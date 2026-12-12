module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped ComplexOrder Matrix

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.GenericPure17

/-! ## Counting the real parameters of pure states (Section I) -/

/-- `pureStateParams D` is the number `2 * D - 2` of real parameters of a normalized
pure state in `ℂ^D`; for `N` qudits of local dimension `d` one has `D = d ^ N`. -/
public def pureStateParams (D : ℕ) : ℕ := 2 * D - 2

/-- `hermitianDim D` is the real dimension `D * D` of the Hermitian `D × D` matrices,
the number of outcomes required by full (naive) tomography. -/
public def hermitianDim (D : ℕ) : ℕ := D * D

/-- `tracelessDim D` is the number `D * D - 1` of independent traceless Hermitian
observables of a `D`-level system. -/
public def tracelessDim (D : ℕ) : ℕ := D * D - 1

/-- `pureMinOutcomes D` is the minimal number `2 * D - 1` of POVM outcomes able to
determine an arbitrary `D`-level pure state: `M` outcomes carry only `M - 1` independent
probabilities, while `2 * D - 2` parameters must be recovered. -/
public def pureMinOutcomes (D : ℕ) : ℕ := 2 * D - 1

/-- `rdmParams d k` is the number `d ^ (2 * k) - 1` of real parameters of a `k`-body
reduced density matrix of an `N`-qudit system of local dimension `d`. -/
public def rdmParams (d k : ℕ) : ℕ := d ^ (2 * k) - 1

/-- `twoRdmParams d k` is the combined parameter count `2 * (d ^ (2 * k) - 1)` of the
two `k`-body RDMs on which the reconstruction scheme of the paper is based. -/
public def twoRdmParams (d k : ℕ) : ℕ := 2 * (d ^ (2 * k) - 1)

/-- `quditPureParams d N` is the number `2 * d ^ N - 2` of real parameters of an
`N`-qudit pure state with local dimension `d` and total dimension `D = d ^ N`. -/
public def quditPureParams (d N : ℕ) : ℕ := 2 * d ^ N - 2

/-- `threeBodyPureParams d` is the count `2 * (2 * d * d) - 2` of real parameters of a
pure state in `ℂ² ⊗ ℂ^d ⊗ ℂ^d`, the setting of Sections II and III. -/
public def threeBodyPureParams (d : ℕ) : ℕ := 2 * (2 * d * d) - 2

/-- `threeBodyTwoRdmParams d` is the count `2 * (2 * d * (2 * d) - 1)` of the RDMs on
`H₁ ⊗ H₂` and `H₁ ⊗ H₃` with `dim H₁ = 2` and `dim H₂ = dim H₃ = d`. -/
public def threeBodyTwoRdmParams (d : ℕ) : ℕ := 2 * (2 * d * (2 * d) - 1)

/-- Section I: the parameter count of a `D`-level pure state equals `2 * (D - 1)`. -/
public theorem pureStateParams_eq (D : ℕ) : pureStateParams D = 2 * (D - 1) := by
  unfold pureStateParams
  omega

/-- Section I: the `O(D)` count, i.e. a pure state carries no more than `2 * D` real
parameters. -/
public theorem pureParams_linear_bound (D : ℕ) : pureStateParams D ≤ 2 * D := by
  unfold pureStateParams
  omega

/-- Section I: a pure state has at most as many parameters as there are independent
traceless Hermitian observables, `2 * D - 2 ≤ D² - 1`. -/
public theorem pureParams_le_tracelessDim (D : ℤ) : 2 * D - 2 ≤ D ^ 2 - 1 := by
  nlinarith [sq_nonneg (D - 1)]

/-- Section I: the traceless Hermitian observables form a proper subspace of the
Hermitian matrices, `D² - 1 < D²`. -/
public theorem tracelessDim_lt_hermitianDim (D : ℤ) : D ^ 2 - 1 < D ^ 2 := by
  linarith

/-- Section I: for `D ≥ 2` an informationally complete POVM is never cheaper than the
optimal pure-state scheme, `2 * D - 1 ≤ D² - 1`. -/
public theorem icPovmMinOutcomes_ge_pureMinOutcomes (D : ℤ) (hD : 2 ≤ D) :
    2 * D - 1 ≤ D ^ 2 - 1 := by
  have h1 : 0 ≤ D := by linarith
  have h2 : 0 ≤ D - 2 := by linarith
  have h3 : 0 ≤ D * (D - 2) := mul_nonneg h1 h2
  nlinarith [h3]

/-- Section I: `M` POVM outcomes yield only `M - 1` independent probabilities, so
recovering the `2 * D - 2` parameters of a pure state forces `M ≥ 2 * D - 1`. -/
public theorem povm_outcomes_lower_bound (D M : ℕ) (hM : 1 ≤ M)
    (h : 2 * D - 2 ≤ M - 1) : 2 * D - 1 ≤ M := by
  omega

/-- Section I (counting input): powers of a positive base are monotone in the exponent. -/
public theorem one_le_pow_le_pow {d : ℕ} (hd : 1 ≤ d) {a b : ℕ} (h : a ≤ b) :
    d ^ a ≤ d ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.add_succ, pow_succ]
      calc d ^ a ≤ d ^ (a + c) := ih (Nat.le_add_right a c)
        _ = d ^ (a + c) * 1 := (Nat.mul_one _).symm
        _ ≤ d ^ (a + c) * d := Nat.mul_le_mul_left _ hd

/-- Section I: two `k`-body RDMs of an `N`-qudit system carry `2 * (d ^ (2 * k) - 1)`
parameters, enough for the `2 * d ^ N - 2` parameters of a pure state whenever
`N ≤ 2 * k`. -/
public theorem qudit_two_rdm_suffices (d N k : ℕ) (hd : 1 ≤ d) (hk : N ≤ 2 * k) :
    quditPureParams d N ≤ twoRdmParams d k := by
  unfold quditPureParams twoRdmParams
  have h : d ^ N ≤ d ^ (2 * k) := one_le_pow_le_pow hd hk
  have h1 : 0 < d ^ (2 * k) := pow_pos (by omega : (0 : ℕ) < d) (2 * k)
  omega

/-- Section I: the qubit case `d = 2`, in which two `k`-body RDMs suffice as soon as
`N ≤ 2 * k`. -/
public theorem qubit_two_rdm_suffices (N k : ℕ) (hk : N ≤ 2 * k) :
    pureStateParams (2 ^ N) ≤ twoRdmParams 2 k := by
  unfold pureStateParams twoRdmParams
  have h : 2 ^ N ≤ 2 ^ (2 * k) := one_le_pow_le_pow (by norm_num) hk
  have h1 : 0 < 2 ^ (2 * k) := pow_pos (by norm_num : (0 : ℕ) < 2) (2 * k)
  omega

/-- Section I: for an odd number `2 * k + 1` of qubits, two `(k + 1)`-body RDMs already
suffice — the `⌈(N + 1) / 2⌉`-body choice advertised in the abstract. -/
public theorem odd_qubit_threshold (k : ℕ) :
    pureStateParams (2 ^ (2 * k + 1)) ≤ twoRdmParams 2 (k + 1) := by
  apply qubit_two_rdm_suffices
  omega

/-- Section I and reference [14]: the two-body RDMs of a generic three-qubit state
determine it, since `14 ≤ 30`. -/
public theorem three_qubit_two_body_suffices :
    pureStateParams (2 ^ 3) ≤ twoRdmParams 2 2 := by
  unfold pureStateParams twoRdmParams
  norm_num

/-- Section I: a single one-body RDM of a four-qubit state carries `6` parameters only,
fewer than the `30` of the state itself. -/
public theorem four_qubit_one_rdm_insufficient :
    2 * (2 ^ (2 * 1) - 1) < pureStateParams (2 ^ 4) := by
  unfold pureStateParams
  norm_num

/-- Section III: for `ℂ² ⊗ ℂ^d ⊗ ℂ^d` the two RDMs on `H₁ ⊗ H₂` and `H₁ ⊗ H₃` carry
`8 * d ^ 2 - 2` parameters, at least the `4 * d ^ 2 - 2` of the state. -/
public theorem three_body_two_rdm_counting (d : ℕ) (hd : 1 ≤ d) :
    threeBodyPureParams d ≤ threeBodyTwoRdmParams d := by
  unfold threeBodyPureParams threeBodyTwoRdmParams
  have hle : 2 * d * d ≤ 2 * d * (2 * d) := Nat.mul_le_mul_left (2 * d) (by omega)
  have hpos : 0 < 2 * d * (2 * d) := by
    have h1 : 0 < 2 * d := by omega
    exact Nat.mul_pos h1 h1
  omega

/-- Section I (dimension threshold): there is no injection from a set of `n` real
parameters into `m < n` outcomes, so a scheme with fewer than `2 * D - 1` outcomes
cannot determine all `D`-level pure states. -/
public theorem parameter_outcome_threshold (n m : ℕ) (h : m < n) :
    ¬ ∃ f : Fin n → Fin m, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin m) :=
    Fintype.card_le_of_injective (f := f) hf
  simp at hle
  omega

/-- Section I: the dimension threshold specialized to the pure-state parameter count
`2 * D - 2`. -/
public theorem povm_outcomes_threshold (D M : ℕ) (h : M - 1 < pureStateParams D) :
    ¬ ∃ f : Fin (pureStateParams D) → Fin (M - 1), Function.Injective f :=
  parameter_outcome_threshold _ _ h

/-! ## Definitions 2 and 3 and the recovery identities -/

/-- Definition 2, equation (2.2): `ρ ∼ ρ'` when both RDMs `Tr₃` and `Tr₂` agree. -/
public def SameRDMs {S R : Type*} (Tr2 Tr3 : S → R) (rho sigma : S) : Prop :=
  Tr3 rho = Tr3 sigma ∧ Tr2 rho = Tr2 sigma

/-- Definition 3, equation (2.3): `|ψ⟩` is `(12, 13)`-UDA when the operators with the
same two RDMs are exactly `|ψ⟩⟨ψ|`. -/
public def IsUDA {S : Type*} (equiv : S → S → Prop) (psi : S) : Prop :=
  ∀ rho : S, equiv rho psi ↔ rho = psi

/-- Definition 3, equation (2.3): for a `(12, 13)`-UDA state, any `ρ` whose two RDMs
agree with those of `|ψ⟩⟨ψ|` must equal `|ψ⟩⟨ψ|` — the recovery property. -/
public theorem uda_singleton {S R : Type*} (Tr2 Tr3 : S → R) (psi : S)
    (h : IsUDA (SameRDMs Tr2 Tr3) psi) (rho : S) (hρ : SameRDMs Tr2 Tr3 rho psi) :
    rho = psi :=
  (h rho).mp hρ

/-- Lemma 1: `(12, 13)`-UDA is invariant under local unitary transformations, since
these act as bijective relabellings of states and of their RDMs (equation (2.1) and the
proof of Lemma 1). -/
public theorem isUDA_map {S T : Type*} (f : S → T) (equiv : S → S → Prop)
    (equiv' : T → T → Prop) (psi : S)
    (hf : ∀ a b : S, equiv' (f a) (f b) ↔ equiv a b)
    (hb : Function.Bijective f) (h : IsUDA equiv psi) : IsUDA equiv' (f psi) := by
  intro rho'
  obtain ⟨rho, rfl⟩ := hb.2 rho'
  rw [hf rho psi, h rho]
  constructor
  · intro hrs
    rw [hrs]
  · intro hrs
    exact hb.1 hrs

/-- Equations (3.6) and (3.7): in the expansion (3.5) of a candidate `ρ`, the cross
coefficient satisfies `α* c = c` with `c = ⟨1|Tr₂(|ψ⟩⟨ψ|)|d⟩ = |ψ₁₁⟩⟨ψ₁d| ≠ 0` by
regularity (Definition 4), hence `α = 1` and `ρ = |ψ⟩⟨ψ|`. -/
public theorem crossCoefficient_eq_one (alpha c : ℂ) (hc : c ≠ 0)
    (h : star alpha * c = c) : alpha = 1 := by
  have h1 : star alpha = 1 := by
    refine mul_right_cancel₀ hc ?_
    simpa using h
  have h2 : star (star alpha) = star (1 : ℂ) := congrArg star h1
  simpa using h2

/-- Equation (3.11): the Gram matrix of a positive semidefinite `H` on the pair
`(|ψ⟩, |nr⟩)` has nonnegative determinant, which is exactly the Cauchy–Schwarz step
`⟨ψ|H|nr⟩ ^ 2 ≤ ⟨ψ|H|ψ⟩ * ⟨nr|H|nr⟩` used to prove `H − |ϕ⟩⟨ϕ| ≥ 0`. -/
public theorem gramDet_nonneg {a b c : ℝ} (h : 0 ≤ a * c - b ^ 2) : b ^ 2 ≤ a * c := by
  linarith

/-- The rank-one projector `|v⟩⟨v|` of a normalized vector is idempotent; this is the
projective identity behind the blocks `P₁ ρ P₁` and `P₂ ρ P₂` of Theorem 1,
equations (3.20) and (3.21). -/
public theorem rankOneProjector_mul_self {n : ℕ} (v : Fin n → ℝ)
    (hv : Finset.univ.sum (fun k : Fin n => v k * v k) = 1) :
    Matrix.of (fun i j : Fin n => v i * v j) * Matrix.of (fun i j : Fin n => v i * v j)
      = Matrix.of (fun i j : Fin n => v i * v j) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hterm : ∀ k : Fin n, (v i * v k) * (v k * v j) = (v i * v j) * (v k * v k) := by
    intro k
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [← Finset.mul_sum, hv]
  ring

/-- Equations (3.21) and (3.24): for a projector `P`, the compressed block `P ρ P` has
the same trace as `ρ P`, by cyclicity of the trace; this is the identity underlying the
`Tr₂(P₂ ρ P₂)` and `Tr₃(P₂ ρ P₂)` computations of Theorem 1. -/
public theorem trace_compress {n : ℕ} (P rho : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) :
    Matrix.trace (P * rho * P) = Matrix.trace (rho * P) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm P (rho * P), Matrix.mul_assoc, hP]

/-- Observation 1, Case A: if `|ϕ⟩⟨r| = |ϕ'⟩⟨r|` with `|r⟩ ≠ 0`, then `|ϕ⟩ = |ϕ'⟩`, so
the completion `|ϕ⟩` in `H|n⟩ = |ϕ⟩⟨r|` is unique. -/
public theorem rankOne_factor_unique {n : ℕ} {phi phi' r : Fin n → ℝ} (hr : r ≠ 0)
    (h : ∀ i j : Fin n, phi i * r j = phi' i * r j) : phi = phi' := by
  funext i
  have hex : ∃ j : Fin n, r j ≠ 0 := by
    by_contra hc
    apply hr
    funext j
    by_contra hne
    exact hc ⟨j, hne⟩
  obtain ⟨j, hj⟩ := hex
  exact mul_right_cancel₀ hj (h i j)

/-- `invSqrtTwo` is the normalization factor `1 / √2` of a balanced qubit superposition. -/
public noncomputable def invSqrtTwo : ℝ := 1 / Real.sqrt 2

/-- Section II and equation (2.7): balanced superpositions are normalized by `1 / √2`,
that is `(1 / √2) ^ 2 = 1 / 2`. -/
public theorem invSqrtTwo_sq : invSqrtTwo ^ 2 = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold invSqrtTwo
  rw [div_pow, one_pow, h2]

end QatlibQuantumMeasurement.Papers.GenericPure17

end
