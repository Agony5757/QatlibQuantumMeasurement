module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Learning multi-scale entangled states: the algebraic core

Formalisation of the algebraic spine of Landon-Cardinal and Poulin,
*Practical learning method for multi-scale entangled states* (arXiv:1204.0792v1).

The file follows the paper:

* `triProduct` and `objective` (eqs. (3)–(5)): the rank objective on the two-qubit reduced
  density matrix `ρ12[U]` used to identify the disentanglers, together with the
  characteristic-polynomial coefficient `b` and the Newton (Bocher) identity
  `6b = 1 - 3 Tr A² + 2 Tr A³`;
* `normAcc` and `infidelity` (eqs. (7)–(13)): propagation of the elementary error through a
  renormalisation layer, its closed product form, the linear accumulation of errors and the
  inversion that converts a global tolerance `E` into a per-step accuracy `ε ≃ E/m`;
* invariance of the density-matrix data (trace, hermiticity, positivity, Hilbert–Schmidt
  inner product) under the isometric gates of the MERA circuit;
* `sweepBlocks` and `PolyBound` (section II C): the polynomial counting of gates, blocks and
  measurement settings which makes the protocol scalable in the number of particles.
-/

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.MeraLearn12

@[expose] public section

/-! ## 1. The rank objective of eqs. (3)–(5) -/

/-- Coefficient `b` of the characteristic polynomial `P[X] = X⁴ - X³ + aX² - bX + c` of the
two-qubit reduced density matrix `ρ12[U]`, eq. (4): the sum of the products of all triples of
eigenvalues, `b = λ1λ2λ3 + λ1λ2λ4 + λ1λ3λ4 + λ2λ3λ4`. -/
public def triProduct (lam : Fin 4 → ℝ) : ℝ :=
  lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 + lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3

/-- The objective function `f(U, ρ123) = ∑_{k>2} λk` of eq. (3), evaluated on the eigenvalues
of `ρ12[U]` sorted in decreasing order `λ1 ≥ λ2 ≥ λ3 ≥ λ4`: the sum of the two smallest
eigenvalues, i.e. the probability of measuring the disentangled qubit in `|1⟩`. -/
public def objective (lam : Fin 4 → ℝ) : ℝ :=
  lam 2 + lam 3

/-- Eq. (4): the coefficient `b` of the characteristic polynomial of a density matrix is
non-negative, being a sum of products of three non-negative eigenvalues. -/
public theorem triProduct_nonneg {lam : Fin 4 → ℝ} (h : ∀ i, 0 ≤ lam i) :
    0 ≤ triProduct lam := by
  have h012 : (0 : ℝ) ≤ lam 0 * lam 1 * lam 2 := mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)
  have h013 : (0 : ℝ) ≤ lam 0 * lam 1 * lam 3 := mul_nonneg (mul_nonneg (h 0) (h 1)) (h 3)
  have h023 : (0 : ℝ) ≤ lam 0 * lam 2 * lam 3 := mul_nonneg (mul_nonneg (h 0) (h 2)) (h 3)
  have h123 : (0 : ℝ) ≤ lam 1 * lam 2 * lam 3 := mul_nonneg (mul_nonneg (h 1) (h 2)) (h 3)
  unfold triProduct
  linarith

/-- Eq. (5): for eigenvalues sorted as `λ1 ≥ λ2 ≥ λ3 ≥ λ4 ≥ 0`, the coefficient `b` vanishes
exactly when the reduced density matrix `ρ12[U]` has rank at most two, i.e. `λ3 = 0` and
therefore `λ4 = 0`. -/
public theorem triProduct_eq_zero_iff {lam : Fin 4 → ℝ}
    (h0 : 0 ≤ lam 3) (h32 : lam 3 ≤ lam 2) (h21 : lam 2 ≤ lam 1) (h10 : lam 1 ≤ lam 0) :
    triProduct lam = 0 ↔ lam 2 = 0 := by
  have h012 : (0 : ℝ) ≤ lam 0 * lam 1 * lam 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h013 : (0 : ℝ) ≤ lam 0 * lam 1 * lam 3 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h023 : (0 : ℝ) ≤ lam 0 * lam 2 * lam 3 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h123 : (0 : ℝ) ≤ lam 1 * lam 2 * lam 3 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  constructor
  · intro hb
    have hterm : lam 0 * lam 1 * lam 2 = 0 := by
      unfold triProduct at hb
      linarith
    rcases mul_eq_zero.mp hterm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · exact h
  · intro h2
    have h3 : lam 3 = 0 := by linarith
    unfold triProduct
    rw [h2, h3]
    ring

/-- Newton (Bocher) identity stated below eq. (5): for a normalised spectrum (`Tr A = 1`) the
coefficient `b` is a polynomial in the density matrix, `6b = 1 - 3 Tr A² + 2 Tr A³`. -/
public theorem six_mul_triProduct_eq {lam : Fin 4 → ℝ}
    (h1 : lam 0 + lam 1 + lam 2 + lam 3 = 1) :
    6 * triProduct lam =
      1 - 3 * (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 + lam 3 ^ 2) +
        2 * (lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3 + lam 3 ^ 3) := by
  have h3 : lam 3 = 1 - lam 0 - lam 1 - lam 2 := by linarith
  unfold triProduct
  rw [h3]
  ring

/-- Eq. (3): the objective `f(U, ρ123)` is non-negative on a density matrix with non-negative
eigenvalues; it is a probability. -/
public theorem objective_nonneg {lam : Fin 4 → ℝ} (h : ∀ i, 0 ≤ lam i) :
    0 ≤ objective lam := by
  unfold objective
  linarith [h 2, h 3]

/-- Eq. (3): the objective is the probability of measuring the disentangled qubit in the
`|1⟩` state, i.e. one minus the weight carried by the two largest eigenvalues. -/
public theorem objective_eq_one_sub_top {lam : Fin 4 → ℝ}
    (h1 : lam 0 + lam 1 + lam 2 + lam 3 = 1) :
    objective lam = 1 - (lam 0 + lam 1) := by
  unfold objective
  linarith

/-- Eq. (3): on a normalised density matrix the objective is at most one. -/
public theorem objective_le_one {lam : Fin 4 → ℝ}
    (h1 : lam 0 + lam 1 + lam 2 + lam 3 = 1) (h : ∀ i, 0 ≤ lam i) :
    objective lam ≤ 1 := by
  unfold objective
  linarith [h 0, h 1]

/-- The objective of eq. (3) is a faithful proxy for the rank criterion (2) and (5): with
sorted eigenvalues it vanishes exactly when the third eigenvalue does, i.e. when `ρ12[U]` has
rank at most two. -/
public theorem objective_eq_zero_iff {lam : Fin 4 → ℝ}
    (h0 : 0 ≤ lam 3) (h32 : lam 3 ≤ lam 2) :
    objective lam = 0 ↔ lam 2 = 0 := by
  unfold objective
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-! ## 2. Propagation of the local error, eqs. (7)–(13) -/

/-- The unnormalised survival probability `1 + ε^cm_k` of eqs. (11)–(12), defined by the
recurrence `P_{k+1} = (1 + ε_k) P_k` with `P_0 = 1`; the paper's elementary errors `ε_1, ε_2,
…` are the values `eps 0, eps 1, …` of the sequence below. -/
public def normAcc (eps : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => normAcc eps k * (1 + eps k)

/-- Eq. (13): the infidelity `1 - |⟨φ|ψ⟩|²` between the reconstructed state `|φ⟩` and the
experimental state `|ψ⟩`, expressed through the accumulated error `1 + ε^cm_m`. -/
public noncomputable def infidelity (eps : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 - 1 / normAcc eps m

/-- Eq. (11): orthogonality of the elementary error vector to the accumulated error vector
turns the squared norms into the multiplicative recurrence
`ε + (1 + ε) ε^cm = (1 + ε)(1 + ε^cm) - 1`. -/
public theorem accum_step (eps acc : ℝ) :
    eps + (1 + eps) * acc = (1 + eps) * (1 + acc) - 1 := by
  ring

/-- Eq. (8): post-selecting the `|0⟩` outcome of the disentangled qubit succeeds with
probability `(1 + ε)⁻¹`, so the post-selected branch carries the normalisation
`(1 + ε)^{-1/2}`. -/
public theorem postselect_probability (eps : ℝ) (h : 0 ≤ eps) :
    (1 / Real.sqrt (1 + eps)) ^ 2 = 1 / (1 + eps) := by
  have hpos : (0 : ℝ) < 1 + eps := by linarith
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]

/-- Eqs. (7) and (9): the branch `|0⟩|η⟩ + |e⟩` normalised by `√(1 + ε)` has unit norm when
`‖η‖² = 1` and `‖e‖² = ε`, which is the normalisation of the state after each elementary step
of the protocol. -/
public theorem normalized_branch_norm (eps : ℝ) (h : 0 ≤ eps) :
    (1 + eps) / (Real.sqrt (1 + eps)) ^ 2 = 1 := by
  have hpos : (0 : ℝ) < 1 + eps := by linarith
  rw [Real.sq_sqrt (le_of_lt hpos)]
  exact div_self hpos.ne'

/-- Eq. (12): the accumulated factor `1 + ε^cm_m` is positive whenever all elementary errors
are non-negative. -/
public theorem normAcc_pos (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ) :
    0 < normAcc eps m := by
  induction m with
  | zero => simp [normAcc]
  | succ m ih =>
    simp only [normAcc]
    exact mul_pos ih (by linarith [h m])

/-- Eq. (12): the accumulated error has the closed product form
`1 + ε^cm_m = ∏_{i<m} (1 + ε_i)`. -/
public theorem normAcc_eq_prod (eps : ℕ → ℝ) (m : ℕ) :
    normAcc eps m = ∏ i ∈ Finset.range m, (1 + eps i) := by
  induction m with
  | zero => simp [normAcc]
  | succ m ih =>
    simp only [normAcc, ih, Finset.prod_range_succ]

/-- Eq. (12): the accumulated factor dominates `1 + ∑_{i<m} ε_i` (Bernoulli's inequality for
products), which is the quantitative source of the linear accumulation of errors. -/
public theorem one_add_sum_le_normAcc (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ) :
    1 + ∑ i ∈ Finset.range m, eps i ≤ normAcc eps m := by
  induction m with
  | zero => simp [normAcc]
  | succ m ih =>
    have hS : (0 : ℝ) ≤ ∑ i ∈ Finset.range m, eps i := Finset.sum_nonneg (fun i _ => h i)
    have hm : (0 : ℝ) ≤ eps m := h m
    have hstep :
        (1 + ∑ i ∈ Finset.range m, eps i) * (1 + eps m) ≤
          normAcc eps m * (1 + eps m) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    simp only [normAcc, Finset.sum_range_succ]
    nlinarith [hstep, mul_nonneg hS hm]

/-- Eq. (13): the infidelity in closed product form,
`1 - |⟨φ|ψ⟩|² = 1 - 1/∏_{i<m} (1 + ε_i)`. -/
public theorem infidelity_eq_prod (eps : ℕ → ℝ) (m : ℕ) :
    infidelity eps m = 1 - 1 / ∏ i ∈ Finset.range m, (1 + eps i) := by
  simp only [infidelity, normAcc_eq_prod]

/-- Auxiliary form of (13) used to bound the infidelity: the accumulated product `P_m` obeys
`P_m (1 - ∑_{i<m} ε_i) ≤ 1`, the multiplicative counterpart of the linear accumulation of
errors. -/
public theorem prod_mul_one_sub_sum_le (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ) :
    (∏ i ∈ Finset.range m, (1 + eps i)) * (1 - ∑ i ∈ Finset.range m, eps i) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hS : (0 : ℝ) ≤ ∑ i ∈ Finset.range m, eps i := Finset.sum_nonneg (fun i _ => h i)
    have hm : (0 : ℝ) ≤ eps m := h m
    have hP : (0 : ℝ) ≤ ∏ i ∈ Finset.range m, (1 + eps i) :=
      Finset.prod_nonneg (fun i _ => by linarith [h i])
    have hfac : (1 + eps m) * (1 - (∑ i ∈ Finset.range m, eps i) - eps m) ≤
        1 - ∑ i ∈ Finset.range m, eps i := by
      nlinarith [hS, hm, mul_nonneg hS hm, mul_nonneg hm hm]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc (∏ i ∈ Finset.range m, (1 + eps i)) * (1 + eps m) *
          (1 - ((∑ i ∈ Finset.range m, eps i) + eps m))
        = (∏ i ∈ Finset.range m, (1 + eps i)) *
            ((1 + eps m) * (1 - (∑ i ∈ Finset.range m, eps i) - eps m)) := by
          ring
      _ ≤ (∏ i ∈ Finset.range m, (1 + eps i)) * (1 - ∑ i ∈ Finset.range m, eps i) :=
          mul_le_mul_of_nonneg_left hfac hP
      _ ≤ 1 := ih

/-- Eq. (13): the global infidelity is bounded by the sum of the elementary errors, i.e. errors
accumulate linearly in the number of disentanglers. -/
public theorem infidelity_le_sum (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ) :
    infidelity eps m ≤ ∑ i ∈ Finset.range m, eps i := by
  have hP : (0 : ℝ) < ∏ i ∈ Finset.range m, (1 + eps i) :=
    Finset.prod_pos (fun i _ => by linarith [h i])
  have hkey := prod_mul_one_sub_sum_le eps h m
  have hle : 1 - ∑ i ∈ Finset.range m, eps i ≤
      1 / ∏ i ∈ Finset.range m, (1 + eps i) := by
    rw [le_div_iff₀ hP]
    linarith
  unfold infidelity
  rw [normAcc_eq_prod]
  linarith

/-- Eq. (13): with a uniform bound `ε_i ≤ ε` on the elementary errors, the global infidelity is
at most `m ε`; a precision inversely proportional to the number of disentanglers therefore
suffices for a constant global error. -/
public theorem infidelity_le_mul (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ) (e : ℝ)
    (he : ∀ i, eps i ≤ e) :
    infidelity eps m ≤ m * e := by
  have h1 := infidelity_le_sum eps h m
  have h2 : ∑ i ∈ Finset.range m, eps i ≤ m * e := by
    calc ∑ i ∈ Finset.range m, eps i ≤ ∑ _i ∈ Finset.range m, e :=
          Finset.sum_le_sum (fun i _ => he i)
      _ = m * e := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- Inversion of (13): a uniform per-step error whose `m`-fold amplification satisfies
`(1 + ε)^m (1 - E) ≤ 1` guarantees a global infidelity of at most `E`. -/
public theorem infidelity_le_of_pow_mul_le (eps : ℕ → ℝ) (h : ∀ i, 0 ≤ eps i) (m : ℕ)
    (e E : ℝ) (he : ∀ i, eps i ≤ e) (hE : E < 1) (hbound : (1 + e) ^ m * (1 - E) ≤ 1) :
    infidelity eps m ≤ E := by
  have he0 : (0 : ℝ) ≤ e := le_trans (h 0) (he 0)
  have hP : (0 : ℝ) < (1 + e) ^ m := pow_pos (by linarith) m
  have hNpos : (0 : ℝ) < normAcc eps m := normAcc_pos eps h m
  have hprod : ∀ n, ∏ i ∈ Finset.range n, (1 + eps i) ≤ (1 + e) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have h1 : 0 ≤ ∏ i ∈ Finset.range k, (1 + eps i) :=
        Finset.prod_nonneg fun i _ => by linarith [h i]
      have h2 : 0 ≤ 1 + e := by linarith
      calc (∏ i ∈ Finset.range k, (1 + eps i)) * (1 + eps k)
          ≤ (∏ i ∈ Finset.range k, (1 + eps i)) * (1 + e) :=
            mul_le_mul_of_nonneg_left (by linarith [he k]) h1
        _ ≤ (1 + e) ^ k * (1 + e) := mul_le_mul_of_nonneg_right ih h2
  have hNle : normAcc eps m ≤ (1 + e) ^ m := by
    rw [normAcc_eq_prod]
    exact hprod m
  have hinv : 1 / (1 + e) ^ m ≤ 1 / normAcc eps m :=
    one_div_le_one_div_of_le hNpos hNle
  have hEpos : (0 : ℝ) < 1 - E := by linarith
  have hEP : 1 - E ≤ 1 / (1 + e) ^ m := by
    rw [le_div_iff₀ hP]
    linarith
  unfold infidelity
  linarith

/-- The per-step tolerance of the paper, `ε = (1 - E)^{-1/m} - 1`: its `m`-fold amplification
is exactly `(1 - E)⁻¹`, so that `ε ≤ (1 - E)^{-1/m} - 1` is the sufficient condition on the
elementary error for a global error `E` (and `≃ E/m` for small `E`). -/
public theorem eps_threshold_pow {E : ℝ} (hE : 0 < 1 - E) (m : ℕ) (hm : 0 < m) :
    (((1 - E) ^ (-(1 / (m : ℝ))) - 1) + 1) ^ m * (1 - E) = 1 := by
  have hbase : (0 : ℝ) ≤ 1 - E := le_of_lt hE
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hprod : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
    rw [one_div, inv_mul_cancel₀ hmne]
  have hmul : (-(1 / (m : ℝ))) * (m : ℝ) = -1 := by
    rw [neg_mul, hprod]
  rw [sub_add_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hbase, hmul, Real.rpow_neg_one]
  exact inv_mul_cancel₀ (ne_of_gt hE)

/-! ## 3. Isometric disentanglers and isometries -/

section UnitaryGates

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Eq. (1): a unitary gate preserves the trace of the density matrix it acts on, so the
reduced density matrix `ρ12[U] = Tr3 (I ⊗ U) ρ123 (I ⊗ U)†` is again a normalised state. -/
public theorem trace_conj_of_unitary (U rho : Matrix N N ℂ) (hU : Uᴴ * U = 1) :
    (U * rho * Uᴴ).trace = rho.trace := by
  rw [Matrix.trace_mul_comm (U * rho) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [DecidableEq N] in
/-- Eq. (1): conjugating by any gate preserves hermiticity, so the rotated reduced density
matrix `ρ12[U]` is hermitian whenever `ρ123` is. -/
public theorem isHermitian_conj (U rho : Matrix N N ℂ) (hrho : rhoᴴ = rho) :
    (U * rho * Uᴴ)ᴴ = U * rho * Uᴴ := by
  simp [Matrix.conjTranspose_mul, hrho, Matrix.mul_assoc]

omit [DecidableEq N] in
/-- Eq. (1): disentanglers and isometries map density matrices to density matrices —
conjugation by a gate preserves positive semidefiniteness. -/
public theorem posSemidef_conj (U : Matrix N N ℂ) {rho : Matrix N N ℂ} (h : rho.PosSemidef) :
    (U * rho * Uᴴ).PosSemidef :=
  h.mul_mul_conjTranspose_same U

/-- The disentanglers and isometries of the MERA circuit compose: a product of unitary gates
is unitary, as used when a whole layer is applied to the state in eqs. (8)–(10). -/
public theorem unitary_mul (U V : Matrix N N ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  calc (U * V)ᴴ * (U * V) = Vᴴ * Uᴴ * (U * V) := by rw [Matrix.conjTranspose_mul]
    _ = Vᴴ * (Uᴴ * U) * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * 1 * V := by rw [hU]
    _ = 1 := by rw [Matrix.mul_one, hV]

/-- Eq. (13): the Hilbert–Schmidt inner product of two density matrices — the fidelity
`|⟨φ|ψ⟩|²` for pure states — is invariant under the unitary gates of the circuit, so undoing a
layer does not change the measured fidelity. -/
public theorem trace_mul_conj_of_unitary (U rho sigma : Matrix N N ℂ) (hU : Uᴴ * U = 1) :
    (U * rho * Uᴴ * (U * sigma * Uᴴ)).trace = (rho * sigma).trace := by
  have h : U * rho * Uᴴ * (U * sigma * Uᴴ) = U * (rho * sigma) * Uᴴ := by
    calc U * rho * Uᴴ * (U * sigma * Uᴴ)
        = U * rho * (Uᴴ * U) * sigma * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * rho * 1 * sigma * Uᴴ := by rw [hU]
      _ = U * (rho * sigma) * Uᴴ := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [h]
  exact trace_conj_of_unitary U (rho * sigma) hU

end UnitaryGates

/-! ## 4. Polynomial parameter and sample scaling (section II C) -/

/-- A function `f : ℕ → ℕ` is polynomially bounded when `f n ≤ C n^k` for some constants
`C`, `k` independent of the number of particles `n`. -/
public def PolyBound (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n : ℕ, f n ≤ C * n ^ k

/-- Number of three-qubit tomographies performed by one sweep of the learning protocol on `n`
sites at MERA depth `L`. -/
public def sweepBlocks (L n : ℕ) : ℕ :=
  L * n

/-- Section II A: each renormalisation layer of a binary MERA on `n` sites consists of at most
`n / 2` disentanglers and at most `n / 2` isometries, hence at most `n` gates — a number that
does not depend on the total size of the system. -/
public theorem layer_gate_count (n : ℕ) :
    n / 2 + n / 2 ≤ n := by
  have h : n / 2 + n / 2 = 2 * (n / 2) := by ring
  rw [h]
  exact Nat.mul_div_le n 2

/-- Section II C: a sweep over `L ≤ n` layers performs at most `L n ≤ n²` block tomographies,
i.e. a number polynomial in the number of particles. -/
public theorem sweepBlocks_le_sq {L n : ℕ} (hL : L ≤ n) :
    sweepBlocks L n ≤ n * n := by
  unfold sweepBlocks
  exact Nat.mul_le_mul_right n hL

/-- Section II C: the block count of a sweep is bounded by `n²`. -/
public theorem sweepBlocks_pow (L n : ℕ) (hL : L ≤ n) :
    sweepBlocks L n ≤ n ^ 2 := by
  rw [pow_two]
  exact sweepBlocks_le_sq hL

/-- Monotonicity of polynomial bounds, used to transfer the bound on block counts to the
number of measurement settings. -/
public theorem polyBound_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun n => le_trans (h n) (hC n)⟩

/-- The quadratic function `n ↦ n²` is polynomially bounded. -/
public theorem polyBound_mul_self : PolyBound (fun n : ℕ => n * n) := by
  refine ⟨1, 2, fun n => ?_⟩
  rw [pow_two, one_mul]

/-- Linear growth is polynomial: `n ↦ c n` satisfies the bound with exponent one. -/
public theorem polyBound_const_mul (c : ℕ) : PolyBound (fun n : ℕ => c * n) := by
  refine ⟨c, 1, fun n => ?_⟩
  rw [pow_one]

/-- Quadratic growth is polynomial: `n ↦ c n²`. -/
public theorem polyBound_const_mul_sq (c : ℕ) : PolyBound (fun n : ℕ => c * (n * n)) := by
  refine ⟨c, 2, fun n => ?_⟩
  rw [pow_two]

/-- Section II C: the number of block tomographies of one sweep is polynomial in the number of
particles whenever the MERA depth grows at most linearly with the system size. -/
public theorem sweepBlocks_polyBound (L : ℕ → ℕ) (hL : ∀ n, L n ≤ n) :
    PolyBound (fun n => sweepBlocks (L n) n) :=
  polyBound_of_le (fun n => sweepBlocks_le_sq (hL n)) polyBound_mul_self

/-- Section II C: the number of measurement settings per sweep is polynomial in `n`. Each of
the `L n` blocks is a block of a fixed number `c` of qubits, so the settings count is `c` times
the block count; this is the scalability statement underlying the "1197 different measurement
settings for each sweep of the 24 qubit system" benchmark. -/
public theorem settings_polyBound (L : ℕ → ℕ) (c : ℕ) (hL : ∀ n, L n ≤ n) :
    PolyBound (fun n => c * sweepBlocks (L n) n) := by
  refine ⟨c, 2, fun n => ?_⟩
  have h := Nat.mul_le_mul_left c (sweepBlocks_le_sq (L := L n) (n := n) (hL n))
  rw [pow_two]
  exact h

end

end QatlibQuantumMeasurement.Papers.MeraLearn12
