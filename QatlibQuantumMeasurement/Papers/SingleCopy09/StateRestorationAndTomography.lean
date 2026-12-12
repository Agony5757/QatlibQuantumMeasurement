module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import QatlibQuantumMeasurement.Papers.SingleCopy09.SingleCopy

/-!
# Quantum state restoration, single-copy tomography, and query complexity

Complete formalization of the remaining main results of
"Quantum state restoration and single-copy tomography"
(Edward Farhi, David Gosset, Avinatan Hassidim, Andrew Lutomirski, Daniel Nagaj, and Peter Shor,
arXiv:0912.3823v1):

* **Theorem 1 & Sec. II.A (pp. 3–5, Eqs. 1–3)**:
  Bipartite Schmidt-decomposed pure state `|ψ⟩ = ∑_{i=1}^χ √p_i |u_i⟩|v_i⟩`, exact partial trace
  maps `F₀`, `F₁`, closed-form Schmidt-basis matrix action, provable convergence of the expected
  stopping-time series `T(σ) = ∑_{k=1}^∞ k Tr[F₁(F₀^{k-1}(σ))]`, first-step conditioning
  `T(σ) = Tr(σ) + T(F₀(σ))`, exact expected oracle-call count `T(ρ_A) = χ · d`, and `T(ρ_A) ≤ d²`.
* **Coherent measurement oracle circuit identity (Thms. 1–2, p. 3, p. 6, p. 9)**:
  Phase kickback of `O_P = P ⊗ I + (I - P) ⊗ σ_x` on ancilla `|-⟩` implements `(2P - I) ⊗ I`
  using one oracle query and one ancilla qubit, and `O_P` is a Hermitian unitary involution.
* **Sec. III POVM reduction (pp. 5–6)**:
  Stinespring dilation `U(|φ⟩|0⟩) = ∑_i (A_i|φ⟩)|i⟩` maps any `d`-outcome POVM `{E_i = A_i† A_i}`
  to computational-basis probabilities `Tr[ρ_B |i⟩⟨i|] = ⟨φ|E_i|φ⟩` and uncomputes back to `|φ⟩`.
* **Sec. III.A State Restoration estimation & Eq. (4) Hoeffding bound (p. 6)**:
  Self-contained Hoeffding's lemma and finite-sample Hoeffding inequality on `Fin N → Bool`,
  union bound over `d` outcomes, and expected oracle cost `E[M_SR] = χ d N` (`O((χd/δ²) log(d/ε))`).
* **Sec. III.B & III.B.1 Jordan 2D plane (Eqs. 5–8) & Alternating Projections (Eq. 9, pp. 7–8)**:
  Orthonormal bases `{|v_i⟩, |v_i^⊥⟩}` and `{|ψ⟩, |ψ_i^⊥⟩}`, Eqs. (5)–(8), exact symmetric
  two-state random walk bound `w(r) ≤ r w(1)` giving expected rounds `≤ 2N`, Hoeffding accuracy
  on `2N - 1` differences, and total expected oracle calls `E[M_AP] ≤ 2d⌈1/2 + ln(2d/ε)/(4δ²)⌉`.
* **Sec. III.B.2 Phase Estimation, Theorem 2 & Table I (Eqs. 10–13, pp. 8–11)**:
  Exact `2 × 2` rotation `W_i|_{S_i} = exp(-2 i θ_i σ_y)` (Eq. 10), eigenvectors `|φ_i^±⟩` with
  eigenvalues `e^{∓ i 2π φ_i}` (Eq. 11), `cos²(π x)` symmetry and Lipschitz bound `≤ π|α - β|`,
  exact symmetric walk `Pr[|ψ^⊥⟩ → |ψ^⊥⟩] = Pr[|ψ⟩ → |ψ⟩]`, exact median lemma
  `P(Bin(r, 1/4) > r/2) ≤ (1/2)(√3/2)^r`, choice of `t` and `r` (Eq. 12), corrected Eq. (13)
  bound `E[M_PE] < 2d r (24π/δ + 1)`, Theorem 2 asymptotic scaling `O((d/δ) log(d/ε))`, and
  a concrete counterexample witness for the confirmed ceiling-omission erratum `2^t ≤ 12π/δ`
  at `δ = π` (`2^4 = 16 > 12`).
-/

namespace QatlibQuantumMeasurement.Papers.SingleCopy09

@[expose] public section

open scoped BigOperators Matrix Kronecker
open Filter Topology

/-! ## Section 1: Bipartite partial trace, Schmidt decomposition, and Theorem 1 -/

/-- Partial trace over subsystem `B` on `H_A ⊗ H_B = (Fin dA × Fin dB → ℂ)`. -/
public def ptraceB {dA dB : ℕ}
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a₁ a₂ => ∑ b : Fin dB, M (a₁, b) (a₂, b)

/-- Partial trace over subsystem `A` on `H_A ⊗ H_B = (Fin dA × Fin dB → ℂ)`. -/
public def ptraceA {dA dB : ℕ}
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : Fin dA, M (a, b₁) (a, b₂)

/-- Outer product `|u⟩⟨v|` for column vectors on a finite index type. -/
public def ketBra {α : Type*} (u v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- Tensor product of two state vectors `|u⟩ ⊗ |v⟩`. -/
public def vecKron {α β : Type*} (u : α → ℂ) (v : β → ℂ) : α × β → ℂ :=
  fun p => u p.1 * v p.2

/-- Hermitian inner product `⟨u, v⟩ = ∑ i, star (u i) * v i` on an arbitrary finite index type. -/
public def hinner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ i : α, star (u i) * v i

/-- Bipartite pure state in Schmidt form `|ψ⟩ = ∑_{i : Fin χ} √(p i) |u i⟩ ⊗ |v i⟩`
(Sec. II, p. 3 of arXiv:0912.3823v1). -/
public noncomputable def schmidtKet {dA dB χ : ℕ}
    (p : Fin χ → ℝ) (u : Fin χ → Fin dA → ℂ) (v : Fin χ → Fin dB → ℂ) :
    Fin dA × Fin dB → ℂ :=
  fun ab => ∑ i : Fin χ, ((Real.sqrt (p i) : ℝ) : ℂ) * u i ab.1 * v i ab.2

/-- Reduced density matrix `ρ_A = ∑_i p_i |u_i⟩⟨u_i|` on subsystem `A`. -/
public def schmidtRhoA {dA χ : ℕ} (p : Fin χ → ℝ) (u : Fin χ → Fin dA → ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  ∑ i : Fin χ, ((p i : ℝ) : ℂ) • ketBra (u i) (u i)

/-- Reduced density matrix `ρ_B = ∑_i p_i |v_i⟩⟨v_i|` on subsystem `B`. -/
public def schmidtRhoB {dB χ : ℕ} (p : Fin χ → ℝ) (v : Fin χ → Fin dB → ℂ) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  ∑ i : Fin χ, ((p i : ℝ) : ℂ) • ketBra (v i) (v i)

/-- Failure branch map `F₀(σ) = Tr_B[(1 - |ψ⟩⟨ψ|)(σ ⊗ I/d)(1 - |ψ⟩⟨ψ|)]`
(Sec. II.A, p. 3 of arXiv:0912.3823v1). -/
public noncomputable def restoreF0 {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (σ : Matrix (Fin dA) (Fin dA) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  let P := ketBra ψ ψ
  let Q := (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) - P
  ptraceB (Q * (σ ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))) * Q)

/-- Success branch map `F₁(σ) = Tr_B[|ψ⟩⟨ψ|(σ ⊗ I/d)|ψ⟩⟨ψ|]`
(Sec. II.A, p. 3 of arXiv:0912.3823v1). -/
public noncomputable def restoreF1 {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (σ : Matrix (Fin dA) (Fin dA) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  let P := ketBra ψ ψ
  ptraceB (P * (σ ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))) * P)

private theorem ptraceB_trace {dA dB : ℕ}
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (ptraceB M).trace = M.trace := by
  simp only [ptraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

private theorem ptraceB_add {dA dB : ℕ}
    (M N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ptraceB (M + N) = ptraceB M + ptraceB N := by
  ext a₁ a₂
  simp [ptraceB, Finset.sum_add_distrib]

private theorem ptraceB_sub {dA dB : ℕ}
    (M N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ptraceB (M - N) = ptraceB M - ptraceB N := by
  ext a₁ a₂
  simp [ptraceB, Finset.sum_sub_distrib]

private theorem ptraceB_smul {dA dB : ℕ} (c : ℂ)
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ptraceB (c • M) = c • ptraceB M := by
  ext a₁ a₂
  simp [ptraceB, Finset.mul_sum]

private theorem ptraceB_kron_id {dA dB : ℕ} (hdB : dB ≠ 0)
    (σ : Matrix (Fin dA) (Fin dA) ℂ) :
    ptraceB (σ ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))) = σ := by
  have hd : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdB
  ext a₁ a₂
  simp only [ptraceB, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd]

private theorem ketBra_mul_ketBra {α : Type*} [Fintype α] (u v w z : α → ℂ) :
    ketBra u v * ketBra w z = hinner v w • ketBra u z := by
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hinner,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- The Schmidt state `|ψ⟩` is normalized when `∑ p_i = 1` and the Schmidt bases are orthonormal. -/
public theorem schmidtKet_norm {dA dB χ : ℕ}
    {p : Fin χ → ℝ} {u : Fin χ → Fin dA → ℂ} {v : Fin χ → Fin dB → ℂ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin χ, p i = 1)
    (hu : ∀ i j, hinner (u i) (u j) = if i = j then 1 else 0)
    (hv : ∀ i j, hinner (v i) (v j) = if i = j then 1 else 0) :
    hinner (schmidtKet p u v) (schmidtKet p u v) = 1 := by
  simp only [hinner, schmidtKet, Fintype.sum_prod_type]
  have h1 :
      ∑ a : Fin dA, ∑ b : Fin dB,
        star (∑ i : Fin χ, ((Real.sqrt (p i) : ℝ) : ℂ) * u i a * v i b) *
          (∑ j : Fin χ, ((Real.sqrt (p j) : ℝ) : ℂ) * u j a * v j b) =
      ∑ i : Fin χ, ∑ j : Fin χ,
        ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ) *
          hinner (u i) (u j) * hinner (v i) (v j) := by
    simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    trans ∑ a : Fin dA, ∑ b : Fin dB, ∑ i : Fin χ, ∑ j : Fin χ,
        (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
          ((star (u i a) * u j a) * (star (v i b) * v j b))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def]
      ring
    · trans ∑ i : Fin χ, ∑ j : Fin χ, ∑ a : Fin dA, ∑ b : Fin dB,
          (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
            ((star (u i a) * u j a) * (star (v i b) * v j b))
      · trans ∑ a : Fin dA, ∑ i : Fin χ, ∑ j : Fin χ, ∑ b : Fin dB,
            (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
              ((star (u i a) * u j a) * (star (v i b) * v j b))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hinner, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  have h2 :
      ∑ i : Fin χ, ∑ j : Fin χ,
        ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ) *
          hinner (u i) (u j) * hinner (v i) (v j) =
      ∑ i : Fin χ, ((p i : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu, hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact_mod_cast Real.mul_self_sqrt (hp i)
  rw [h2, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Sec. II (p. 3): tracing out subsystem `B` from `|ψ⟩⟨ψ|` yields `ρ_A = ∑_i p_i |u_i⟩⟨u_i|`. -/
public theorem ptraceB_schmidtKet {dA dB χ : ℕ}
    {p : Fin χ → ℝ} {u : Fin χ → Fin dA → ℂ} {v : Fin χ → Fin dB → ℂ}
    (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ i j, hinner (v i) (v j) = if i = j then 1 else 0) :
    ptraceB (ketBra (schmidtKet p u v) (schmidtKet p u v)) = schmidtRhoA p u := by
  ext a₁ a₂
  simp only [ptraceB, ketBra, schmidtKet, schmidtRhoA, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  trans ∑ i : Fin χ, ∑ j : Fin χ,
      ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ) *
        u i a₁ * star (u j a₂) * hinner (v j) (v i)
  · trans ∑ b : Fin dB, ∑ i : Fin χ, ∑ j : Fin χ,
        ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ) *
          u i a₁ * star (u j a₂) * (star (v j b) * v i b)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hinner, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq : ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) = ((p i : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hp i)
    rw [hsq]
    simp only [Complex.star_def]
    ring

/-- Trace preservation of the quantum instrument `{F₀, F₁}` for any unit state `|ψ⟩`:
`Tr[F₀(σ)] + Tr[F₁(σ)] = Tr[σ]`. -/
public theorem restoreF0_add_restoreF1_trace {dA dB : ℕ} (hdB : dB ≠ 0)
    {ψ : Fin dA × Fin dB → ℂ} (hψ : hinner ψ ψ = 1)
    (σ : Matrix (Fin dA) (Fin dA) ℂ) :
    (restoreF0 ψ σ).trace + (restoreF1 ψ σ).trace = σ.trace := by
  let P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := ketBra ψ ψ
  let M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    σ ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))
  have hP2 : P * P = P := by
    simp only [P, ketBra_mul_ketBra, hψ, one_smul]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hP2]
    abel
  simp only [restoreF0, restoreF1, ptraceB_trace]
  change ((1 - P) * M * (1 - P)).trace + (P * M * P).trace = σ.trace
  rw [Matrix.trace_mul_cycle (1 - P) M (1 - P), hQ2,
      Matrix.trace_mul_cycle P M P, hP2, ← Matrix.trace_add, ← add_mul, sub_add_cancel, one_mul]
  rw [← ptraceB_trace, ptraceB_kron_id hdB]

/-- Sec. II.A (p. 5): exact action of `F₁` on a Schmidt basis projector `|u_i⟩⟨u_i|`:
`F₁(|u_i⟩⟨u_i|) = (p_i / d) ρ_A`. -/
public theorem restoreF1_schmidtBasis {dA dB χ : ℕ}
    {p : Fin χ → ℝ} {u : Fin χ → Fin dA → ℂ} {v : Fin χ → Fin dB → ℂ}
    (hp : ∀ j, 0 ≤ p j)
    (hu : ∀ j k, hinner (u j) (u k) = if j = k then 1 else 0)
    (hv : ∀ j k, hinner (v j) (v k) = if j = k then 1 else 0)
    (i : Fin χ) :
    restoreF1 (schmidtKet p u v) (ketBra (u i) (u i)) =
      (((p i / (dB : ℝ) : ℝ) : ℂ)) • schmidtRhoA p u := by
  let ψ := schmidtKet p u v
  let M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    ketBra (u i) (u i) ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))
  have hscalar :
      ketBra ψ ψ * M * ketBra ψ ψ = (((p i / (dB : ℝ) : ℝ) : ℂ)) • ketBra ψ ψ := by
    ext x y
    simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      M, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    have hinner_val :
        ∑ k : Fin dA × Fin dB,
          (∑ l : Fin dA × Fin dB,
            ψ x * star (ψ l) *
              (u i l.1 * star (u i k.1) * if l.2 = k.2 then (dB : ℂ)⁻¹ else 0)) *
            (ψ k * star (ψ y)) =
        (((p i : ℝ) : ℂ) * (dB : ℂ)⁻¹) * (ψ x * star (ψ y)) := by
      have hmid :
          ∑ b : Fin dB,
            (∑ a₁ : Fin dA, star (ψ (a₁, b)) * u i a₁) *
              (∑ a₂ : Fin dA, star (u i a₂) * ψ (a₂, b)) =
          ((p i : ℝ) : ℂ) := by
        have hstep1 : ∀ b : Fin dB,
            ∑ a : Fin dA, star (u i a) * ψ (a, b) =
              ((Real.sqrt (p i) : ℝ) : ℂ) * v i b := by
          intro b
          simp only [ψ, schmidtKet, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans ∑ j : Fin χ, ((Real.sqrt (p j) : ℝ) : ℂ) * v j b * hinner (u i) (u j)
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hinner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          · simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hstep2 : ∀ b : Fin dB,
            ∑ a : Fin dA, star (ψ (a, b)) * u i a =
              ((Real.sqrt (p i) : ℝ) : ℂ) * star (v i b) := by
          intro b
          have := congrArg star (hstep1 b)
          simp only [star_sum, star_mul', star_star] at this
          simp only [Complex.star_def, Complex.conj_ofReal] at this ⊢
          convert this using 1
          refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hstep1, hstep2]
        trans ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) * hinner (v i) (v i)
        · simp only [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        · simp only [hv i i, ↓reduceIte, mul_one]
          exact_mod_cast Real.mul_self_sqrt (hp i)
      rw [Fintype.sum_prod_type]
      trans (dB : ℂ)⁻¹ *
          (∑ b : Fin dB,
            (∑ a₁ : Fin dA, star (ψ (a₁, b)) * u i a₁) *
              (∑ a₂ : Fin dA, star (u i a₂) * ψ (a₂, b))) *
          (ψ x * star (ψ y))
      · rw [Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        trans ∑ a₂ : Fin dA, ∑ a₁ : Fin dA,
            ψ x * star (ψ (a₁, b)) * (u i a₁ * star (u i a₂) * (dB : ℂ)⁻¹) *
              (ψ (a₂, b) * star (ψ y))
        · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          have hcollapse :
              ∑ b' : Fin dB,
                ψ x * star (ψ (a₁, b')) *
                  (u i a₁ * star (u i a₂) * if b' = b then (dB : ℂ)⁻¹ else 0) *
                  (ψ (a₂, b) * star (ψ y)) =
              ∑ b' : Fin dB, if b' = b then
                ψ x * star (ψ (a₁, b')) * (u i a₁ * star (u i a₂) * (dB : ℂ)⁻¹) *
                  (ψ (a₂, b) * star (ψ y)) else 0 :=
            Finset.sum_congr rfl fun b' _ => by split_ifs <;> ring
          rw [hcollapse, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
      · rw [hmid]; ring
    simpa [div_eq_mul_inv] using hinner_val
  simp only [restoreF1]
  change ptraceB (ketBra ψ ψ * M * ketBra ψ ψ) = _
  rw [hscalar, ptraceB_smul, ptraceB_schmidtKet hp hv]

/-- Sec. II.A (p. 5): exact action of `F₀` on a Schmidt basis projector `|u_i⟩⟨u_i|`:
`F₀(|u_i⟩⟨u_i|) = (1 - 2 p_i / d) |u_i⟩⟨u_i| + (p_i / d) ρ_A`. -/
public theorem restoreF0_schmidtBasis {dA dB χ : ℕ} (hdB : dB ≠ 0)
    {p : Fin χ → ℝ} {u : Fin χ → Fin dA → ℂ} {v : Fin χ → Fin dB → ℂ}
    (hp : ∀ j, 0 ≤ p j)
    (hu : ∀ j k, hinner (u j) (u k) = if j = k then 1 else 0)
    (hv : ∀ j k, hinner (v j) (v k) = if j = k then 1 else 0)
    (i : Fin χ) :
    restoreF0 (schmidtKet p u v) (ketBra (u i) (u i)) =
      (1 - 2 * (((p i / (dB : ℝ) : ℝ) : ℂ))) • ketBra (u i) (u i) +
        (((p i / (dB : ℝ) : ℝ) : ℂ)) • schmidtRhoA p u := by
  let ψ := schmidtKet p u v
  let P := ketBra ψ ψ
  let M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    ketBra (u i) (u i) ⊗ₖ (((dB : ℂ)⁻¹) • (1 : Matrix (Fin dB) (Fin dB) ℂ))
  have hPM : ptraceB (P * M) = (((p i / (dB : ℝ) : ℝ) : ℂ)) • ketBra (u i) (u i) := by
    ext a₁ a₂
    simp only [ptraceB, Matrix.of_apply, Matrix.mul_apply, P, ketBra, M,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    have hstep2 : ∀ b : Fin dB,
        ∑ a : Fin dA, star (ψ (a, b)) * u i a =
          ((Real.sqrt (p i) : ℝ) : ℂ) * star (v i b) := by
      intro b
      have hstep1 : ∑ a : Fin dA, star (u i a) * ψ (a, b) =
          ((Real.sqrt (p i) : ℝ) : ℂ) * v i b := by
        simp only [ψ, schmidtKet, Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ j : Fin χ, ((Real.sqrt (p j) : ℝ) : ℂ) * v j b * hinner (u i) (u j)
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        · simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have := congrArg star hstep1
      simp only [star_sum, star_mul', star_star] at this
      simp only [Complex.star_def, Complex.conj_ofReal] at this ⊢
      convert this using 1
      refine Finset.sum_congr rfl fun a _ => by ring
    have hsimp :
        ∑ b : Fin dB, ∑ k : Fin dA × Fin dB,
          ψ (a₁, b) * star (ψ k) *
            (u i k.1 * star (u i a₂) * if k.2 = b then (dB : ℂ)⁻¹ else 0) =
        (dB : ℂ)⁻¹ * star (u i a₂) *
          ∑ b : Fin dB, ψ (a₁, b) * (((Real.sqrt (p i) : ℝ) : ℂ) * star (v i b)) := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      trans ∑ a : Fin dA,
          ψ (a₁, b) * (star (ψ (a, b)) * u i a) * star (u i a₂) * (dB : ℂ)⁻¹
      · refine Finset.sum_congr rfl fun a _ => ?_
        have : ∑ b' : Fin dB, ψ (a₁, b) * star (ψ (a, b')) *
            (u i a * star (u i a₂) * if b' = b then (dB : ℂ)⁻¹ else 0) =
            ∑ b' : Fin dB, if b' = b then
              ψ (a₁, b) * star (ψ (a, b')) * (u i a * star (u i a₂) * (dB : ℂ)⁻¹) else 0 := by
          refine Finset.sum_congr rfl fun b' _ => by split_ifs <;> ring
        rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hstep2 b]
        ring
    have hsum_b :
        ∑ b : Fin dB, ψ (a₁, b) * (((Real.sqrt (p i) : ℝ) : ℂ) * star (v i b)) =
          ((p i : ℝ) : ℂ) * u i a₁ := by
      simp only [ψ, schmidtKet, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ j : Fin χ,
          ((Real.sqrt (p j) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) * u j a₁ *
            hinner (v i) (v j)
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      · simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hsq : ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) = ((p i : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hp i)
        rw [hsq]
    have hgoal :
        ∑ b : Fin dB, ∑ k : Fin dA × Fin dB,
          ψ (a₁, b) * star (ψ k) *
            (u i k.1 * star (u i a₂) * if k.2 = b then (dB : ℂ)⁻¹ else 0) =
        (((p i / (dB : ℝ) : ℝ) : ℂ)) * (u i a₁ * star (u i a₂)) := by
      rw [hsimp, hsum_b]
      push_cast [div_eq_mul_inv]
      ring
    simpa [mul_ite, mul_one, mul_zero] using hgoal
  have hMP : ptraceB (M * P) = (((p i / (dB : ℝ) : ℝ) : ℂ)) • ketBra (u i) (u i) := by
    have hconj : ∀ a₁ a₂, (ptraceB (M * P)) a₁ a₂ = star ((ptraceB (P * M)) a₂ a₁) := by
      intro a₁ a₂
      simp only [ptraceB, Matrix.of_apply, Matrix.mul_apply, P, ketBra, M,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hkb : b = k.2
      · simp only [hkb, ↓reduceIte, Complex.star_def, map_inv₀, map_one, Complex.conj_natCast]
        ring
      · have hne : k.2 ≠ b := Ne.symm hkb
        simp [hkb, hne]
    ext a₁ a₂
    rw [hconj, hPM]
    simp only [Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hF1 : ptraceB (P * M * P) = (((p i / (dB : ℝ) : ℝ) : ℂ)) • schmidtRhoA p u :=
    restoreF1_schmidtBasis hp hu hv i
  have hexpand : (1 - P) * M * (1 - P) = M - P * M - M * P + P * M * P := by
    noncomm_ring
  simp only [restoreF0]
  change ptraceB ((1 - P) * M * (1 - P)) = _
  rw [hexpand, ptraceB_add, ptraceB_sub, ptraceB_sub, ptraceB_kron_id hdB, hPM, hMP, hF1]
  ext a₁ a₂
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Scalar diagonal-basis failure transition `F₀` acting on a weight vector `w : Fin χ → ℝ`
representing `σ = ∑_i w_i |u_i⟩⟨u_i|` (Sec. II.A, p. 5). -/
public noncomputable def f0Vec {χ : ℕ} (p : Fin χ → ℝ) (d : ℝ) (w : Fin χ → ℝ) : Fin χ → ℝ :=
  fun j => (1 - 2 * p j / d) * w j + (p j / d) * (∑ i : Fin χ, p i * w i)

/-- Scalar diagonal-basis success probability `Tr[F₁(σ)] = ∑_i (p_i / d) w_i` (Sec. II.A, p. 5). -/
public noncomputable def f1Trace {χ : ℕ} (p : Fin χ → ℝ) (d : ℝ) (w : Fin χ → ℝ) : ℝ :=
  (∑ i : Fin χ, p i * w i) / d

/-- Exact correspondence between the matrix operator `F₀` and the diagonal vector update `f0Vec`. -/
public theorem restoreF0_diag_eq_f0Vec {dA dB χ : ℕ} (hdB : dB ≠ 0)
    {p : Fin χ → ℝ} {u : Fin χ → Fin dA → ℂ} {v : Fin χ → Fin dB → ℂ}
    (hp : ∀ j, 0 ≤ p j)
    (hu : ∀ j k, hinner (u j) (u k) = if j = k then 1 else 0)
    (hv : ∀ j k, hinner (v j) (v k) = if j = k then 1 else 0)
    (w : Fin χ → ℝ) :
    restoreF0 (schmidtKet p u v) (∑ i : Fin χ, ((w i : ℝ) : ℂ) • ketBra (u i) (u i)) =
      ∑ j : Fin χ, ((f0Vec p dB w j : ℝ) : ℂ) • ketBra (u j) (u j) := by
  have hlin : ∀ (f : Fin χ → Matrix (Fin dA) (Fin dA) ℂ),
      restoreF0 (schmidtKet p u v) (∑ i : Fin χ, f i) =
        ∑ i : Fin χ, restoreF0 (schmidtKet p u v) (f i) := by
    intro f
    ext a₁ a₂
    simp only [restoreF0, ptraceB, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply]
    trans ∑ b : Fin dB, ∑ i : Fin χ,
        ∑ k : Fin dA × Fin dB,
          (∑ l : Fin dA × Fin dB,
            (1 - ketBra (schmidtKet p u v) (schmidtKet p u v)) (a₁, b) l *
              (f i l.1 k.1 * ((dB : ℂ)⁻¹ • (1 : Matrix (Fin dB) (Fin dB) ℂ)) l.2 k.2)) *
            (1 - ketBra (schmidtKet p u v) (schmidtKet p u v)) k (a₂, b)
    · refine Finset.sum_congr rfl fun b _ => ?_
      trans ∑ k : Fin dA × Fin dB, ∑ i : Fin χ,
          (∑ l : Fin dA × Fin dB,
            (1 - ketBra (schmidtKet p u v) (schmidtKet p u v)) (a₁, b) l *
              (f i l.1 k.1 * ((dB : ℂ)⁻¹ • (1 : Matrix (Fin dB) (Fin dB) ℂ)) l.2 k.2)) *
            (1 - ketBra (schmidtKet p u v) (schmidtKet p u v)) k (a₂, b)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        trans ∑ l : Fin dA × Fin dB, ∑ i : Fin χ,
            (1 - ketBra (schmidtKet p u v) (schmidtKet p u v)) (a₁, b) l *
              (f i l.1 k.1 * ((dB : ℂ)⁻¹ • (1 : Matrix (Fin dB) (Fin dB) ℂ)) l.2 k.2)
        · refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · exact Finset.sum_comm
  have hsmul : ∀ (c : ℂ) (σ : Matrix (Fin dA) (Fin dA) ℂ),
      restoreF0 (schmidtKet p u v) (c • σ) = c • restoreF0 (schmidtKet p u v) σ := by
    intro c σ
    ext a₁ a₂
    simp only [restoreF0, ptraceB, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hlin]
  simp_rw [hsmul, restoreF0_schmidtBasis hdB hp hu hv]
  ext a₁ a₂
  simp only [schmidtRhoA, f0Vec, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hpart2 :
      ∑ i : Fin χ, ((w i : ℝ) : ℂ) *
          (((p i / (dB : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin χ, ((p j : ℝ) : ℂ) * ketBra (u j) (u j) a₁ a₂) =
      ∑ j : Fin χ,
          ((((p j / (dB : ℝ) * ∑ i : Fin χ, p i * w i : ℝ) : ℂ))) *
            ketBra (u j) (u j) a₁ a₂ := by
    trans ∑ i : Fin χ, ∑ j : Fin χ,
        ((w i : ℝ) : ℂ) * ((p i : ℝ) : ℂ) * ((p j : ℝ) : ℂ) * (dB : ℂ)⁻¹ *
          ketBra (u j) (u j) a₁ a₂
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast [div_eq_mul_inv]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast [div_eq_mul_inv]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
  trans (∑ i : Fin χ, ((w i : ℝ) : ℂ) * ((1 - 2 * (((p i / (dB : ℝ) : ℝ) : ℂ))) *
        ketBra (u i) (u i) a₁ a₂)) +
      (∑ i : Fin χ, ((w i : ℝ) : ℂ) * (((p i / (dB : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin χ, ((p j : ℝ) : ℂ) * ketBra (u j) (u j) a₁ a₂))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

private theorem f0Vec_add {χ : ℕ} (p : Fin χ → ℝ) (d : ℝ) (u v : Fin χ → ℝ) :
    f0Vec p d (u + v) = f0Vec p d u + f0Vec p d v := by
  ext j
  simp only [f0Vec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem f0Vec_smul {χ : ℕ} (p : Fin χ → ℝ) (d c : ℝ) (u : Fin χ → ℝ) :
    f0Vec p d (c • u) = c • f0Vec p d u := by
  ext j
  simp only [f0Vec, Pi.smul_apply, smul_eq_mul]
  have : ∑ i : Fin χ, p i * (c * u i) = c * ∑ i : Fin χ, p i * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

private theorem f0Vec_iter_add {χ : ℕ} (p : Fin χ → ℝ) (d : ℝ) (k : ℕ) (u v : Fin χ → ℝ) :
    (f0Vec p d)^[k] (u + v) = (f0Vec p d)^[k] u + (f0Vec p d)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, f0Vec_add]

private theorem f0Vec_iter_smul {χ : ℕ} (p : Fin χ → ℝ) (d c : ℝ) (k : ℕ) (u : Fin χ → ℝ) :
    (f0Vec p d)^[k] (c • u) = c • (f0Vec p d)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, f0Vec_smul]

private theorem f0Vec_nonneg {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (_hp1 : ∀ i, p i ≤ 1) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ j, 0 ≤ f0Vec p d w j := by
  intro j
  have hdpos : 0 < d := by linarith
  have hsum_ge : p j * w j ≤ ∑ i : Fin χ, p i * w i :=
    Finset.single_le_sum (f := fun i => p i * w i) (fun i _ => mul_nonneg (hp i) (hw i))
      (Finset.mem_univ j)
  have hterm : 0 ≤ (1 - 2 * p j / d + p j ^ 2 / d) * w j := by
    apply mul_nonneg _ (hw j)
    have hsq : 2 * p j - p j ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - p j)]
    have hdiv : (2 * p j - p j ^ 2) / d ≤ 1 := by
      rw [div_le_one hdpos]
      linarith
    linarith [show 1 - 2 * p j / d + p j ^ 2 / d = 1 - (2 * p j - p j ^ 2) / d by ring]
  have hle : (1 - 2 * p j / d + p j ^ 2 / d) * w j ≤ f0Vec p d w j := by
    simp only [f0Vec]
    have h1 : (p j / d) * (p j * w j) ≤ (p j / d) * (∑ i : Fin χ, p i * w i) :=
      mul_le_mul_of_nonneg_left hsum_ge (div_nonneg (hp j) (le_of_lt hdpos))
    linarith [show (1 - 2 * p j / d + p j ^ 2 / d) * w j =
      (1 - 2 * p j / d) * w j + (p j / d) * (p j * w j) by ring]
  linarith

private theorem f0Vec_sum_eq {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hsum : ∑ i : Fin χ, p i = 1) (w : Fin χ → ℝ) :
    ∑ j : Fin χ, f0Vec p d w j = (∑ j : Fin χ, w j) - f1Trace p d w := by
  simp only [f0Vec, f1Trace, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin χ, (1 - 2 * p j / d) * w j =
      (∑ j : Fin χ, w j) - 2 * (∑ j : Fin χ, p j * w j) / d := by
    trans ∑ j : Fin χ, (w j - 2 * (p j * w j) / d)
    · refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum]
  have h2 : ∑ j : Fin χ, p j / d * (∑ i : Fin χ, p i * w i) =
      (∑ i : Fin χ, p i * w i) / d := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hsum]
    ring
  rw [h1, h2]
  ring

private theorem f0Vec_iter_nonneg {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    ∀ j, 0 ≤ (f0Vec p d)^[k] w j := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact f0Vec_nonneg hp hp1 hd ih

private theorem f0Vec_iter_sum_le {χ : ℕ} {p : Fin χ → ℝ} {d pmin : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hsum : ∑ i : Fin χ, p i = 1)
    (_hpmin_pos : 0 < pmin) (hpmin : ∀ i, pmin ≤ p i) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    ∑ j : Fin χ, (f0Vec p d)^[k] w j ≤ (1 - pmin / d) ^ k * ∑ j : Fin χ, w j := by
  have hdpos : 0 < d := by linarith
  have hq0 : 0 ≤ 1 - pmin / d := by
    have : pmin ≤ 1 := by
      by_cases hχ : Nonempty (Fin χ)
      · obtain ⟨i₀⟩ := hχ
        exact le_trans (hpmin i₀) (hp1 i₀)
      · have h0 : (∑ i : Fin χ, p i) = 0 := Finset.sum_eq_zero fun i _ => (hχ ⟨i⟩).elim
        linarith
    have : pmin / d ≤ 1 := (div_le_one hdpos).mpr (by linarith)
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', f0Vec_sum_eq hsum]
    have hwk := f0Vec_iter_nonneg hp hp1 hd hw k
    have htr : pmin / d * (∑ j : Fin χ, (f0Vec p d)^[k] w j) ≤
        f1Trace p d ((f0Vec p d)^[k] w) := by
      simp only [f1Trace]
      rw [div_mul_eq_mul_div, Finset.mul_sum]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hdpos)
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpmin j) (hwk j)
    calc
      (∑ j : Fin χ, (f0Vec p d)^[k] w j) - f1Trace p d ((f0Vec p d)^[k] w)
        ≤ (1 - pmin / d) * ∑ j : Fin χ, (f0Vec p d)^[k] w j := by linarith
      _ ≤ (1 - pmin / d) * ((1 - pmin / d) ^ k * ∑ j : Fin χ, w j) :=
          mul_le_mul_of_nonneg_left ih hq0
      _ = (1 - pmin / d) ^ (k + 1) * ∑ j : Fin χ, w j := by ring

/-- Expected number of projective measurements `T(w) = ∑_{k=1}^∞ k · Tr[F₁(F₀^{k-1}(σ))]`
(Eq. (2) of arXiv:0912.3823v1). -/
public noncomputable def expectedRestoreTime {χ : ℕ} (p : Fin χ → ℝ) (d : ℝ) (w : Fin χ → ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] w)

private theorem summable_f1Trace_iter {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Summable (fun k : ℕ => f1Trace p d ((f0Vec p d)^[k] w)) ∧
    Summable (fun k : ℕ => ((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] w)) := by
  have hdpos : 0 < d := by linarith
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp i)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
    linarith
  by_cases hχ : Nonempty (Fin χ)
  · have hne : (Finset.univ : Finset (Fin χ)).Nonempty := Finset.univ_nonempty_iff.mpr hχ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ p hne
    set pmin := p i₀
    have hpmin_pos : 0 < pmin := hp i₀
    have hpmin : ∀ i, pmin ≤ p i := fun i => hi₀ i (Finset.mem_univ i)
    set q := 1 - pmin / d
    have hq0 : 0 ≤ q := by
      have : pmin / d ≤ 1 := (div_le_one hdpos).mpr (by linarith [hp1 i₀])
      linarith
    have hq1 : q < 1 := by
      have : 0 < pmin / d := div_pos hpmin_pos hdpos
      linarith
    have hbound : ∀ k : ℕ, 0 ≤ f1Trace p d ((f0Vec p d)^[k] w) ∧
        f1Trace p d ((f0Vec p d)^[k] w) ≤ q ^ k * (∑ j : Fin χ, w j) := by
      intro k
      have hwk := f0Vec_iter_nonneg hp0 hp1 hd hw k
      refine ⟨?_, ?_⟩
      · exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (hwk j)) (le_of_lt hdpos)
      · have hle1 : f1Trace p d ((f0Vec p d)^[k] w) ≤ ∑ j : Fin χ, (f0Vec p d)^[k] w j := by
          simp only [f1Trace]
          have hnum : ∑ j : Fin χ, p j * (f0Vec p d)^[k] w j ≤
              ∑ j : Fin χ, (f0Vec p d)^[k] w j :=
            Finset.sum_le_sum fun j _ => by nlinarith [hp1 j, hwk j]
          calc
            (∑ j : Fin χ, p j * (f0Vec p d)^[k] w j) / d
              ≤ (∑ j : Fin χ, (f0Vec p d)^[k] w j) / d :=
                div_le_div_of_nonneg_right hnum (le_of_lt hdpos)
            _ ≤ ∑ j : Fin χ, (f0Vec p d)^[k] w j := by
                exact div_le_self (Finset.sum_nonneg fun j _ => hwk j) hd
        exact le_trans hle1 (f0Vec_iter_sum_le hp0 hp1 hsum hpmin_pos hpmin hd hw k)
    have hsum0 : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
    have hsum_f1 : Summable (fun k : ℕ => f1Trace p d ((f0Vec p d)^[k] w)) :=
      Summable.of_nonneg_of_le (fun k => (hbound k).1) (fun k => (hbound k).2)
        (hsum0.mul_right (∑ j : Fin χ, w j))
    have hsum_k : Summable (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) := by
      have h1 : Summable (fun k : ℕ => (k : ℝ) * q ^ k) := by
        have hr : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
        have := summable_pow_mul_geometric_of_norm_lt_one 1 hr
        simpa using this
      simpa [add_mul] using h1.add hsum0
    have hsum_kf1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] w)) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (by positivity) (hbound k).1)
        (fun k => by
          have := mul_le_mul_of_nonneg_left (hbound k).2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
          simpa [mul_assoc] using this)
        (hsum_k.mul_right (∑ j : Fin χ, w j))
    exact ⟨hsum_f1, hsum_kf1⟩
  · have h0 : (∑ i : Fin χ, p i) = 0 := Finset.sum_eq_zero fun i _ => (hχ ⟨i⟩).elim
    linarith

private theorem tsum_f1Trace_eq_sum {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑' k : ℕ, f1Trace p d ((f0Vec p d)^[k] w) = ∑ j : Fin χ, w j := by
  have hdpos : 0 < d := by linarith
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp i)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
    linarith
  have hχ : Nonempty (Fin χ) := by
    by_contra h
    have : (∑ i : Fin χ, p i) = 0 := Finset.sum_eq_zero fun i _ => (h ⟨i⟩).elim
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ p (Finset.univ_nonempty_iff.mpr hχ)
  set pmin := p i₀
  have hpmin_pos : 0 < pmin := hp i₀
  have hpmin : ∀ i, pmin ≤ p i := fun i => hi₀ i (Finset.mem_univ i)
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, f1Trace p d ((f0Vec p d)^[k] w) =
        (∑ j : Fin χ, w j) - ∑ j : Fin χ, (f0Vec p d)^[n] w j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply', f0Vec_sum_eq hsum]
      ring
  have hlim_rem : Tendsto (fun n : ℕ => ∑ j : Fin χ, (f0Vec p d)^[n] w j) atTop (𝓝 0) := by
    have hq0 : 0 ≤ 1 - pmin / d := by
      have : pmin / d ≤ 1 := (div_le_one hdpos).mpr (by linarith [hp1 i₀])
      linarith
    have hq1 : 1 - pmin / d < 1 := by
      have : 0 < pmin / d := div_pos hpmin_pos hdpos
      linarith
    refine squeeze_zero
      (fun n => Finset.sum_nonneg fun j _ => f0Vec_iter_nonneg hp0 hp1 hd hw n j)
      (fun n => f0Vec_iter_sum_le hp0 hp1 hsum hpmin_pos hpmin hd hw n)
      ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (∑ j : Fin χ, w j)
    simpa using this
  have hlim_sum :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, f1Trace p d ((f0Vec p d)^[k] w))
        atTop (𝓝 (∑ j : Fin χ, w j)) := by
    simp_rw [hpart]
    have hconst : Tendsto (fun _ : ℕ => ∑ j : Fin χ, w j) atTop (𝓝 (∑ j : Fin χ, w j)) :=
      tendsto_const_nhds
    simpa using hconst.sub hlim_rem
  exact tendsto_nhds_unique (summable_f1Trace_iter hp hsum hd hw).1.hasSum.tendsto_sum_nat hlim_sum

/-- First-step conditioning identity (Sec. II.A, p. 5 of arXiv:0912.3823v1):
`T(w) = (∑ w_j) + T(F₀(w))`. -/
public theorem expectedRestoreTime_step {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hd : 1 ≤ d)
    {w : Fin χ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    expectedRestoreTime p d w =
      (∑ j : Fin χ, w j) + expectedRestoreTime p d (f0Vec p d w) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp i)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
    linarith
  have hw1 : ∀ j, 0 ≤ f0Vec p d w j := f0Vec_nonneg hp0 hp1 hd hw
  obtain ⟨hs0, hs1⟩ := summable_f1Trace_iter hp hsum hd hw
  obtain ⟨hs0', hs1'⟩ := summable_f1Trace_iter hp hsum hd hw1
  simp only [expectedRestoreTime]
  rw [hs1.tsum_eq_zero_add]
  have hshift :
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k + 1] w) =
        (∑' k : ℕ, f1Trace p d ((f0Vec p d)^[k] (f0Vec p d w))) +
        (∑' k : ℕ, ((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] (f0Vec p d w))) := by
    rw [← hs0'.tsum_add hs1']
    refine tsum_congr fun k => ?_
    rw [Function.iterate_succ_apply]
    push_cast
    ring
  rw [hshift, tsum_f1Trace_eq_sum hp hsum hd hw1]
  simp only [Nat.cast_zero, zero_add, one_mul, Function.iterate_zero_apply]
  rw [f0Vec_sum_eq hsum w]
  ring

/-- Linearity of `T` on non-negative combinations (Eq. (3) of arXiv:0912.3823v1):
`T(∑_i c_i e_i) = ∑_i c_i T(e_i)`. -/
public theorem expectedRestoreTime_linear {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hd : 1 ≤ d)
    {c : Fin χ → ℝ} (_hc : ∀ i, 0 ≤ c i) :
    expectedRestoreTime p d c =
      ∑ i : Fin χ, c i * expectedRestoreTime p d (fun j => if j = i then 1 else 0) := by
  have he_nonneg : ∀ i j : Fin χ, 0 ≤ (if j = i then (1 : ℝ) else 0) := fun i j => by
    split_ifs <;> norm_num
  have hbasis_sum : ∀ k : ℕ,
      f1Trace p d ((f0Vec p d)^[k] c) =
        ∑ i : Fin χ, c i * f1Trace p d ((f0Vec p d)^[k] (fun j => if j = i then 1 else 0)) := by
    intro k
    have hc_eq : c = ∑ i : Fin χ, c i • (fun j : Fin χ => if j = i then (1 : ℝ) else 0) := by
      ext j
      simp [Finset.sum_apply]
    have hiter : ∀ (s : Finset (Fin χ)) (g : Fin χ → Fin χ → ℝ),
        (f0Vec p d)^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, (f0Vec p d)^[k] (g i) := by
      classical
      intro s g
      induction s using Finset.induction with
      | empty =>
        have hzero : (f0Vec p d)^[k] 0 = 0 := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            ext j; simp [f0Vec]
        simpa using hzero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, f0Vec_iter_add, ih, Finset.sum_insert ha]
    have hf1_sum : ∀ (g : Fin χ → Fin χ → ℝ),
        f1Trace p d (∑ i : Fin χ, g i) = ∑ i : Fin χ, f1Trace p d (g i) := by
      intro g
      simp only [f1Trace, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
    have hf1_smul : ∀ (a : ℝ) (v : Fin χ → ℝ), f1Trace p d (a • v) = a * f1Trace p d v := by
      intro a v
      simp only [f1Trace, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    conv_lhs => rw [hc_eq, hiter]
    rw [hf1_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f0Vec_iter_smul, hf1_smul]
  simp only [expectedRestoreTime]
  simp_rw [hbasis_sum, Finset.mul_sum]
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin χ)),
      Summable (fun k : ℕ =>
        c i * (((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] (fun j => if j = i then 1 else 0)))) :=
    fun i _ => ((summable_f1Trace_iter hp hsum hd (he_nonneg i)).2).mul_left (c i)
  have heq :
      (fun k : ℕ => ∑ i : Fin χ,
        ((k : ℝ) + 1) * (c i * f1Trace p d ((f0Vec p d)^[k] (fun j => if j = i then 1 else 0)))) =
      (fun k : ℕ => ∑ i : Fin χ,
        c i * (((k : ℝ) + 1) * f1Trace p d ((f0Vec p d)^[k] (fun j => if j = i then 1 else 0)))) := by
    ext k; refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq, Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => tsum_mul_left

/-- **Theorem 1 of Farhi–Gosset–Hassidim–Lutomirski–Nagaj–Shor (arXiv:0912.3823v1, pp. 3–5)**:
Starting from `ρ_A = Tr_B |ψ⟩⟨ψ|` of Schmidt rank `χ`, the exact expected number of verifier
measurements to restore `|ψ⟩` is `T(ρ_A) = χ · d`, independent of the Schmidt spectrum `{p_i}`! -/
public theorem theorem1_expected_restore_time_eq {χ : ℕ} {p : Fin χ → ℝ} {d : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hd : 1 ≤ d) :
    expectedRestoreTime p d p = (χ : ℝ) * d := by
  have hdpos : 0 < d := by linarith
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp i)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
    linarith
  let e : Fin χ → Fin χ → ℝ := fun i j => if j = i then 1 else 0
  have he_nonneg : ∀ i j, 0 ≤ e i j := fun i j => by
    simp only [e]; split_ifs <;> norm_num
  have hstep_i : ∀ i : Fin χ,
      2 * p i * expectedRestoreTime p d (e i) - p i * expectedRestoreTime p d p = d := by
    intro i
    have h1 := expectedRestoreTime_step hp hsum hd (he_nonneg i)
    have hsum_e : ∑ j : Fin χ, e i j = 1 := by simp [e]
    rw [hsum_e] at h1
    have hf0_e : f0Vec p d (e i) =
        fun j => (1 - 2 * p i / d) * e i j + (p i / d) * p j := by
      ext j
      simp only [f0Vec, e]
      have hpe : ∑ l : Fin χ, p l * (if l = i then (1 : ℝ) else 0) = p i := by
        simp [mul_ite]
      rw [hpe]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]; ring
    have hf0_nonneg := f0Vec_nonneg hp0 hp1 hd (he_nonneg i)
    have hlin_f0 := expectedRestoreTime_linear hp hsum hd hf0_nonneg
    have hlin_p := expectedRestoreTime_linear hp hsum hd hp0
    rw [hlin_f0] at h1
    have hsplit :
        ∑ j : Fin χ, f0Vec p d (e i) j * expectedRestoreTime p d (e j) =
          (1 - 2 * p i / d) * expectedRestoreTime p d (e i) +
            (p i / d) * expectedRestoreTime p d p := by
      simp_rw [hf0_e, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [e]
      · rw [hlin_p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit] at h1
    have hdiff : (2 * p i / d) * expectedRestoreTime p d (e i) -
        (p i / d) * expectedRestoreTime p d p = 1 := by linarith
    have := congrArg (· * d) hdiff
    field_simp [ne_of_gt hdpos] at this
    linarith
  have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hstep_i i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_eq
  have hleft1 : ∑ i : Fin χ, 2 * p i * expectedRestoreTime p d (e i) =
      2 * expectedRestoreTime p d p := by
    rw [expectedRestoreTime_linear hp hsum hd hp0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hleft2 : ∑ i : Fin χ, p i * expectedRestoreTime p d p = expectedRestoreTime p d p := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [hleft1, hleft2] at hsum_eq
  linarith

/-- **Theorem 1 upper bound (arXiv:0912.3823v1, p. 3)**: since `χ ≤ d = dim H_B`,
`T(ρ_A) = χ · d ≤ d²`. -/
public theorem theorem1_expected_restore_time_le_sq {χ dB : ℕ} {p : Fin χ → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin χ, p i = 1) (hdB : 1 ≤ dB) (hχ : χ ≤ dB) :
    expectedRestoreTime p (dB : ℝ) p ≤ (dB : ℝ) ^ 2 := by
  have hd : (1 : ℝ) ≤ (dB : ℝ) := by exact_mod_cast hdB
  rw [theorem1_expected_restore_time_eq hp hsum hd, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hχ) (by positivity)

/-! ## Section 2: Coherent oracle phase-kickback circuit (Thms. 1–2, pp. 3, 6, 9) -/

/-- Pauli `σ_x` matrix on a single ancilla qubit. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The coherent projector-measurement oracle `O_P = P ⊗ I + (I - P) ⊗ σ_x`
assumed in Theorems 1 and 2 of arXiv:0912.3823v1 (p. 3, p. 6). -/
public def coherentOracle {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 : Matrix (Fin d) (Fin d) ℂ) - P) ⊗ₖ pauliX

/-- The single-qubit `|-⟩ = (|0⟩ - |1⟩) / √2` ancilla state. -/
public noncomputable def minusKet : Fin 2 → ℂ :=
  fun b => if b = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `O_P` is an involution (`O_P² = I`) whenever `P` is a projector (`P² = P`). -/
public theorem coherentOracle_mul_self {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P * P = P) :
    coherentOracle P * coherentOracle P = 1 := by
  have hX2 : pauliX * pauliX = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hP]
    abel
  simp only [coherentOracle]
  rw [add_mul, mul_add, mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hP, hPQ, hQP, hQ2, hX2, mul_one, Matrix.zero_kronecker, Matrix.zero_kronecker,
      add_zero, zero_add, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

/-- Phase-kickback circuit identity (Sec. III.B.2, p. 9 of arXiv:0912.3823v1):
applying the coherent measurement oracle `O_P = P ⊗ I + (I - P) ⊗ σ_x` once with the ancilla
initialized in `|-⟩` implements the reflection `(2P - I)` on the system register. -/
public theorem coherentOracle_phase_kickback {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    coherentOracle P *ᵥ vecKron v minusKet =
      vecKron (((2 : ℂ) • P - 1) *ᵥ v) minusKet := by
  ext ⟨i, b⟩
  simp only [coherentOracle, Matrix.mulVec, dotProduct, vecKron, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, pauliX, Matrix.one_apply, minusKet]
  fin_cases b
  · simp only [Fin.zero_eta, ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.one_eq_zero_iff,
      mul_one, mul_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij] <;> ring
  · simp only [Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij] <;> ring

/-! ## Section 3: General POVM reduction to subsystem basis measurement (Sec. III, pp. 5–6) -/

/-- Stinespring-dilated state `|ψ⟩ = ∑_i (A_i |φ⟩) ⊗ |i⟩` for a `d`-outcome POVM
`{E_i = A_i† A_i}` (Sec. III, p. 5 of arXiv:0912.3823v1). -/
public def povmDilatedState {dA dB : ℕ} (A : Fin dB → Matrix (Fin dA) (Fin dA) ℂ)
    (φ : Fin dA → ℂ) : Fin dA × Fin dB → ℂ :=
  fun p => (A p.2 *ᵥ φ) p.1

/-- Sec. III (pp. 5–6 of arXiv:0912.3823v1): the computational-basis probability
`Tr[ρ_B |i⟩⟨i|]` on the dilated state equals the POVM outcome probability `⟨φ|E_i|φ⟩`
where `E_i = A_i† A_i`. -/
public theorem povm_reduction_prob_eq {dA dB : ℕ}
    (A : Fin dB → Matrix (Fin dA) (Fin dA) ℂ) (φ : Fin dA → ℂ) (i : Fin dB) :
    (ptraceA (ketBra (povmDilatedState A φ) (povmDilatedState A φ))) i i =
      hinner φ (((A i)ᴴ * A i) *ᵥ φ) := by
  simp only [ptraceA, ketBra, povmDilatedState, Matrix.of_apply, hinner, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, star_sum,
    star_mul', Complex.star_def]
  trans ∑ a : Fin dA, ∑ j : Fin dA, ∑ k : Fin dA,
      star (φ j) * star (A i a j) * A i a k * φ k
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.star_def]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Complex.star_def]; ring

/-- The Stinespring dilation preserves norm when `∑_i A_i† A_i = I`. -/
public theorem povm_dilation_norm_preserved {dA dB : ℕ}
    {A : Fin dB → Matrix (Fin dA) (Fin dA) ℂ}
    (hPOVM : ∑ i : Fin dB, (A i)ᴴ * A i = 1) (φ : Fin dA → ℂ) :
    hinner (povmDilatedState A φ) (povmDilatedState A φ) = hinner φ φ := by
  have h1 : hinner (povmDilatedState A φ) (povmDilatedState A φ) =
      ∑ i : Fin dB, (ptraceA (ketBra (povmDilatedState A φ) (povmDilatedState A φ))) i i := by
    simp only [hinner, ptraceA, ketBra, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  simp_rw [povm_reduction_prob_eq]
  simp only [hinner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hrow : ∑ k : Fin dA, ∑ i : Fin dB, star (φ j) * (((A i)ᴴ * A i) j k * φ k) =
      ∑ k : Fin dA, star (φ j) * ((∑ i : Fin dB, (A i)ᴴ * A i) j k * φ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hrow, hPOVM]
  simp [Matrix.one_apply]

/-! ## Section 4: Self-contained Hoeffding inequality (Eq. 4) & State Restoration complexity -/

/-- Product Bernoulli distribution on `N` i.i.d. trials with success probability `q`. -/
public def iidBernoulliProb {N : ℕ} (q : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ j : Fin N, if ω j then q else 1 - q

/-- Empirical frequency `(1/N) ∑ x_j` of `N` Bernoulli trials. -/
public noncomputable def empFreq {N : ℕ} (ω : Fin N → Bool) : ℝ :=
  (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ)

private theorem bernoulli_mgf_le {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q)) ≤ Real.exp (t ^ 2 / 8) := by
  -- Prove f(t) := log((1-q) + q * e^t) - q*t <= t^2 / 8 via second-derivative bound f''(s) <= 1/4.
  by_cases hq_zero : q = 0
  · subst hq_zero; simp only [sub_zero, one_mul, mul_zero, Real.exp_zero, zero_mul,
      add_zero, Real.one_le_exp_iff]; positivity
  by_cases hq_one : q = 1
  · subst hq_one; simp only [sub_self, zero_mul, zero_add, one_mul, mul_zero, Real.exp_zero,
      Real.one_le_exp_iff]; positivity
  have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
  have h1qpos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq_one)
  let g : ℝ → ℝ := fun s => Real.log ((1 - q) + q * Real.exp s) - q * s
  let h : ℝ → ℝ := fun s => s ^ 2 / 8 - g s
  have hpos_den : ∀ s : ℝ, 0 < (1 - q) + q * Real.exp s := fun s =>
    add_pos h1qpos (mul_pos hqpos (Real.exp_pos s))
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (q * Real.exp s / ((1 - q) + q * Real.exp s) - q) s := by
    intro s
    have h1 : HasDerivAt (fun x => (1 - q) + q * Real.exp x) (q * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_mul q).const_add (1 - q)
    have h2 : HasDerivAt (fun x => Real.log ((1 - q) + q * Real.exp x))
        (q * Real.exp s / ((1 - q) + q * Real.exp s)) s := h1.log (ne_of_gt (hpos_den s))
    have h3 : HasDerivAt (fun x => q * x) q s := by simpa using (hasDerivAt_id s).const_mul q
    exact HasDerivAt.sub h2 h3
  let gp : ℝ → ℝ := fun s => q * Real.exp s / ((1 - q) + q * Real.exp s) - q
  have hgp_deriv : ∀ s : ℝ,
      HasDerivAt gp
        ((1 - q) * (q * Real.exp s) / ((1 - q) + q * Real.exp s) ^ 2) s := by
    intro s
    have hnum : HasDerivAt (fun x => q * Real.exp x) (q * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul q
    have hden : HasDerivAt (fun x => (1 - q) + q * Real.exp x) (q * Real.exp s) s := by
      simpa using hnum.const_add (1 - q)
    have hdiv := hnum.div hden (ne_of_gt (hpos_den s))
    have hsub := hdiv.sub_const q
    convert hsub using 1
    ring
  have hgp_le : ∀ s : ℝ,
      (1 - q) * (q * Real.exp s) / ((1 - q) + q * Real.exp s) ^ 2 ≤ 1 / 4 := by
    intro s
    have hden2 : 0 < ((1 - q) + q * Real.exp s) ^ 2 := sq_pos_of_pos (hpos_den s)
    rw [div_le_div_iff₀ hden2 (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg ((1 - q) - q * Real.exp s)]
  have hp_deriv : ∀ s : ℝ, HasDerivAt (fun x => x / 4 - gp x)
      (1 / 4 - (1 - q) * (q * Real.exp s) / ((1 - q) + q * Real.exp s) ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun x => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const 4
    exact h1.sub (hgp_deriv s)
  have hmono_p : Monotone (fun x => x / 4 - gp x) :=
    monotone_of_deriv_nonneg
      (fun x => (hp_deriv x).differentiableAt)
      (fun x => by rw [(hp_deriv x).deriv]; linarith [hgp_le x])
  have hp0 : (0 : ℝ) / 4 - gp 0 = 0 := by simp [gp]
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (s / 4 - gp s) s := by
    intro s
    have h1 : HasDerivAt (fun x => x ^ 2 / 8) (s / 4) s := by
      have := (hasDerivAt_pow 2 s).div_const 8
      convert this using 1; ring
    exact h1.sub (hg_deriv s)
  have hh0 : h 0 = 0 := by simp [h, g]
  have hh_nonneg : 0 ≤ h t := by
    by_cases ht : 0 ≤ t
    · have hmono : MonotoneOn h (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hh_deriv x).deriv]
            have := hmono_p (le_of_lt hx.1)
            linarith [hp0])
      simpa [hh0] using hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    · push Not at ht
      have hanti : AntitoneOn h (Set.Icc t 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hh_deriv x).deriv]
            have := hmono_p (le_of_lt hx.2)
            linarith [hp0])
      simpa [hh0] using hanti (Set.left_mem_Icc.mpr (le_of_lt ht))
        (Set.right_mem_Icc.mpr (le_of_lt ht)) (le_of_lt ht)
  have hg_le : g t ≤ t ^ 2 / 8 := by linarith [show h t = t ^ 2 / 8 - g t from rfl]
  have hexp_eq :
      (1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q)) = Real.exp (g t) := by
    simp only [g]
    rw [Real.exp_sub, Real.exp_log (hpos_den t), div_eq_mul_inv, ← Real.exp_neg, add_mul,
      mul_assoc, ← Real.exp_add, show -t * q = -(q * t) by ring,
      show t * (1 - q) = t + -(q * t) by ring]
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr hg_le

private theorem iidBernoulli_mgf_le {N : ℕ} {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ ω : Fin N → Bool,
        iidBernoulliProb q ω *
          Real.exp (t * ∑ j : Fin N, ((if ω j then (1 : ℝ) else 0) - q)) ≤
      Real.exp ((N : ℝ) * t ^ 2 / 8) := by
  have hfactor :
      ∑ ω : Fin N → Bool,
        iidBernoulliProb q ω *
          Real.exp (t * ∑ j : Fin N, ((if ω j then (1 : ℝ) else 0) - q)) =
      ∏ j : Fin N,
        ((1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q))) := by
    trans ∑ ω : Fin N → Bool,
        ∏ j : Fin N,
          ((if ω j then q else 1 - q) *
            Real.exp (t * ((if ω j then (1 : ℝ) else 0) - q)))
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [iidBernoulliProb, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    · have hps :
          (∏ j : Fin N, ∑ b : Bool,
              ((if b then q else 1 - q) * Real.exp (t * ((if b then (1 : ℝ) else 0) - q)))) =
          ∑ ω : Fin N → Bool, ∏ j : Fin N,
              ((if ω j then q else 1 - q) * Real.exp (t * ((if ω j then (1 : ℝ) else 0) - q))) :=
        Fintype.prod_sum (fun (_ : Fin N) (b : Bool) =>
          (if b then q else 1 - q) * Real.exp (t * ((if b then (1 : ℝ) else 0) - q)))
      rw [← hps]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
      ring
  rw [hfactor]
  have hterm_nonneg : 0 ≤ (1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q)) :=
    add_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      (mul_nonneg hq0 (le_of_lt (Real.exp_pos _)))
  calc
    ∏ _j : Fin N, ((1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q)))
      = ((1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q))) ^ N := by
        simp
    _ ≤ (Real.exp (t ^ 2 / 8)) ^ N :=
        pow_le_pow_left₀ hterm_nonneg (bernoulli_mgf_le hq0 hq1) N
    _ = Real.exp ((N : ℝ) * t ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Eq. (4) of arXiv:0912.3823v1 (Hoeffding's inequality)**:
for `N ≥ 1` i.i.d. `Bernoulli(q)` trials and any `δ > 0`,
`Pr[|(1/N) ∑ x_j - q| ≥ δ] ≤ 2 exp(-2 N δ²)`. -/
public theorem hoeffding_eq4 {N : ℕ} (hN : 0 < N) {q δ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ) :
    (∑ ω : Fin N → Bool, if δ ≤ |empFreq ω - q| then iidBernoulliProb q ω else 0) ≤
      2 * Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_nonneg : ∀ ω : Fin N → Bool, 0 ≤ iidBernoulliProb q ω := fun ω =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hsum_diff : ∀ ω : Fin N → Bool,
      ∑ j : Fin N, ((if ω j then (1 : ℝ) else 0) - q) = (N : ℝ) * (empFreq ω - q) := by
    intro ω
    simp only [empFreq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hNpos]
  have hupper :
      (∑ ω : Fin N → Bool, if δ ≤ empFreq ω - q then iidBernoulliProb q ω else 0) ≤
        Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
    have hmarkov :
        Real.exp (4 * (N : ℝ) * δ ^ 2) *
          (∑ ω : Fin N → Bool, if δ ≤ empFreq ω - q then iidBernoulliProb q ω else 0) ≤
        ∑ ω : Fin N → Bool,
          iidBernoulliProb q ω *
            Real.exp ((4 * δ) * ∑ j : Fin N, ((if ω j then (1 : ℝ) else 0) - q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · rw [hsum_diff ω, mul_comm (Real.exp _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp_nonneg ω)
        have hpos : 0 < 4 * δ * (N : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt hpos)]
      · rw [mul_zero]
        exact mul_nonneg (hp_nonneg ω) (le_of_lt (Real.exp_pos _))
    have hmgf := iidBernoulli_mgf_le (N := N) (t := 4 * δ) hq0 hq1
    have hcomb :
        Real.exp (4 * (N : ℝ) * δ ^ 2) *
          (∑ ω : Fin N → Bool, if δ ≤ empFreq ω - q then iidBernoulliProb q ω else 0) ≤
        Real.exp (2 * (N : ℝ) * δ ^ 2) := by
      calc
        _ ≤ Real.exp ((N : ℝ) * (4 * δ) ^ 2 / 8) := le_trans hmarkov hmgf
        _ = Real.exp (2 * (N : ℝ) * δ ^ 2) := by congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-4 * (N : ℝ) * δ ^ 2)))
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
    convert hmul using 1
    · rw [show -4 * (N : ℝ) * δ ^ 2 + 4 * (N : ℝ) * δ ^ 2 = 0 by ring, Real.exp_zero, one_mul]
    · congr 1; ring
  have hlower :
      (∑ ω : Fin N → Bool, if δ ≤ -(empFreq ω - q) then iidBernoulliProb q ω else 0) ≤
        Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
    have hmarkov :
        Real.exp (4 * (N : ℝ) * δ ^ 2) *
          (∑ ω : Fin N → Bool, if δ ≤ -(empFreq ω - q) then iidBernoulliProb q ω else 0) ≤
        ∑ ω : Fin N → Bool,
          iidBernoulliProb q ω *
            Real.exp ((-4 * δ) * ∑ j : Fin N, ((if ω j then (1 : ℝ) else 0) - q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · rw [hsum_diff ω, mul_comm (Real.exp _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp_nonneg ω)
        have hpos : 0 < 4 * δ * (N : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt hpos)]
      · rw [mul_zero]
        exact mul_nonneg (hp_nonneg ω) (le_of_lt (Real.exp_pos _))
    have hmgf := iidBernoulli_mgf_le (N := N) (t := -4 * δ) hq0 hq1
    have hcomb :
        Real.exp (4 * (N : ℝ) * δ ^ 2) *
          (∑ ω : Fin N → Bool, if δ ≤ -(empFreq ω - q) then iidBernoulliProb q ω else 0) ≤
        Real.exp (2 * (N : ℝ) * δ ^ 2) := by
      calc
        _ ≤ Real.exp ((N : ℝ) * (-4 * δ) ^ 2 / 8) := le_trans hmarkov hmgf
        _ = Real.exp (2 * (N : ℝ) * δ ^ 2) := by congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-4 * (N : ℝ) * δ ^ 2)))
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
    convert hmul using 1
    · rw [show -4 * (N : ℝ) * δ ^ 2 + 4 * (N : ℝ) * δ ^ 2 = 0 by ring, Real.exp_zero, one_mul]
    · congr 1; ring
  have hsplit :
      (∑ ω : Fin N → Bool, if δ ≤ |empFreq ω - q| then iidBernoulliProb q ω else 0) ≤
        (∑ ω : Fin N → Bool, if δ ≤ empFreq ω - q then iidBernoulliProb q ω else 0) +
        (∑ ω : Fin N → Bool, if δ ≤ -(empFreq ω - q) then iidBernoulliProb q ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h1 : δ ≤ empFreq ω - q
    · have ha : δ ≤ |empFreq ω - q| := le_trans h1 (le_abs_self _)
      simp [h1, ha]
      split_ifs <;> linarith [hp_nonneg ω]
    · by_cases h2 : δ ≤ -(empFreq ω - q)
      · have ha : δ ≤ |empFreq ω - q| := le_trans h2 (neg_le_abs _)
        simp only [ha, h1, h2, ↓reduceIte, zero_add, le_refl]
      · have ha : ¬(δ ≤ |empFreq ω - q|) := by
          intro habs
          rcases le_abs.mp habs with h | h
          · exact h1 h
          · exact h2 h
        simp only [ha, h1, h2, ↓reduceIte, add_zero, le_refl]
  linarith

/-- Sec. III.A (p. 6): choosing `N ≥ (1 / (2 δ²)) ln(2d / ε)` guarantees the union bound
`2 d exp(-2 N δ²) ≤ ε`, and the expected oracle calls of state-restoration tomography
equal `E[M_SR] = χ · d · N`. -/
public theorem stateRestoration_union_bound {d : ℕ} {N δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hε : 0 < ε)
    (hN : (1 / (2 * δ ^ 2)) * Real.log (2 * (d : ℝ) / ε) ≤ N) :
    2 * (d : ℝ) * Real.exp (-2 * N * δ ^ 2) ≤ ε := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have harg : 0 < 2 * (d : ℝ) / ε := by positivity
  have hexp : -2 * N * δ ^ 2 ≤ -Real.log (2 * (d : ℝ) / ε) := by
    have hmul := mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ 2 * δ ^ 2 by positivity)
    have hcancel : 2 * δ ^ 2 * (1 / (2 * δ ^ 2) * Real.log (2 * (d : ℝ) / ε)) =
        Real.log (2 * (d : ℝ) / ε) := by
      field_simp [ne_of_gt hδ]
    linarith
  calc
    2 * (d : ℝ) * Real.exp (-2 * N * δ ^ 2)
      ≤ 2 * (d : ℝ) * Real.exp (-Real.log (2 * (d : ℝ) / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 2 * (d : ℝ) * (2 * (d : ℝ) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg]
    _ = ε := by field_simp [ne_of_gt hdpos, ne_of_gt hε]

/-! ## Section 5: Jordan 2D plane (Eqs. 5–8), symmetric walk & Alternating Projections -/

/-- Sec. III.B (Eqs. 5–7, p. 7): the rotated basis states `|v_i⟩`, `|v_i^⊥⟩`, `|ψ_i^⊥⟩`
expressed in terms of an orthonormal pair `{|e₀⟩, |e₁⟩}` (representing `|v_i⟩, |v_i^⊥⟩`)
with angle `cos² θ = q ∈ (0, 1)`. -/
public noncomputable def jordanPsi (q : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt q : ℝ) : ℂ), ((Real.sqrt (1 - q) : ℝ) : ℂ)]

/-- Orthogonal partner `|ψ_i^⊥⟩ = -√(1 - q)|v_i⟩ + √q |v_i^⊥⟩` (Eq. (6) of arXiv:0912.3823v1). -/
public noncomputable def jordanPsiPerp (q : ℝ) : Fin 2 → ℂ :=
  ![-((Real.sqrt (1 - q) : ℝ) : ℂ), ((Real.sqrt q : ℝ) : ℂ)]

/-- Eqs. (5)–(8) of arXiv:0912.3823v1 (p. 7): `{|ψ⟩, |ψ_i^⊥⟩}` is orthonormal, inverse
expansion Eq. (7) recovers `|v_i⟩` and `|v_i^⊥⟩`, and `|⟨v_i|ψ⟩|² = |⟨v_i^⊥|ψ_i^⊥⟩|² = q`. -/
public theorem jordan_plane_eqs5_to_8 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    hinner (jordanPsi q) (jordanPsi q) = 1 ∧
    hinner (jordanPsiPerp q) (jordanPsiPerp q) = 1 ∧
    hinner (jordanPsi q) (jordanPsiPerp q) = 0 ∧
    ((Real.sqrt q : ℝ) : ℂ) • jordanPsi q -
        ((Real.sqrt (1 - q) : ℝ) : ℂ) • jordanPsiPerp q = ![1, 0] ∧
    ((Real.sqrt (1 - q) : ℝ) : ℂ) • jordanPsi q +
        ((Real.sqrt q : ℝ) : ℂ) • jordanPsiPerp q = ![0, 1] ∧
    hinner (![1, 0]) (jordanPsi q) * star (hinner (![1, 0]) (jordanPsi q)) = ((q : ℝ) : ℂ) ∧
    hinner (![0, 1]) (jordanPsiPerp q) * star (hinner (![0, 1]) (jordanPsiPerp q)) = ((q : ℝ) : ℂ) := by
  have hsq1 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq0
  have hsq2 : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) =
      (((1 - q : ℝ) : ℂ)) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hq1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hinner, jordanPsi, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal]
    rw [hsq1, hsq2]; push_cast; ring
  · simp only [hinner, jordanPsiPerp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg]
    rw [hsq1, hsq2]; push_cast; ring
  · simp only [hinner, jordanPsi, jordanPsiPerp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    ring
  · ext i; fin_cases i
    · change ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) -
        ((Real.sqrt (1 - q) : ℝ) : ℂ) * (-((Real.sqrt (1 - q) : ℝ) : ℂ)) = 1
      rw [mul_neg, sub_neg_eq_add, hsq1, hsq2]; push_cast; ring
    · change ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) -
        ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = 0
      ring
  · ext i; fin_cases i
    · change ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) +
        ((Real.sqrt q : ℝ) : ℂ) * (-((Real.sqrt (1 - q) : ℝ) : ℂ)) = 0
      ring
    · change ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) +
        ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = 1
      rw [hsq1, hsq2]; push_cast; ring
  · simp only [hinner, jordanPsi, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_one, map_zero, one_mul, zero_mul, add_zero, Complex.conj_ofReal]
    exact hsq1
  · simp only [hinner, jordanPsiPerp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_one, map_zero, one_mul, zero_mul, zero_add, Complex.conj_ofReal]
    exact hsq1

/-- Symmetric two-state Markov chain flip probability `w(r)` after `r` steps with single-step
transition probability `p ∈ [0, 1]` (used in Sec. III.B.1 p. 8 and Sec. III.B.2 p. 10). -/
public def symWalkFlip (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => p * (1 - symWalkFlip p r) + (1 - p) * symWalkFlip p r

/-- Boundedness `0 ≤ w(r) ≤ 1` of the symmetric two-state random walk. -/
public theorem symWalkFlip_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    0 ≤ symWalkFlip p r ∧ symWalkFlip p r ≤ 1 := by
  induction r with
  | zero => simp [symWalkFlip]
  | succ r ih =>
    simp only [symWalkFlip]
    constructor <;> nlinarith [ih.1, ih.2]

/-- Union-bound inequality `w(r) ≤ r · w(1)` for the symmetric two-state random walk
(Sec. III.B.1, p. 8 and Sec. III.B.2, p. 10 of arXiv:0912.3823v1). -/
public theorem symWalkFlip_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    symWalkFlip p r ≤ (r : ℝ) * p := by
  induction r with
  | zero => simp [symWalkFlip]
  | succ r ih =>
    have hb := symWalkFlip_bounds hp0 hp1 r
    simp only [symWalkFlip, Nat.cast_add, Nat.cast_one]
    nlinarith [hb.1, hb.2]

/-- Expected number of rounds `N + w(N) / w(1) ≤ 2 N` for any symmetric two-state walk
recovery step (Sec. III.B.1 p. 8 and Sec. III.B.2 p. 10). -/
public theorem symWalk_expected_rounds_le_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    (N : ℝ) + (if p = 0 then 0 else symWalkFlip p N / p) ≤ 2 * (N : ℝ) := by
  split_ifs with h0
  · linarith
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hdiv : symWalkFlip p N / p ≤ (N : ℝ) :=
      (div_le_iff₀ hppos).mpr (symWalkFlip_le_mul hp0 hp1 N)
    linarith

/-- Sec. III.B.1 (p. 8): Alternating Projections sample count
`N = ⌈1/2 + ln(2d/ε) / (4 δ²)⌉` guarantees `2N - 1 ≥ ln(2d/ε) / (2 δ²)`, hence
Hoeffding error `≤ ε / d` per outcome and total expected oracle calls `E[M_AP] ≤ 2 d N`. -/
public theorem alternatingProjections_bounds {d : ℕ} {δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 2 * (d : ℝ)) :
    let N := Nat.ceil (1 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2))
    1 ≤ N ∧
    2 * Real.exp (-2 * (2 * (N : ℝ) - 1) * δ ^ 2) ≤ ε / (d : ℝ) ∧
    (2 * (d : ℝ) * (N : ℝ) ≤
      2 * (d : ℝ) * (3 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog0 : 0 ≤ Real.log (2 * (d : ℝ) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hε1)
  have harg : 1 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2) > 0 := by positivity
  set N := Nat.ceil (1 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2))
  have hN_ge : 1 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; simp only [h0, Nat.cast_zero] at hN_ge; linarith)
  have hN_lt : (N : ℝ) < (1 / 2 + Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2)) + 1 :=
    Nat.ceil_lt_add_one (le_of_lt harg)
  refine ⟨hN_pos, ?_, ?_⟩
  · have h2N : (1 / (2 * δ ^ 2)) * Real.log (2 * (d : ℝ) / ε) ≤ 2 * (N : ℝ) - 1 := by
      have : Real.log (2 * (d : ℝ) / ε) / (2 * δ ^ 2) ≤ 2 * (N : ℝ) - 1 := by
        have h1 := mul_le_mul_of_nonneg_left hN_ge (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : 2 * (Real.log (2 * (d : ℝ) / ε) / (4 * δ ^ 2)) =
            Real.log (2 * (d : ℝ) / ε) / (2 * δ ^ 2) := by ring
        linarith
      simpa [div_eq_mul_inv, mul_comm] using this
    have hub := stateRestoration_union_bound hd hδ hε h2N
    rw [le_div_iff₀ hdpos]
    linarith
  · nlinarith

/-! ## Section 6: Phase Estimation (Eqs. 10–13), Median Lemma, Theorem 2 & Erratum `e001` -/

/-- Exact `2 × 2` rotation matrix `W_i|_{S_i} = exp(-2 i θ σ_y)` in the orthonormal basis
`{|ψ⟩, |ψ_i^⊥⟩}` (Eq. (10) of arXiv:0912.3823v1, p. 9). -/
public noncomputable def wiRotationMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (2 * θ) : ℂ), -(Real.sin (2 * θ) : ℂ);
     (Real.sin (2 * θ) : ℂ),  (Real.cos (2 * θ) : ℂ)]

/-- Eigenstates `|φ_i^±⟩ = (|ψ⟩ ± i |ψ_i^⊥⟩) / √2` of `W_i` (Eq. (11) of arXiv:0912.3823v1). -/
public noncomputable def wiEigenvector (s : ℂ) : Fin 2 → ℂ :=
  fun k => if k = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else s * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Eq. (10) of arXiv:0912.3823v1 (p. 9): in the orthonormal basis `{|ψ⟩, |ψ_i^⊥⟩}`,
`(2P - I)(2Q_i - I) = [[cos 2θ, -sin 2θ], [sin 2θ, cos 2θ]] = exp(-2 i θ σ_y)`. -/
public theorem wi_eq_rotation_eq10 (θ : ℝ) :
    let P2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let v : Fin 2 → ℂ := ![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)]
    let Q2 : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • ketBra v v - 1
    P2 * Q2 = wiRotationMat θ := by
  ext i j
  have hcos2 : (Real.cos (2 * θ) : ℂ) =
      (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
    have := Real.cos_two_mul' θ
    exact_mod_cast by simpa [sq] using this
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hpyth : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    exact_mod_cast by simpa [sq] using this
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, ketBra, Matrix.of_apply,
      wiRotationMat, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, Fin.zero_eta,
      ↓reduceIte, h10]
    rw [hcos2]; linear_combination hpyth
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, ketBra, Matrix.of_apply,
      wiRotationMat, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_ofReal, Fin.zero_eta,
      Fin.mk_one, ↓reduceIte, h01]
    rw [hsin2]; ring
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, ketBra, Matrix.of_apply,
      wiRotationMat, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, Fin.zero_eta,
      Fin.mk_one, ↓reduceIte, h10]
    rw [hsin2]; ring
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, ketBra, Matrix.of_apply,
      wiRotationMat, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_ofReal,
      Fin.mk_one, ↓reduceIte, h01]
    rw [hcos2]; linear_combination -hpyth

/-- Eq. (11) of arXiv:0912.3823v1 (p. 9): `|φ_i^+⟩` and `|φ_i^-⟩` are orthonormal eigenstates of
`W_i` with eigenvalues `e^{-2iθ}` and `e^{+2iθ}`. -/
public theorem wi_eigenvectors_eq11 (θ : ℝ) :
    wiRotationMat θ *ᵥ wiEigenvector 1 =
        Complex.exp (-(2 * (θ : ℂ) * Complex.I)) • wiEigenvector 1 ∧
    wiRotationMat θ *ᵥ wiEigenvector (-1) =
        Complex.exp (2 * (θ : ℂ) * Complex.I) • wiEigenvector (-1) ∧
    hinner (wiEigenvector 1) (wiEigenvector 1) = 1 ∧
    hinner (wiEigenvector (-1)) (wiEigenvector (-1)) = 1 ∧
    hinner (wiEigenvector 1) (wiEigenvector (-1)) = 0 := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hexp_neg : Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
      (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [show -(2 * (θ : ℂ) * Complex.I) = (((-(2 * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_pos : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [show 2 * (θ : ℂ) * Complex.I = (((2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hw0 : ∀ s : ℂ, wiEigenvector s 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun _ => rfl
  have hw1 : ∀ s : ℂ, wiEigenvector s 1 = s * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun s => by
    simp [wiEigenvector, h10]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k
    · simp only [wiRotationMat, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, hw0, hw1, hexp_neg]
      ring
    · simp only [wiRotationMat, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_one, hw0, hw1, hexp_neg]
      linear_combination (Real.sin (2 * θ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I_sq
  · ext k; fin_cases k
    · simp only [wiRotationMat, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, hw0, hw1, hexp_pos]
      ring
    · simp only [wiRotationMat, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_one, hw0, hw1, hexp_pos]
      linear_combination (Real.sin (2 * θ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I_sq
  · simp only [hinner, Fin.sum_univ_two, hw0, hw1, one_mul, Complex.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, Complex.conj_I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = (1 - Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
      _ = (1 - (-1)) * (2 : ℂ)⁻¹ := by rw [hI2, hsqrt2]
      _ = 1 := by norm_num
  · simp only [hinner, Fin.sum_univ_two, hw0, hw1, neg_one_mul, Complex.star_def, map_mul,
      map_neg, map_inv₀, Complex.conj_ofReal, Complex.conj_I, neg_neg]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = (1 - Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
      _ = (1 - (-1)) * (2 : ℂ)⁻¹ := by rw [hI2, hsqrt2]
      _ = 1 := by norm_num
  · simp only [hinner, Fin.sum_univ_two, hw0, hw1, one_mul, neg_one_mul, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I_sq

/-- Phase-estimation post-measurement symmetry (Sec. III.B.2, p. 10 of arXiv:0912.3823v1):
starting from either `|ψ⟩ = (|φ^+⟩ + |φ^-⟩)/√2` or `|ψ^⊥⟩ = -i(|φ^+⟩ - |φ^-⟩)/√2`,
after applying phase estimation (`|φ^+⟩|0⟩ ↦ |φ^+⟩|γ⟩`, `|φ^-⟩|0⟩ ↦ |φ^-⟩|µ⟩`),
(1) the reduced density matrix on the `t`-qubit ancilla is `(1/2)(|γ⟩⟨γ| + |µ⟩⟨µ|)` in BOTH cases,
(2) the transition probabilities satisfy `Pr[|ψ^⊥⟩ → |ψ^⊥⟩] = Pr[|ψ⟩ → |ψ⟩] = (1 + Re⟨γ|µ⟩)/2`
and `Pr[|ψ^⊥⟩ → |ψ⟩] = Pr[|ψ⟩ → |ψ^⊥⟩] = (1 - Re⟨γ|µ⟩)/2`! -/
public theorem phaseEst_symmetric_walk_and_ancilla {M : ℕ}
    (γ μ : Fin M → ℂ) (hγ : hinner γ γ = 1) (hμ : hinner μ μ = 1) :
    let Ψ0 : Fin 2 × Fin M → ℂ := fun p =>
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (wiEigenvector 1 p.1 * γ p.2 + wiEigenvector (-1) p.1 * μ p.2)
    let Ψ1 : Fin 2 × Fin M → ℂ := fun p =>
      (-Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (wiEigenvector 1 p.1 * γ p.2 - wiEigenvector (-1) p.1 * μ p.2)
    ptraceA (ketBra Ψ0 Ψ0) = (1 / 2 : ℂ) • (ketBra γ γ + ketBra μ μ) ∧
    ptraceA (ketBra Ψ1 Ψ1) = (1 / 2 : ℂ) • (ketBra γ γ + ketBra μ μ) ∧
    (∑ m : Fin M, star (Ψ0 (0, m)) * Ψ0 (0, m)) =
      (∑ m : Fin M, star (Ψ1 (1, m)) * Ψ1 (1, m)) ∧
    (∑ m : Fin M, star (Ψ0 (1, m)) * Ψ0 (1, m)) =
      (∑ m : Fin M, star (Ψ1 (0, m)) * Ψ1 (0, m)) ∧
    (∑ m : Fin M, star (Ψ0 (0, m)) * Ψ0 (0, m)) =
      ((1 : ℂ) / 2) * (1 + (hinner γ μ + hinner μ γ) / 2) := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h10_fin : ((1 : Fin 2) = 0) = False := by decide
  have hw0 : ∀ s : ℂ, wiEigenvector s 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun _ => rfl
  have hw1 : ∀ s : ℂ, wiEigenvector s 1 = s * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun s => by
    simp [wiEigenvector, h10_fin]
  have h00 : ∀ m,
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (wiEigenvector 1 0 * γ m + wiEigenvector (-1) 0 * μ m) =
        (1 / 2 : ℂ) * (γ m + μ m) := by
    intro m
    rw [hw0, hw0]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * γ m +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * μ m)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (γ m + μ m) := by ring
      _ = (1 / 2 : ℂ) * (γ m + μ m) := by rw [hsqrt2]; ring
  have h01 : ∀ m,
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (wiEigenvector 1 1 * γ m + wiEigenvector (-1) 1 * μ m) =
        (Complex.I / 2) * (γ m - μ m) := by
    intro m
    rw [hw1, hw1]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * γ m +
          -1 * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * μ m)
        = Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (γ m - μ m) := by ring
      _ = (Complex.I / 2) * (γ m - μ m) := by rw [hsqrt2]; ring
  have h10 : ∀ m,
      (-Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (wiEigenvector 1 0 * γ m - wiEigenvector (-1) 0 * μ m) =
        (-Complex.I / 2) * (γ m - μ m) := by
    intro m
    rw [hw0, hw0]
    calc
      (-Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * γ m - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * μ m)
        = (-Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (γ m - μ m) := by ring
      _ = (-Complex.I / 2) * (γ m - μ m) := by rw [hsqrt2]; ring
  have h11 : ∀ m,
      (-Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (wiEigenvector 1 1 * γ m - wiEigenvector (-1) 1 * μ m) =
        (1 / 2 : ℂ) * (γ m + μ m) := by
    intro m
    rw [hw1, hw1]
    calc
      (-Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (1 * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * γ m -
            -1 * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * μ m)
        = (-(Complex.I * Complex.I)) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (γ m + μ m) := by ring
      _ = (1 / 2 : ℂ) * (γ m + μ m) := by rw [Complex.I_mul_I, hsqrt2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext m₁ m₂
    simp only [ptraceA, ketBra, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Fin.sum_univ_two]
    rw [h00 m₁, h00 m₂, h01 m₁, h01 m₂]
    simp only [Complex.star_def, map_mul, map_add, map_sub, map_div₀, Complex.conj_I,
      map_ofNat, map_one]
    linear_combination -(1 / 4 : ℂ) * (γ m₁ - μ m₁) *
      ((starRingEnd ℂ) (γ m₂) - (starRingEnd ℂ) (μ m₂)) * Complex.I_sq
  · ext m₁ m₂
    simp only [ptraceA, ketBra, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Fin.sum_univ_two]
    rw [h10 m₁, h10 m₂, h11 m₁, h11 m₂]
    simp only [Complex.star_def, map_mul, map_add, map_sub, map_div₀, map_neg, Complex.conj_I,
      map_ofNat, map_one]
    linear_combination -(1 / 4 : ℂ) * (γ m₁ - μ m₁) *
      ((starRingEnd ℂ) (γ m₂) - (starRingEnd ℂ) (μ m₂)) * Complex.I_sq
  · refine Finset.sum_congr rfl fun m _ => by simp only [h00, h11]
  · refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [h01 m, h10 m]
    simp only [Complex.star_def, map_mul, map_sub, map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  · simp_rw [h00]
    simp only [star_mul', star_add, Complex.star_def, map_div₀, map_one, map_ofNat]
    trans ((1 : ℂ) / 4) * (hinner γ γ + hinner μ μ + hinner γ μ + hinner μ γ)
    · simp only [hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by simp only [Complex.star_def]; ring
    · rw [hγ, hμ]; ring

/-- Symmetry `cos²(π (1 - x)) = cos²(π x)` and period invariance `cos²(π(x + k)) = cos²(π x)`
(Sec. III.B.2, pp. 9 & 11 of arXiv:0912.3823v1). -/
public theorem cos_sq_pi_symm (x : ℝ) :
    Real.cos (Real.pi * (1 - x)) ^ 2 = Real.cos (Real.pi * x) ^ 2 := by
  rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.cos_pi_sub, neg_sq]

/-- Tight Lipschitz bound `|cos²(πα) - cos²(πβ)| ≤ π |α - β| ≤ 2π |α - β|`
(Sec. III.B.2, p. 11 of arXiv:0912.3823v1). -/
public theorem cos_sq_pi_lipschitz (α β : ℝ) :
    |Real.cos (Real.pi * α) ^ 2 - Real.cos (Real.pi * β) ^ 2| ≤ Real.pi * |α - β| ∧
    |Real.cos (Real.pi * α) ^ 2 - Real.cos (Real.pi * β) ^ 2| ≤ 2 * Real.pi * |α - β| := by
  have htrig : Real.cos (Real.pi * α) ^ 2 - Real.cos (Real.pi * β) ^ 2 =
      (Real.cos (2 * Real.pi * α) - Real.cos (2 * Real.pi * β)) / 2 := by
    have h1 := Real.cos_two_mul (Real.pi * α)
    have h2 := Real.cos_two_mul (Real.pi * β)
    have ha : 2 * (Real.pi * α) = 2 * Real.pi * α := by ring
    have hb : 2 * (Real.pi * β) = 2 * Real.pi * β := by ring
    rw [ha] at h1; rw [hb] at h2
    linarith
  have h1 : |Real.cos (Real.pi * α) ^ 2 - Real.cos (Real.pi * β) ^ 2| ≤ Real.pi * |α - β| := by
    rw [htrig, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * α) (2 * Real.pi * β)
    have heq : |2 * Real.pi * α - 2 * Real.pi * β| = 2 * Real.pi * |α - β| := by
      rw [show 2 * Real.pi * α - 2 * Real.pi * β = (2 * Real.pi) * (α - β) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [heq] at hlip
    linarith
  exact ⟨h1, by nlinarith [Real.pi_pos, abs_nonneg (α - β)]⟩

/-- Per-sample accuracy of phase estimation (Sec. III.B.2, p. 11):
if either `|φ̃ - φ| ≤ δ/(3π)` or `|φ̃ - (1 - φ)| ≤ δ/(3π)`, then `|cos²(π φ̃) - cos²(π φ)| < δ`. -/
public theorem phaseEst_sample_accuracy {φ φ_est δ : ℝ} (hδ : 0 < δ)
    (hacc : |φ_est - φ| ≤ δ / (3 * Real.pi) ∨ |φ_est - (1 - φ)| ≤ δ / (3 * Real.pi)) :
    |Real.cos (Real.pi * φ_est) ^ 2 - Real.cos (Real.pi * φ) ^ 2| < δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases hacc with h1 | h2
  · have hlip := (cos_sq_pi_lipschitz φ_est φ).1
    have hbound : Real.pi * |φ_est - φ| ≤ δ / 3 := by
      calc
        Real.pi * |φ_est - φ| ≤ Real.pi * (δ / (3 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hpi)
        _ = δ / 3 := by field_simp [ne_of_gt hpi]
    linarith
  · rw [← cos_sq_pi_symm φ]
    have hlip := (cos_sq_pi_lipschitz φ_est (1 - φ)).1
    have hbound : Real.pi * |φ_est - (1 - φ)| ≤ δ / 3 := by
      calc
        Real.pi * |φ_est - (1 - φ)| ≤ Real.pi * (δ / (3 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hpi)
        _ = δ / 3 := by field_simp [ne_of_gt hpi]
    linarith

/-- **Exact Median Lemma (Nagaj–Wocjan–Zhang [8], Sec. III.B.2, p. 11 of arXiv:0912.3823v1)**:
for `r` independent trials each failing with probability `1/4`, the probability that a strict
majority (`2k > r`) fail is at most `(1/2) (√3 / 2)^r` (in fact at most `(1 / (2√3)) (√3 / 2)^r`). -/
public theorem median_lemma_strict_majority (r : ℕ) :
    (∑ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k),
      (r.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (r - k)) ≤
      (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ r := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hterm : ∀ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k),
      (r.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (r - k) ≤
        (r.choose k : ℝ) * (Real.sqrt 3 / 4) ^ r := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have h2k : r < 2 * k := (Finset.mem_filter.mp hk).2
    have hpow : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (r - k) ≤ (Real.sqrt 3 / 4) ^ r := by
      have h4 : (4 : ℝ) ^ k * (4 : ℝ) ^ (r - k) = (4 : ℝ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hkr]
      rw [div_pow, div_pow, div_pow, one_pow, ← mul_div_mul_comm, one_mul, h4]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq : (3 : ℝ) ^ (r - k) = (Real.sqrt 3) ^ (2 * (r - k)) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hsq]
      exact pow_le_pow_right₀ hsqrt3_ge1 (by omega)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsymm :
      2 * (∑ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k), (r.choose k : ℝ)) ≤
        (2 : ℝ) ^ r := by
    let S := (Finset.range (r + 1)).filter (fun k => r < 2 * k)
    let T := (Finset.range (r + 1)).filter (fun k => 2 * k < r)
    have hST_eq : ∑ k ∈ S, (r.choose k : ℝ) = ∑ k ∈ T, (r.choose k : ℝ) := by
      refine Finset.sum_nbij (fun k => r - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S, T, Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        have ha' : a ∈ S := ha
        have hb' : b ∈ S := hb
        simp only [S, Finset.mem_filter, Finset.mem_range] at ha' hb'
        dsimp only at hab
        omega
      · intro k hk
        have hk' : k ∈ T := hk
        simp only [T, Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨r - k, ?_, ?_⟩
        · change r - k ∈ S
          simp only [S, Finset.mem_filter, Finset.mem_range]
          omega
        · dsimp only; omega
      · intro k hk
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        exact_mod_cast (Nat.choose_symm hkr).symm
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro k hkS hkT
      simp only [S, T, Finset.mem_filter] at hkS hkT
      omega
    have hsub : S ∪ T ⊆ Finset.range (r + 1) := by
      intro k hk
      rcases Finset.mem_union.mp hk with h | h <;> exact (Finset.mem_filter.mp h).1
    have htot : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast Nat.sum_range_choose r
    calc
      2 * ∑ k ∈ S, (r.choose k : ℝ)
        = (∑ k ∈ S, (r.choose k : ℝ)) + ∑ k ∈ T, (r.choose k : ℝ) := by rw [hST_eq]; ring
      _ = ∑ k ∈ S ∪ T, (r.choose k : ℝ) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = (2 : ℝ) ^ r := htot
  calc
    ∑ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k),
        (r.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (r - k)
      ≤ ∑ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k),
          (r.choose k : ℝ) * (Real.sqrt 3 / 4) ^ r := Finset.sum_le_sum hterm
    _ = (∑ k ∈ (Finset.range (r + 1)).filter (fun k => r < 2 * k), (r.choose k : ℝ)) *
          (Real.sqrt 3 / 4) ^ r := (Finset.sum_mul _ _ _).symm
    _ ≤ ((2 : ℝ) ^ r / 2) * (Real.sqrt 3 / 4) ^ r := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ r := by
        rw [div_eq_mul_inv, mul_comm ((2 : ℝ) ^ r), mul_assoc, ← mul_pow]
        have h24 : (2 : ℝ) * (Real.sqrt 3 / 4) = Real.sqrt 3 / 2 := by ring
        rw [h24]; ring

/-- Eq. (12) precision and repetition bounds (Sec. III.B.2, pp. 9–11 of arXiv:0912.3823v1):
with `t = ⌈log₂(3π/δ)⌉ + 2` and `r = ⌈log₂(d/(2ε)) / log₂(2/√3)⌉`:
1. `2^{-(t - 2)} ≤ δ / (3π)` (ensuring per-round QPE phase precision `δ/(3π)`),
2. `(1/2) (√3 / 2)^r ≤ ε / d` (ensuring union-bound failure probability `≤ ε`),
3. **Corrected Eq. (13)**: `2^t < 24π / δ`, hence `2 d r (2^t + 1) < 2 d r (24π / δ + 1)`. -/
public theorem phaseEst_eq12_and_corrected_eq13 {d : ℕ} {δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 3 * Real.pi)
    (hε : 0 < ε) (hε_le : 2 * ε ≤ (d : ℝ)) :
    let t := Nat.ceil (Real.logb 2 (3 * Real.pi / δ)) + 2
    let r := Nat.ceil (Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3))
    (1 : ℝ) / (2 : ℝ) ^ (t - 2) ≤ δ / (3 * Real.pi) ∧
    (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ r ≤ ε / (d : ℝ) ∧
    ((2 : ℝ) ^ t < 24 * Real.pi / δ) ∧
    (2 * (d : ℝ) * (r : ℝ) * ((2 : ℝ) ^ t + 1) ≤
      2 * (d : ℝ) * (r : ℝ) * (24 * Real.pi / δ + 1)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3pi_ge1 : (1 : ℝ) ≤ 3 * Real.pi / δ := (one_le_div hδ).mpr hδ_le
  have hlogt_nonneg : 0 ≤ Real.logb 2 (3 * Real.pi / δ) :=
    Real.logb_nonneg (by norm_num) h3pi_ge1
  set n := Nat.ceil (Real.logb 2 (3 * Real.pi / δ))
  have hn_ge : Real.logb 2 (3 * Real.pi / δ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < Real.logb 2 (3 * Real.pi / δ) + 1 := Nat.ceil_lt_add_one hlogt_nonneg
  have h2n_ge : 3 * Real.pi / δ ≤ (2 : ℝ) ^ n := by
    calc
      3 * Real.pi / δ = (2 : ℝ) ^ (Real.logb 2 (3 * Real.pi / δ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_ge
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have h2n_lt : (2 : ℝ) ^ n < 6 * Real.pi / δ := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ < (2 : ℝ) ^ (Real.logb 2 (3 * Real.pi / δ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn_lt
      _ = (2 : ℝ) ^ (Real.logb 2 (3 * Real.pi / δ)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = (3 * Real.pi / δ) * 2 := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_one]
      _ = 6 * Real.pi / δ := by ring
  have h2t_lt : (2 : ℝ) ^ (n + 2) < 24 * Real.pi / δ := by
    calc
      (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ n * 4 := by ring
      _ < (6 * Real.pi / δ) * 4 := by linarith
      _ = 24 * Real.pi / δ := by ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hratio_gt1 : 1 < 2 / Real.sqrt 3 := by
    rw [one_lt_div hsqrt3_pos]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog_den_pos : 0 < Real.logb 2 (2 / Real.sqrt 3) :=
    Real.logb_pos (by norm_num) hratio_gt1
  have hde_ge1 : 1 ≤ (d : ℝ) / (2 * ε) := (one_le_div (by positivity)).mpr hε_le
  set r := Nat.ceil (Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3))
  have hr_ge : Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3) ≤ (r : ℝ) :=
    Nat.le_ceil _
  have hr_mul : Real.logb 2 ((d : ℝ) / (2 * ε)) ≤ (r : ℝ) * Real.logb 2 (2 / Real.sqrt 3) :=
    (div_le_iff₀ hlog_den_pos).mp hr_ge
  have hpow_ge : (d : ℝ) / (2 * ε) ≤ (2 / Real.sqrt 3) ^ r := by
    calc
      (d : ℝ) / (2 * ε) = (2 : ℝ) ^ (Real.logb 2 ((d : ℝ) / (2 * ε))) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (2 / Real.sqrt 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_mul
      _ = ((2 : ℝ) ^ (Real.logb 2 (2 / Real.sqrt 3))) ^ (r : ℝ) := by
          rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = (2 / Real.sqrt 3) ^ (r : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = (2 / Real.sqrt 3) ^ r := Real.rpow_natCast _ r
  have hmed : (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ r ≤ ε / (d : ℝ) := by
    have hinv : (Real.sqrt 3 / 2) ^ r = ((2 / Real.sqrt 3) ^ r)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv]
    have hle_inv : ((2 / Real.sqrt 3) ^ r)⁻¹ ≤ ((d : ℝ) / (2 * ε))⁻¹ :=
      inv_anti₀ (by positivity) hpow_ge
    calc
      (1 / 2 : ℝ) * ((2 / Real.sqrt 3) ^ r)⁻¹
        ≤ (1 / 2 : ℝ) * ((d : ℝ) / (2 * ε))⁻¹ :=
          mul_le_mul_of_nonneg_left hle_inv (by norm_num)
      _ = ε / (d : ℝ) := by field_simp [ne_of_gt hdpos, ne_of_gt hε]
  refine ⟨?_, hmed, h2t_lt, ?_⟩
  · simp only [Nat.add_sub_cancel]
    calc
      (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / (3 * Real.pi / δ) :=
        one_div_le_one_div_of_le (by positivity) h2n_ge
      _ = δ / (3 * Real.pi) := by field_simp [ne_of_gt hδ, ne_of_gt hpi]
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Theorem 2 & Table I asymptotic query complexity (arXiv:0912.3823v1, pp. 6, 10–11)**:
for all `d ≥ 1`, `0 < δ ≤ 3π`, `0 < ε ≤ d/4`, the phase-estimation single-copy tomography
expected oracle call bound obeys the explicit closed-form `O((d / δ) log(d / ε))` upper bound. -/
public theorem theorem2_phaseEst_asymptotic_bound {d : ℕ} {δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 3 * Real.pi)
    (hε : 0 < ε) (hε_le : 4 * ε ≤ (d : ℝ)) :
    let t := Nat.ceil (Real.logb 2 (3 * Real.pi / δ)) + 2
    let r := Nat.ceil (Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3))
    2 * (d : ℝ) * (r : ℝ) * ((2 : ℝ) ^ t + 1) ≤
      324 * Real.pi * ((d : ℝ) / δ) * Real.logb 2 ((d : ℝ) / ε) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hratio_gt1 : 1 < 2 / Real.sqrt 3 := by
    rw [one_lt_div hsqrt3_pos, Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog_den_pos : 0 < Real.logb 2 (2 / Real.sqrt 3) :=
    Real.logb_pos (by norm_num) hratio_gt1
  have hlog_den_ge : (1 / 5 : ℝ) ≤ Real.logb 2 (2 / Real.sqrt 3) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have hpow5 : ((2 : ℝ) ^ ((1 / 5 : ℝ))) ^ 5 ≤ (2 / Real.sqrt 3) ^ 5 := by
      have hlhs : ((2 : ℝ) ^ ((1 / 5 : ℝ))) ^ 5 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hlhs, div_pow]
      have hsq : (Real.sqrt 3) ^ 5 = 9 * Real.sqrt 3 := by
        have h2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc
          (Real.sqrt 3) ^ 5 = ((Real.sqrt 3) ^ 2) ^ 2 * Real.sqrt 3 := by ring
          _ = 9 * Real.sqrt 3 := by rw [h2]; ring
      rw [hsq, le_div_iff₀ (by positivity)]
      have hsqrt3_lt : Real.sqrt 3 < 16 / 9 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow5
  have hde2 : 2 ≤ (d : ℝ) / (2 * ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlog_num_ge1 : 1 ≤ Real.logb 2 ((d : ℝ) / (2 * ε)) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((d : ℝ) / (2 * ε)) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hde2
  have hlog_num_le : Real.logb 2 ((d : ℝ) / (2 * ε)) ≤ Real.logb 2 ((d : ℝ) / ε) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by
        rw [div_le_div_iff₀ (by positivity) hε]
        nlinarith)
  set r := Nat.ceil (Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3))
  have hr_lt : (r : ℝ) < Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (le_of_lt hlog_den_pos))
  have hdiv_le : Real.logb 2 ((d : ℝ) / (2 * ε)) / Real.logb 2 (2 / Real.sqrt 3) ≤
      5 * Real.logb 2 ((d : ℝ) / (2 * ε)) := by
    rw [div_le_iff₀ hlog_den_pos]
    nlinarith
  have hr_le : (r : ℝ) ≤ 6 * Real.logb 2 ((d : ℝ) / ε) := by linarith
  have h13 := (phaseEst_eq12_and_corrected_eq13 hd hδ hδ_le hε (by linarith)).2.2.2
  have hfactor : 24 * Real.pi / δ + 1 ≤ 27 * Real.pi / δ := by
    have : 1 ≤ 3 * Real.pi / δ := (one_le_div hδ).mpr hδ_le
    linarith [show 24 * Real.pi / δ + 3 * Real.pi / δ = 27 * Real.pi / δ by ring]
  have hbase :
      2 * (d : ℝ) * (r : ℝ) * (24 * Real.pi / δ + 1) ≤
        2 * (d : ℝ) * (6 * Real.logb 2 ((d : ℝ) / ε)) * (27 * Real.pi / δ) := by
    calc
      2 * (d : ℝ) * (r : ℝ) * (24 * Real.pi / δ + 1)
        ≤ 2 * (d : ℝ) * (r : ℝ) * (27 * Real.pi / δ) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ ≤ 2 * (d : ℝ) * (6 * Real.logb 2 ((d : ℝ) / ε)) * (27 * Real.pi / δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hr_le (by positivity)
  have hconst :
      2 * (d : ℝ) * (6 * Real.logb 2 ((d : ℝ) / ε)) * (27 * Real.pi / δ) =
        324 * Real.pi * ((d : ℝ) / δ) * Real.logb 2 ((d : ℝ) / ε) := by ring
  linarith

/-- **Confirmed Erratum `e001` witness (Sec. III.B.2, p. 10 Eq. 13 of arXiv:0912.3823v1)**:
with `t = ⌈log₂(3π/δ)⌉ + 2` (p. 9 Eq. 12), dropping the ceiling in `2^t ≤ 12π/δ` fails at
`δ = π`, where `t = ⌈log₂ 3⌉ + 2 = 4`, so `2^t = 16 > 12 = 12π/π`. The tight valid upper bound
is `2^t < 24π/δ` (`phaseEst_eq12_and_corrected_eq13`). -/
public theorem eq13_printed_12pi_bound_fails :
    let δ := Real.pi
    let t := Nat.ceil (Real.logb 2 (3 * Real.pi / δ)) + 2
    t = 4 ∧ (2 : ℝ) ^ t = 16 ∧ 12 * Real.pi / δ = 12 ∧ (12 * Real.pi / δ < (2 : ℝ) ^ t) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h3 : 3 * Real.pi / Real.pi = 3 := by field_simp [hpi]
  have h12 : 12 * Real.pi / Real.pi = 12 := by field_simp [hpi]
  have hceil : Nat.ceil (Real.logb 2 3) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · norm_num
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · norm_num
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  refine ⟨?_, ?_, h12, ?_⟩
  · simp [h3, hceil]
  · simp [h3, hceil]; norm_num
  · simp [h3, hceil, h12]; norm_num

end

end QatlibQuantumMeasurement.Papers.SingleCopy09
