module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MeasurementIsometry

/-! The deterministic least-squares bound for the actual matrix product
operator constraint, Eqs. (9)–(13). -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- The site tensors of an open-chain matrix product operator with the stated bonds. -/
abbrev MpoFactors (n d : ℕ) (r : Fin (n + 1) → ℕ) :=
  ∀ i : Fin n, Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ

/-- Contract the site tensors by summing over the sequence of bond indices. -/
@[expose] def mpoMatrix {n d : ℕ} {r : Fin (n + 1) → ℕ} (T : MpoFactors n d r) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun row col => ∑ k : (∀ j, Fin (r j)), ∏ i : Fin n, T i (row i) (col i) (k i.castSucc) (k i.succ)

/-- The paper's feasible set, including the unit boundary bonds and
Hermitian trace-one constraints of Eq. (10). -/
@[expose] def mpoFeasible (n d : ℕ) (r : Fin (n + 1) → ℕ) :
    Set (Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :=
  {X | r 0 = 1 ∧ r (Fin.last n) = 1 ∧ X.IsHermitian ∧ X.trace = 1 ∧
       ∃ T : MpoFactors n d r, mpoMatrix T = X}

/-- The global constrained MPO optimum satisfies the Frobenius inequality
with the exact dimension coefficient and the empirical residual. -/
theorem mpo_least_squares_direction {J : Type*} [Fintype J] {n d : ℕ}
    (r : Fin (n + 1) → ℕ) (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (y : J → ℝ)
    (hA : ∀ k, (A k).IsHermitian) (hD : UniformSecondMoment A)
    (truth estimate : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (ht : truth ∈ mpoFeasible n d r) (he : estimate ∈ mpoFeasible n d r)
    (hfit : IsMinOn (fitLoss A y) (mpoFeasible n d r) estimate) :
    (d : ℝ)^n / ((Fintype.card J : ℝ) * ((d : ℝ)^n + 1)) * frobeniusSq (estimate-truth) ≤
      2 * ∑ k, (y k - born (A k) truth) * born (A k) (estimate-truth) := by
  have h := least_squares_design_direction A y hA hD (mpoFeasible n d r) truth estimate ht hfit
    ht.2.2.1 he.2.2.1 ht.2.2.2.1 he.2.2.2.1
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

end QatlibQuantumMeasurement.Papers.MpoTomog24
