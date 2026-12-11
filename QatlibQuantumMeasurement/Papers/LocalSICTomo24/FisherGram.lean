module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {M ι : Type*} [Fintype M]

/-- Finite Fisher information entry from Eq. (11).

`P m` is the probability of outcome `m`, and `score m α` is the value of
`∂ log P(m) / ∂ θ_α` at the fixed parameter point. The definition is purely
algebraic: no differentiability or support condition on `P` is built in. -/
noncomputable def fisherEntry (P : M → ℝ) (score : M → ι → ℝ) (α β : ι) : ℝ :=
  ∑ m, P m * score m α * score m β

/-- Eq. (11) is symmetric in the two parameter indices. -/
theorem fisherEntry_symm (P : M → ℝ) (score : M → ι → ℝ) (α β : ι) :
    fisherEntry P score α β = fisherEntry P score β α := by
  unfold fisherEntry
  apply Finset.sum_congr rfl
  intro m _
  ring

variable [Fintype ι]

/-- The Fisher quadratic form written as a sum of weighted squares of the
score projections `∑ α, score m α * x α`. -/
noncomputable def fisherQuadratic (P : M → ℝ) (score : M → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ m, P m * (∑ α, score m α * x α) ^ 2

/-- Each term of the weighted-square representation is nonnegative when the
corresponding probability is nonnegative. -/
theorem fisherQuadratic_nonneg (P : M → ℝ) (score : M → ι → ℝ)
    (hP : ∀ m, 0 ≤ P m) (x : ι → ℝ) :
    0 ≤ fisherQuadratic P score x := by
  unfold fisherQuadratic
  exact Finset.sum_nonneg fun m _ => mul_nonneg (hP m) (sq_nonneg _)

/-- The quadratic form of the finite Fisher matrix is the weighted sum of
squared score projections. This identity is the algebraic source of positive
semidefiniteness; the Fisher information is evaluated at the fixed parameter point. -/
theorem fisherEntry_quadratic_eq (P : M → ℝ) (score : M → ι → ℝ) (x : ι → ℝ) :
    (∑ α, ∑ β, x α * fisherEntry P score α β * x β)
      = fisherQuadratic P score x := by
  classical
  unfold fisherQuadratic
  calc
    (∑ α, ∑ β, x α * fisherEntry P score α β * x β)
        = ∑ α, ∑ β, ∑ m, (x α * score m α) * P m * (score m β * x β) := by
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro β _
          rw [fisherEntry]
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          ring
    _ = ∑ α, ∑ m, ∑ β, (x α * score m α) * P m * (score m β * x β) := by
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
    _ = ∑ m, ∑ α, ∑ β, (x α * score m α) * P m * (score m β * x β) := by
          exact Finset.sum_comm
    _ = ∑ m, P m * (∑ α, score m α * x α) ^ 2 := by
          apply Finset.sum_congr rfl
          intro m _
          rw [sq, Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro β _
          ring

/-- The finite Fisher matrix is positive semidefinite on real parameter
vectors when all probabilities are nonnegative. -/
theorem fisherEntry_quadratic_nonneg (P : M → ℝ) (score : M → ι → ℝ)
    (hP : ∀ m, 0 ≤ P m) (x : ι → ℝ) :
    0 ≤ ∑ α, ∑ β, x α * fisherEntry P score α β * x β := by
  rw [fisherEntry_quadratic_eq]
  exact fisherQuadratic_nonneg P score hP x

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
