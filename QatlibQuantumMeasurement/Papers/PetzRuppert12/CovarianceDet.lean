module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.GCongr

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.PetzRuppert12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The averaged quadratic-error matrix in Sec. 4 after equal averaged Bernoulli
variances have been reduced to a common scalar. -/
noncomputable def averageError (c : ℝ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  c • (T⁻¹ * (T⁻¹)ᵀ)

/-- The averaged quadratic-error determinant is the common variance power
divided by the square of the design determinant. -/
theorem det_averageError (c : ℝ) (T : Matrix ι ι ℝ) :
    (averageError c T).det = c ^ Fintype.card ι / T.det ^ 2 := by
  rw [averageError, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]

/-- At fixed nonnegative common variance, a larger absolute design determinant
gives a no larger averaged quadratic-error determinant. -/
theorem det_averageError_antitone (c : ℝ) (hc : 0 ≤ c) (T U : Matrix ι ι ℝ)
    (hT : T.det ≠ 0) (h : |T.det| ≤ |U.det|) :
    (averageError c U).det ≤ (averageError c T).det := by
  rw [det_averageError c U,
      det_averageError c T]
  apply div_le_div_of_nonneg_left (pow_nonneg hc _) (sq_pos_of_ne_zero hT)
  rw [← sq_abs T.det, ← sq_abs U.det]
  gcongr

end QatlibQuantumMeasurement.Papers.PetzRuppert12
