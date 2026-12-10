module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.LinRegTomog13

/-- For an invertible Gram matrix, the product of the least-squares solution operator
and its transpose is the inverse Gram matrix. This gives the deterministic matrix
identity used in the analysis of the estimator covariance in arXiv:1304.6827v2. -/
theorem least_squares_covariance_shape
    {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (X : Matrix M K ℝ) (h : IsUnit (X.transpose * X).det) :
    let B : Matrix K M ℝ := (X.transpose * X)⁻¹ * X.transpose
    B * B.transpose = (X.transpose * X)⁻¹ := by
  dsimp only
  have hGt : (X.transpose * X).transpose = X.transpose * X := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hIt : ((X.transpose * X)⁻¹).transpose = (X.transpose * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGt]
  calc
    ((X.transpose * X)⁻¹ * X.transpose) *
        ((X.transpose * X)⁻¹ * X.transpose).transpose
        = ((X.transpose * X)⁻¹ * X.transpose) * (X * (X.transpose * X)⁻¹) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hIt]
    _ = ((X.transpose * X)⁻¹ * (X.transpose * X)) * (X.transpose * X)⁻¹ := by
            simp only [Matrix.mul_assoc]
    _ = (X.transpose * X)⁻¹ := by
            rw [Matrix.nonsing_inv_mul (X.transpose * X) h, one_mul]

end QatlibQuantumMeasurement.Papers.LinRegTomog13
