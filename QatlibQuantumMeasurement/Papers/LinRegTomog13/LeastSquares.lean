module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped Matrix

/-! # The deterministic error of the least-squares estimate

The normal-equation solution in Eq. (5) of
[Qi et al.](https://arxiv.org/abs/1304.6827v2) propagates the empirical residual
through the inverse Gram matrix followed by the transposed design.
-/

namespace QatlibQuantumMeasurement.Papers.LinRegTomog13

/-- The solution specified by the normal equations for an informationally complete
design, before projecting the estimate onto the set of density operators. -/
noncomputable def leastSquares {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (X : Matrix M K ℝ) (y : M → ℝ) : K → ℝ :=
  ((X.transpose * X)⁻¹ * X.transpose) *ᵥ y

/-- If the design Gram matrix is invertible and the data satisfy the regression
model, the estimation error is the normal-equation solution applied to the noise. -/
theorem leastSquares_eq_add_error {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (X : Matrix M K ℝ) (hGram : IsUnit (X.transpose * X).det) (θ : K → ℝ)
    (y e : M → ℝ) (hy : y = X *ᵥ θ + e) :
    leastSquares X y = θ + leastSquares X e := by
  rw [leastSquares, leastSquares, hy, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGram, Matrix.one_mulVec]

end QatlibQuantumMeasurement.Papers.LinRegTomog13
