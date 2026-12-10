module

import QatlibQuantumMeasurement.Papers.ConfRegion23.ProjectedResidual
import QatlibQuantumMeasurement.Papers.LinRegTomog13.Gram

open QatlibQuantumMeasurement.Papers.ConfRegion23
open QatlibQuantumMeasurement.Papers.LinRegTomog13
open scoped Matrix

/-- Any scalar test of the projected residual gives the same result in data coordinates. -/
example {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (M : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] V) (hleft : Function.LeftInverse L M)
    (ρ : V) (f : W) (score : W → ℝ) :
    score (M (ρ - L f)) = score ((M.comp L) (M ρ - f)) :=
  congrArg score (projected_reconstruction_error M L hleft ρ f)

/-- The diagonal entries of the propagated unit noise equal those of the inverse Gram matrix. -/
example {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (X : Matrix M K ℝ) (h : IsUnit (X.transpose * X).det) (i : K) :
    let B : Matrix K M ℝ := (X.transpose * X)⁻¹ * X.transpose
    (B * B.transpose) i i = ((X.transpose * X)⁻¹) i i :=
  congrArg (fun C : Matrix K K ℝ => C i i) (least_squares_covariance_shape X h)
