module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Deterministic error of the linear-inverse estimator

The identities are the linear-algebraic step in Section III of
[de Gois and Kleinmann](https://arxiv.org/abs/2308.01851v3).
-/

namespace QatlibQuantumMeasurement.Papers.ConfidenceRegions

/-- A left inverse sends the empirical residual to the reconstruction error.
The measurement map may have more outcomes than state coordinates. -/
theorem leftInverse_residual {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (M : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] V) (hML : Function.LeftInverse L M)
    (ρ : V) (f : W) :
    L (M ρ - f) = ρ - L f := by
  rw [LinearMap.map_sub, hML ρ]

end QatlibQuantumMeasurement.Papers.ConfidenceRegions
