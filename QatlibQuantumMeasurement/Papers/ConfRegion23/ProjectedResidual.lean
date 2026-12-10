module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ConfRegion23

/-- Deterministic reduction behind the measurement norm of Eq. (6): composing the
forward map with the left inverse turns the reconstruction error of `ρ` from the
measurement `f` into the same error measured on `M ρ`. No surjectivity of `M`, nor any
squareness, is required. -/
theorem projected_reconstruction_error
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (M : V →ₗ[ℝ] W) (L : W →ₗ[ℝ] V) (hleft : Function.LeftInverse L M)
    (ρ : V) (f : W) :
    M (ρ - L f) = (M.comp L) (M ρ - f) := by
  change M (ρ - L f) = M (L (M ρ - f))
  rw [map_sub L, hleft ρ]

end QatlibQuantumMeasurement.Papers.ConfRegion23
