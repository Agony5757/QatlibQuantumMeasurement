module

import QatlibQuantumMeasurement.Papers.BifurcTomog14.PhysicalImposition

open scoped InnerProductSpace
open QatlibQuantumMeasurement.Papers.BifurcTomog14

private noncomputable def eigenbasis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private noncomputable def generator : EuclideanSpace ℂ (Fin 2) := eigenbasis 0

private noncomputable def input : EuclideanSpace ℂ (Fin 2) := Complex.I • eigenbasis 1

/-- In the coordinate where the input vanishes, Eq. (19) inserts the
generator modulus with phase one. -/
private theorem fills_zero_coordinate :
    ⟪eigenbasis 0, physicalImposition eigenbasis generator input⟫_ℂ = 1 := by
  have horth : ⟪eigenbasis 0, eigenbasis 1⟫_ℂ = 0 :=
    eigenbasis.inner_eq_zero (by decide)
  have hdiag : ⟪eigenbasis 0, eigenbasis 0⟫_ℂ = 1 :=
    (orthonormal_iff_ite.mp eigenbasis.orthonormal 0 0).trans (by simp)
  rw [imposition_coordinate, generator, input, inner_smul_right, horth, hdiag]
  simp [impositionPhase]

/-- The generator-centered Bures estimate applies across orthogonal input
and generator rays, including the zero phase convention. -/
private theorem orthogonal_ray_bound :
    buresDistance (physicalImposition eigenbasis generator input) generator ≤
      2 * buresDistance input generator := by
  apply imposition_bures_bound eigenbasis generator input
  · exact eigenbasis.norm_eq_one 0
  · rw [input, norm_smul, Complex.norm_I, eigenbasis.norm_eq_one, one_mul]
