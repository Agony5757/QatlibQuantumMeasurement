module

import QatlibQuantumMeasurement.Papers.PetzMatrix17.LocalReconstruction

open scoped Matrix Kronecker
open QatlibQuantumMeasurement.Papers.PetzMatrix17

private def keepCorner : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ where
  toFun X := Matrix.of fun _ _ => X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def corner : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def restoreCorner : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := X 0 0 • corner
  map_add' X Y := by
    change (X 0 0 + Y 0 0) • corner = X 0 0 • corner + Y 0 0 • corner
    exact add_smul _ _ _
  map_smul' t X := by
    change (t * X 0 0) • corner = t • (X 0 0 • corner)
    exact mul_smul _ _ _

private theorem restore_kept_corner : restoreCorner (keepCorner corner) = corner := by
  change (1 : ℂ) • corner = corner
  exact one_smul _ _

/-- Both local maps compress their inputs to a one-dimensional space. On
the corner product, their concrete recovery maps certify preservation of
the coefficient rank, even though neither forward map is injective. -/
private example : (coefficientMatrix (localAction keepCorner keepCorner (corner ⊗ₖ corner))).rank =
    (coefficientMatrix (corner ⊗ₖ corner)).rank := by
  apply (coefficientRank_eq_iff_localRecovery keepCorner keepCorner (corner ⊗ₖ corner)).mpr
  refine ⟨restoreCorner, restoreCorner, ?_⟩
  rw [localAction_kronecker, localAction_kronecker, restore_kept_corner]

private example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    (hr : (coefficientMatrix (localAction keepCorner keepCorner ρ)).rank =
      (coefficientMatrix ρ).rank)
    (hG : coefficientMatrix (localAction keepCorner keepCorner ρ) * G *
      coefficientMatrix (localAction keepCorner keepCorner ρ) =
      coefficientMatrix (localAction keepCorner keepCorner ρ)) :
    localAction (localFromMatrix (coefficientMatrix ρ * (localMatrix keepCorner)ᵀ * G))
      (localFromMatrix (G * localMatrix keepCorner * coefficientMatrix ρ)ᵀ)
      (localAction keepCorner keepCorner ρ) = ρ :=
  localRecovery_of_innerInverse keepCorner keepCorner ρ G hr hG
