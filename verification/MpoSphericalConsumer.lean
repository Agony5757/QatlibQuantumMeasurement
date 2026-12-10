module

import QatlibQuantumMeasurement.Papers.MpoTomog24.SphericalSampleTail

open QatlibQuantumMeasurement.Papers.MpoTomog24
open scoped Matrix.Norms.Frobenius ComplexOrder

set_option autoImplicit false

/-- A consumer can use the same finite spherical family in the existing
two-copy isometry and the new third-moment variance bound. -/
example {J : Type*} [Fintype J] [Nonempty J] {t : ℕ} (ht : 3 ≤ t)
    (P : J → Matrix (Fin 2) (Fin 2) ℂ) (hP : ∀ k, (P k).PosSemidef)
    (hDesign : UniformTensorMoments t P) (X R : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (htr : X.trace = 0) (hnorm : ‖X‖ = 1)
    (hR : R.PosSemidef) (hRtr : R.trace = 1) :
    UniformSecondMoment (sphericalEffect P) ∧
      1/3 ≤ ∑ k, born (sphericalEffect P k) R * (2 * born (P k) X)^2 := by
  refine ⟨sphericalEffect_uniformSecondMoment (by omega) P hDesign, ?_⟩
  simpa only [born_sphericalEffect, Fintype.card_fin, Nat.cast_ofNat] using
    (spherical_born_second_moment_bounds ht (by simp) P (fun k => (hP k).1)
      hDesign X R hX htr hnorm hR hRtr).1
