module

public import QatlibQuantumMeasurement.Concepts.MoorePenrose

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MotkaWillful21

open QatlibQuantumMeasurement.Concepts.MoorePenrose

variable {P D S : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Eq. (2.8) of the fixed edition. The pattern map `F` sends probes to data and
the probe map `R` sends probes to signal parameters. When both have full
column rank, the detector-first map `F R⁺` has pseudoinverse `R F⁺`. -/
theorem reverseOrder (F : P →ₗ[ℝ] D) (R : P →ₗ[ℝ] S) (hF : Function.Injective F)
    (hR : Function.Injective R) : pinv (F ∘ₗ pinv R) = R ∘ₗ pinv F :=
  pinv_comp_pinv_of_injective hF hR

/-- Eqs. (2.4) and (2.6) of the fixed edition. Under the full-rank condition the
detector-first estimate and the data-pattern estimate of the same data `f`
return the same signal parameters. -/
theorem detectorEqPattern (F : P →ₗ[ℝ] D) (R : P →ₗ[ℝ] S) (hF : Function.Injective F)
    (hR : Function.Injective R) (f : D) : pinv (F ∘ₗ pinv R) f = R (pinv F f) :=
  LinearMap.congr_fun (reverseOrder F R hF hR) f

/-- The regular-inverse case of Eq. (2.8). For bijective `F` and `R` with
ordinary inverses `Fi` and `Ri`, the pseudoinverse of `F Ri` is `R Fi`. -/
theorem reverseOrderBijective {Fi : D →ₗ[ℝ] P} {Ri : S →ₗ[ℝ] P}
    (F : P →ₗ[ℝ] D) (R : P →ₗ[ℝ] S) (hF : F ∘ₗ Fi = LinearMap.id)
    (hFi : Fi ∘ₗ F = LinearMap.id) (hR : R ∘ₗ Ri = LinearMap.id)
    (hRi : Ri ∘ₗ R = LinearMap.id) : pinv (F ∘ₗ Ri) = R ∘ₗ Fi := by
  have hFinj : Function.Injective F :=
    (show Function.LeftInverse Fi F from fun x => by
      have h := LinearMap.congr_fun hFi x
      simpa using h).injective
  have hRinj : Function.Injective R :=
    (show Function.LeftInverse Ri R from fun x => by
      have h := LinearMap.congr_fun hRi x
      simpa using h).injective
  rw [← pinv_eq_of_bijective hR hRi, ← pinv_eq_of_bijective hF hFi]
  exact reverseOrder F R hFinj hRinj

end QatlibQuantumMeasurement.Papers.MotkaWillful21
