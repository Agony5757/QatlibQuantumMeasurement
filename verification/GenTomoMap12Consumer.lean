module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.GenTomoMap12.GeneralizedTomogram
import QatlibQuantumMeasurement.Papers.GenTomoMap12.ThickAndStarTomography

open QatlibQuantumMeasurement.Papers.GenTomoMap12

/-! Ordinary consumer exercising the compiled public API of `GenTomoMap12` across
`GeneralizedTomogram` and `ThickAndStarTomography`. -/

example := @starProduct_algebra_eq34_36

example {n : ℕ} (q p : Fin n → ℝ) :
    (bertrandJacobian q p).det = ∏ j : Fin n, q j :=
  (bertrandMap_bijection_and_jacobian_eq43_44 q p).2.1

example (N : ℕ) : IsSymplectic (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
  (isp_symplectic_and_orbit_fourier_sec5 (N := N)).2.1

example (σ : ℝ) (hσ : 0 < σ) : ∫ z : ℝ, gaussWindow σ z = 1 :=
  (gaussian_window_and_coherent_tomogram_eq60_66.1 σ hσ).2.1

example := thick_quadratic_and_symplectic_inversion_eq59_72_77
example := thick_radon_vs_symplectic_separation_sec7
example := erratum_e001_eq70_72_73_extra_2pi
example := erratum_e002_eq36_fA_fA
