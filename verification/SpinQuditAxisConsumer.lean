module

import QatlibQuantumMeasurement.Papers.SpinQudit20.AxisLowerBound

open QatlibQuantumMeasurement.Papers.SpinQudit20

/-- A spin-half degree-one decoder cannot satisfy Eq. (11) using two axes. -/
private theorem no_two_axis_decoder
    (decoder : Matrix (PolarizationOrder 1) (Fin 2) ℂ)
    (rotation : Matrix (Fin 2) (PolarizationOrder 1) ℂ) :
    ¬ (∀ m n, ∑ v, decoder m v * star (rotation v n) = if m = n then 1 else 0) := by
  intro hdecode
  have h := axes_ge_of_recovery (d := 2) (by decide) decoder rotation hdecode
  simp at h

/-- Even for Hermitian coefficients, two real directional moments cannot
determine the three real coordinates of the spin-half degree-one sector. -/
private theorem no_two_axis_readout
    (readout : HermitianCoordinates 1 →ₗ[ℝ] (Fin 2 → ℝ)) :
    ¬ Function.Injective readout := by
  intro hreadout
  have h := axes_ge_of_real_readout (d := 2) (by decide) readout hreadout
  simp at h
