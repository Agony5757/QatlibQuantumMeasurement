module

import QatlibQuantumMeasurement.Papers.KerrProbe22.Reflection

open QatlibQuantumMeasurement.Papers.KerrProbe22

/-- The finite calibration of Eq. (8) gives a unique population for any
two-level readout with distinct calibrated endpoints. -/
example (κex κtot : ℝ) (δ : Fin 4 → Fin 4 → ℝ) (X : Fin 4 → Fin 4 → ℂ)
    (Y : Fin 4 → ℝ) (p q : ℝ) :
    let C := calibration κex κtot δ X Y
    response C X 0 1 1 ≠ response C X 0 1 0 →
    response C X 0 1 p = response C X 0 1 q → p = q := by
  intro C hc he
  exact (injective_iff C X 0 1).mpr hc he

/-- The distance from the left endpoint determines the magnitude of the population. -/
example (C X : Fin 4 → Fin 4 → ℂ) (p : ℝ) :
    ‖response C X 0 1 p - response C X 0 1 0‖ =
      |p| * ‖response C X 0 1 1 - response C X 0 1 0‖ := by
  simpa using distance C X 0 1 p 0
