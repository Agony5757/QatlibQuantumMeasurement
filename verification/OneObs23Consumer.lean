module

import QatlibQuantumMeasurement.Papers.OneObs23.FisherAverage

open QatlibQuantumMeasurement.Papers.OneObs23
open scoped Real

/-- The half-strength coupling has strictly higher average error. -/
example : average π < average (π / 2) :=
  strict_decrease ⟨Real.pi_div_two_pos, (half_lt_self Real.pi_pos).le⟩
    ⟨Real.pi_pos, le_rfl⟩ (half_lt_self Real.pi_pos)

/-- Saturation in the physical interval identifies the optimal interaction. -/
example {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) (h : average θ = 2 / 3) : θ = π :=
  (minimum hθ).2.mp h
