module

import QatlibQuantumMeasurement.Papers.HamProtocol21.FiniteQubitChannel
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.HamProtocol21.Transverse

namespace HamiltonShadowConsumer

/-- A nonzero evolution with both modes transmitted. The input is
the pure qubit with Bloch coordinates (3/5, 0, 4/5). -/
theorem half_quarter_turn_observed_state :
    finiteShadow (Real.pi / 4) (blochMatrix 1 (3 / 5) 0 (4 / 5)) =
      blochMatrix 1 (3 / 20) 0 (2 / 5) := by
  have hSin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    norm_num [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  have hCos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    norm_num [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  rw [finiteShadow_eq, offRate, diagRate, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hSin, hCos]
  norm_num

/-- At positive time π/2 the two opposite computational-basis states
have identical observed mean through this specific finite ensemble. -/
theorem quarter_turn_loses_population :
    finiteShadow (Real.pi / 2) (blochMatrix 1 0 0 1) =
      finiteShadow (Real.pi / 2) (blochMatrix 1 0 0 (-1)) := by
  simp [finiteShadow_eq, diagRate]

end HamiltonShadowConsumer
