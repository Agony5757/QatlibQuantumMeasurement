module

import QatlibQuantumMeasurement.Papers.LocalPOVM23.Tetrahedron
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.LocalPOVM23

namespace LocalPOVM23Consumer

/-- At a quarter turn the first reported coordinate is the laboratory y
component, and the second is the negative laboratory x component. -/
theorem quarter_turn (x y z : ℝ) :
    scored (shape (1 / 2)) (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) x y z =
      (y, -x, z) := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    norm_num [Set.mem_Ico]
  rw [score_frame (shape_pos hr)]
  simp

/-- The same design at zero azimuth reproduces a pure input. -/
theorem pure_state :
    scored (shape (1 / 2)) 1 0 (3 / 5) 0 (4 / 5) = (3 / 5, 0, 4 / 5) := by
  exact zero_frame (by norm_num [Set.mem_Ico]) _ _ _

end LocalPOVM23Consumer
