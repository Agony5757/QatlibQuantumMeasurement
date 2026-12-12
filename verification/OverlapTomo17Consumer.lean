module

import QatlibQuantumMeasurement.Papers.OverlapTomo17.CoherentProbe
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.OverlapTomo17 MeasureTheory

/-- A half-efficient detector on a 3–4–5 splitter scans an arbitrary complex center. -/
example (Q : ℂ → ℝ) (c : ℂ) :
    (41 / 50) * noClick (1 / 2) (3 / 5) (4 / 5) Q (-(3 / 4 : ℝ) • c) =
      blur (9 / 41) Q c := by
  have h := scan_center (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (3 / 5 : ℝ) ≠ 0) (by norm_num : (4 / 5 : ℝ) ≠ 0) (by norm_num) Q c
  norm_num [kappa] at h ⊢
  exact h

example (Q : ℂ → ℝ) (hQ : Integrable Q) (c : ℂ) :
    Integrable (fun α : ℂ => Real.exp (-(9 / 41) * ‖α - c‖ ^ 2) * Q α) :=
  blur_integrable (by norm_num : (0 : ℝ) ≤ 9 / 41) hQ c
