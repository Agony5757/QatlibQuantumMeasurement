module

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DirectErr16.DirectFisher

/-! A half-overlap DST measurement on the maximally mixed qubit. -/

open QatlibQuantumMeasurement.Papers.DirectErr16

private noncomputable def measured : Fin 3 → ℝ :=
  measuredCoordinates (Real.sqrt (3 / 4)) (1 / 2) (1 / 2) 0 0

private theorem measured_balanced : measured = ![1 / 2, 1 / 2, 1 / 2] := by
  rw [measured, measuredCoordinates_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

example :
    Matrix.trace (metric (1 / 2) *
      (fisher (1 / 2) (measured 0) (measured 1) (measured 2))⁻¹) = 11 / 6 := by
  rw [measured_balanced]
  have h := fisher_trace_eq (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    (by norm_num [Regular, settingMass]) (by norm_num)
  norm_num [settingMass] at h
  simpa using h
