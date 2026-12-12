module

import QatlibQuantumMeasurement.Papers.Optomech14.PulsedReadout

open MeasureTheory Filter QatlibQuantumMeasurement.Papers.Optomech14

example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : readout 3 2 μ = readout 3 2 ν) : μ = ν :=
  readout_injective (by norm_num : (3 : ℝ) ≠ 0) 2 μ ν h

example : Tendsto (widthSq 3 2) atTop (nhds (1 / 2)) := by
  have h := width_limit (by norm_num : (3 : ℝ) ≠ 0) 2
  rwa [printed_gap.2, neg_neg] at h

example (p x : ℝ) :
    (p - 3 * x) ^ 2 / 9 + x ^ 2 = (x - position 3 2 0 p) ^ 2 / (2 * widthSq 3 2 0) +
      p ^ 2 / precision 3 2 0 := by
  have h := conditional_square 3 2 (le_refl 0) p x
  norm_num at h
  exact h
