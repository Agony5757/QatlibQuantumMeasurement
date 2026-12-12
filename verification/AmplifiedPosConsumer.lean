module

import QatlibQuantumMeasurement.Papers.AmplifiedPos18.MeasuredVariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open QatlibQuantumMeasurement.Papers.AmplifiedPos18

namespace AmplifiedPosConsumer

private theorem logFour_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

/-- A unit-duration run with fourfold variance gain and 50% heterodyne
efficiency has referred variance 5/4 in the source's zero-occupation model. -/
theorem fourfoldGainVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y noise : Ω → ℝ)
    (hY : MemLp Y 2 μ) (hNoise : MemLp noise 2 μ) (hIndependent : IndepFun Y noise μ)
    (hAmplified : Var[Y; μ] = amplifiedVariance (2 * Real.log 4) (Real.log 4) 0 (1 / 2) 1)
    (hDetector : Var[noise; μ] = heterodyneNoise (1 / 2)) :
    Var[estimateFromRecord (2 * Real.log 4) (Real.log 4) 1 Y noise; μ] = 5 / 4 := by
  have hGain : Real.log 4 < 2 * Real.log 4 := by linarith [logFour_pos]
  have hDiff : 2 * Real.log 4 - Real.log 4 = Real.log 4 := by ring
  have hExp : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [estimateFromRecord_variance_eq μ _ _ 0 (1 / 2) 1 Y noise hY hNoise hIndependent
    hAmplified hDetector (ne_of_gt hGain), hDiff, mul_one, hExp]
  norm_num
  field_simp [ne_of_gt logFour_pos]
  ring

/-- The same detector with no squeezing time refers variance 2 to the input. -/
theorem noDelayVariance :
    estimateVariance (2 * Real.log 4) (Real.log 4) 0 (1 / 2) 0 = 2 := by
  rw [estimateVariance_at_zero _ _ _ _ (by norm_num)]
  norm_num

/-- At the oscillation threshold the time-dependent term is exactly linear. -/
theorem thresholdVariance :
    estimateVariance (Real.log 4) (Real.log 4) 0 (1 / 2) 1 = 2 + Real.log 4 / 2 := by
  rw [estimateVariance_at_threshold _ _ _ _ (by norm_num)]
  norm_num [thermalDiffusion]

end AmplifiedPosConsumer
