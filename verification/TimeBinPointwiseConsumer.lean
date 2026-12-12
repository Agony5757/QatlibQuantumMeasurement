module

import QatlibQuantumMeasurement.Papers.TimeBin20.PointwiseDensity
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.TimeBin20
open scoped ComplexOrder

/-- Two complex samples of a propagated pulse yield an ideal positive density of trace six. -/
private theorem sampled_density :
    let M := detectionDensity (fun x => (x : ℂ) + Complex.I) 2 1
    M.PosSemidef ∧ M.rank ≤ 1 ∧ M.trace = 6 := by
  have hweight : detectorWeight (fun x => (x : ℂ) + Complex.I) 2 1 = 6 := by
    norm_num [detectorWeight, Complex.normSq_apply]
  simpa [hweight] using pointwise_density (fun x => (x : ℂ) + Complex.I) 2 1

/-- At the same detector outcome, Eq. (13) gives a normalized ket. -/
private theorem sampled_normalized_ket :
    ∑ i, Complex.normSq (detectorKet (fun x => (x : ℂ) + Complex.I) 2 1 i) = 1 := by
  apply detectorKet_normSq
  norm_num [detectorWeight, Complex.normSq_apply]
