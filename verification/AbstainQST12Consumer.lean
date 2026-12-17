module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.AbstainQST12.AbstentionEstimation
import QatlibQuantumMeasurement.Papers.AbstainQST12.ExactSU2Abstention
import QatlibQuantumMeasurement.Papers.AbstainQST12.AsymptoticAbstention
import QatlibQuantumMeasurement.Papers.AbstainQST12.ScalingRegimeAndErratum

open QatlibQuantumMeasurement.Papers.AbstainQST12
open Filter Topology

/-! Ordinary consumer exercising the compiled public API of `AbstainQST12` across
`AbstentionEstimation`, `ExactSU2Abstention`, `AsymptoticAbstention`, and
`ScalingRegimeAndErratum`. -/

example (N : ℕ) {r : ℝ} (hr0 : r ≠ 0) :
    ∑ k ∈ Finset.range (N / 2 + 1), blockProb N r k = 1 :=
  blockProb_sum_eq_one N hr0

example (N k : ℕ) (hk : 2 * k ≤ N) :
    (blockMult N k : ℝ) =
      (N.choose k : ℝ) * ((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1) :=
  blockMult_eq11 N k hk

example {R : ℝ} (hR : 1 < R) : StrictMono (fun M : ℕ => blockDelta M R) :=
  blockDelta_strictMono hR

example := @optimal_threshold_abstention_eq28_32
example := @su2_optimal_threshold_abstention
example := @binaryKL_nonneg_and_eq_zero_iff
example := @binaryKL_peak_and_gaussian_eq44
example := @stirling_blockProb_eq42
example := @tail_acceptance_ldp_eq48

example {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - (1 + blockDelta N (Rparam r)) / 2))
      atTop (nhds ((r + 1) / (2 * r))) :=
  fmax_asymptotic_eq50 hr0 hr1

example := @threshold_fidelity_asymptotic_eq49
example := @det_fidelity_asymptotic_eq19_45

example : HasDerivAt effectivePurity (1 / 3) 1 :=
  effective_copies_and_purity_p14.2.2.1

example : ∫ ξ in Set.Ioi (0 : ℝ), pXi 1 ξ = 1 :=
  (scaling_regime_distribution_and_Q_eq52_53 one_pos).2.2.2.2.2

example := @scaling_regime_delta_limit_eq54

example : ∫ ξ in Set.Ioi (0 : ℝ), DeltaXi 1 ξ * pXi 1 ξ = Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
  rw [(scaling_regime_fidelity_integral_eq56_57 one_pos).1 0 (le_refl 0)]
  exact (scaling_regime_fidelity_integral_eq56_57 one_pos).2.2.1

example := erratum_e001_p10_local_stern_gerlach
