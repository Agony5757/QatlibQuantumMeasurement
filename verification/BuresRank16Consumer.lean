module

import QatlibQuantumMeasurement.Papers.BuresRank16.MainResults.RankChange

set_option autoImplicit false
set_option warningAsError true

open QatlibQuantumMeasurement.Papers.BuresRank16.MainResults

open Filter
open scoped Topology

-- c005. The two distinct endpoint values concern a point and a limit.
example : spectralQFI 0 ≠ (4 : ℝ) ∧
    Tendsto (fun t : ℝ => 4 * buresQuotient t) (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) := by
  refine ⟨?_, rank_change_endpoint.2⟩
  rw [rank_change_endpoint.1]
  norm_num

-- c014. Recover the reported squared fidelity from the root convention.
example (s t : ℝ) : sourceFidelity s t =
    (|Real.sin s * Real.sin t| + |Real.cos s * Real.cos t|) ^ 2 := by
  rw [sourceFidelity, purity_root_fidelity]

-- c015. The unscaled quotient has a different limit.
example : Tendsto buresQuotient (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun t : ℝ => 4 * buresQuotient t) (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) :=
  ⟨bures_quotient_tendsto, four_bures_quotient_tendsto⟩

-- c016 and c005. Use only the proved rank direction and the endpoint exclusion.
example {t : ℝ} (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    (purityDensity t).rank = 2 ∧ (purityDensity 0).rank = 1 ∧
      ¬ 0 < populations 0 0 + populations 0 0 :=
  ⟨purity_density_rank_two hs hc, purity_density_zero_rank, zero_population_pair_is_excluded⟩

-- s001. The witness also meets the information conclusion for arbitrary SLDs.
example : IsSLD 0 0 ∧ sldInformation 0 0 = 0 ∧ sldInformation 0 0 = spectralQFI 0 :=
  ⟨zero_is_sld, zero_sld_information, (sld_information_zero zero_is_sld).trans spectral_qfi_zero.symm⟩

-- Public name checks complement the ordinary use cases above.
#check bures_distance_squared_zero
#check bures_quotient_half_angle
#check bures_quotient_tendsto
#check four_bures_quotient_tendsto
#check populations_isProbVector
#check purity_density_deriv_zero
#check purity_density_eventually_rank_two
#check purity_density_hasDerivAt_zero
#check purity_density_isDensity
#check purity_density_rank_two
#check purity_density_zero_rank
#check purity_root_fidelity
#check rank_change_endpoint
#check root_fidelity_zero
#check sld_information_zero
#check spectral_qfi_zero
#check sqrt_source_fidelity
#check zero_is_sld
#check zero_population_pair_is_excluded
#check zero_sld_information
