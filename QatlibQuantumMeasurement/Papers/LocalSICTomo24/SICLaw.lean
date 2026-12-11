module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.BornNormalize

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The chain mass of the local SIC sampler for one MPDO site list, read as a
real weight on outcome words. -/
noncomputable def chainWeight (C : List (K → Bool → Matrix I I ℂ)) :
    (Fin (C.map mpdoTensor).length → Fin 4) → ℝ :=
  fun w => chainMass 1 (C.map mpdoTensor) w

/-- The local SIC chain weights sum to one whenever the total density trace is
nonzero.  This is the normalization used by the sampling procedure of the
paper (lines 337-371): the word mass is divided by the total prefix mass. -/
theorem chainWeight_sum_eq_one (C : List (K → Bool → Matrix I I ℂ))
    (hn : (densityOperator (C.map mpdoTensor)).trace.re ≠ 0) :
    (∑ w : Fin (C.map mpdoTensor).length → Fin 4, chainWeight C w) = 1 := by
  have hp : prefixMass 1 (C.map mpdoTensor) ≠ 0 := by
    rw [prefixMass_eq_densityTrace]
    exact hn
  calc
    (∑ w : Fin (C.map mpdoTensor).length → Fin 4, chainWeight C w)
        = ∑ w : Fin (C.map mpdoTensor).length → Fin 4,
            wordMass 1 (C.map mpdoTensor) w / prefixMass 1 (C.map mpdoTensor) := by
          refine Finset.sum_congr rfl ?_
          intro w _
          exact chainMass_eq_joint 1 (C.map mpdoTensor) w hp
            (mpdo_wordMass_nonneg C)
    _ = 1 := sum_normalized_wordMass 1 (C.map mpdoTensor) hp

/-- Each chain weight is nonnegative when the total density trace is strictly
positive.  Strict positivity, not mere nonvanishing, is required because the
weights are word masses divided by the prefix mass. -/
theorem chainWeight_nonneg (C : List (K → Bool → Matrix I I ℂ))
    (hpos : 0 < (densityOperator (C.map mpdoTensor)).trace.re)
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    0 ≤ chainWeight C w := by
  have hpre : 0 < prefixMass 1 (C.map mpdoTensor) := by
    rw [prefixMass_eq_densityTrace]
    exact hpos
  have hp : prefixMass 1 (C.map mpdoTensor) ≠ 0 := hpre.ne'
  rw [chainWeight,
    chainMass_eq_joint 1 (C.map mpdoTensor) w hp (mpdo_wordMass_nonneg C)]
  exact div_nonneg (mpdo_wordMass_nonneg C w) hpre.le

open ProbabilityTheory

/-- Point-mass (singleton) packaging of the normalized chain law as a `PMF`:
each outcome word carries its normalized chain mass. -/
noncomputable def chainPMF (C : List (K → Bool → Matrix I I ℂ))
    (hpos : 0 < (densityOperator (C.map mpdoTensor)).trace.re) :
    PMF (Fin (C.map mpdoTensor).length → Fin 4) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (chainWeight C w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => chainWeight_nonneg C hpos w),
      chainWeight_sum_eq_one C hpos.ne', ENNReal.ofReal_one])

/-- The PMF assigns each outcome word its normalized product SIC probability. -/
theorem chainPMF_apply (C : List (K → Bool → Matrix I I ℂ))
    (hpos : 0 < (densityOperator (C.map mpdoTensor)).trace.re)
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    (chainPMF C hpos w).toReal = chainWeight C w := by
  rw [chainPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (chainWeight_nonneg C hpos w)]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
