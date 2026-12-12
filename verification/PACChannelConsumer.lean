module

import QatlibQuantumMeasurement.Papers.PACChannel18.ProductAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open QatlibQuantumMeasurement.Papers.PACChannel18
open scoped BigOperators ENNReal

namespace PACChannelConsumer

private noncomputable def bitLaw (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : PMF Bool := by
  refine PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) ?_
  have hMass (b : Bool) : 0 ≤ if b then p else 1 - p := by
    cases b
    · simpa using sub_nonneg.mpr h₁
    · simpa using h₀
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hMass b)]
  have hSum : (∑ b : Bool, if b then p else 1 - p) = 1 := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    ring
  rw [hSum, ENNReal.ofReal_one]

private theorem bitLaw_mass (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (b : Bool) :
    mass (bitLaw p h₀ h₁) b = if b then p else 1 - p := by
  change (ENNReal.ofReal (if b then p else 1 - p)).toReal = _
  apply ENNReal.toReal_ofReal
  cases b
  · simpa using sub_nonneg.mpr h₁
  · simpa using h₀

private noncomputable def leftBits (i : Fin 2) : PMF Bool :=
  if i = 0 then bitLaw (1 / 4) (by norm_num) (by norm_num)
  else bitLaw (1 / 2) (by norm_num) (by norm_num)

private noncomputable def rightBits (_ : Fin 2) : PMF Bool :=
  bitLaw (3 / 4) (by norm_num) (by norm_num)

private noncomputable def leftProduct : PMF (Fin 2 → Bool) := independentProduct leftBits
private noncomputable def rightProduct : PMF (Fin 2 → Bool) := independentProduct rightBits

private theorem average_distance :
    (∑ i, totalVariation (leftBits i) (rightBits i)) = (Fintype.card (Fin 2) : ℝ) * (3 / 8) := by
  norm_num [Fin.sum_univ_two, leftBits, rightBits, totalVariation, Fintype.sum_bool, bitLaw_mass]

/-- The actual heterogeneous independent product assigns mass 1/8
to observing a success followed by a failure under the left law. -/
theorem observed_word_mass :
    mass leftProduct (fun i => decide (i = 0)) = 1 / 8 := by
  rw [leftProduct, independentProduct_mass]
  norm_num [Fin.prod_univ_two, leftBits, bitLaw_mass]

/-- The average marginal distance is 3/8, yielding the explicit
two-observation trace-distance lower bound. -/
theorem two_observations_separate :
    1 - Real.exp (-(9 / 64 : ℝ)) ≤ totalVariation leftProduct rightProduct := by
  have h := independentProduct_totalVariation_ge leftBits rightBits (3 / 8) average_distance
  have hExponent : -(↑(Fintype.card (Fin 2)) * (3 / 8 : ℝ) ^ 2) / 2 = -(9 / 64) := by
    norm_num
  rwa [hExponent] at h

/-- The same observations give a concrete binary likelihood comparison. -/
theorem two_observations_likelihood_error :
    likelihoodErrorLeft leftProduct rightProduct + likelihoodErrorRight leftProduct rightProduct ≤
      Real.exp (-(9 / 64 : ℝ)) := by
  rw [likelihood_pair_error_eq]
  linarith only [two_observations_separate]

end PACChannelConsumer
