module

public import QatlibQuantumMeasurement.Papers.PhysSector16.FilterWitness
public import QatlibQuantumMeasurement.Papers.Sugiyama13.CountConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.PhysSector16

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {d J Ω : Type*} [Fintype d] [Fintype J] [DecidableEq J]
  [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Index repeated outcomes of the same POVM, represented as a single setting. -/
abbrev Shots (N : ℕ) := Sugiyama13.Trial (fun _ : Unit => N)

/-- The observed linear filter (A2) from categorical shot frequencies. -/
noncomputable def sampleFilter (N : ℕ) (records : Shots N → J) (y : J → ℝ) : ℝ :=
  ∑ j, y j * Sugiyama13.outcomeFrequency (M := fun _ : Unit => J) (fun _ => N) records () j

omit [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
private theorem weight_range (y : J → ℝ) (j : J) :
    y j ∈ Set.Icc (-Real.sqrt (∑ k, y k ^ 2)) (Real.sqrt (∑ k, y k ^ 2)) := by
  have hq : 0 ≤ ∑ k, y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (y k)
  have hj : y j ^ 2 ≤ ∑ k, y k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
  have habs : |y j| ≤ Real.sqrt (∑ k, y k ^ 2) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [sq_abs, Real.sq_sqrt hq]
  exact abs_le.mp habs

/-- At every positive sample size the statistic (A2) is unbiased for
the expectation of (A1), as soon as each shot has the specified Born marginal. -/
theorem sampleFilter_expectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ) (y : J → ℝ)
    (N : ℕ) (hN : N ≠ 0) (Y : Shots N → Ω → J)
    (hMeas : ∀ t, Measurable (Y t))
    (hBorn : ∀ t j, μ.real {ω | Y t ω = j} = born ρ effects j) :
    (∫ ω, sampleFilter N (fun t => Y t ω) y ∂μ) = (ρ * filterOperator effects y).trace.re := by
  let g (j : J) := y j / (N : ℝ)
  have hg : Measurable g := measurable_of_finite _
  have hInt (t : Shots N) : Integrable (fun ω => g (Y t ω)) μ := by
    refine ⟨(hg.comp (hMeas t)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := Real.sqrt (∑ k, y k ^ 2) / (N : ℝ)) ?_⟩
    refine ae_of_all μ fun ω => ?_
    change ‖y (Y t ω) / (N : ℝ)‖ ≤ Real.sqrt (∑ k, y k ^ 2) / (N : ℝ)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
    exact div_le_div_of_nonneg_right (abs_le.mpr (weight_range y (Y t ω))) (Nat.cast_nonneg N)
  have hMean (t : Shots N) : (∫ ω, g (Y t ω) ∂μ) = ∑ j, born ρ effects j * g j := by
    have hMap := (integrable_map_measure hg.aestronglyMeasurable (hMeas t).aemeasurable).2 (hInt t)
    rw [← integral_map (hMeas t).aemeasurable hg.aestronglyMeasurable, integral_fintype hMap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_measureReal_apply (hMeas t) (measurableSet_singleton j)]
    exact congrArg (· * g j) (hBorn t j)
  have hScore (ω : Ω) : sampleFilter N (fun t => Y t ω) y = ∑ t, g (Y t ω) := by
    simpa [sampleFilter, g] using Sugiyama13.weighted_frequency_eq_trial_sum
      (M := fun _ : Unit => J) (fun _ => N) (fun t => Y t ω) (fun _ => y)
  simp_rw [hScore]
  rw [integral_finsetSum Finset.univ (fun t _ => hInt t), filter_expectation]
  have hCard : Fintype.card (Shots N) = N := by
    rw [Fintype.card_sigma]
    simp
  simp only [hMean, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Finset.mul_sum, g]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [Nat.cast_ne_zero.mpr hN]

/-- Equation (A4) for independent copies measured with the same finite POVM.
The individual recorded outcomes are independent. The frequencies themselves
are computed from those outcomes through (A2). -/
theorem sampleFilter_concentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Matrix d d ℂ) (effects : J → Matrix d d ℂ) (y : J → ℝ)
    (N : ℕ) (hN : N ≠ 0) (hWeights : 0 < ∑ j, y j ^ 2)
    (Y : Shots N → Ω → J) (hMeas : ∀ t, Measurable (Y t)) (hIndep : iIndepFun Y μ)
    (hBorn : ∀ t j, μ.real {ω | Y t ω = j} = born ρ effects j)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |sampleFilter N (fun t => Y t ω) y -
        (ρ * filterOperator effects y).trace.re|} ≤
      2 * Real.exp (-(N : ℝ) * δ ^ 2 / (2 * ∑ j, y j ^ 2)) := by
  let q := ∑ j, y j ^ 2
  let s := Real.sqrt q
  let c : ℝ≥0 := ∑ t : Shots N, Sugiyama13.trialProxy
    (fun _ : Unit => N) (fun _ => -s) (fun _ => s) t
  let X (ω : Ω) := sampleFilter N (fun t => Y t ω) y - (ρ * filterOperator effects y).trace.re
  have hSub : HasSubgaussianMGF X c μ := by
    have h := Sugiyama13.centeredFrequencyScore_subgaussian (M := fun _ : Unit => J)
      μ (fun _ => N) (fun _ => hN) Y hMeas hIndep (fun _ => born ρ effects) (fun _ => y)
      hBorn (fun _ => -s) (fun _ => s) (fun _ j => weight_range y j)
    convert h using 1
    funext ω
    simp [X, sampleFilter, Sugiyama13.centeredFrequencyScore, mul_sub,
      Finset.sum_sub_distrib, filter_expectation]
  have hWidth : (s - -s) ^ 2 = 4 * q := by
    have hs : s ^ 2 = q := Real.sq_sqrt hWeights.le
    calc
      _ = 4 * s ^ 2 := by ring
      _ = _ := by rw [hs]
  have hProxy : (c : ℝ) = q / N := by
    unfold c
    rw [Sugiyama13.sum_trialProxy _ (fun _ => hN)]
    simp only [Finset.univ_unique, Finset.sum_singleton, hWidth]
    ring
  have hExp : Real.exp (-δ ^ 2 / (2 * (c : ℝ))) =
      Real.exp (-(N : ℝ) * δ ^ 2 / (2 * q)) := by
    rw [hProxy]
    congr 1
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hN', ne_of_gt hWeights]
  have hPlus : μ.real {ω | δ ≤ X ω} ≤ Real.exp (-(N : ℝ) * δ ^ 2 / (2 * q)) :=
    (hSub.measure_ge_le hδ).trans_eq hExp
  have hMinus : μ.real {ω | δ ≤ -X ω} ≤ Real.exp (-(N : ℝ) * δ ^ 2 / (2 * q)) :=
    (hSub.neg.measure_ge_le hδ).trans_eq hExp
  have hEvent : {ω | δ ≤ |X ω|} = {ω | δ ≤ X ω} ∪ {ω | δ ≤ -X ω} := by
    ext ω
    change δ ≤ |X ω| ↔ δ ≤ X ω ∨ δ ≤ -X ω
    rw [abs_eq_max_neg, le_max_iff]
  change μ.real {ω | δ ≤ |X ω|} ≤ _
  rw [hEvent]
  have hUnion := (measureReal_union_le (μ := μ) {ω | δ ≤ X ω} {ω | δ ≤ -X ω}).trans
    (add_le_add hPlus hMinus)
  simpa only [two_mul, q] using hUnion

/-- The shot budget of Eq. (A5) makes the Hoeffding bound at most α. -/
theorem sampleBudget_sufficient (N : ℕ) (q δ α : ℝ) (hq : 0 < q) (hδ : 0 < δ) (hα : 0 < α)
    (hBudget : -(2 * Real.log (α / 2)) * q / δ ^ 2 ≤ (N : ℝ)) :
    2 * Real.exp (-(N : ℝ) * δ ^ 2 / (2 * q)) ≤ α := by
  have hBudget' := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hBudget
  have hExp : -(N : ℝ) * δ ^ 2 / (2 * q) ≤ Real.log (α / 2) := by
    apply (div_le_iff₀ (mul_pos zero_lt_two hq)).mpr
    linarith
  calc
    _ ≤ 2 * Real.exp (Real.log (α / 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) zero_le_two
    _ = α := by rw [Real.exp_log (half_pos hα)]; ring

end QatlibQuantumMeasurement.Papers.PhysSector16
