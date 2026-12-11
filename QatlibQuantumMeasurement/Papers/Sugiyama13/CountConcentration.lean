module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.Counts
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {J : Type*} {M : J → Type*} [Fintype J] [∀ j, Fintype (M j)]
  [∀ j, DecidableEq (M j)] [∀ j, MeasurableSpace (M j)] [∀ j, MeasurableSingletonClass (M j)]
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integral_finite_score {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (μ : Measure Ω) [IsFiniteMeasure μ]
    (x : Ω → T) (hx : Measurable x) (g : T → ℝ) :
    (∫ ω, g (x ω) ∂μ) = ∑ a, μ.real {ω | x ω = a} * g a := by
  classical
  have hset (a : T) : MeasurableSet {ω | x ω = a} := hx (measurableSet_singleton a)
  let f (a : T) := {ω | x ω = a}.indicator (fun _ => g a)
  have heq : (fun ω => g (x ω)) = fun ω => ∑ a, f a ω := by
    funext ω
    rw [Finset.sum_eq_single (x ω)]
    · simp [f]
    · intro a _ ha
      simp [f, Ne.symm ha]
    · simp
  rw [heq, integral_finsetSum]
  · exact Finset.sum_congr rfl fun a _ => integral_indicator_const (g a) (hset a)
  · exact fun a _ => (integrable_const (g a)).indicator (hset a)

/-- The Hoeffding variance proxy of a single weighted trial, in the
normalization of the moment-generating function. -/
noncomputable def trialProxy (n : J → ℕ) (lo hi : J → ℝ) (t : Trial n) : ℝ≥0 :=
  (‖hi t.1 / n t.1 - lo t.1 / n t.1‖₊ / 2) ^ 2

/-- Repeating a setting `n j` times cancels one denominator in the sum of
squared trial widths, giving `c′α/4` from (A13). -/
theorem sum_trialProxy (n : J → ℕ) (hn : ∀ j, n j ≠ 0) (lo hi : J → ℝ) :
    ((∑ t : Trial n, trialProxy n lo hi t : ℝ≥0) : ℝ) =
      ∑ j, (hi j - lo j) ^ 2 / (4 * n j) := by
  rw [NNReal.coe_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [trialProxy, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n j : ℝ) * (‖hi j / n j - lo j / n j‖ / 2) ^ 2 = _
  rw [Real.norm_eq_abs, div_pow, sq_abs, ← sub_div]
  field_simp [Nat.cast_ne_zero.mpr (hn j)]
  ring

/-- Centered LLS score from the difference between empirical frequencies
and the true outcome probabilities, before substituting an inverse design. -/
noncomputable def centeredFrequencyScore (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (p B : (j : J) → M j → ℝ) : ℝ :=
  ∑ j, ∑ a, B j a * (outcomeFrequency n y j a - p j a)

/-- For independent categorical shots, the centered coordinate score has a
sub-Gaussian MGF obtained from the actual trial scores (A10). Each exact
setting probability is supplied as the corresponding one-shot marginal. -/
theorem centeredFrequencyScore_subgaussian (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) (Y : (t : Trial n) → Ω → M t.1)
    (hy : ∀ t, Measurable (Y t)) (hind : iIndepFun Y μ)
    (p B : (j : J) → M j → ℝ)
    (hp : ∀ t a, μ.real {ω | Y t ω = a} = p t.1 a)
    (lo hi : J → ℝ) (hb : ∀ j a, B j a ∈ Set.Icc (lo j) (hi j)) :
    HasSubgaussianMGF (fun ω => centeredFrequencyScore n (fun t => Y t ω) p B)
      (∑ t : Trial n, trialProxy n lo hi t) μ := by
  let score (t : Trial n) (ω : Ω) := B t.1 (Y t ω) / n t.1
  let centered (t : Trial n) (ω : Ω) := score t ω - ∫ ω', score t ω' ∂μ
  have hmean (t : Trial n) : (∫ ω, score t ω ∂μ) =
      ∑ a, p t.1 a * (B t.1 a / n t.1) := by
    exact (integral_finite_score μ (Y t) (hy t) (fun a => B t.1 a / n t.1)).trans
      (by simp only [hp])
  have hmeanSum : (∑ t : Trial n, ∫ ω, score t ω ∂μ) = ∑ j, ∑ a, B j a * p j a := by
    simp only [hmean]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ _ : Fin (n j), ∑ a, p j a * (B j a / n j)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [Nat.cast_ne_zero.mpr (hn j)]
  have hscore (t : Trial n) : Measurable (score t) :=
    (measurable_of_finite fun a => B t.1 a / n t.1).comp (hy t)
  have hcentered : iIndepFun centered μ :=
    hind.comp (fun t a => B t.1 a / n t.1 - ∫ ω', score t ω' ∂μ)
      (fun _ => measurable_of_finite _)
  have hmgf (t : Trial n) : HasSubgaussianMGF (centered t) (trialProxy n lo hi t) μ := by
    have hN : 0 ≤ (n t.1 : ℝ) := by positivity
    have hb' : ∀ᵐ ω ∂μ, score t ω ∈ Set.Icc (lo t.1 / n t.1) (hi t.1 / n t.1) :=
      ae_of_all _ fun ω => ⟨div_le_div_of_nonneg_right (hb t.1 (Y t ω)).1 hN,
        div_le_div_of_nonneg_right (hb t.1 (Y t ω)).2 hN⟩
    exact hasSubgaussianMGF_of_mem_Icc (hscore t).aemeasurable hb'
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hcentered (s := Finset.univ)
    (fun t _ => hmgf t)
  have heq : (fun ω => centeredFrequencyScore n (fun t => Y t ω) p B) =
      fun ω => ∑ t, centered t ω := by
    funext ω
    simp only [centeredFrequencyScore, mul_sub, Finset.sum_sub_distrib, centered, hmeanSum]
    rw [weighted_frequency_eq_trial_sum]
  rw [heq]
  exact hsum

end QatlibQuantumMeasurement.Papers.Sugiyama13
