module

public import QatlibQuantumMeasurement.Papers.NussCher09.SimpleApproximation
import all QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Equal-prior Bayes error and the measurable-space Chernoff limit in Theorem 2.1. -/

public section

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NussCher09

/-- Optimal equal-prior error over all measurable tests taking values in [0,1]. -/
@[expose] noncomputable def measuredBayesError {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ :=
  sInf ((fun t : X → ℝ => ((∫ x, t x ∂P) + (∫ x, (1 - t x) ∂Q)) / 2) ''
    {t | Measurable t ∧ ∀ x, t x ∈ Icc (0 : ℝ) 1})

private theorem integral_density_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p t : X → ℝ} (hp : Measurable p) (ht : Measurable t)
    (hp₀ : ∀ x, 0 ≤ p x) (ht₀ : ∀ x, 0 ≤ t x) :
    (∫ x, t x ∂(μ.withDensity (ENNReal.ofReal ∘ p))) = ∫ x, p x * t x ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall ht₀) ht.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => mul_nonneg (hp₀ x) (ht₀ x))
      (hp.mul ht).aestronglyMeasurable]
  have hg : Measurable (fun x => ENNReal.ofReal (t x)) := ENNReal.measurable_ofReal.comp ht
  rw [lintegral_withDensity_eq_lintegral_mul μ (ENNReal.measurable_ofReal.comp hp) hg]
  congr 1
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul (hp₀ x)).symm

private theorem integrable_density_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p t : X → ℝ} (hp : Measurable p) (ht : Measurable t) (hpi : Integrable p μ)
    (hp₀ : ∀ x, 0 ≤ p x) (ht₀ : ∀ x, t x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => p x * t x) μ := by
  refine hpi.mono' (hp.mul ht).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp₀ x) (ht₀ x).1)]
  exact mul_le_of_le_one_right (hp₀ x) (ht₀ x).2

/-- The maximum-likelihood decision attains half the integral of the smaller density.
Allowing measurable randomized tests does not reduce that risk. -/
theorem measured_bayes_eq_min {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) :
    measuredBayesError (μ.withDensity (ENNReal.ofReal ∘ p))
      (μ.withDensity (ENNReal.ofReal ∘ q)) = (∫ x, min (p x) (q x) ∂μ) / 2 := by
  classical
  let d := fun x => min (p x) (q x)
  let S := {x | p x ≤ q x}
  let winner := S.indicator (fun _ : X => (1 : ℝ))
  have hS : MeasurableSet S := measurableSet_le hp hq
  have hw : Measurable winner := measurable_const.indicator hS
  have hW (x : X) : winner x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ S <;> simp [winner, h]
  have hd : Integrable d μ := hpi.inf hqi
  let error := fun t : X → ℝ =>
    ((∫ x, t x ∂(μ.withDensity (ENNReal.ofReal ∘ p))) +
      (∫ x, (1 - t x) ∂(μ.withDensity (ENNReal.ofReal ∘ q)))) / 2
  have herror (t : X → ℝ) (ht : Measurable t) (h₀ : ∀ x, t x ∈ Icc (0 : ℝ) 1) :
      error t = (∫ x, (p x * t x + q x * (1-t x)) ∂μ) / 2 := by
    have ht' : Measurable (fun x => 1-t x) := measurable_const.sub ht
    have hc (x : X) : 1-t x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(h₀ x).2], by linarith [(h₀ x).1]⟩
    unfold error
    rw [integral_density_mul μ hp ht hp₀ (fun x => (h₀ x).1),
      integral_density_mul μ hq ht' hq₀ (fun x => (hc x).1),
      ← integral_add (integrable_density_mul hp ht hpi hp₀ h₀)
        (integrable_density_mul hq ht' hqi hq₀ hc)]
  change sInf (error '' {t | Measurable t ∧ ∀ x, t x ∈ Icc (0 : ℝ) 1}) = _
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨winner, ⟨hw,hW⟩, ?_⟩
    rw [herror winner hw hW]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · simp [winner, hx, min_eq_left (show p x ≤ q x from hx)]
    · simp [winner, hx, min_eq_right (le_of_not_ge (show ¬ p x ≤ q x from hx))]
  · rintro _ ⟨t, ⟨ht,h₀⟩, rfl⟩
    rw [herror t ht h₀]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have ht' : Measurable (fun x => 1-t x) := measurable_const.sub ht
    have hc (x : X) : 1-t x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(h₀ x).2], by linarith [(h₀ x).1]⟩
    refine integral_mono hd ((integrable_density_mul hp ht hpi hp₀ h₀).add
      (integrable_density_mul hq ht' hqi hq₀ hc)) fun x => ?_
    change min (p x) (q x) ≤ p x * t x + q x * (1-t x)
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hc x).1]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (h₀ x).1]

private theorem ofReal_finset_prod {I : Type*} (s : Finset I) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ENNReal.ofReal (∏ i ∈ s, a i) = ∏ i ∈ s, ENNReal.ofReal (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.ofReal_mul (ha i), ih]

private theorem product_withDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (p : X → ℝ) (hp₀ : ∀ x, 0 ≤ p x)
    (hpi : Integrable p μ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.withDensity (ENNReal.ofReal ∘ p)) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun xs => ENNReal.ofReal (∏ i, p (xs i))) := by
  let ν := μ.withDensity (ENNReal.ofReal ∘ p)
  have hν : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (p x) ∂μ) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hpi (Eventually.of_forall hp₀)]
    exact ENNReal.ofReal_lt_top
  let hpProduct := fun xs : Fin n → X => ∏ i, p (xs i)
  have hprodNonneg (xs : Fin n → X) : 0 ≤ hpProduct xs := Finset.prod_nonneg fun i _ => hp₀ (xs i)
  have hprodInt : Integrable hpProduct (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod fun _ => hpi
  apply Measure.pi_eq
  intro t ht
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht),
    ← ofReal_integral_eq_lintegral_ofReal hprodInt.integrableOn (Eventually.of_forall hprodNonneg),
    Measure.restrict_pi_pi (fun _ => μ) t, integral_fintype_prod_eq_prod]
  rw [ofReal_finset_prod _ _ (fun i => integral_nonneg hp₀)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (ht i)]
  exact ofReal_integral_eq_lintegral_ofReal hpi.integrableOn (Eventually.of_forall hp₀)

private theorem log_infimum {S : Set ℝ} (hs : S.Nonempty) (h₀ : ∀ a ∈ S, 0 ≤ a) :
    ENNReal.log (ENNReal.ofReal (sInf S)) =
      sInf ((fun t => ENNReal.log (ENNReal.ofReal t)) '' S) := by
  have hb : BddBelow S := ⟨0, h₀⟩
  symm
  apply IsGLB.csInf_eq _ (hs.image _)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (csInf_le hb ha))
  · intro c h
    cases c with
    | bot => exact bot_le
    | top =>
      obtain ⟨a,ha⟩ := hs
      exact False.elim ((not_le_of_gt (ENNReal.log_lt_top_iff.mpr ENNReal.ofReal_lt_top))
        (h ⟨a,ha,rfl⟩))
    | coe c =>
      have hExp : ENNReal.log (ENNReal.ofReal (Real.exp c)) = (c : EReal) := by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      have hLe : Real.exp c ≤ sInf S := by
        apply le_csInf hs
        intro a ha
        have hf : ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal a :=
          ENNReal.log_le_log_iff.mp (hExp.trans_le (h ⟨a,ha,rfl⟩))
        simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg c), ENNReal.toReal_ofReal (h₀ a ha)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
      rw [← hExp]
      exact ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hLe)

/-- For probability measures on any measurable space, the optimal equal-prior
error of repeated independent observations has the classical Chernoff rate. -/
theorem classical_chernoff_measurable {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let μ := P + Q
    let p := fun x => (P.rnDeriv μ x).toReal
    let q := fun x => (Q.rnDeriv μ x).toReal
    Tendsto (fun n => logRiskRate
      (measuredBayesError (Measure.pi fun _ : Fin n => P) (Measure.pi fun _ => Q)) n) atTop
      (𝓝 (sInf ((fun s => ENNReal.log (ENNReal.ofReal (measuredMoment μ p q s))) '' Icc 0 1))) := by
  let μ := P + Q
  let p := fun x => (P.rnDeriv μ x).toReal
  let q := fun x => (Q.rnDeriv μ x).toReal
  have hp : Measurable p := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hq : Measurable q := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hpi : Integrable p μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P univ))
  have hqi : Integrable q μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q univ))
  have hp₀ (x : X) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hq₀ (x : X) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hμ (R : Measure X) [IsFiniteMeasure R] (hR : R ≪ μ) :
      μ.withDensity (ENNReal.ofReal ∘ fun x => (R.rnDeriv μ x).toReal) = R := by
    calc
      _ = μ.withDensity (R.rnDeriv μ) := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top R μ] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      _ = R := Measure.withDensity_rnDeriv_eq R μ hR
  have hP := hμ P (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hQ := hμ Q (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hh : ENNReal.log (ENNReal.ofReal (sInf (measuredMoment μ p q '' Icc 0 1))) =
      sInf ((fun s => ENNReal.log (ENNReal.ofReal (measuredMoment μ p q s))) '' Icc 0 1) := by
    have hset : (measuredMoment μ p q '' Icc 0 1).Nonempty :=
      (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩).image _
    have hn : ∀ a ∈ measuredMoment μ p q '' Icc 0 1, 0 ≤ a := by
      rintro _ ⟨s, hs, rfl⟩
      exact integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hp₀ x) _) (Real.rpow_nonneg (hq₀ x) _)
    simpa only [← Set.image_comp, Function.comp_def] using log_infimum hset hn
  change Tendsto (fun n => logRiskRate
    (measuredBayesError (Measure.pi fun _ : Fin n => P) (Measure.pi fun _ => Q)) n) atTop (𝓝 _)
  rw [← hh]
  have h := measured_chernoff_limit μ p q hp hq hp₀ hq₀ hpi hqi (1/2) (by norm_num) (by norm_num)
  apply h.congr
  intro n
  have hPn := product_withDensity μ p hp₀ hpi n
  have hQn := product_withDensity μ q hq₀ hqi n
  rw [hP] at hPn
  rw [hQ] at hQn
  have hpN : Measurable (fun xs : Fin n → X => ∏ i, p (xs i)) :=
    Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
  have hqN : Measurable (fun xs : Fin n → X => ∏ i, q (xs i)) :=
    Finset.measurable_prod _ fun i _ => hq.comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin n => P) = (Measure.pi fun _ : Fin n => μ).withDensity
    (ENNReal.ofReal ∘ fun xs => ∏ i, p (xs i)) at hPn
  change (Measure.pi fun _ : Fin n => Q) = (Measure.pi fun _ : Fin n => μ).withDensity
    (ENNReal.ofReal ∘ fun xs => ∏ i, q (xs i)) at hQn
  rw [hPn, hQn, measured_bayes_eq_min _ _ _ hpN hqN
    (fun xs => Finset.prod_nonneg fun i _ => hp₀ (xs i))
    (fun xs => Finset.prod_nonneg fun i _ => hq₀ (xs i))
    (Integrable.fintype_prod fun _ => hpi) (Integrable.fintype_prod fun _ => hqi)]
  congr 1
  unfold measuredOverlap
  ring

end QatlibQuantumMeasurement.Papers.NussCher09
