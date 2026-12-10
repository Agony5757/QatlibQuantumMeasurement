module

public import QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation
import all QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous extension of the Hellinger arc from the open Chernoff interval
to both endpoints on the common positive support. -/

public section

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NussCher09

/-- The one-point Hellinger term restricted to the common positive support. -/
@[expose] noncomputable def supportedKernel (a b s : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then a ^ (1-s) * b ^ s else 0

/-- The Hellinger moment with both endpoints evaluated on common support. -/
@[expose] noncomputable def supportedMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, supportedKernel (p x) (q x) s ∂μ

/-- The supported kernel is nonnegative, even off the common support. -/
theorem supportedKernel_nonneg (a b s : ℝ) : 0 ≤ supportedKernel a b s := by
  unfold supportedKernel
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2.le _)
  · exact le_rfl

/-- Weighted AM–GM bounds the supported kernel by the sum of the densities. -/
theorem supportedKernel_le_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ∈ Icc (0 : ℝ) 1) : supportedKernel a b s ≤ a + b := by
  unfold supportedKernel
  split_ifs
  · have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs.2) hs.1 ha hb (by ring)
    exact h.trans (by nlinarith [mul_nonneg hs.1 ha, mul_nonneg (sub_nonneg.mpr hs.2) hb])
  · exact add_nonneg ha hb

/-- On the Chernoff interval, the supported kernel is monotone in both nonnegative densities. -/
theorem supportedKernel_mono {a b A B s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) (hs : s ∈ Icc (0 : ℝ) 1) :
    supportedKernel a b s ≤ supportedKernel A B s := by
  by_cases h : 0 < a ∧ 0 < b
  · have h' : 0 < A ∧ 0 < B := ⟨h.1.trans_le hA, h.2.trans_le hB⟩
    rw [supportedKernel, supportedKernel, ite_eq_left h, ite_eq_left h']
    exact mul_le_mul (Real.rpow_le_rpow ha hA (sub_nonneg.mpr hs.2))
      (Real.rpow_le_rpow hb hB hs.1) (Real.rpow_nonneg hb _) (Real.rpow_nonneg (ha.trans hA) _)
  · rw [supportedKernel, ite_eq_right h]
    exact supportedKernel_nonneg A B s

/-- The support-restricted integrand is measurable for measurable densities. -/
theorem measurable_supportedKernel {X : Type*} [MeasurableSpace X] {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Measurable (fun x => supportedKernel (p x) (q x) s) := by
  unfold supportedKernel
  refine Measurable.ite ((measurableSet_lt measurable_const hp).inter
    (measurableSet_lt measurable_const hq)) ?_ measurable_const
  exact ((Real.continuous_rpow_const (sub_nonneg.mpr hs.2)).measurable.comp hp).mul
    ((Real.continuous_rpow_const hs.1).measurable.comp hq)

/-- Integrability on the whole interval is controlled by the sum of the densities. -/
theorem integrable_supportedKernel {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => supportedKernel (p x) (q x) s) μ := by
  apply (hpi.add hqi).mono' (measurable_supportedKernel hp hq hs).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (supportedKernel_nonneg _ _ _)]
  exact supportedKernel_le_add (hp₀ x) (hq₀ x) hs

/-- Restricting to common support removes the jumps at the two Chernoff endpoints. -/
theorem continuousOn_supportedMoment {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) :
    ContinuousOn (supportedMoment μ p q) (Icc 0 1) := by
  intro t ht
  unfold ContinuousWithinAt supportedMoment
  refine tendsto_integral_filter_of_dominated_convergence (p + q) ?_ ?_ (hpi.add hqi) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (measurable_supportedKernel hp hq hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (supportedKernel_nonneg _ _ _)]
    exact supportedKernel_le_add (hp₀ x) (hq₀ x) hs
  · refine Eventually.of_forall fun x => ?_
    apply ContinuousAt.continuousWithinAt
    by_cases hx : 0 < p x ∧ 0 < q x
    · simp only [supportedKernel, hx]
      exact (((Real.continuous_const_rpow hx.1.ne').comp
        (continuous_const.sub continuous_id)).mul (Real.continuous_const_rpow hx.2.ne')).continuousAt
    · simp only [supportedKernel, hx, ite_false]
      exact continuousAt_const

private theorem fullKernel_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => p x ^ (1-s) * q x ^ s) μ := by
  have hF := ((Real.continuous_rpow_const (sub_nonneg.mpr hs.2)).measurable.comp hp).mul
    ((Real.continuous_rpow_const hs.1).measurable.comp hq)
  apply (hpi.add hqi).mono' hF.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change |p x ^ (1-s) * q x ^ s| ≤ p x + q x
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hp₀ x) _) (Real.rpow_nonneg (hq₀ x) _))]
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs.2) hs.1 (hp₀ x) (hq₀ x) (by ring)
  exact h.trans (by nlinarith [mul_nonneg hs.1 (hp₀ x), mul_nonneg (sub_nonneg.mpr hs.2) (hq₀ x)])

private theorem supported_le_full {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    supportedMoment μ p q s ≤ measuredMoment μ p q s := by
  unfold supportedMoment measuredMoment
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => supportedKernel_nonneg _ _ _)
    (fullKernel_integrable hp hq hpi hqi hp₀ hq₀ hs)
  refine Eventually.of_forall fun x => ?_
  change supportedKernel (p x) (q x) s ≤ p x ^ (1-s) * q x ^ s
  unfold supportedKernel
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (hp₀ x) _) (Real.rpow_nonneg (hq₀ x) _)

private theorem supported_eq_full_interior {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℝ) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    supportedMoment μ p q s = measuredMoment μ p q s := by
  unfold supportedMoment measuredMoment
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change supportedKernel (p x) (q x) s = p x ^ (1-s) * q x ^ s
  unfold supportedKernel
  split_ifs with h
  · rfl
  · by_cases hp : 0 < p x
    · have hz : q x = 0 := le_antisymm (le_of_not_gt fun hq => h ⟨hp,hq⟩) (hq₀ x)
      rw [hz, Real.zero_rpow hs.1.ne', mul_zero]
    · have hz : p x = 0 := le_antisymm (le_of_not_gt hp) (hp₀ x)
      rw [hz, Real.zero_rpow (sub_pos.mpr hs.2).ne', zero_mul]

/-- The minimum on common support equals the infimum of the original Chernoff moment,
even when the original moment jumps at an endpoint. -/
theorem supported_moment_eq_inf {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hmin : IsMinOn (supportedMoment μ p q) (Icc 0 1) s) :
    supportedMoment μ p q s = sInf (measuredMoment μ p q '' Icc 0 1) := by
  have hcont := continuousOn_supportedMoment hp hq hpi hqi hp₀ hq₀
  have h : IsGLB (measuredMoment μ p q '' Icc 0 1) (supportedMoment μ p q s) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hmin ht).trans (supported_le_full hp hq hpi hqi hp₀ hq₀ ht)
    · intro a ha
      have hc : IsClosed ({t ∈ Icc (0 : ℝ) 1 | a ≤ supportedMoment μ p q t}) :=
        isClosed_Icc.isClosed_le continuousOn_const hcont
      have hi : Ioo (0 : ℝ) 1 ⊆ {t ∈ Icc (0 : ℝ) 1 | a ≤ supportedMoment μ p q t} := by
        intro t ht
        refine ⟨⟨ht.1.le, ht.2.le⟩, ?_⟩
        rw [supported_eq_full_interior μ p q hp₀ hq₀ ht]
        exact ha ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      have hsClosure : s ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
      exact (closure_minimal hi hc hsClosure).2
  exact (h.csInf_eq ⟨_, s, hs, rfl⟩).symm

end QatlibQuantumMeasurement.Papers.NussCher09
