module

public import QatlibQuantumMeasurement.Papers.NussCher09.FinitePartition
import all QatlibQuantumMeasurement.Papers.NussCher09.FinitePartition
public import QatlibQuantumMeasurement.Papers.NussCher09.SupportIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Simple lower densities jointly approximate the product overlap and
the common-support Hellinger arc. -/

public section

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NussCher09

private theorem kernel_common_weight {w a b s : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    w * supportedKernel a b s = supportedKernel (w * a) (w * b) s := by
  rcases hw.eq_or_lt with hzero | hwPos
  · simp [← hzero, supportedKernel]
  · have hsPos : (0 < w*a ∧ 0 < w*b) ↔ (0 < a ∧ 0 < b) := by
      rw [mul_pos_iff_of_pos_left hwPos, mul_pos_iff_of_pos_left hwPos]
    unfold supportedKernel
    rw [if_congr hsPos rfl rfl]
    split_ifs
    · rw [Real.mul_rpow hw ha, Real.mul_rpow hw hb]
      calc
        _ = (w ^ (1-s) * w ^ s) * (a ^ (1-s) * b ^ s) := by
          rw [← Real.rpow_add hwPos, sub_add_cancel, Real.rpow_one]
        _ = _ := by ring
    · rw [mul_zero]

private theorem supportMoment_eq_kernel_sum {I : Type*} [Fintype I] (p q : I → ℝ) (s : ℝ) :
    supportMoment p q s = ∑ i, supportedKernel (p i) (q i) s := by
  classical
  let _ : Fintype (CommonSupport p q) := Fintype.ofFinite _
  let f := fun x => p x ^ (1-s) * q x ^ s
  change (∑ i : CommonSupport p q, f i) = ∑ i, if 0 < p i ∧ 0 < q i then f i else 0
  rw [← Finset.sum_filter]
  have h : (Finset.univ : Finset (CommonSupport p q)) =
      (Finset.univ : Finset I).subtype (fun i => 0 < p i ∧ 0 < q i) :=
    (Finset.subtype_eq_univ.mpr fun i _ => Finset.mem_univ i).symm
  rw [h, Finset.sum_subtype_eq_sum_filter]

/-- Integrating on a finite partition gives precisely the finite common-support
moment of the two cell-mass laws, including cells of measure zero. -/
theorem supportMoment_step {X I : Type*} [Fintype I] [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSingletonClass I] (μ : Measure X) [IsFiniteMeasure μ]
    (label : X → I) (hl : Measurable label) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (s : ℝ) :
    supportMoment (cellWeight μ label a) (cellWeight μ label b) s =
      supportedMoment μ (a ∘ label) (b ∘ label) s := by
  have hf : Integrable (fun i => supportedKernel (a i) (b i) s) (Measure.map label μ) :=
    Integrable.of_finite
  rw [supportMoment_eq_kernel_sum, supportedMoment]
  change _ = ∫ x, (fun i => supportedKernel (a i) (b i) s) (label x) ∂μ
  rw [← integral_map hl.aemeasurable hf.aestronglyMeasurable, integral_fintype hf]
  apply Finset.sum_congr rfl
  intro i _
  exact (kernel_common_weight (measureReal_nonneg (μ := Measure.map label μ) (s := {i}))
    (ha i) (hb i)).symm

private noncomputable def approxReal {X : Type*} [MeasurableSpace X] (p : X → ℝ) (k : ℕ) :
    SimpleFunc X ℝ :=
  (SimpleFunc.eapprox (ENNReal.ofReal ∘ p) k).map ENNReal.toReal

private theorem approx_nonneg {X : Type*} [MeasurableSpace X] (p : X → ℝ) (k : ℕ) (x : X) :
    0 ≤ approxReal p k x := ENNReal.toReal_nonneg

private theorem approx_le {X : Type*} [MeasurableSpace X] {p : X → ℝ}
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (k : ℕ) (x : X) : approxReal p k x ≤ p x := by
  have hI := SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp hp) x
  have h := le_iSup (fun n => SimpleFunc.eapprox (ENNReal.ofReal ∘ p) n x) k
  rw [hI] at h
  simpa [approxReal, ENNReal.toReal_ofReal (hpn x)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem approx_mono {X : Type*} [MeasurableSpace X] (p : X → ℝ) (x : X) :
    Monotone (fun k => approxReal p k x) := by
  intro k l h
  have he := SimpleFunc.monotone_eapprox (ENNReal.ofReal ∘ p) h x
  exact ENNReal.toReal_mono (ne_of_lt (SimpleFunc.eapprox_lt_top _ _ _)) he

private theorem approx_tendsto {X : Type*} [MeasurableSpace X] {p : X → ℝ}
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (x : X) :
    Tendsto (fun k => approxReal p k x) atTop (𝓝 (p x)) := by
  simpa [approxReal, ENNReal.toReal_ofReal (hpn x), Function.comp_def] using
    (ENNReal.tendsto_toReal (a := ENNReal.ofReal (p x)) ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp hp) x)

private theorem supported_approx_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => supportedMoment μ (approxReal p n) (approxReal q n) s)
      atTop (𝓝 (supportedMoment μ p q s)) := by
  unfold supportedMoment
  refine tendsto_integral_of_dominated_convergence (p+q) ?_ (hpi.add hqi) ?_ ?_
  · intro n
    exact (measurable_supportedKernel (approxReal p n).measurable
      (approxReal q n).measurable hs).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (supportedKernel_nonneg _ _ _)]
    exact (supportedKernel_le_add (approx_nonneg p n x) (approx_nonneg q n x) hs).trans
      (add_le_add (approx_le hp hp₀ n x) (approx_le hq hq₀ n x))
  · refine Eventually.of_forall fun x => ?_
    have hx := approx_tendsto hp hp₀ x
    have hy := approx_tendsto hq hq₀ x
    by_cases h : 0 < p x ∧ 0 < q x
    · have hx' := hx.eventually (Ioi_mem_nhds h.1)
      have hy' := hy.eventually (Ioi_mem_nhds h.2)
      have ht := (((Real.continuous_rpow_const (sub_nonneg.mpr hs.2)).continuousAt.tendsto.comp hx).mul
        ((Real.continuous_rpow_const hs.1).continuousAt.tendsto.comp hy))
      rw [supportedKernel, ite_eq_left h]
      refine ht.congr' ?_
      filter_upwards [hx', hy'] with n ha hb
      exact (ite_eq_left (show 0 < approxReal p n x ∧ 0 < approxReal q n x from ⟨ha,hb⟩)).symm
    · rw [supportedKernel, ite_eq_right h]
      refine tendsto_const_nhds.congr ?_
      intro n
      symm
      apply ite_eq_right
      exact fun ha => h ⟨ha.1.trans_le (approx_le hp hp₀ n x), ha.2.trans_le (approx_le hq hq₀ n x)⟩

private theorem approx_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) (hpi : Integrable p μ) (k : ℕ) :
    Integrable (approxReal p k) μ := by
  apply hpi.mono' (approxReal p k).measurable.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (approx_nonneg p k x)]
  exact approx_le hp hp₀ k x

private def simpleLabel {X I : Type*} [MeasurableSpace X] (f : SimpleFunc X I) (x : X) :
    Set.range f := ⟨f x, x, rfl⟩

/-- The measurable Chernoff limit for product densities on a finite dominating
measure. The factor can in particular be one half, giving equal-prior error. -/
theorem measured_chernoff_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (factor : ℝ) (hfactor : 0 < factor)
    (hfactorLe : factor ≤ 1) :
    Tendsto (fun n => logRiskRate (factor * measuredOverlap μ p q n) n) atTop
      (𝓝 (ENNReal.log (ENNReal.ofReal (sInf (measuredMoment μ p q '' Icc 0 1))))) := by
  let pair := fun k => (approxReal p k).pair (approxReal q k)
  let I := fun k => Set.range (pair k)
  let inst (k : ℕ) : Fintype (I k) := (pair k).finite_range.fintype
  let label := fun k => simpleLabel (pair k)
  let a := fun k (i : I k) => i.val.1
  let b := fun k (i : I k) => i.val.2
  let P := fun k => cellWeight μ (label k) (a k)
  let Q := fun k => cellWeight μ (label k) (b k)
  let F := fun k => supportMoment (P k) (Q k)
  let M := supportedMoment μ p q
  let r := fun n => measuredOverlap μ p q n
  let m := sInf (measuredMoment μ p q '' Icc 0 1)
  have hl (k : ℕ) : Measurable (label k) := by
    exact (pair k).measurable.subtype_mk
  have ha (k : ℕ) (i : I k) : 0 ≤ a k i := by
    obtain ⟨x, hx⟩ := i.property
    change 0 ≤ i.val.1
    rw [← hx]
    exact approx_nonneg p k x
  have hb (k : ℕ) (i : I k) : 0 ≤ b k i := by
    obtain ⟨x, hx⟩ := i.property
    change 0 ≤ i.val.2
    rw [← hx]
    exact approx_nonneg q k x
  have hP (k : ℕ) (i : I k) : 0 ≤ P k i := mul_nonneg measureReal_nonneg (ha k i)
  have hQ (k : ℕ) (i : I k) : 0 ≤ Q k i := mul_nonneg measureReal_nonneg (hb k i)
  have he (k : ℕ) (s : ℝ) :
      F k s = supportedMoment μ (approxReal p k) (approxReal q k) s :=
    supportMoment_step μ (label k) (hl k) (a k) (b k) (ha k) (hb k) s
  have hFc (k : ℕ) : ContinuousOn (F k) (Icc 0 1) := (continuous_supportMoment (P k) (Q k)).continuousOn
  have hFm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Monotone (F · t) := by
    intro k l hkl
    change F k t ≤ F l t
    rw [he k t, he l t]
    unfold supportedMoment
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => supportedKernel_nonneg _ _ _) ?_
      (Eventually.of_forall fun x => ?_)
    · exact integrable_supportedKernel (approxReal p l).measurable (approxReal q l).measurable
        (approx_integrable hp hp₀ hpi l) (approx_integrable hq hq₀ hqi l)
        (approx_nonneg p l) (approx_nonneg q l) ht
    · exact supportedKernel_mono (approx_nonneg p k x) (approx_nonneg q k x)
        (approx_mono p x hkl) (approx_mono q x hkl) ht
  have hMc : ContinuousOn M (Icc 0 1) := continuousOn_supportedMoment hp hq hpi hqi hp₀ hq₀
  have hFto (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (F · t) atTop (𝓝 (M t)) := by
    exact (supported_approx_tendsto hp hq hpi hqi hp₀ hq₀ ht).congr (fun k => (he k t).symm)
  have hlimit := chernoff_minima_tendsto F M hFc hFm hMc hFto
  have hs : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have heval {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hmin : IsMinOn g (Icc 0 1) t) :
      sInf (g '' Icc 0 1) = g t :=
    IsLeast.csInf_eq ⟨⟨t,ht,rfl⟩, fun _ ⟨y,hy,h⟩ => h ▸ hmin hy⟩
  have hfmin (k : ℕ) : sInf (F k '' Icc 0 1) = sInf (chernoffMass (P k) (Q k) '' Icc 0 1) := by
    obtain ⟨s, hs, hmin⟩ := exists_supportMoment_min (P k) (Q k)
    exact (heval hs hmin).trans (supportMoment_eq_inf (P k) (Q k) (hP k) (hQ k) hs hmin)
  have hMmin : sInf (M '' Icc 0 1) = m := by
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hs hMc
    exact (heval hs hmin).trans (supported_moment_eq_inf hp hq hpi hqi hp₀ hq₀ hs hmin)
  have hscore : Tendsto (fun k => sInf (chernoffMass (P k) (Q k) '' Icc 0 1)) atTop (𝓝 m) := by
    rw [hMmin] at hlimit
    exact hlimit.congr hfmin
  have hMn : 0 ≤ m := by
    rw [← hMmin]
    refine le_csInf (hs.image M) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact integral_nonneg fun x => supportedKernel_nonneg _ _ _
  have hr (n : ℕ) : 0 ≤ r n := by
    exact integral_nonneg fun xs => le_min (Finset.prod_nonneg fun i _ => hp₀ (xs i))
      (Finset.prod_nonneg fun i _ => hq₀ (xs i))
  apply chernoff_limit_of_scaled_finite_bounds P Q hP hQ (fun n => factor * r n)
    (fun n => mul_nonneg hfactor.le (hr n)) m hMn factor hfactor hscore
  · intro k n
    apply mul_le_mul_of_nonneg_left _ hfactor.le
    exact finite_overlap_le_measured μ (label k) (hl k) (a k) (b k) (ha k) (hb k)
      p q hpi hqi (approx_le hp hp₀ k) (approx_le hq hq₀ k) n
  · intro n
    exact (mul_le_of_le_one_left (hr n) hfactorLe).trans
      (measured_overlap_le_inf μ p q hp₀ hq₀ hpi hqi n)

end QatlibQuantumMeasurement.Papers.NussCher09
