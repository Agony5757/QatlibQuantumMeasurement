module

public import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalLimit
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalities

/-! Finite approximation of the Chernoff exponent, including a vanishing
optimal moment. The density and product-measure bounds are supplied separately. -/

public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NussCher09

private theorem minimum_value {g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hm : IsMinOn g s x) : sInf (g '' s) = g x := by
  apply IsLeast.csInf_eq
  exact ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, he⟩ => he ▸ hm hy⟩

/-- The minimum of a monotone continuous approximation converges to the
minimum of its pointwise continuous limit on the compact Chernoff interval. -/
theorem chernoff_minima_tendsto (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ k, ContinuousOn (F k) (Icc 0 1))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, Monotone (F · t))
    (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (F · t) atTop (𝓝 (f t))) :
    Tendsto (fun k => sInf (F k '' Icc 0 1)) atTop (𝓝 (sInf (f '' Icc 0 1))) := by
  have hs : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hxMin⟩ := isCompact_Icc.exists_isMinOn hs hf
  have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF hmono hf h
  rw [minimum_value hx hxMin]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ε hε] with k hk
  obtain ⟨y, hy, hyMin⟩ := isCompact_Icc.exists_isMinOn hs (hF k)
  rw [minimum_value hy hyMin, Real.dist_eq, abs_lt]
  have hx' := hk x hx
  have hy' := hk y hy
  rw [Real.dist_eq, abs_lt] at hx' hy'
  have hxy : f x ≤ f y := hxMin hy
  have hyx : F k y ≤ F k x := hyMin hx
  exact ⟨by linarith [hy'.2], by linarith [hx'.1]⟩

/-- Nonnegative risks squeezed between a Chernoff moment's power and scaled
finite-alphabet overlaps with limiting optimal moment have the same log rate. -/
theorem chernoff_limit_of_scaled_finite_bounds {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (p q : ∀ k, I k → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hq : ∀ k i, 0 ≤ q k i)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (m : ℝ) (hm : 0 ≤ m)
    (w : ℝ) (hw : 0 < w)
    (happrox : Tendsto (fun k => sInf (chernoffMass (p k) (q k) '' Icc 0 1))
      atTop (𝓝 m))
    (hlower : ∀ k n, w * productOverlap (p k) (q k) n ≤ r n)
    (hupper : ∀ n, r n ≤ m ^ n) :
    Tendsto (fun n => logRiskRate (r n) n) atTop (𝓝 (ENNReal.log (ENNReal.ofReal m))) := by
  rcases hm.eq_or_lt with hzero | hmPos
  · subst m
    rw [ENNReal.ofReal_zero, ENNReal.log_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hne : n ≠ 0 := by omega
    have he : r n = 0 := le_antisymm (by simpa only [zero_pow hne] using hupper n) (hr n)
    simp [he, logRiskRate]
  · rw [ENNReal.log_ofReal_of_pos hmPos]
    let M := fun k => sInf (chernoffMass (p k) (q k) '' Icc 0 1)
    have hPos : ∀ᶠ k in atTop, 0 < M k :=
      happrox.eventually (Ioi_mem_nhds hmPos)
    have hLog : Tendsto (fun k => (Real.log (M k) : EReal)) atTop (𝓝 (Real.log m : EReal)) :=
      EReal.tendsto_coe.mpr ((Real.continuousAt_log hmPos.ne').tendsto.comp happrox)
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro lo hlo
      obtain ⟨k, hk, hkPos⟩ := ((hLog.eventually (Ioi_mem_nhds hlo)).and hPos).exists
      have hfin := finite_chernoff_extended (p k) (q k) (hp k) (hq k)
        hw
      change Tendsto (fun n => logRiskRate (w * productOverlap (p k) (q k) n) n) atTop
        (𝓝 (ENNReal.log (ENNReal.ofReal (M k)))) at hfin
      rw [ENNReal.log_ofReal_of_pos hkPos] at hfin
      filter_upwards [hfin.eventually (Ioi_mem_nhds hk)] with n hn
      exact hn.trans_le (logRiskRate_mono (hlower k n) n)
    · intro hi hhi
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have he : logRiskRate (m^n) n = (Real.log m : EReal) := by
        rw [logRiskRate, ite_eq_left (pow_pos hmPos _), Real.log_pow]
        congr 1
        field_simp
      exact ((logRiskRate_mono (hupper n) n).trans_eq he).trans_lt hhi

/-- Nonnegative risks squeezed between a Chernoff moment's power and
finite-alphabet overlaps with limiting optimal moment have the same log rate. -/
theorem chernoff_limit_of_finite_bounds {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (p q : ∀ k, I k → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hq : ∀ k i, 0 ≤ q k i)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (m : ℝ) (hm : 0 ≤ m)
    (happrox : Tendsto (fun k => sInf (chernoffMass (p k) (q k) '' Icc 0 1))
      atTop (𝓝 m))
    (hlower : ∀ k n, productOverlap (p k) (q k) n ≤ r n)
    (hupper : ∀ n, r n ≤ m ^ n) :
    Tendsto (fun n => logRiskRate (r n) n) atTop (𝓝 (ENNReal.log (ENNReal.ofReal m))) :=
  chernoff_limit_of_scaled_finite_bounds p q hp hq r hr m hm 1 one_pos happrox
    (fun k n => by simpa only [one_mul] using hlower k n) hupper

open MeasureTheory

/-- The common mass of two product densities over a common base measure. -/
noncomputable def measuredOverlap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) (n : ℕ) : ℝ :=
  ∫ xs : Fin n → X, min (∏ i, p (xs i)) (∏ i, q (xs i)) ∂(Measure.pi fun _ => μ)

/-- The one-copy Chernoff moment over a common base measure. -/
noncomputable def measuredMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, p x ^ (1 - s) * q x ^ s ∂μ

private theorem product_rpow {I : Type*} (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (s : ℝ) (indices : Finset I) :
    (∏ i ∈ indices, a i)^s = ∏ i ∈ indices, (a i)^s := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert i indices hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (ha i) (Finset.prod_nonneg fun j _ => ha j), ih]

/-- For integrable densities on any sigma-finite base measure, full product
overlap is at most the one-copy Chernoff moment to the power of the copy count. -/
theorem measured_overlap_le_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    measuredOverlap μ p q n ≤ (measuredMoment μ p q s)^n := by
  let f := fun x => p x ^ (1 - s) * q x ^ s
  have hpExp : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hfA : AEMeasurable f μ :=
    ((Real.continuous_rpow_const hpExp).measurable.comp_aemeasurable hpi.aemeasurable).mul
      ((Real.continuous_rpow_const hs.1).measurable.comp_aemeasurable hqi.aemeasurable)
  have hfi : Integrable f μ := by
    apply (hpi.add hqi).mono' hfA.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change |p x ^ (1 - s) * q x ^ s| ≤ p x + q x
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _))]
    have h := Real.geom_mean_le_arith_mean2_weighted hpExp hs.1 (hp x) (hq x) (by ring)
    exact h.trans (by nlinarith [mul_nonneg hs.1 (hp x), mul_nonneg hpExp (hq x)])
  let μn := Measure.pi (fun _ : Fin n => μ)
  have hpos : 0 ≤ᵐ[μn] fun xs => min (∏ i : Fin n, p (xs i)) (∏ i : Fin n, q (xs i)) :=
    Eventually.of_forall fun xs => le_min (Finset.prod_nonneg fun i _ => hp (xs i))
      (Finset.prod_nonneg fun i _ => hq (xs i))
  have hi : Integrable (fun xs : Fin n → X => ∏ i, f (xs i)) μn :=
    Integrable.fintype_prod fun _ => hfi
  calc
    measuredOverlap μ p q n ≤ ∫ xs : Fin n → X, ∏ i, f (xs i) ∂μn := by
      apply integral_mono_of_nonneg hpos hi
      refine Eventually.of_forall fun xs => ?_
      have h := QatlibQuantumMeasurement.Papers.QuantumChernoff.min_le_rpow_mul_rpow
        (Finset.prod_nonneg (s := Finset.univ) fun i _ => hp (xs i))
        (Finset.prod_nonneg (s := Finset.univ) fun i _ => hq (xs i)) hpExp (by linarith [hs.1])
      rw [sub_sub_cancel, product_rpow (fun i : Fin n => p (xs i)) (fun i => hp (xs i)) (1 - s) Finset.univ,
        product_rpow (fun i : Fin n => q (xs i)) (fun i => hq (xs i)) s Finset.univ,
        ← Finset.prod_mul_distrib] at h
      exact h
    _ = (measuredMoment μ p q s)^n := by
      rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
      rfl

/-- The power bound also holds for the infimum of the one-copy moments,
whether or not the minimum is attained at a common-support endpoint. -/
theorem measured_overlap_le_inf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (n : ℕ) :
    measuredOverlap μ p q n ≤ (sInf (measuredMoment μ p q '' Icc 0 1))^n := by
  let m := sInf (measuredMoment μ p q '' Icc 0 1)
  let upper := {t : ℝ | measuredOverlap μ p q n ≤ t^n}
  have hc : IsClosed upper := isClosed_le continuous_const (continuous_id.pow n)
  have hset : (measuredMoment μ p q '' Icc 0 1).Nonempty :=
    ⟨measuredMoment μ p q 0, ⟨0, by norm_num, rfl⟩⟩
  have hupper : Ioi m ⊆ upper := by
    intro t ht
    have ht' : m < t := ht
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, measuredMoment μ p q s < t := by
      by_contra! h
      exact not_le_of_gt ht' (le_csInf hset (by rintro _ ⟨s, hs, rfl⟩; exact h s hs))
    have hnn : 0 ≤ measuredMoment μ p q s :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)
    exact (measured_overlap_le_moment μ p q hp hq hpi hqi hs n).trans
      (pow_le_pow_left₀ hnn hst.le n)
  exact closure_minimal hupper hc (by simp [closure_Ioi] : m ∈ closure (Ioi m))

end QatlibQuantumMeasurement.Papers.NussCher09
