module

public import QatlibQuantumMeasurement.Papers.AbstainQST12.ExactSU2Abstention
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Gendra, Ronco-Bonvehi, Calsamiglia, Muñoz-Tapia & Bagan (2012) — The `r = a / √N` Scaling Regime
(Sec. 3.4, Eqs. 51–57) and Confirmed Erratum `e001` (Sec. 3.2, p. 10)

Extends `QatlibQuantumMeasurement.Papers.AbstainQST12.ExactSU2Abstention` for arXiv:1205.5479v1.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AbstainQST12

open scoped BigOperators
open Filter Topology Real MeasureTheory

/-! ### Part 4: Sec. 3.4 Scaling Regime `r = a / √N` (Eqs. 51–57) -/

/-- Standard Gauss error function `erf(z) = (2 / √π) ∫_0^z exp(-t²) dt`. -/
noncomputable def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)

/-- Basic analytic properties of `erf`: `erf 0 = 0`, oddness `erf (-z) = -erf z`,
derivative `(2 / √π) exp(-z²)`, and asymptotic limit `erf(z) → 1` as `z → ∞`. -/
theorem erf_properties :
    erf 0 = 0 ∧
    (∀ z : ℝ, erf (-z) = -erf z) ∧
    (∀ z : ℝ, HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2)) z) ∧
    Tendsto erf atTop (nhds 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [erf]
  · intro z
    unfold erf
    have hneg : ∫ t in (0 : ℝ)..(-z), Real.exp (-t ^ 2) = -∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := z) (fun t => Real.exp (-t ^ 2))
      simp only [neg_zero, neg_sq] at h
      rw [intervalIntegral.integral_symm (0 : ℝ) (-z)] at h
      linarith
    rw [hneg]; ring
  · intro z
    have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 z :=
      hcont.intervalIntegrable 0 z
    have hderiv := intervalIntegral.integral_hasDerivAt_right hint
      (hcont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hcont.continuousAt
    exact hderiv.const_mul (2 / Real.sqrt Real.pi)
  · have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 0) volume := by
      have h : IntegrableOn (fun t : ℝ => Real.exp (-1 * t ^ 2)) (Set.Ioi 0) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
      simpa using h
    have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
      have h := integral_gaussian_Ioi (1 : ℝ)
      simpa using h
    rw [hval] at htend
    have hmul := htend.const_mul (2 / Real.sqrt Real.pi)
    have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
      have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    rwa [h1] at hmul

/-- Eq. (52): leading-order probability density `p(ξ)` in the `r = a / √N` regime. -/
noncomputable def pXi (a ξ : ℝ) : ℝ :=
  (Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) - Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) * ξ /
    (Real.sqrt (2 * Real.pi) * a)

/-- Eq. (53): exact abstention rate `Q(ξ*) = ∫_0^{ξ*} p(ξ) dξ` in the `r = a / √N` regime. -/
noncomputable def QXi (a ξs : ℝ) : ℝ :=
  (1 / 2) * (erf ((ξs + a) / Real.sqrt 2) + erf ((ξs - a) / Real.sqrt 2)) -
    (Real.exp (-((ξs - a) / Real.sqrt 2) ^ 2) - Real.exp (-((ξs + a) / Real.sqrt 2) ^ 2)) /
      (Real.sqrt (2 * Real.pi) * a)

/-- Eq. (54): leading-order fidelity gain `Δ(ξ) = 1 - 2/(1 - e^{2aξ}) - 1/(aξ)`. -/
noncomputable def DeltaXi (a ξ : ℝ) : ℝ :=
  1 - 2 / (1 - Real.exp (2 * a * ξ)) - 1 / (a * ξ)

/-- Eq. (56): exact fidelity integral `Δ*(ξ*) = ∫_{ξ*}^∞ Δ(ξ) p(ξ) dξ` in the `r = a / √N` regime. -/
noncomputable def DeltaStarXi (a ξs : ℝ) : ℝ :=
  ((1 - a ^ 2) / (2 * a ^ 2)) * (erf ((ξs - a) / Real.sqrt 2) - erf ((ξs + a) / Real.sqrt 2)) +
    (Real.exp (-((ξs - a) / Real.sqrt 2) ^ 2) + Real.exp (-((ξs + a) / Real.sqrt 2) ^ 2)) /
      (Real.sqrt (2 * Real.pi) * a)

private lemma hasDerivAt_erf_shift (c ξ : ℝ) :
    HasDerivAt (fun u : ℝ => erf ((u + c) / Real.sqrt 2))
      (Real.sqrt (2 / Real.pi) * Real.exp (-((ξ + c) / Real.sqrt 2) ^ 2)) ξ := by
  have hlin : HasDerivAt (fun u : ℝ => (u + c) / Real.sqrt 2) (1 / Real.sqrt 2) ξ := by
    simpa using ((hasDerivAt_id ξ).add_const c).div_const (Real.sqrt 2)
  have hcomp := (erf_properties.2.2.1 ((ξ + c) / Real.sqrt 2)).comp ξ hlin
  refine hcomp.congr_deriv ?_
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hrew : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt Real.pi * (1 / Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2, hsqpi]
    linarith
  rw [hrew]; ring

private lemma hasDerivAt_exp_shift (c ξ : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-((u + c) / Real.sqrt 2) ^ 2))
      (-(ξ + c) * Real.exp (-((ξ + c) / Real.sqrt 2) ^ 2)) ξ := by
  have hlin : HasDerivAt (fun u : ℝ => (u + c) / Real.sqrt 2) (1 / Real.sqrt 2) ξ := by
    simpa using ((hasDerivAt_id ξ).add_const c).div_const (Real.sqrt 2)
  have hsq := hlin.pow 2
  have hneg := hsq.neg
  have hexp := hneg.exp
  refine hexp.congr_deriv ?_
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hstep : 2 * ((ξ + c) / Real.sqrt 2) * (1 / Real.sqrt 2) = ξ + c := by
    calc
      2 * ((ξ + c) / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 2 * (ξ + c) / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 2 * (ξ + c) / 2 := by rw [hsq]
      _ = ξ + c := by ring
  rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  calc
    Real.exp (-((ξ + c) / Real.sqrt 2) ^ 2) * -(2 * ((ξ + c) / Real.sqrt 2) * (1 / Real.sqrt 2))
      = Real.exp (-((ξ + c) / Real.sqrt 2) ^ 2) * -(ξ + c) := by rw [hstep]
    _ = -(ξ + c) * Real.exp (-((ξ + c) / Real.sqrt 2) ^ 2) := by ring

/-- Sec. 3.4 (Eqs. 52–53): positivity of `p(ξ)`, exact FTC evaluation
`∫_0^{ξ*} p(ξ) dξ = Q(ξ*)`, boundary values `Q(0) = 0` and `lim_{ξ* → ∞} Q(ξ*) = 1`, and unit
normalization `∫_0^∞ p(ξ) dξ = 1`. -/
theorem scaling_regime_distribution_and_Q_eq52_53 {a : ℝ} (ha : 0 < a) :
    (∀ ξ : ℝ, 0 < ξ → 0 < pXi a ξ) ∧
    (∀ ξ : ℝ, HasDerivAt (QXi a) (pXi a ξ) ξ) ∧
    QXi a 0 = 0 ∧
    Tendsto (QXi a) atTop (nhds 1) ∧
    (∀ ξs : ℝ, 0 ≤ ξs → ∫ ξ in (0 : ℝ)..ξs, pXi a ξ = QXi a ξs) ∧
    (∫ ξ in Set.Ioi (0 : ℝ), pXi a ξ = 1) := by
  have hpos : ∀ ξ : ℝ, 0 < ξ → 0 < pXi a ξ := by
    intro ξ hξ
    rw [pXi]
    have hlt : ((ξ - a) / Real.sqrt 2) ^ 2 < ((ξ + a) / Real.sqrt 2) ^ 2 := by
      have hdiff : ((ξ + a) / Real.sqrt 2) ^ 2 - ((ξ - a) / Real.sqrt 2) ^ 2 = 2 * a * ξ := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [div_pow, div_pow, h2]; ring
      nlinarith
    have hexp : Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) < Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hsub : 0 < Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) - Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) := by
      linarith
    positivity
  have hderiv : ∀ ξ : ℝ, HasDerivAt (QXi a) (pXi a ξ) ξ := by
    intro ξ
    have h1 := hasDerivAt_erf_shift a ξ
    have h2 : HasDerivAt (fun u : ℝ => erf ((u - a) / Real.sqrt 2))
        (Real.sqrt (2 / Real.pi) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) ξ := by
      simpa [sub_eq_add_neg] using hasDerivAt_erf_shift (-a) ξ
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-((u - a) / Real.sqrt 2) ^ 2))
        (-(ξ - a) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) ξ := by
      simpa [sub_eq_add_neg] using hasDerivAt_exp_shift (-a) ξ
    have h4 := hasDerivAt_exp_shift a ξ
    have hcomb := ((h1.add h2).const_mul (1 / 2)).sub ((h3.sub h4).div_const (Real.sqrt (2 * Real.pi) * a))
    refine hcomb.congr_deriv ?_
    rw [pXi]
    have hsqrt_id : (1 / 2 : ℝ) * Real.sqrt (2 / Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq2, hsqpi]
      linarith [h2]
    have hden_ne : Real.sqrt (2 * Real.pi) * a ≠ 0 := by positivity
    calc
      (1 / 2) * (Real.sqrt (2 / Real.pi) * Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) -
        (-(ξ - a) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) -
          -(ξ + a) * Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) / (Real.sqrt (2 * Real.pi) * a)
        = ((1 / 2) * Real.sqrt (2 / Real.pi)) *
            (Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) + Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) -
          (-(ξ - a) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) +
            (ξ + a) * Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) / (Real.sqrt (2 * Real.pi) * a) := by
          ring
      _ = (1 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) + Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) -
          (-(ξ - a) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) +
            (ξ + a) * Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) / (Real.sqrt (2 * Real.pi) * a) := by
          rw [hsqrt_id]
      _ = (Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) - Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) * ξ /
            (Real.sqrt (2 * Real.pi) * a) := by
          field_simp [hden_ne]; ring
  have hQ0 : QXi a 0 = 0 := by
    unfold QXi
    have h1 : (0 - a) / Real.sqrt 2 = -((0 + a) / Real.sqrt 2) := by ring
    rw [h1, erf_properties.2.1, neg_sq]
    ring
  have hQlim : Tendsto (QXi a) atTop (nhds 1) := by
    have hshift : ∀ c : ℝ, Tendsto (fun u : ℝ => (u + c) / Real.sqrt 2) atTop atTop := fun c =>
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    have herf1 : Tendsto (fun u : ℝ => erf ((u + a) / Real.sqrt 2)) atTop (nhds 1) :=
      erf_properties.2.2.2.comp (hshift a)
    have herf2 : Tendsto (fun u : ℝ => erf ((u - a) / Real.sqrt 2)) atTop (nhds 1) := by
      exact (erf_properties.2.2.2.comp (hshift (-a))).congr (fun u => by simp [sub_eq_add_neg])
    have hexp_zero : ∀ c : ℝ, Tendsto (fun u : ℝ => Real.exp (-((u + c) / Real.sqrt 2) ^ 2))
        atTop (nhds 0) := fun c => by
      have hsq : Tendsto (fun u : ℝ => ((u + c) / Real.sqrt 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (hshift c)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    have hexp1 : Tendsto (fun u : ℝ => Real.exp (-((u - a) / Real.sqrt 2) ^ 2)) atTop (nhds 0) := by
      exact (hexp_zero (-a)).congr (fun u => by simp [sub_eq_add_neg])
    have hexp2 := hexp_zero a
    have hcomb := ((herf1.add herf2).const_mul (1 / 2 : ℝ)).sub
      ((hexp1.sub hexp2).div_const (Real.sqrt (2 * Real.pi) * a))
    have hval : (1 / 2 : ℝ) * (1 + 1) - (0 - 0) / (Real.sqrt (2 * Real.pi) * a) = 1 := by ring
    rw [hval] at hcomb
    exact hcomb
  refine ⟨hpos, hderiv, hQ0, hQlim, ?_, ?_⟩
  · intro ξs _
    have hcont : Continuous (pXi a) := by unfold pXi; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable 0 ξs)
    rw [hQ0, sub_zero] at h
    exact h
  · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => hderiv x) (fun x hx => (hpos x hx).le) hQlim
    rw [hQ0, sub_zero] at h
    exact h

/-- Sec. 3.4 (Eq. 54): **Exact discrete-to-continuum limit of the per-block fidelity gain** in
the `r = a / √N` regime: `Δ_{⌊ξ √N⌋}(R(a / √N)) → Δ(ξ) = 1 - 2/(1 - e^{2aξ}) - 1/(aξ)`. -/
theorem scaling_regime_delta_limit_eq54 {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    Tendsto
      (fun N : ℕ => blockDelta (Nat.floor (ξ * Real.sqrt (N : ℝ))) (Rparam (a / Real.sqrt (N : ℝ))))
      atTop (nhds (DeltaXi a ξ)) := by
  let s : ℕ → ℝ := fun N => Real.sqrt (N : ℝ)
  let M : ℕ → ℕ := fun N => Nat.floor (ξ * s N)
  have hs_atTop : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hs_inv : Tendsto (fun N : ℕ => 1 / s N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs_atTop
  have hM_ratio : Tendsto (fun N : ℕ => (M N : ℝ) / s N) atTop (nhds ξ) := by
    have hlow : Tendsto (fun N : ℕ => ξ - 1 / s N) atTop (nhds ξ) := by
      simpa using tendsto_const_nhds.sub hs_inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      have hfl : ξ * s N - 1 < (M N : ℝ) := by linarith [Nat.lt_floor_add_one (ξ * s N)]
      rw [le_div_iff₀ hspos]
      have : (ξ - 1 / s N) * s N = ξ * s N - 1 := by field_simp [hspos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      rw [div_le_iff₀ hspos]
      exact Nat.floor_le (by positivity)
  have hM_atTop : Tendsto (fun N : ℕ => (M N : ℝ)) atTop atTop := by
    have h1 := hM_ratio.pos_mul_atTop hξ hs_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    exact div_mul_cancel₀ _ hspos.ne'
  have hM1_ratio : Tendsto (fun N : ℕ => ((M N : ℝ) + 1) / s N) atTop (nhds ξ) := by
    have h := hM_ratio.add hs_inv
    rw [add_zero] at h
    refine h.congr (fun N => by ring)
  have hM2_ratio : Tendsto (fun N : ℕ => ((M N : ℝ) + 2) / s N) atTop (nhds ξ) := by
    have h := hM_ratio.add (hs_inv.const_mul 2)
    rw [mul_zero, add_zero] at h
    refine h.congr (fun N => by ring)
  have hlogR_scaled : Tendsto
      (fun N : ℕ => s N * Real.log (Rparam (a / s N))) atTop (nhds (2 * a)) := by
    have hderiv_R : HasDerivAt (fun u : ℝ => Real.log ((1 + a * u) / (1 - a * u))) (2 * a) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + a * u) a 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add (1 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hq := (h1.div h2 (by norm_num)).log (by norm_num)
      refine (hq.congr_of_eventuallyEq (by filter_upwards with y; simp)).congr_deriv ?_
      simp only [Pi.div_apply]; norm_num; ring
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_R
    have hinv_nhds : Tendsto (fun N : ℕ => 1 / s N) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hs_inv, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (div_pos one_pos hspos).ne'
    have hcomp := hslope.comp hinv_nhds
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    simp only [Function.comp_apply, slope_def_field, mul_zero, add_zero, sub_zero, div_one,
      Real.log_one, Rparam]
    have h1 : a * (1 / s N) = a / s N := by ring
    rw [h1]
    field_simp [hspos.ne']
  have hRpow : Tendsto (fun N : ℕ => (Rparam (a / s N)) ^ (M N + 1)) atTop (nhds (Real.exp (2 * a * ξ))) := by
    have hexp_arg : Tendsto (fun N : ℕ => ((M N : ℝ) + 1) * Real.log (Rparam (a / s N)))
        atTop (nhds (2 * a * ξ)) := by
      have hprod := hM1_ratio.mul hlogR_scaled
      rw [show ξ * (2 * a) = 2 * a * ξ by ring] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      field_simp [hspos.ne']
    have hexp := (Real.continuous_exp.tendsto _).comp hexp_arg
    refine hexp.congr' ?_
    filter_upwards [hs_atTop.eventually_gt_atTop a, eventually_ge_atTop 1] with N hsa _
    have hRpos : 0 < Rparam (a / s N) := by
      have hr0 : 0 < a / s N := div_pos ha (lt_trans ha hsa)
      have hr1 : a / s N < 1 := (div_lt_one (lt_trans ha hsa)).mpr hsa
      exact lt_trans zero_lt_one (Rparam_gt_one hr0 hr1)
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRpos]
    push_cast; ring_nf
  have hterm1 : Tendsto (fun N : ℕ => (2 / ((M N : ℝ) + 2)) * (Rparam (a / s N) / (Rparam (a / s N) - 1)))
      atTop (nhds (1 / (a * ξ))) := by
    have hnum : Tendsto (fun N : ℕ => 1 + a / s N) atTop (nhds 1) := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) + a * (1 / s N)) atTop (nhds (1 + a * 0)) := tendsto_const_nhds.add (hs_inv.const_mul a)
      rw [mul_zero, add_zero] at h
      exact h.congr (fun N => by ring)
    have hden : Tendsto (fun N : ℕ => a * (((M N : ℝ) + 2) / s N)) atTop (nhds (a * ξ)) :=
      hM2_ratio.const_mul a
    have hq := hnum.div hden (by positivity)
    refine hq.congr' ?_
    filter_upwards [hs_atTop.eventually_gt_atTop a, eventually_ge_atTop 1] with N hsa _
    have hspos : 0 < s N := lt_trans ha hsa
    have hr0 : 0 < a / s N := div_pos ha hspos
    have hr1 : a / s N < 1 := (div_lt_one hspos).mpr hsa
    have hRratio : Rparam (a / s N) / (Rparam (a / s N) - 1) = (1 + a / s N) / (2 * (a / s N)) := by
      rw [Rparam]
      have h1mr : 1 - a / s N ≠ 0 := by linarith
      have hsub : (1 + a / s N) / (1 - a / s N) - 1 = 2 * (a / s N) / (1 - a / s N) := by
        field_simp [h1mr]; ring
      rw [hsub]
      field_simp [h1mr, hr0.ne']
    simp only [Pi.div_apply]
    rw [hRratio]
    have hM2ne : (M N : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hspos.ne', ha.ne', hM2ne]
  have hterm2 : Tendsto
      (fun N : ℕ => (2 / ((M N : ℝ) + 2)) * (((M N : ℝ) + 1) / ((Rparam (a / s N)) ^ (M N + 1) - 1)))
      atTop (nhds (2 / (Real.exp (2 * a * ξ) - 1))) := by
    have h1 : Tendsto (fun N : ℕ => 2 * (((M N : ℝ) + 1) / ((M N : ℝ) + 2))) atTop (nhds 2) := by
      have hq := hM1_ratio.div hM2_ratio hξ.ne'
      rw [div_self hξ.ne'] at hq
      have hm := hq.const_mul 2
      rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hspos : 0 < s N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hspos.ne']
    have h2 : Tendsto (fun N : ℕ => (Rparam (a / s N)) ^ (M N + 1) - 1) atTop
        (nhds (Real.exp (2 * a * ξ) - 1)) := hRpow.sub tendsto_const_nhds
    have hne : Real.exp (2 * a * ξ) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * a * ξ) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hq := h1.div h2 hne
    refine hq.congr (fun N => by simp only [Pi.div_apply, div_eq_mul_inv]; ring)
  have hcomb : Tendsto (fun N : ℕ => 1 - ((2 / ((M N : ℝ) + 2)) * (Rparam (a / s N) / (Rparam (a / s N) - 1)) -
      (2 / ((M N : ℝ) + 2)) * (((M N : ℝ) + 1) / ((Rparam (a / s N)) ^ (M N + 1) - 1))))
      atTop (nhds (DeltaXi a ξ)) := by
    have h : Tendsto (fun N : ℕ => (1 : ℝ) - ((2 / ((M N : ℝ) + 2)) * (Rparam (a / s N) / (Rparam (a / s N) - 1)) - (2 / ((M N : ℝ) + 2)) * (((M N : ℝ) + 1) / ((Rparam (a / s N)) ^ (M N + 1) - 1)))) atTop (nhds (1 - (1 / (a * ξ) - 2 / (Real.exp (2 * a * ξ) - 1)))) := tendsto_const_nhds.sub (hterm1.sub hterm2)
    have hval : 1 - (1 / (a * ξ) - 2 / (Real.exp (2 * a * ξ) - 1)) = DeltaXi a ξ := by
      rw [DeltaXi]
      have hexp1 : 1 < Real.exp (2 * a * ξ) := Real.one_lt_exp_iff.mpr (by positivity)
      have hne : Real.exp (2 * a * ξ) - 1 ≠ 0 := by linarith
      have hne' : 1 - Real.exp (2 * a * ξ) ≠ 0 := by linarith
      have hflip : -(2 / (Real.exp (2 * a * ξ) - 1)) = 2 / (1 - Real.exp (2 * a * ξ)) := by
        field_simp [hne, hne']; ring
      linarith
    rwa [hval] at h
  refine hcomb.congr' ?_
  filter_upwards [hs_atTop.eventually_gt_atTop a, eventually_ge_atTop 1] with N hsa _
  have hspos : 0 < s N := lt_trans ha hsa
  have hR : 1 < Rparam (a / s N) := Rparam_gt_one (div_pos ha hspos) ((div_lt_one hspos).mpr hsa)
  have hdef := one_sub_blockDelta_eq (M N) hR
  linarith

private lemma deltaXi_pos {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) : 0 < DeltaXi a ξ := by
  set u : ℝ := 2 * a * ξ
  have hu : 0 < u := by positivity
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hkey : 0 < u * (Real.exp u + 1) - 2 * (Real.exp u - 1) := by
    let g : ℝ → ℝ := fun t => t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
    let g' : ℝ → ℝ := fun t => (t - 1) * Real.exp t + 1
    have hg'_pos : ∀ t, 0 < t → 0 < g' t := by
      intro t ht
      have h1 : ∀ s, HasDerivAt g' (s * Real.exp s) s := fun s => by
        have hd := (((hasDerivAt_id s).sub_const 1).mul (Real.hasDerivAt_exp s)).add_const 1
        exact (hd.congr_of_eventuallyEq (by filter_upwards with x; simp [g'])).congr_deriv (by simp; ring)
      have hmono : StrictMonoOn g' (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact (by fun_prop : Continuous g').continuousOn
        · intro s hs
          rw [interior_Ici] at hs
          rw [(h1 s).deriv]
          exact mul_pos hs (Real.exp_pos s)
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]; exact hmono (le_refl 0) ht.le ht
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t => by
      have h1 := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add_const 1)
      have h2 := ((Real.hasDerivAt_exp t).sub_const 1).const_mul 2
      exact ((h1.sub h2).congr_of_eventuallyEq (by filter_upwards with x; simp [g])).congr_deriv (by simp [g']; ring)
    have hg_mono : StrictMonoOn g (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (by fun_prop : Continuous g).continuousOn
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        exact hg'_pos t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]; exact hg_mono (le_refl 0) hu.le hu
  rw [DeltaXi]
  have h1 : 1 - 2 / (1 - Real.exp u) - 2 / u =
      (u * (Real.exp u + 1) - 2 * (Real.exp u - 1)) / (u * (Real.exp u - 1)) := by
    have hne1 : 1 - Real.exp u ≠ 0 := by linarith
    have hne2 : Real.exp u - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2, hu.ne']
    ring
  have h2 : 1 / (a * ξ) = 2 / u := by dsimp only [u]; field_simp [ha.ne', hξ.ne']
  rw [show 2 * a * ξ = u from rfl, h2, h1]
  have hden : 0 < u * (Real.exp u - 1) := mul_pos hu (by linarith)
  exact div_pos hkey hden

/-- Sec. 3.4 (Eqs. 56–57): **Exact improper fidelity integral `Δ*(ξ*) = ∫_{ξ*}^∞ Δ(ξ) p(ξ) dξ`**
for every `a > 0` and `ξ* ≥ 0`, together with the exact no-abstention (`ξ* = 0, Q = 0`) value at
`a = 1`: `F = (1/2) (1 + √(2 / (π e))) < 1` (confirming that perfect estimation is unattainable
without abstention in the `r = a / √N` regime). -/
theorem scaling_regime_fidelity_integral_eq56_57 {a : ℝ} (ha : 0 < a) :
    (∀ ξs : ℝ, 0 ≤ ξs → ∫ ξ in Set.Ioi ξs, DeltaXi a ξ * pXi a ξ = DeltaStarXi a ξs) ∧
    (QXi 1 0 = 0 ∧
      DeltaStarXi 1 0 = Real.sqrt (2 / (Real.pi * Real.exp 1)) ∧
      (1 / 2) * (1 + DeltaStarXi 1 0 / (1 - QXi 1 0)) =
        (1 / 2) * (1 + Real.sqrt (2 / (Real.pi * Real.exp 1))) ∧
      (1 / 2) * (1 + DeltaStarXi 1 0 / (1 - QXi 1 0)) < 1) := by
  let deltaP : ℝ → ℝ := fun ξ =>
    ξ * (Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) + Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) /
      (Real.sqrt (2 * Real.pi) * a) -
    (Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) - Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2)) /
      (Real.sqrt (2 * Real.pi) * a ^ 2)
  have hprod_eq : ∀ ξ : ℝ, 0 < ξ → DeltaXi a ξ * pXi a ξ = deltaP ξ := by
    intro ξ hξ
    rw [DeltaXi, pXi]
    dsimp only [deltaP]
    have hrel : Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2) =
        Real.exp (-((ξ + a) / Real.sqrt 2) ^ 2) * Real.exp (2 * a * ξ) := by
      rw [← Real.exp_add]
      congr 1
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, div_pow, h2]; ring
    have hne : 1 - Real.exp (2 * a * ξ) ≠ 0 := by
      have : 1 < Real.exp (2 * a * ξ) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hden : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [hrel]
    field_simp [hne, hden, ha.ne', hξ.ne']
    ring
  have hderiv : ∀ ξ : ℝ, HasDerivAt (fun u => -DeltaStarXi a u) (deltaP ξ) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun u : ℝ => erf ((u - a) / Real.sqrt 2))
        (Real.sqrt (2 / Real.pi) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) ξ := by
      simpa [sub_eq_add_neg] using hasDerivAt_erf_shift (-a) ξ
    have h2 := hasDerivAt_erf_shift a ξ
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-((u - a) / Real.sqrt 2) ^ 2))
        (-(ξ - a) * Real.exp (-((ξ - a) / Real.sqrt 2) ^ 2)) ξ := by
      simpa [sub_eq_add_neg] using hasDerivAt_exp_shift (-a) ξ
    have h4 := hasDerivAt_exp_shift a ξ
    have hDS := (((h1.sub h2).const_mul ((1 - a ^ 2) / (2 * a ^ 2))).add
      ((h3.add h4).div_const (Real.sqrt (2 * Real.pi) * a))).neg
    refine hDS.congr_deriv ?_
    dsimp only [deltaP]
    have hsqrt_id : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq2, hsqpi]
      linarith [h2]
    have hden : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [hsqrt_id]
    field_simp [hden, ha.ne']
    ring
  have hlim : Tendsto (fun u => -DeltaStarXi a u) atTop (nhds 0) := by
    have hshift : ∀ c : ℝ, Tendsto (fun u : ℝ => (u + c) / Real.sqrt 2) atTop atTop := fun c =>
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    have herf1 : Tendsto (fun u : ℝ => erf ((u - a) / Real.sqrt 2)) atTop (nhds 1) := by
      exact (erf_properties.2.2.2.comp (hshift (-a))).congr (fun u => by simp [sub_eq_add_neg])
    have herf2 : Tendsto (fun u : ℝ => erf ((u + a) / Real.sqrt 2)) atTop (nhds 1) :=
      erf_properties.2.2.2.comp (hshift a)
    have hexp_zero : ∀ c : ℝ, Tendsto (fun u : ℝ => Real.exp (-((u + c) / Real.sqrt 2) ^ 2))
        atTop (nhds 0) := fun c => by
      have hsq : Tendsto (fun u : ℝ => ((u + c) / Real.sqrt 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (hshift c)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    have hexp1 : Tendsto (fun u : ℝ => Real.exp (-((u - a) / Real.sqrt 2) ^ 2)) atTop (nhds 0) := by
      exact (hexp_zero (-a)).congr (fun u => by simp [sub_eq_add_neg])
    have hexp2 := hexp_zero a
    have hcomb := (((herf1.sub herf2).const_mul ((1 - a ^ 2) / (2 * a ^ 2))).add
      ((hexp1.add hexp2).div_const (Real.sqrt (2 * Real.pi) * a))).neg
    have hval : -(((1 - a ^ 2) / (2 * a ^ 2)) * (1 - 1) + (0 + 0) / (Real.sqrt (2 * Real.pi) * a)) = 0 := by ring
    rw [hval] at hcomb
    exact hcomb
  constructor
  · intro ξs hξs
    have hcongr : ∫ ξ in Set.Ioi ξs, DeltaXi a ξ * pXi a ξ = ∫ ξ in Set.Ioi ξs, deltaP ξ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun ξ hξ =>
        hprod_eq ξ (lt_of_le_of_lt hξs hξ))
    rw [hcongr]
    have hnn : ∀ ξ ∈ Set.Ioi ξs, 0 ≤ deltaP ξ := by
      intro ξ hξ
      have hξ0 : 0 < ξ := lt_of_le_of_lt hξs hξ
      rw [← hprod_eq ξ hξ0]
      exact mul_nonneg (deltaXi_pos ha hξ0).le
        ((scaling_regime_distribution_and_Q_eq52_53 ha).1 ξ hξ0).le
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => hderiv x) hnn hlim
    simpa using h
  · have hQ0 : QXi 1 0 = 0 := (scaling_regime_distribution_and_Q_eq52_53 one_pos).2.2.1
    have hDS0 : DeltaStarXi 1 0 = Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
      unfold DeltaStarXi
      have h1 : ((0 - 1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2 : ((0 + 1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h1, h2]
      have hzero : (1 - (1 : ℝ) ^ 2) / (2 * 1 ^ 2) = 0 := by norm_num
      rw [hzero, zero_mul, zero_add, mul_one]
      have he : Real.exp (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.exp 1) := by
        have hsq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) :=
          (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos 1).le (Real.exp_pos _).le).mpr
            (by rw [← Real.exp_add]; norm_num)
        rw [hsq, Real.exp_neg]
        exact (one_div _).symm
      rw [he]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsqe : Real.sqrt (Real.exp 1) ≠ 0 := by positivity
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by norm_num)]
      have h2eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsqpi, hsq2, hsqe]
      linarith [h2eq]
    have hlt1 : Real.sqrt (2 / (Real.pi * Real.exp 1)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      nlinarith
    refine ⟨hQ0, hDS0, ?_, ?_⟩
    · rw [hQ0, hDS0]; ring
    · rw [hQ0, hDS0]; linarith

/-! ### Part 5: Confirmed Erratum (`e001`, Sec. 3.2, p. 10) -/

/-- **Confirmed Erratum `e001` (Sec. 3.2, p. 10 — Local Stern–Gerlach abstention rate)**:
The paper states that performing a local `σ_z` Stern–Gerlach measurement on every qubit and
abstaining unless all `N` outcomes agree yields abstention probability `Q = 1 - [(1 + r)/2]^N`.
1. Averaging the true all-agree acceptance probability `((1 + r u)/2)^N + ((1 - r u)/2)^N`
   uniformly over the Bloch sphere `u = cos θ ∈ [-1, 1]` yields the exact acceptance probability
   `Q̄_SG = (2 / (N + 1)) * [((1 + r)/2)^{N+1} - ((1 - r)/2)^{N+1}] / r = (2 / (N + 1)) * p_J`,
   so `Q_SG = 1 - (2 / (N + 1)) * p_J`.
2. At `N = 1`, for every `0 < r < 1`, the true abstention rate is `Q_SG = 0` (a single outcome
   always agrees with itself), whereas the printed formula gives `(1 - r) / 2 > 0`.
3. At `N = 2` and `r = 1` (pure states), the true abstention rate is `Q_SG = 1 / 3`, whereas the
   printed formula gives `1 - 1^2 = 0`. -/
theorem erratum_e001_p10_local_stern_gerlach :
    (∀ (N : ℕ) (r : ℝ), r ≠ 0 →
      (1 / 2) * ∫ u in (-1 : ℝ)..1, (((1 + r * u) / 2) ^ N + ((1 - r * u) / 2) ^ N) =
        (2 / ((N : ℝ) + 1)) * blockProb N r 0) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      let Q_true := 1 - (1 / 2) * ∫ u in (-1 : ℝ)..1, (((1 + r * u) / 2) ^ 1 + ((1 - r * u) / 2) ^ 1)
      let Q_printed := 1 - ((1 + r) / 2) ^ 1
      Q_true = 0 ∧ Q_printed = (1 - r) / 2 ∧ Q_true ≠ Q_printed) ∧
    (let Q_true := 1 - (1 / 2) * ∫ u in (-1 : ℝ)..1, (((1 + 1 * u) / 2) ^ 2 + ((1 - 1 * u) / 2) ^ 2)
     let Q_printed := 1 - ((1 + (1 : ℝ)) / 2) ^ 2
     Q_true = 1 / 3 ∧ Q_printed = 0 ∧ Q_true ≠ Q_printed) := by
  have hmain : ∀ (N : ℕ) (r : ℝ), r ≠ 0 →
      (1 / 2) * ∫ u in (-1 : ℝ)..1, (((1 + r * u) / 2) ^ N + ((1 - r * u) / 2) ^ N) =
        (2 / ((N : ℝ) + 1)) * blockProb N r 0 := by
    intro N r hr
    let F : ℝ → ℝ := fun u =>
      (2 / (r * ((N : ℝ) + 1))) * (((1 + r * u) / 2) ^ (N + 1) - ((1 - r * u) / 2) ^ (N + 1))
    have hderiv : ∀ u : ℝ, HasDerivAt F (((1 + r * u) / 2) ^ N + ((1 - r * u) / 2) ^ N) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => (1 + r * x) / 2) (r / 2) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul r)).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => (1 - r * x) / 2) (-(r / 2)) u := by
        have h : HasDerivAt (fun x : ℝ => (1 - r * x) / 2) ((0 - r * 1) / 2) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul r)).div_const 2
        convert h using 1; ring
      have hp1 := h1.pow (N + 1)
      have hp2 := h2.pow (N + 1)
      have hF := (hp1.sub hp2).const_mul (2 / (r * ((N : ℝ) + 1)))
      refine hF.congr_deriv ?_
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hr, hN1]
      ring
    have hcont : Continuous (fun u : ℝ => ((1 + r * u) / 2) ^ N + ((1 - r * u) / 2) ^ N) := by
      fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (hcont.intervalIntegrable (-1) 1)
    rw [hint]
    simp only [F, blockProb, blockMult, ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
      mul_one]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr, hN1]
    ring
  refine ⟨hmain, ?_, ?_⟩
  · intro r hr0 hr1
    have h1 := hmain 1 r hr0.ne'
    have hprob1 : blockProb 1 r 0 = 1 := by
      simp only [blockProb, blockMult, ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
        mul_one]
      field_simp [hr0.ne']
      ring
    rw [hprob1] at h1
    dsimp only
    rw [h1]
    refine ⟨by norm_num, by ring, ?_⟩
    linarith
  · have h2 := hmain 2 1 one_ne_zero
    have hprob2 : blockProb 2 1 0 = 1 := by
      simp only [blockProb, blockMult, ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
        mul_one]
      norm_num
    rw [hprob2] at h2
    dsimp only
    rw [h2]
    norm_num

end QatlibQuantumMeasurement.Papers.AbstainQST12

end
