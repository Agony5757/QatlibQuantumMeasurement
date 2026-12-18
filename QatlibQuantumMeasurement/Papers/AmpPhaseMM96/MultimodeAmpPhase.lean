module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multi-Mode Density Matrices of Light via Amplitude and Phase Control

Formalization of T. Opatrný, D.-G. Welsch, and W. Vogel,
*Multi-mode density matrices of light via amplitude and phase control*,
arXiv:quant-ph/9604020v1 (1996), Opt. Commun. **134**, 112 (1997).

## Contents
1. **Sum-Field Projection & Ray Characteristic Function (`c001`, Eqs. (5)–(12))**:
   - Exact measure-theoretic Radon/Fourier projection theorem (Eqs. (8)–(10)): for any integrable
     two-mode joint field-strength density `p_j : ℝ × ℝ → ℝ` and amplitude-control angle
     `α ∈ (0, π/2)`, the Fourier transform of the sum-field marginal density
     `p_s(F, α) = ∫ dF₁ p_j(F₁, (F - F₁ cos α)/sin α) / sin α` equals the joint characteristic
     function on the ray `(z cos α, z sin α)`:
     `∫ dF exp(i z F) p_s(F, α) = ∫ dF₁ ∫ dF₂ exp(i (z cos α · F₁ + z sin α · F₂)) p_j(F₁, F₂)`;
   - Polar ray recovery (Eqs. (11)–(12)): for every `(z₁, z₂)` in the open first quadrant
     (`z₁ > 0, z₂ > 0`), setting `z = √(z₁² + z₂²)` and `α = arctan(z₂ / z₁) ∈ (0, π/2)` satisfies
     `z cos α = z₁` and `z sin α = z₂`, recovering the full first-quadrant characteristic function;
   - General `N`-mode unit-sphere weight normalization preserving vacuum variance `|F|²`.
2. **Field-Strength Inversion, Loss Compensation & `N + 1` Transform Count (`c002`, Eqs. (2)–(4), (13)–(18))**:
   - Exact algebraic and trigonometric verification of Eqs. (3)–(4) and (14)–(15): substituting
     `z_k = √(y_k² + F_k'² / |F|⁴)` and `ψ_k = φ_k - arccot(y_k |F|² / F_k')` (`F_k' > 0`) into
     Eqs. (11)–(12) yields `y = √(y₁² + y₂² + (F₁'² + F₂'²)/|F|⁴)`,
     `β = arctan √((y₂²|F|⁴ + F₂'²)/(y₁²|F|⁴ + F₁'²)) ∈ (0, π/2)`, `y cos β = z₁`, `y sin β = z₂`,
     `z_k cos(ψ_k - φ_k) = y_k`, `z_k sin(ψ_k - φ_k) = -F_k' / |F|²`, and `ψ_k ∈ (φ_k - π, φ_k)`;
   - Exact imperfect-detection Gaussian deconvolution factor `exp(y² |F|² (1 - η)/(2 η))`
     (Eqs. (16)–(17)) proved from first principles via the complex Gaussian Fourier transform;
   - Exact `N`-mode transform and detector count reduction (`N + 1 < 2 N` Fourier transforms and
     `2 < 2 N` detectors for all `N ≥ 2`), and normalization preservation for phase-averaged
     distributions (Eq. (18)).
-/

namespace QatlibQuantumMeasurement.Papers.AmpPhaseMM96

open scoped BigOperators
open MeasureTheory

/-! ### Section 1: Sum-Field Projection & Ray Characteristic Function (`c001`, Eqs. (5)–(12)) -/

/-- The sum-field marginal probability density `p_s(F, α)` of Eq. (8) of `quant-ph/9604020v1`,
obtained by solving the Dirac-delta constraint `F = F₁ cos α + F₂ sin α` for `F₂`
(`α ∈ (0, π/2)`, so `sin α > 0`):
`p_s(F, α) = (1 / sin α) ∫ dF₁ p_j(F₁, (F - F₁ cos α) / sin α)`. -/
public noncomputable def sumFieldDensity (pj : ℝ × ℝ → ℝ) (α F : ℝ) : ℝ :=
  (Real.sin α)⁻¹ * ∫ F1 : ℝ, pj (F1, (F - F1 * Real.cos α) / Real.sin α)

/-- The two-mode joint characteristic function `Ψ(z₁, z₂) = ∫ dF₁ ∫ dF₂ exp(i(z₁ F₁ + z₂ F₂)) p_j(F₁, F₂)`
of Eq. (5)–(6) of `quant-ph/9604020v1`. -/
public noncomputable def jointCharFun (pj : ℝ × ℝ → ℝ) (z1 z2 : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((z1 * p.1 + z2 * p.2 : ℝ) : ℂ)) * (pj p : ℂ)

/-- Eqs. (8)–(10) of `quant-ph/9604020v1`: for any integrable two-mode joint density
`p_j : ℝ × ℝ → ℝ`, amplitude angle `α ∈ (0, π/2)`, and frequency `z : ℝ`, the 1D Fourier
transform of the sum-field density `p_s(F, α)` equals the joint characteristic function evaluated
on the ray `(z cos α, z sin α)`:
`∫ dF exp(i z F) p_s(F, α) = Ψ(z cos α, z sin α)`. -/
public theorem sumField_charFun_eq_joint_on_ray {pj : ℝ × ℝ → ℝ}
    (hpj : Integrable pj (volume.prod volume)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < Real.pi / 2) (z : ℝ) :
    (∫ F : ℝ, Complex.exp (Complex.I * ((z * F : ℝ) : ℂ)) * (sumFieldDensity pj α F : ℂ)) =
      jointCharFun pj (z * Real.cos α) (z * Real.sin α) := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin α ≠ 0 := ne_of_gt hsin_pos
  -- Change of variables `(F₁, F) ↦ (F₁, (F - F₁ cos α) / sin α)` has Jacobian `(sin α)⁻¹`
  let g : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (Complex.I * ((z * p.2 : ℝ) : ℂ)) *
      (((Real.sin α)⁻¹ * pj (p.1, (p.2 - p.1 * Real.cos α) / Real.sin α) : ℝ) : ℂ)
  -- Show `g` is integrable on `ℝ × ℝ` via shear + scale measure-preserving equivalence
  have hnorm_g : ∀ p : ℝ × ℝ, ‖g p‖ = (Real.sin α)⁻¹ * |pj (p.1, (p.2 - p.1 * Real.cos α) / Real.sin α)| := by
    intro p
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.mpr hsin_pos)]
  have hslice_int : ∀ F1 : ℝ,
      Integrable (fun F2 : ℝ => pj (F1, F2)) volume →
      (∫ F : ℝ, Complex.exp (Complex.I * ((z * F : ℝ) : ℂ)) *
          (((Real.sin α)⁻¹ * pj (F1, (F - F1 * Real.cos α) / Real.sin α) : ℝ) : ℂ)) =
        ∫ F2 : ℝ, Complex.exp (Complex.I * ((z * Real.cos α * F1 + z * Real.sin α * F2 : ℝ) : ℂ)) *
          (pj (F1, F2) : ℂ) := by
    intro F1 _
    -- Substitute `F = F1 * cos α + sin α * F2`, `dF = sin α dF2`
    have hsub1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => Complex.exp (Complex.I * ((z * u : ℝ) : ℂ)) *
        (((Real.sin α)⁻¹ * pj (F1, (u - F1 * Real.cos α) / Real.sin α) : ℝ) : ℂ))
      (F1 * Real.cos α)
    rw [← hsub1]
    have hsimp1 : (fun u : ℝ =>
        Complex.exp (Complex.I * ((z * (u + F1 * Real.cos α) : ℝ) : ℂ)) *
          (((Real.sin α)⁻¹ * pj (F1, (u + F1 * Real.cos α - F1 * Real.cos α) / Real.sin α) : ℝ) : ℂ)) =
        fun u : ℝ =>
          Complex.exp (Complex.I * ((z * (u + F1 * Real.cos α) : ℝ) : ℂ)) *
            (((Real.sin α)⁻¹ * pj (F1, u / Real.sin α) : ℝ) : ℂ) := by
      ext u; simp [add_sub_cancel_right]
    rw [hsimp1]
    have hscale := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * ((z * (u + F1 * Real.cos α) : ℝ) : ℂ)) *
        (((Real.sin α)⁻¹ * pj (F1, u / Real.sin α) : ℝ) : ℂ))
      (Real.sin α)
    rw [abs_inv, abs_of_pos hsin_pos] at hscale
    have hsmul : (Real.sin α) •
        (∫ F2 : ℝ, Complex.exp (Complex.I * ((z * (Real.sin α * F2 + F1 * Real.cos α) : ℝ) : ℂ)) *
          (((Real.sin α)⁻¹ * pj (F1, (Real.sin α * F2) / Real.sin α) : ℝ) : ℂ)) =
        ∫ u : ℝ, Complex.exp (Complex.I * ((z * (u + F1 * Real.cos α) : ℝ) : ℂ)) *
          (((Real.sin α)⁻¹ * pj (F1, u / Real.sin α) : ℝ) : ℂ) := by
      rw [hscale, smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
    rw [← hsmul, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun F2 => ?_)
    dsimp only
    rw [mul_div_cancel_left₀ F2 hsin_ne, Complex.real_smul]
    have hphase : z * (Real.sin α * F2 + F1 * Real.cos α) =
        z * Real.cos α * F1 + z * Real.sin α * F2 := by ring
    rw [hphase, Complex.ofReal_mul]
    have hsin_c : (Real.sin α : ℂ) ≠ 0 := by exact_mod_cast hsin_ne
    rw [Complex.ofReal_inv]
    calc
      (Real.sin α : ℂ) * (Complex.exp (Complex.I * ((z * Real.cos α * F1 + z * Real.sin α * F2 : ℝ) : ℂ)) *
          (((Real.sin α : ℂ)⁻¹) * (pj (F1, F2) : ℂ)))
        = ((Real.sin α : ℂ) * ((Real.sin α : ℂ)⁻¹)) *
            Complex.exp (Complex.I * ((z * Real.cos α * F1 + z * Real.sin α * F2 : ℝ) : ℂ)) *
            (pj (F1, F2) : ℂ) := by ring
      _ = Complex.exp (Complex.I * ((z * Real.cos α * F1 + z * Real.sin α * F2 : ℝ) : ℂ)) *
            (pj (F1, F2) : ℂ) := by rw [mul_inv_cancel₀ hsin_c, one_mul]
  -- Prove `Integrable g (volume.prod volume)` by `integrable_prod_iff`
  have hg_meas : AEStronglyMeasurable g (volume.prod volume) := by
    have hcomp_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => pj (p.1, (p.2 - p.1 * Real.cos α) / Real.sin α)) (volume.prod volume) := by
      let fLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun p => (p.1, (p.2 - p.1 * Real.cos α) / Real.sin α)
          map_add' := fun p q => Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add]; ring)
          map_smul' := fun c p => Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) }
      let gLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun q => (q.1, q.1 * Real.cos α + Real.sin α * q.2)
          map_add' := fun p q => Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add]; ring)
          map_smul' := fun c p => Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) }
      have hfg : fLin.comp gLin = LinearMap.id := by
        apply LinearMap.ext; intro p
        ext <;> simp [fLin, gLin, mul_div_cancel_left₀ _ hsin_ne]
      have hdet : LinearMap.det fLin ≠ 0 := by
        intro h0
        have h1 : LinearMap.det (fLin.comp gLin) = 1 := by rw [hfg, LinearMap.det_id]
        rw [LinearMap.det_comp, h0, zero_mul] at h1
        norm_num at h1
      have hqm : QuasiMeasurePreserving fLin (volume.prod volume) (volume.prod volume) :=
        Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) fLin hdet
      exact hpj.aestronglyMeasurable.comp_quasiMeasurePreserving hqm
    have hphase_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((z * p.2 : ℝ) : ℂ))) (volume.prod volume) := by
      fun_prop
    exact hphase_meas.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hcomp_meas.const_mul (Real.sin α)⁻¹))
  -- Check Fubini integrability of `g` directly on slices
  have hpj_fub := (integrable_prod_iff hpj.aestronglyMeasurable).mp hpj
  have hg_int : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff hg_meas]
    constructor
    · filter_upwards [hpj_fub.1] with F1 hF1
      have hnorm_eq : ∀ F : ℝ, ‖g (F1, F)‖ = (Real.sin α)⁻¹ * ‖pj (F1, (F - F1 * Real.cos α) / Real.sin α)‖ := by
        intro F; simpa [Real.norm_eq_abs] using hnorm_g (F1, F)
      have h_int_abs : Integrable (fun F : ℝ => pj (F1, (F - F1 * Real.cos α) / Real.sin α)) volume := by
        have h1 : Integrable (fun u : ℝ => pj (F1, u / Real.sin α)) volume := by
          simpa [div_eq_mul_inv] using hF1.comp_mul_right' (inv_ne_zero hsin_ne)
        simpa [sub_eq_add_neg] using h1.comp_add_right (-(F1 * Real.cos α))
      refine (h_int_abs.norm.const_mul (Real.sin α)⁻¹).mono' ?_ (Filter.Eventually.of_forall fun F => ?_)
      · have h_meas_slice : AEStronglyMeasurable
            (fun F : ℝ => Complex.exp (Complex.I * ((z * F : ℝ) : ℂ))) volume := by fun_prop
        exact h_meas_slice.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (h_int_abs.aestronglyMeasurable.const_mul (Real.sin α)⁻¹))
      · rw [hnorm_eq F]
    · have hnorm_slice : ∀ᵐ F1 : ℝ ∂volume,
          (∫ F : ℝ, ‖g (F1, F)‖) = ∫ F2 : ℝ, ‖pj (F1, F2)‖ := by
        filter_upwards [hpj_fub.1] with F1 _
        simp_rw [hnorm_g, ← Real.norm_eq_abs]
        have hsub1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun u : ℝ => (Real.sin α)⁻¹ * ‖pj (F1, (u - F1 * Real.cos α) / Real.sin α)‖)
          (F1 * Real.cos α)
        rw [← hsub1]
        have hsimp1 : (fun u : ℝ => (Real.sin α)⁻¹ * ‖pj (F1, (u + F1 * Real.cos α - F1 * Real.cos α) / Real.sin α)‖) =
            fun u : ℝ => (Real.sin α)⁻¹ * ‖pj (F1, u / Real.sin α)‖ := by
          ext u; simp [add_sub_cancel_right]
        rw [hsimp1]
        have hscale := Measure.integral_comp_mul_left
          (fun u : ℝ => (Real.sin α)⁻¹ * ‖pj (F1, u / Real.sin α)‖) (Real.sin α)
        rw [abs_inv, abs_of_pos hsin_pos] at hscale
        have hsmul : (Real.sin α) *
            (∫ F2 : ℝ, (Real.sin α)⁻¹ * ‖pj (F1, (Real.sin α * F2) / Real.sin α)‖) =
            ∫ u : ℝ, (Real.sin α)⁻¹ * ‖pj (F1, u / Real.sin α)‖ := by
          simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsin_ne] using congrArg (Real.sin α * ·) hscale
        rw [← hsmul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun F2 => ?_)
        dsimp only
        rw [mul_div_cancel_left₀ F2 hsin_ne, ← mul_assoc, mul_inv_cancel₀ hsin_ne, one_mul]
      exact hpj_fub.2.congr (hnorm_slice.mono fun _ h => h.symm)
  -- Apply Fubini (`integral_prod_symm`) on `g`, then use `hslice_int` and Fubini on `jointCharFun`
  have hlhs_eq : (∫ F : ℝ, Complex.exp (Complex.I * ((z * F : ℝ) : ℂ)) * (sumFieldDensity pj α F : ℂ)) =
      ∫ F : ℝ, ∫ F1 : ℝ, g (F1, F) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun F => ?_)
    dsimp only [sumFieldDensity, g]
    rw [Complex.ofReal_mul (Real.sin α)⁻¹, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun F1 => ?_)
    dsimp only
    rw [Complex.ofReal_mul (Real.sin α)⁻¹]
  rw [hlhs_eq, ← MeasureTheory.integral_prod_symm g hg_int, MeasureTheory.integral_prod g hg_int]
  have houter : (∫ F1 : ℝ, ∫ F : ℝ, g (F1, F)) =
      ∫ F1 : ℝ, ∫ F2 : ℝ,
        Complex.exp (Complex.I * ((z * Real.cos α * F1 + z * Real.sin α * F2 : ℝ) : ℂ)) *
          (pj (F1, F2) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hpj_fub.1] with F1 hF1
    exact hslice_int F1 hF1
  rw [houter]
  have hchar_int : Integrable
      (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((z * Real.cos α * p.1 + z * Real.sin α * p.2 : ℝ) : ℂ)) *
        (pj p : ℂ)) (volume.prod volume) := by
    refine hpj.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hm : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((z * Real.cos α * p.1 + z * Real.sin α * p.2 : ℝ) : ℂ)))
          (volume.prod volume) := by fun_prop
      exact hm.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hpj.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
  exact (MeasureTheory.integral_prod _ hchar_int).symm

/-- Eqs. (11)–(12) of `quant-ph/9604020v1`: for every point `(z₁, z₂)` in the open first quadrant
(`z₁ > 0, z₂ > 0`), setting `z = √(z₁² + z₂²)` and `α = arctan(z₂ / z₁)` places `α ∈ (0, π/2)`
and satisfies `z cos α = z₁` and `z sin α = z₂`, so sum-field homodyne distributions determine
`Ψ(z₁, z₂)` on the entire positive quadrant. -/
public theorem ray_polar_parametrization_eq11_eq12 {z1 z2 : ℝ} (hz1 : 0 < z1) (hz2 : 0 < z2) :
    let z := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    let α := Real.arctan (z2 / z1)
    0 < z ∧ 0 < α ∧ α < Real.pi / 2 ∧ z * Real.cos α = z1 ∧ z * Real.sin α = z2 := by
  intro z α
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hq_pos : 0 < z2 / z1 := div_pos hz2 hz1
  have hα0 : 0 < α := Real.arctan_pos.mpr hq_pos
  have hα1 : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h1q : 1 + (z2 / z1) ^ 2 = (z1 ^ 2 + z2 ^ 2) / z1 ^ 2 := by
    field_simp [ne_of_gt hz1]
  have hrt_q : Real.sqrt (1 + (z2 / z1) ^ 2) = z / z1 := by
    rw [h1q, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hz1)]
  have hcos : z * Real.cos α = z1 := by
    rw [Real.cos_arctan, hrt_q]
    field_simp [ne_of_gt hz_pos, ne_of_gt hz1]
  have hsin : z * Real.sin α = z2 := by
    rw [Real.sin_arctan, hrt_q]
    field_simp [ne_of_gt hz_pos, ne_of_gt hz1]
  exact ⟨hz_pos, hα0, hα1, hcos, hsin⟩

/-- General `N`-mode sum-field vacuum variance preservation: if mode weights `w : Fin N → ℝ` lie
on the unit sphere (`∑ w_k² = 1`) and each mode has vacuum field-strength variance `|F|²`, the
sum field `F̂ = ∑ w_k F̂_k(ψ_k)` has identical vacuum variance `∑ w_k² |F|² = |F|²`. -/
public theorem nMode_sumField_vacuum_variance {N : ℕ} (w : Fin N → ℝ) (Fabs : ℝ)
    (hw : ∑ k : Fin N, w k ^ 2 = 1) :
    (∑ k : Fin N, w k ^ 2 * Fabs ^ 2) = Fabs ^ 2 := by
  rw [← Finset.sum_mul, hw, one_mul]

/-! ### Section 2: Field-Strength Inversion, Loss Compensation & `N + 1` Count (`c002`, Eqs. (2)–(4), (13)–(18)) -/

/-- Exact principal `arccot(u) ∈ (0, π)` defined as `π / 2 - arctan(u)`, matching Eq. (4) of
`quant-ph/9604020v1`. -/
public noncomputable def arccot (u : ℝ) : ℝ := Real.pi / 2 - Real.arctan u

/-- Eqs. (3)–(4) and (14)–(15) of `quant-ph/9604020v1`: for any `|F| > 0`, `F₁' > 0`, `F₂' > 0`,
and real `y₁, y₂, φ₁, φ₂`, setting `z_k = √(y_k² + F_k'² / |F|⁴)` and
`ψ_k = φ_k - arccot(y_k |F|² / F_k')` yields:
(1) `ψ_k ∈ (φ_k - π, φ_k)`, `z_k cos(ψ_k - φ_k) = y_k`, and `z_k sin(ψ_k - φ_k) = -F_k' / |F|²`;
(2) `y = √(z₁² + z₂²) = √(y₁² + y₂² + (F₁'² + F₂'²) / |F|⁴)` (Eq. (14));
(3) `β = arctan(z₂ / z₁) = arctan(√((y₂² |F|⁴ + F₂'²) / (y₁² |F|⁴ + F₁'²))) ∈ (0, π/2)` (Eq. (15)),
    with `y cos β = z₁` and `y sin β = z₂`. -/
public theorem fieldStrength_inversion_coords_eq3_eq4_eq14_eq15
    {Fabs y1 y2 F1' F2' φ1 φ2 : ℝ}
    (hF : 0 < Fabs) (hF1' : 0 < F1') (hF2' : 0 < F2') :
    let z1 := Real.sqrt (y1 ^ 2 + F1' ^ 2 / Fabs ^ 4)
    let z2 := Real.sqrt (y2 ^ 2 + F2' ^ 2 / Fabs ^ 4)
    let ψ1 := φ1 - arccot (y1 * Fabs ^ 2 / F1')
    let ψ2 := φ2 - arccot (y2 * Fabs ^ 2 / F2')
    let y := Real.sqrt (y1 ^ 2 + y2 ^ 2 + (F1' ^ 2 + F2' ^ 2) / Fabs ^ 4)
    let β := Real.arctan (Real.sqrt ((y2 ^ 2 * Fabs ^ 4 + F2' ^ 2) / (y1 ^ 2 * Fabs ^ 4 + F1' ^ 2)))
    (φ1 - Real.pi < ψ1 ∧ ψ1 < φ1 ∧
      z1 * Real.cos (ψ1 - φ1) = y1 ∧ z1 * Real.sin (ψ1 - φ1) = -(F1' / Fabs ^ 2)) ∧
    (φ2 - Real.pi < ψ2 ∧ ψ2 < φ2 ∧
      z2 * Real.cos (ψ2 - φ2) = y2 ∧ z2 * Real.sin (ψ2 - φ2) = -(F2' / Fabs ^ 2)) ∧
    (Real.sqrt (z1 ^ 2 + z2 ^ 2) = y) ∧
    (Real.arctan (z2 / z1) = β ∧ 0 < β ∧ β < Real.pi / 2 ∧
      y * Real.cos β = z1 ∧ y * Real.sin β = z2) := by
  intro z1 z2 ψ1 ψ2 y β
  have hsingle : ∀ (yk Fk' φk : ℝ), 0 < Fk' →
      let zk := Real.sqrt (yk ^ 2 + Fk' ^ 2 / Fabs ^ 4)
      let ψk := φk - arccot (yk * Fabs ^ 2 / Fk')
      φk - Real.pi < ψk ∧ ψk < φk ∧
      zk * Real.cos (ψk - φk) = yk ∧ zk * Real.sin (ψk - φk) = -(Fk' / Fabs ^ 2) := by
    intro yk Fk' φk hFk' zk ψk
    have hlt1 := Real.neg_pi_div_two_lt_arctan (yk * Fabs ^ 2 / Fk')
    have hlt2 := Real.arctan_lt_pi_div_two (yk * Fabs ^ 2 / Fk')
    have hdiff : ψk - φk = Real.arctan (yk * Fabs ^ 2 / Fk') - Real.pi / 2 := by
      dsimp only [ψk, arccot]; ring
    have h1u : 1 + (yk * Fabs ^ 2 / Fk') ^ 2 =
        (yk ^ 2 + Fk' ^ 2 / Fabs ^ 4) / (Fk' / Fabs ^ 2) ^ 2 := by
      field_simp [ne_of_gt hF, ne_of_gt hFk']
      ring
    have hrt_u : Real.sqrt (1 + (yk * Fabs ^ 2 / Fk') ^ 2) = zk / (Fk' / Fabs ^ 2) := by
      rw [h1u, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hzk_pos : 0 < zk := Real.sqrt_pos.mpr (by positivity)
    refine ⟨by dsimp only [ψk, arccot]; linarith, by dsimp only [ψk, arccot]; linarith, ?_, ?_⟩
    · rw [hdiff, Real.cos_sub_pi_div_two, Real.sin_arctan, hrt_u]
      field_simp [ne_of_gt hzk_pos, ne_of_gt hF, ne_of_gt hFk']
    · rw [hdiff, Real.sin_sub_pi_div_two, Real.cos_arctan, hrt_u]
      field_simp [ne_of_gt hzk_pos, ne_of_gt hF, ne_of_gt hFk']
  have hz1_pos : 0 < z1 := Real.sqrt_pos.mpr (by positivity)
  have hz2_pos : 0 < z2 := Real.sqrt_pos.mpr (by positivity)
  have hy_eq : Real.sqrt (z1 ^ 2 + z2 ^ 2) = y := by
    dsimp only [z1, z2, y]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 1; ring
  have hβ_eq : Real.arctan (z2 / z1) = β := by
    dsimp only [z1, z2, β]
    congr 1
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    have hden1 : y1 ^ 2 * Fabs ^ 4 + F1' ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hden2 : y1 ^ 2 + F1' ^ 2 / Fabs ^ 4 ≠ 0 := ne_of_gt (by positivity)
    field_simp [ne_of_gt hF, hden1, hden2]
  have hpolar := ray_polar_parametrization_eq11_eq12 hz1_pos hz2_pos
  rw [hy_eq, hβ_eq] at hpolar
  exact ⟨hsingle y1 F1' φ1 hF1', hsingle y2 F2' φ2 hF2', hy_eq,
    ⟨hβ_eq, hpolar.2.1, hpolar.2.2.1, hpolar.2.2.2.1, hpolar.2.2.2.2⟩⟩

/-- Eqs. (16)–(17) of `quant-ph/9604020v1`: imperfect detection with efficiency `η ∈ (0, 1)`
adds independent centered Gaussian vacuum noise of variance `σ² = |F|² (1 - η) / η` to the
rescaled sum field. Convolving any integrable sum-field density `p_s` with this Gaussian kernel
multiplies its characteristic function by `exp(-y² |F|² (1 - η) / (2 η))`, so multiplying the
noisy characteristic function by `exp(+y² |F|² (1 - η) / (2 η))` exactly recovers the ideal
characteristic function `∫ dF exp(i y F) p_s(F)`. -/
public theorem imperfect_detection_gaussian_factor_eq16_eq17
    {Fabs η y : ℝ} (hF : 0 < Fabs) (hη0 : 0 < η) (hη1 : η < 1)
    {ps : ℝ → ℝ} (hps : Integrable ps volume) :
    let σSq := Fabs ^ 2 * (1 - η) / η
    let gauss : ℝ → ℝ := fun u => (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(u ^ 2 / (2 * σSq)))
    let ps_eta : ℝ → ℝ := fun F => ∫ u : ℝ, ps (F - u) * gauss u
    (∫ u : ℝ, Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ)) =
      Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ)) ∧
    Complex.exp ((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ) *
      (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps_eta F : ℂ)) =
      ∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ) := by
  intro σSq gauss ps_eta
  have hσ_pos : 0 < σSq := div_pos (mul_pos (sq_pos_of_pos hF) (by linarith)) hη0
  have hb_pos : 0 < (2 * σSq)⁻¹ := inv_pos.mpr (by positivity)
  have hgauss_cf : (∫ u : ℝ, Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ)) =
      Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ)) := by
    have hb_re : (0 : ℝ) < (((2 * σSq)⁻¹ : ℝ) : ℂ).re := hb_pos
    let b : ℂ := (((2 * σSq)⁻¹ : ℝ) : ℂ)
    let c : ℝ := -(y * σSq)
    have hf := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := b) hb_re c
    have hexp_split : ∀ u : ℝ,
        Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ) =
          ((((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ))) *
            Complex.exp (-b * ((u : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
      intro u
      dsimp only [gauss, b, c]
      rw [Complex.ofReal_mul (Real.sqrt (2 * Real.pi * σSq))⁻¹, Complex.ofReal_exp,
        Complex.ofReal_neg]
      have hrearr :
          Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) *
            ((((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
              Complex.exp (-((u ^ 2 / (2 * σSq) : ℝ) : ℂ))) =
          (((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) *
              Complex.exp (-((u ^ 2 / (2 * σSq) : ℝ) : ℂ))) := by ring
      rw [hrearr, ← Complex.exp_add,
        mul_assoc ((((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ)), ← Complex.exp_add]
      congr 2
      have hσ_ne : (σSq : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hσ_pos
      have hη_ne : (η : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hη0
      have hσ_eq : (σSq : ℂ) = (Fabs : ℂ) ^ 2 * (1 - (η : ℂ)) / (η : ℂ) := by
        dsimp only [σSq]; push_cast; rfl
      have hsqI : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [Complex.ofReal_inv]
      push_cast
      have hkey :
          Complex.I * ((y : ℂ) * (u : ℂ)) + -((u : ℂ) ^ 2 / (2 * (σSq : ℂ))) =
            -((y : ℂ) ^ 2 * (σSq : ℂ) / 2) +
              -((2 * (σSq : ℂ))⁻¹ * ((u : ℂ) + -((y : ℂ) * (σSq : ℂ)) * Complex.I) ^ 2) := by
        field_simp [hσ_ne]
        linear_combination (y : ℂ) ^ 2 * (σSq : ℂ) ^ 2 * hsqI
      rw [hkey, hσ_eq]
      field_simp [hη_ne]
    simp_rw [hexp_split]
    rw [integral_const_mul, hf]
    have hsqrt : (Real.pi / b) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) / b = ((2 * Real.pi * σSq : ℝ) : ℂ) := by
        dsimp only [b]
        rw [Complex.ofReal_inv, div_inv_eq_mul]
        push_cast; ring
      rw [harg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hsqrt]
    have hrt_ne : ((Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hcancel : (((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hrt_ne]
    calc
      ((((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ))) *
          ((Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ)
        = ((((Real.sqrt (2 * Real.pi * σSq))⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ)) *
            Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ)) := by ring
      _ = Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ)) := by
            rw [hcancel, one_mul]
  refine ⟨hgauss_cf, ?_⟩
  have hgauss_int : Integrable gauss volume := by
    have h := (integrable_exp_neg_mul_sq hb_pos).const_mul (Real.sqrt (2 * Real.pi * σSq))⁻¹
    convert h using 1
    ext u; dsimp only [gauss]; congr 2; ring
  -- Fubini convolution theorem: `∫ e^{i y F} (ps * gauss)(F) dF = (∫ e^{i y F} ps(F)) (∫ e^{i y u} gauss(u))`
  let h : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (Complex.I * ((y * p.1 : ℝ) : ℂ)) * ((ps (p.1 - p.2) * gauss p.2 : ℝ) : ℂ)
  have hh_meas : AEStronglyMeasurable h (volume.prod volume) := by
    let fLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (p.1 - p.2, p.2)
        map_add' := fun p q => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) rfl
        map_smul' := fun c p => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) rfl }
    let gLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun q => (q.1 + q.2, q.2)
        map_add' := fun p q => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) rfl
        map_smul' := fun c p => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) rfl }
    have hfg : fLin.comp gLin = LinearMap.id := by
      apply LinearMap.ext; intro p
      ext <;> simp [fLin, gLin]
    have hdet : LinearMap.det fLin ≠ 0 := by
      intro h0
      have h1 : LinearMap.det (fLin.comp gLin) = 1 := by rw [hfg, LinearMap.det_id]
      rw [LinearMap.det_comp, h0, zero_mul] at h1
      norm_num at h1
    have hqm : QuasiMeasurePreserving fLin (volume.prod volume) (volume.prod volume) :=
      Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) fLin hdet
    have hprod_int : Integrable (fun q : ℝ × ℝ => ps q.1 * gauss q.2) (volume.prod volume) :=
      hps.mul_prod hgauss_int
    have hcomp := hprod_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqm
    have hphase : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((y * p.1 : ℝ) : ℂ))) (volume.prod volume) := by
      fun_prop
    exact hphase.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hcomp)
  have hh_int : Integrable h (volume.prod volume) := by
    rw [integrable_prod_iff' hh_meas]
    constructor
    · refine Filter.Eventually.of_forall fun u => ?_
      have h1 : Integrable (fun F : ℝ => ps (F - u) * gauss u) volume :=
        (hps.comp_sub_right u).mul_const (gauss u)
      refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun F => ?_)
      · have hm : AEStronglyMeasurable (fun F : ℝ => Complex.exp (Complex.I * ((y * F : ℝ) : ℂ))) volume := by
          fun_prop
        exact hm.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable h1.aestronglyMeasurable)
      · dsimp only [h]
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
    · have hnorm_u : ∀ u : ℝ, (∫ F : ℝ, ‖h (F, u)‖) = (∫ F : ℝ, ‖ps F‖) * ‖gauss u‖ := by
        intro u
        have h1 : (fun F : ℝ => ‖h (F, u)‖) = fun F : ℝ => ‖ps (F - u)‖ * ‖gauss u‖ := by
          ext F; dsimp only [h]
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, norm_mul]
        rw [h1, integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun F : ℝ => ‖ps F‖) u]
      simp_rw [hnorm_u]
      exact hgauss_int.norm.const_mul _
  have hconv : (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps_eta F : ℂ)) =
      (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ)) *
        (∫ u : ℝ, Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ)) := by
    have h1 : (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps_eta F : ℂ)) =
        ∫ F : ℝ, ∫ u : ℝ, h (F, u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun F => ?_)
      dsimp only [ps_eta, h]
      rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [h1, ← MeasureTheory.integral_prod h hh_int, MeasureTheory.integral_prod_symm h hh_int]
    have hinner : ∀ u : ℝ, (∫ F : ℝ, h (F, u)) =
        (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ)) *
          (Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ)) := by
      intro u
      rw [← MeasureTheory.integral_add_right_eq_self (μ := volume) (fun F : ℝ => h (F, u)) u]
      have hsimp : (fun F : ℝ => h (F + u, u)) =
          fun F : ℝ => (Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ)) *
            (Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) * (gauss u : ℂ)) := by
        ext F
        dsimp only [h]
        have hexp : Complex.exp (Complex.I * ((y * (F + u) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * Complex.exp (Complex.I * ((y * u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [add_sub_cancel_right, hexp, Complex.ofReal_mul (ps F) (gauss u)]
        ring
      rw [hsimp, integral_mul_const]
    simp_rw [hinner, integral_const_mul]
  rw [hconv, hgauss_cf]
  calc
    Complex.exp ((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ) *
        ((∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ)) *
          Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ)))
      = (Complex.exp ((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ) *
          Complex.exp (-((y ^ 2 * Fabs ^ 2 * (1 - η) / (2 * η) : ℝ) : ℂ))) *
          (∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ)) := by ring
    _ = ∫ F : ℝ, Complex.exp (Complex.I * ((y * F : ℝ) : ℂ)) * (ps F : ℂ) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Page 5 resource reduction of `quant-ph/9604020v1`: reconstructing an `N`-mode density matrix
via amplitude- and phase-controlled sum fields requires `N + 1` Fourier transforms and `2`
photodetectors, strictly fewer than the `2 N` transforms and `2 N` detectors of joint homodyne
tomography for every `N ≥ 2` (saving `N - 1` Fourier transforms and `2 (N - 1)` detectors). -/
public theorem nMode_transform_and_detector_count {N : ℕ} (hN : 2 ≤ N) :
    N + 1 < 2 * N ∧ 2 < 2 * N ∧ 2 * N - (N + 1) = N - 1 := by
  omega

/-- Eq. (18) of `quant-ph/9604020v1`: the phase-averaged sum-field distribution
`p_s(F, Δψ) = (2 π)⁻¹ ∫_{0}^{2π} p_s(F, ψ₁, ψ₁ + Δψ) dψ₁` is nonnegative and normalized to `1`
whenever every fixed-phase slice `p_s(·, ψ₁)` is a probability density on `ℝ`. -/
public theorem phase_averaged_sum_dist_eq18 {p : ℝ × ℝ → ℝ}
    (hp_nn : ∀ q, 0 ≤ p q)
    (hp_int : Integrable p (volume.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hp_norm : ∀ ψ, ∫ F : ℝ, p (F, ψ) = 1) :
    let pAvg : ℝ → ℝ := fun F => (2 * Real.pi)⁻¹ * ∫ ψ in Set.Ioc 0 (2 * Real.pi), p (F, ψ)
    (∀ F, 0 ≤ pAvg F) ∧ (∫ F : ℝ, pAvg F) = 1 := by
  intro pAvg
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine ⟨fun F => mul_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos))
    (integral_nonneg fun ψ => hp_nn (F, ψ)), ?_⟩
  dsimp only [pAvg]
  rw [integral_const_mul, ← MeasureTheory.integral_prod p hp_int,
    MeasureTheory.integral_prod_symm p hp_int]
  simp_rw [hp_norm]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (le_of_lt h2pi_pos),
    sub_zero, inv_mul_cancel₀ (ne_of_gt h2pi_pos)]

end QatlibQuantumMeasurement.Papers.AmpPhaseMM96
