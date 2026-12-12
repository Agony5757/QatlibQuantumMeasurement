module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coherent-probe reduction for a single on/off detector

[OverlapTomo17], arXiv:1708.08463v1, Eqs. (8)–(11). The splitter has
real rows (u,v) and (v,−u). Set η₂ = 0 and take one complex mode. We
start with the two-input Husimi integral and integrate the probe out.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.OverlapTomo17

open MeasureTheory Real
noncomputable section

/-- The Gaussian integral after translating the complex probe coordinate. -/
theorem plane_gaussian {b : ℝ} (hb : 0 < b) (c : ℂ) :
    (∫ z : ℂ, exp (-b * ‖z - c‖ ^ 2)) = π / b := by
  rw [integral_sub_right_eq_self (fun z : ℂ => exp (-b * ‖z‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
  norm_num

private theorem square_real {q : ℝ} (hq : 0 ≤ q) (v x y : ℝ) :
    y ^ 2 + q * (x + v * y) ^ 2 =
      (1 + q * v ^ 2) * (y + q * v / (1 + q * v ^ 2) * x) ^ 2 +
        q / (1 + q * v ^ 2) * x ^ 2 := by
  have h : 0 < 1 + q * v ^ 2 := by positivity
  field_simp
  ring

/-- Complete the square simultaneously in the two real quadratures of
the complex probe, retaining the residual Gaussian in the signal. -/
theorem probe_square {q : ℝ} (hq : 0 ≤ q) (v : ℝ) (x y : ℂ) :
    ‖y‖ ^ 2 + q * ‖x + v • y‖ ^ 2 =
      (1 + q * v ^ 2) * ‖y + (q * v / (1 + q * v ^ 2)) • x‖ ^ 2 +
        q / (1 + q * v ^ 2) * ‖x‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination square_real hq v x.re y.re + square_real hq v x.im y.im

/-- The inner integral from Eqs. (8)–(9) with q = η/(1−η). The
normalization 1/π is the single-mode coherent Husimi density. -/
def probe (q v : ℝ) (a β : ℂ) : ℝ :=
  ∫ z : ℂ, (exp (-‖z - β‖ ^ 2) / π) * exp (-q * ‖a + v • z‖ ^ 2)

/-- Exact evaluation of the coherent-probe integral, including its
normalizing determinant. -/
theorem integrate_probe {q : ℝ} (hq : 0 ≤ q) (v : ℝ) (a β : ℂ) :
    probe q v a β =
      exp (-(q / (1 + q * v ^ 2)) * ‖a + v • β‖ ^ 2) / (1 + q * v ^ 2) := by
  let b := 1 + q * v ^ 2
  let x := a + v • β
  let c := β - (q * v / b) • x
  have hb : 0 < b := by unfold b; positivity
  have hx (z : ℂ) : x + v • (z - β) = a + v • z := by
    rw [smul_sub]
    unfold x
    abel
  have hc (z : ℂ) : z - c = z - β + (q * v / b) • x := by
    unfold c
    abel
  have transform (z : ℂ) :
      (exp (-‖z - β‖ ^ 2) / π) * exp (-q * ‖a + v • z‖ ^ 2) =
        (exp (-(q / b) * ‖x‖ ^ 2) / π) * exp (-b * ‖z - c‖ ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, hc, ← hx]
    have hs := probe_square hq v x (z - β)
    unfold b
    congr 2
    linarith
  unfold probe
  simp_rw [transform]
  rw [integral_const_mul, plane_gaussian hb]
  change _ = exp (-(q / b) * ‖x‖ ^ 2) / b
  field_simp [Real.pi_ne_zero]

/-- The prefactor parameter from Eq. (11) for a single detector. -/
def kappa (η u : ℝ) : ℝ := 1 - η * u ^ 2

/-- The two-input no-click law from Eq. (8), after inserting Eq. (9)
and setting the second detector efficiency to zero. -/
def noClick (η u v : ℝ) (Q : ℂ → ℝ) (β : ℂ) : ℝ :=
  ∫ α : ℂ, Q α * probe (η / (1 - η)) v (u • α) β / (1 - η)

/-- The one-mode Weierstrass transform of a signal Husimi function. -/
def blur (w : ℝ) (Q : ℂ → ℝ) (c : ℂ) : ℝ :=
  ∫ α : ℂ, exp (-w * ‖α - c‖ ^ 2) * Q α

/-- A nonnegative blur precision preserves integrability for every
integrable signal, without any smoothness hypothesis on its Husimi density. -/
theorem blur_integrable {w : ℝ} (hw : 0 ≤ w) {Q : ℂ → ℝ} (hQ : Integrable Q)
    (c : ℂ) : Integrable (fun α : ℂ => exp (-w * ‖α - c‖ ^ 2) * Q α) := by
  have hc : Continuous (fun α : ℂ => exp (-w * ‖α - c‖ ^ 2)) := by fun_prop
  apply hQ.norm.mono' (hc.aestronglyMeasurable.mul hQ.aestronglyMeasurable)
  filter_upwards with α
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (sq_nonneg _)))

/-- The admissible efficiency and splitter imply a positive blur precision. -/
theorem kappa_range {η u v : ℝ} (hη : 0 < η) (hlt : η < 1)
    (hu : u ≠ 0) (hrow : u ^ 2 + v ^ 2 = 1) :
    0 < kappa η u ∧ kappa η u < 1 := by
  have hv : 0 ≤ η * v ^ 2 := by positivity
  have h : 0 < η * u ^ 2 := mul_pos hη (sq_pos_of_ne_zero hu)
  unfold kappa
  constructor <;> nlinarith [congrArg (η * ·) hrow]

/-- Eq. (11) as an equality of actual complex-plane integrals for a
one-mode real splitter. An integrable signal is sufficient and the
probe need not have real amplitude. -/
theorem no_click_eq11 {η u v : ℝ} (hη : 0 < η) (hlt : η < 1)
    (hu : u ≠ 0) (hrow : u ^ 2 + v ^ 2 = 1) (Q : ℂ → ℝ) (β : ℂ) :
    noClick η u v Q β = (kappa η u)⁻¹ *
      blur ((1 - kappa η u) / kappa η u) Q (-(v / u) • β) := by
  have hden := sub_pos.mpr hlt
  have hκ := (kappa_range hη hlt hu hrow).1
  have hq := div_pos hη hden
  have hb : 1 + η / (1 - η) * v ^ 2 = kappa η u / (1 - η) := by
    unfold kappa
    field_simp
    linear_combination η * hrow
  have norm (α : ℂ) : ‖u • α + v • β‖ ^ 2 = u ^ 2 * ‖α - -(v / u) • β‖ ^ 2 := by
    have h : u • (α - -(v / u) • β) = u • α + v • β := by
      rw [neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ hu]
    rw [← h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold noClick blur
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with α
  rw [integrate_probe hq.le, hb, norm]
  have he : -(η / (1 - η) / (kappa η u / (1 - η))) *
      (u ^ 2 * ‖α - -(v / u) • β‖ ^ 2) =
      -((1 - kappa η u) / kappa η u) * ‖α - -(v / u) • β‖ ^ 2 := by
    rw [show 1 - kappa η u = η * u ^ 2 by unfold kappa; ring]
    field_simp
  rw [he]
  field_simp

/-- With both splitter ports coupled, the coherent probe can center
the blurred signal at any complex argument. -/
theorem scan_center {η u v : ℝ} (hη : 0 < η) (hlt : η < 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (hrow : u ^ 2 + v ^ 2 = 1) (Q : ℂ → ℝ) (c : ℂ) :
    kappa η u * noClick η u v Q (-(u / v) • c) =
      blur ((1 - kappa η u) / kappa η u) Q c := by
  rw [no_click_eq11 hη hlt hu hrow, smul_smul,
    show -(v / u) * -(u / v) = 1 by field_simp, one_smul,
    mul_inv_cancel_left₀ (kappa_range hη hlt hu hrow).1.ne']

end
end QatlibQuantumMeasurement.Papers.OverlapTomo17
