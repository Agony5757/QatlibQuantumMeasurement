module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.SphericalScoreMoments
public import QatlibQuantumMeasurement.Papers.MpoTomog24.ThirdMomentTrace

/-! The third spherical tensor moment gives the normalized score variance. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]

/-- The second moment of the score under the true Born law has the
variance correction given by the third tensor moment, Eq. (74). -/
theorem spherical_born_second_moment [Nonempty I] {t : ℕ} (ht : 3 ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0)
    (hR : R.IsHermitian) (hRtr : R.trace = 1) :
    (∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) X)^2) =
      ((Fintype.card I : ℝ)^2 / (((Fintype.card I : ℝ)+1)*((Fintype.card I : ℝ)+2))) *
        (‖X‖^2 + 2 * (X^2 * R).trace.re) := by
  rw [normalized_born_weighted_moment (m := 2) ht P hP hDesign X R hX hR,
    third_mixed_permutation_sum X R hXtr hRtr, Complex.add_re,
    show (X^2).trace.re = ‖X‖^2 by
      rw [pow_two, trace_square_re_eq_frobeniusSq X hX, frobeniusSq_eq_norm_sq],
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  congr 1
  have hD : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Nat.ascFactorial_eq_prod_range]
  norm_num [Finset.prod_range_succ]
  field_simp

/-- For dimension at least two, the normalized score's second moment lies
between one third and three when its traceless direction has unit norm. -/
theorem spherical_born_second_moment_bounds [Nonempty I] {t : ℕ} (ht : 3 ≤ t)
    (hd : 2 ≤ Fintype.card I)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) (hXnorm : ‖X‖ = 1)
    (hR : R.PosSemidef) (hRtr : R.trace = 1) :
    let S := ∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
      ((Fintype.card I : ℝ) * born (P k) X)^2
    1/3 ≤ S ∧ S ≤ 3 := by
  dsimp
  rw [spherical_born_second_moment ht P hP hDesign X R hX hXtr hR.1 hRtr, hXnorm, one_pow]
  let D := (Fintype.card I : ℝ)
  let c := D^2 / ((D+1)*(D+2))
  have hd₂ : 2 ≤ D := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd₀ : 0 ≤ D := by linarith
  have hden : 0 < (D+1)*(D+2) := by positivity
  have hc₀ : 0 ≤ c := div_nonneg (sq_nonneg _) hden.le
  have hc₁ : c ≤ 1 := by
    apply (div_le_one hden).2
    nlinarith only [hd₀]
  have hc₃ : 1/3 ≤ c := by
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_nonneg (show 0 ≤ D-2 by linarith) (show 0 ≤ 2*D+1 by positivity)]
  let q := (X^2 * R).trace.re
  have hq₀ : 0 ≤ q := trace_square_mul_state_nonneg X R hX hR
  have hq₁ : q ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (norm_trace_power_mul_state_le_one X R hX hXnorm.le hR hRtr 2))
  change 1/3 ≤ c * (1+2*q) ∧ c * (1+2*q) ≤ 3
  constructor
  · exact hc₃.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ 1+2*q by linarith only [hq₀]) hc₀)
  · exact (mul_le_mul_of_nonneg_left (show 1+2*q ≤ 3 by linarith only [hq₁]) hc₀).trans
      (by linarith only [hc₁])

end QatlibQuantumMeasurement.Papers.MpoTomog24
