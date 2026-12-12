module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

namespace QatlibQuantumMeasurement.Papers.OptWeakPure17

@[expose] public section

/-- Weak value `w_i = b_i alpha_i / (sum_j b_j alpha_j)` of the projector `|i><i|`, with
pre-selected amplitudes `alpha` and post-selection amplitudes `b`, eq. (1.4) of
1702.00347v1. -/
public noncomputable def weakValue {ι : Type*} [Fintype ι] (b alpha : ι → ℂ) (i : ι) : ℂ :=
  b i * alpha i / ∑ j, b j * alpha j

/-- The weak values of a complete set of projectors sum to one, `sum_i w_i = 1`; this is
`w+ + w- = 1` in eq. (1.4) and `w+ + w0 + w- = 1` in eq. (1.20) of 1702.00347v1. -/
public theorem weakValue_sum_eq_one {ι : Type*} [Fintype ι] (b alpha : ι → ℂ)
    (hS : ∑ j, b j * alpha j ≠ 0) :
    ∑ i, weakValue b alpha i = 1 := by
  simp only [weakValue]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hS

/-- Reconstruction of a pure state from weak values: with `S = sum_j b_j alpha_j` nonzero
and `b_i` nonzero, eq. (1.4) of 1702.00347v1 gives `alpha_i = S (w_i / b_i)`, that is,
`w_i / b_i = alpha_i / S`. -/
public theorem weakValue_reconstruction {ι : Type*} [Fintype ι] (b alpha : ι → ℂ)
    (hS : ∑ j, b j * alpha j ≠ 0) (i : ι) (hb : b i ≠ 0) :
    alpha i = (∑ j, b j * alpha j) * (weakValue b alpha i / b i) := by
  simp only [weakValue]
  field_simp

/-- Denominator identity behind eq. (1.14) of 1702.00347v1: for `p = |b+|^2`,
`q = |b-|^2` with `p + q = 1`, and `w+ = x + i y`, `w- = 1 - w+`,
`q (x^2 + y^2) + p ((1 - x)^2 + y^2) = (x - p)^2 + y^2 + p q`. -/
public theorem qubit_metric_denominator (p q x y : ℝ) (h : p + q = 1) :
    q * (x ^ 2 + y ^ 2) + p * ((1 - x) ^ 2 + y ^ 2) = (x - p) ^ 2 + y ^ 2 + p * q := by
  have hq : q = 1 - p := by linarith
  rw [hq]
  ring

/-- Argument identity for the qubit Kaehler potential, eq. (1.13) of 1702.00347v1:
`|w+ / b+|^2 + |w- / b-|^2 = ((x - p)^2 + y^2 + p q) / (p q)` for `p = |b+|^2`,
`q = |b-|^2` with `p + q = 1`, `w+ = x + i y` and `w- = 1 - w+`. -/
public theorem qubit_kahler_argument (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p + q = 1) :
    (x ^ 2 + y ^ 2) / p + ((1 - x) ^ 2 + y ^ 2) / q
      = ((x - p) ^ 2 + y ^ 2 + p * q) / (p * q) := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hpq0 : p * q ≠ 0 := mul_ne_zero hp0 hq0
  have hden := qubit_metric_denominator p q x y h
  field_simp
  linarith

/-- Qubit Kaehler potential in weak-value coordinates, eq. (1.13) of 1702.00347v1:
`K = 4 log(|w+ / b+|^2 + |w- / b-|^2)`, written in the real coordinates `w+ = x + i y`. -/
public noncomputable def qubitKahler (p q x y : ℝ) : ℝ :=
  4 * Real.log ((x ^ 2 + y ^ 2) / p + ((1 - x) ^ 2 + y ^ 2) / q)

/-- Eq. (1.13) of 1702.00347v1: the qubit Kaehler potential equals
`4 log(((x - p)^2 + y^2 + p q) / (p q))` with `p = |b+|^2`, `q = |b-|^2`, `p + q = 1`. -/
public theorem qubitKahler_eq (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q) (h : p + q = 1) :
    qubitKahler p q x y = 4 * Real.log (((x - p) ^ 2 + y ^ 2 + p * q) / (p * q)) := by
  unfold qubitKahler
  rw [qubit_kahler_argument p q x y hp hq h]

/-- The qubit line element of eq. (1.14) of 1702.00347v1 is positive definite: for
`p, q > 0` the conformal factor `4 p q / ((x - p)^2 + y^2 + p q)^2` is positive. -/
public theorem qubit_metric_pos (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 < 4 * p * q / ((x - p) ^ 2 + y ^ 2 + p * q) ^ 2 := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hnum : 0 < 4 * p * q := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp) hq
  have hdenpos : 0 < (x - p) ^ 2 + y ^ 2 + p * q := by
    have h1 : 0 ≤ (x - p) ^ 2 := sq_nonneg (x - p)
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hden : 0 < ((x - p) ^ 2 + y ^ 2 + p * q) ^ 2 := pow_pos hdenpos 2
  exact div_pos hnum hden

/-- Eq. (1.18) of 1702.00347v1: for `p = |b+|^2`, `q = |b-|^2` with `p + q = 1`, the
qubit ratio obeys `1 / (p q) >= 4`, its minimum at `|b+|^2 = |b-|^2 = 1/2`. -/
public theorem qubit_ratio_lower_bound (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p + q = 1) : 4 ≤ 1 / (p * q) := by
  have hpq : 0 < p * q := mul_pos hp hq
  rw [le_div_iff₀ hpq]
  have hsum : (p + q) ^ 2 = 1 := by rw [h]; norm_num
  have hsq : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
  have hid : 4 * p * q = (p + q) ^ 2 - (p - q) ^ 2 := by ring
  linarith

/-- Strict form of eq. (1.18) of 1702.00347v1: for `p != q` the qubit ratio is strictly
larger than `4`, so the minimum is attained only at `|b+|^2 = |b-|^2 = 1/2`. -/
public theorem qubit_ratio_strict (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : p + q = 1)
    (hne : p ≠ q) : 4 < 1 / (p * q) := by
  have hpq : 0 < p * q := mul_pos hp hq
  rw [lt_div_iff₀ hpq]
  have hsum : (p + q) ^ 2 = 1 := by rw [h]; norm_num
  have hsq : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hid : 4 * p * q = (p + q) ^ 2 - (p - q) ^ 2 := by ring
  linarith

/-- The value `4` in eq. (1.18) of 1702.00347v1 is attained at the mutually unbiased
post-selection `|b+|^2 = |b-|^2 = 1/2`: `1 / ((1/2)(1/2)) = 4`. -/
public theorem qubit_ratio_at_mub : 1 / ((1 / 2 : ℝ) * (1 / 2)) = 4 := by
  norm_num

/-- State-averaged qubit error area of eq. (1.18) of 1702.00347v1 as a function of the
post-selection probabilities `p = |b+|^2`, `q = |b-|^2` and statistical error `Delta`. -/
public noncomputable def qubitAveragedErrorArea (Delta p q : ℝ) : ℝ :=
  16 * Delta ^ 2 * (1 / (p * q))

/-- Eq. (1.18) of 1702.00347v1: the state-averaged qubit error area is bounded below by
`64 Delta_s^2`, its value at the mutually unbiased post-selection `|b+|^2 = |b-|^2 = 1/2`. -/
public theorem qubit_error_area_lower_bound (Delta p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p + q = 1) :
    64 * Delta ^ 2 ≤ qubitAveragedErrorArea Delta p q := by
  have h4 : 4 ≤ 1 / (p * q) := qubit_ratio_lower_bound p q hp hq h
  have hD : 0 ≤ 16 * Delta ^ 2 := by positivity
  calc 64 * Delta ^ 2 = 16 * Delta ^ 2 * 4 := by ring
    _ ≤ 16 * Delta ^ 2 * (1 / (p * q)) := mul_le_mul_of_nonneg_left h4 hD
    _ = qubitAveragedErrorArea Delta p q := rfl

/-- Eq. (1.18) of 1702.00347v1 is attained at the mutually unbiased post-selection
`|b+|^2 = |b-|^2 = 1/2`: `16 Delta_s^2 / ((1/2)(1/2)) = 64 Delta_s^2`. -/
public theorem qubit_error_area_at_mub (Delta : ℝ) :
    qubitAveragedErrorArea Delta (1 / 2) (1 / 2) = 64 * Delta ^ 2 := by
  unfold qubitAveragedErrorArea
  have h : (1 / 2 : ℝ) * (1 / 2) = 4⁻¹ := by norm_num
  rw [h, one_div, inv_inv]
  ring

/-- Eq. (1.32) of 1702.00347v1: for `p = |b+|^2`, `q = |b0|^2`, `r = |b-|^2` with
`p + q + r = 1`, the qutrit ratio obeys `1 / (p q r) >= 27`, its minimum at
`|b+|^2 = |b0|^2 = |b-|^2 = 1/3`. -/
public theorem qutrit_ratio_lower_bound (p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hsum : p + q + r = 1) : 27 ≤ 1 / (p * q * r) := by
  have hpqr : 0 < p * q * r := mul_pos (mul_pos hp hq) hr
  rw [le_div_iff₀ hpqr]
  have hp1 : p < 1 := by linarith
  have hqr : q + r = 1 - p := by linarith
  have h1 : 4 * q * r ≤ (q + r) ^ 2 := by
    have h : 4 * q * r = (q + r) ^ 2 - (q - r) ^ 2 := by ring
    linarith [sq_nonneg (q - r)]
  have h2 : 4 * p * q * r ≤ p * (1 - p) ^ 2 := by
    have hmul : p * (4 * q * r) ≤ p * (q + r) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
    have hqr2 : (q + r) ^ 2 = (1 - p) ^ 2 := by rw [hqr]
    calc 4 * p * q * r = p * (4 * q * r) := by ring
      _ ≤ p * (q + r) ^ 2 := hmul
      _ = p * (1 - p) ^ 2 := by rw [hqr2]
  have h3 : 27 * p * (1 - p) ^ 2 ≤ 4 := by
    have hfac : 4 - 27 * p * (1 - p) ^ 2 = (3 * p - 1) ^ 2 * (4 - 3 * p) := by ring
    have h43 : 0 < 4 - 3 * p := by linarith
    have hnn : 0 ≤ (3 * p - 1) ^ 2 * (4 - 3 * p) :=
      mul_nonneg (sq_nonneg (3 * p - 1)) (le_of_lt h43)
    linarith
  have h4 : 4 * (27 * p * q * r) ≤ 4 := by
    calc 4 * (27 * p * q * r) = 27 * (4 * p * q * r) := by ring
      _ ≤ 27 * (p * (1 - p) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 27)
      _ = 27 * p * (1 - p) ^ 2 := by ring
      _ ≤ 4 := h3
  linarith

/-- The value `27` in eq. (1.32) of 1702.00347v1 is attained at the mutually unbiased
post-selection `|b+|^2 = |b0|^2 = |b-|^2 = 1/3`: `1 / ((1/3)(1/3)(1/3)) = 27`. -/
public theorem qutrit_ratio_at_mub :
    1 / ((1 / 3 : ℝ) * (1 / 3) * (1 / 3)) = 27 := by
  norm_num

/-- State-averaged qutrit error volume of eq. (1.32) of 1702.00347v1 as a function of the
post-selection probabilities `p = |b+|^2`, `q = |b0|^2`, `r = |b-|^2` and statistical
error `Delta`. -/
public noncomputable def qutritAveragedErrorVolume (Delta p q r : ℝ) : ℝ :=
  (4 * Delta ^ 4 / 5) * (1 / (p * q * r))

/-- Eq. (1.32) of 1702.00347v1: the state-averaged qutrit error volume is bounded below by
`(4 Delta_s^4 / 5) 27`, its value at the mutually unbiased post-selection
`|b+|^2 = |b0|^2 = |b-|^2 = 1/3`. -/
public theorem qutrit_error_volume_lower_bound (Delta p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hsum : p + q + r = 1) :
    (4 * Delta ^ 4 / 5) * 27 ≤ qutritAveragedErrorVolume Delta p q r := by
  have h27 : 27 ≤ 1 / (p * q * r) := qutrit_ratio_lower_bound p q r hp hq hr hsum
  have hD : 0 ≤ 4 * Delta ^ 4 / 5 := by positivity
  calc (4 * Delta ^ 4 / 5) * 27 ≤ (4 * Delta ^ 4 / 5) * (1 / (p * q * r)) :=
        mul_le_mul_of_nonneg_left h27 hD
    _ = qutritAveragedErrorVolume Delta p q r := rfl

/-- Eq. (1.32) of 1702.00347v1 is attained at the mutually unbiased post-selection
`|b+|^2 = |b0|^2 = |b-|^2 = 1/3`:
`4 Delta_s^4 / (5 (1/3)(1/3)(1/3)) = (4 Delta_s^4 / 5) 27`. -/
public theorem qutrit_error_volume_at_mub (Delta : ℝ) :
    qutritAveragedErrorVolume Delta (1 / 3) (1 / 3) (1 / 3)
      = (4 * Delta ^ 4 / 5) * 27 := by
  unfold qutritAveragedErrorVolume
  have h : (1 / 3 : ℝ) * (1 / 3) * (1 / 3) = 27⁻¹ := by norm_num
  have hInv : (1 / 27⁻¹ : ℝ) = 27 := by norm_num
  rw [h, hInv]

end

end QatlibQuantumMeasurement.Papers.OptWeakPure17
