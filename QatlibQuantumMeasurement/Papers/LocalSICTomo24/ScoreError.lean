module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- If `κ` is a positive lower bound for `p` and `q`, `|d| ≤ B`,
`|d - e| ≤ η`, and `|p - q| ≤ δ`, then the scalar quotient error is at
most `η / κ + B * δ / κ^2`. -/
theorem scoreRatio_error
    {κ p q d e B η δ : ℝ}
    (hκ : 0 < κ) (hκp : κ ≤ p) (hκq : κ ≤ q)
    (hd : |d| ≤ B) (hde : |d - e| ≤ η) (hpq : |p - q| ≤ δ) :
    |d / p - e / q| ≤ η / κ + B * δ / κ ^ 2 := by
  have hp : 0 < p := lt_of_lt_of_le hκ hκp
  have hq : 0 < q := lt_of_lt_of_le hκ hκq
  have hB : 0 ≤ B := le_trans (abs_nonneg d) hd
  have hη : 0 ≤ η := le_trans (abs_nonneg (d - e)) hde
  have hδ : 0 ≤ δ := le_trans (abs_nonneg (p - q)) hpq
  have hden : κ ^ 2 ≤ p * q := by
    have h1 : 0 ≤ (p - κ) * q :=
      mul_nonneg (sub_nonneg.mpr hκp) (le_of_lt hq)
    have h2 : 0 ≤ κ * (q - κ) :=
      mul_nonneg (le_of_lt hκ) (sub_nonneg.mpr hκq)
    nlinarith
  have hdecomp :
      d / p - e / q = (d - e) / q + d * (q - p) / (p * q) := by
    field_simp [hp.ne', hq.ne', (mul_pos hp hq).ne']
    ring
  calc
    |d / p - e / q|
        = |(d - e) / q + d * (q - p) / (p * q)| := by rw [hdecomp]
    _ ≤ |(d - e) / q| + |d * (q - p) / (p * q)| := abs_add_le _ _
    _ ≤ η / κ + B * δ / κ ^ 2 := by
      apply add_le_add
      · calc
          |(d - e) / q| = |d - e| / q := by
            rw [abs_div, abs_of_pos hq]
          _ ≤ η / q := div_le_div_of_nonneg_right hde (le_of_lt hq)
          _ ≤ η / κ := div_le_div_of_nonneg_left hη hκ hκq
      · calc
          |d * (q - p) / (p * q)| = |d| * |q - p| / (p * q) := by
            rw [abs_div, abs_mul, abs_of_pos (mul_pos hp hq)]
          _ ≤ B * δ / (p * q) := by
            apply div_le_div_of_nonneg_right
            · have hqp : |q - p| ≤ δ := by
                rw [abs_sub_comm q p]
                exact hpq
              exact mul_le_mul hd hqp (abs_nonneg _) hB
            · exact le_of_lt (mul_pos hp hq)
          _ ≤ B * δ / κ ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hB hδ) (pow_pos hκ 2) hden

/-- Single-factor form: the same lower bound gives `|d / p| ≤ B / κ`. -/
theorem abs_div_le_floor
    {κ p d B : ℝ}
    (hκ : 0 < κ) (hκp : κ ≤ p) (hd : |d| ≤ B) :
    |d / p| ≤ B / κ := by
  have hp : 0 < p := lt_of_lt_of_le hκ hκp
  have hB : 0 ≤ B := le_trans (abs_nonneg d) hd
  calc
    |d / p| = |d| / p := by rw [abs_div, abs_of_pos hp]
    _ ≤ B / p := div_le_div_of_nonneg_right hd (le_of_lt hp)
    _ ≤ B / κ := div_le_div_of_nonneg_left hB hκ hκp


end QatlibQuantumMeasurement.Papers.LocalSICTomo24
