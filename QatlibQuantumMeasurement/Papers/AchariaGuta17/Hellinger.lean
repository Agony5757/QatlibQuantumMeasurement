module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.AchariaGuta17

/-- The squared Hellinger distance between Bernoulli distributions with
parameters `p` and `q`, written in the square-root form of Eq. (7). -/
noncomputable def hellingerSq (p q : ℝ) : ℝ :=
  (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2

/-- For nonnegative `x` and `y`, the square of the difference of square roots
is at most the absolute difference of the original numbers. -/
theorem sqrt_sub_sq_le_abs_sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  set a := Real.sqrt x with ha
  set b := Real.sqrt y with hb
  have ha0 : 0 ≤ a := by simp [ha]
  have hb0 : 0 ≤ b := by simp [hb]
  have hax : a ^ 2 = x := by simpa [ha] using Real.sq_sqrt hx
  have hby : b ^ 2 = y := by simpa [hb] using Real.sq_sqrt hy
  have hfac : |x - y| = |a - b| * (a + b) := by
    rw [← hax, ← hby]
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    rw [abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  have hle : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  calc
    (a - b) ^ 2 = |a - b| ^ 2 := by rw [sq_abs]
    _ ≤ |a - b| * (a + b) := by
      simpa [pow_two] using
        mul_le_mul_of_nonneg_left hle (abs_nonneg (a - b))
    _ = |x - y| := hfac.symm

/-- Eq. (7): on Bernoulli spectra, the square-root definition of the squared
Hellinger distance expands to
`2 - 2 * (sqrt (p * q) + sqrt ((1 - p) * (1 - q)))`. -/
theorem hellingerSq_eq (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    hellingerSq p q =
      2 - 2 * (Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))) := by
  have hsp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq0
  have h1p : (Real.sqrt (1 - p)) ^ 2 = 1 - p :=
    Real.sq_sqrt (sub_nonneg.mpr hp1)
  have h1q : (Real.sqrt (1 - q)) ^ 2 = 1 - q :=
    Real.sq_sqrt (sub_nonneg.mpr hq1)
  have hpq : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q :=
    Real.sqrt_mul hp0 q
  have h1pq : Real.sqrt ((1 - p) * (1 - q)) =
      Real.sqrt (1 - p) * Real.sqrt (1 - q) :=
    Real.sqrt_mul (sub_nonneg.mpr hp1) (1 - q)
  unfold hellingerSq
  simp only [sub_sq]
  rw [hsp, hsq, h1p, h1q, hpq, h1pq]
  ring

/-- The Bernoulli Hellinger bound following Eq. (7):
`D_H^2(p, q) ≤ 2 * |p - q|` for `p, q` in `[0, 1]`. -/
theorem hellingerSq_le_two_abs_sub (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    hellingerSq p q ≤ 2 * |p - q| := by
  have h1 : (Real.sqrt p - Real.sqrt q) ^ 2 ≤ |p - q| :=
    sqrt_sub_sq_le_abs_sub p q hp0 hq0
  have h2 : (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 ≤ |p - q| := by
    have h := sqrt_sub_sq_le_abs_sub (1 - p) (1 - q)
      (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
    rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg] at h
    exact h
  unfold hellingerSq
  linarith

end QatlibQuantumMeasurement.Papers.AchariaGuta17
