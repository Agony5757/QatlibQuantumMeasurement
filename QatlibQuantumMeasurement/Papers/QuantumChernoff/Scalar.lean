module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.QuantumChernoff

/-- For nonnegative real numbers `a` and `b` and `s ∈ [0, 1]`, the weighted
geometric mean `a ^ s * b ^ (1 - s)` is at least `min a b`, including when
either input is zero. -/
theorem min_le_rpow_mul_rpow {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min a b ≤ a ^ s * b ^ (1 - s) := by
  let m := min a b
  have hm : 0 ≤ m := le_min ha hb
  have hma : m ≤ a := min_le_left a b
  have hmb : m ≤ b := min_le_right a b
  have hpow_a : m ^ s ≤ a ^ s :=
    Real.rpow_le_rpow hm hma hs0
  have hpow_b : m ^ (1 - s) ≤ b ^ (1 - s) :=
    Real.rpow_le_rpow hm hmb (sub_nonneg.mpr hs1)
  have hmul :
      m ^ s * m ^ (1 - s) ≤ a ^ s * b ^ (1 - s) :=
    mul_le_mul hpow_a hpow_b
      (Real.rpow_nonneg hm (1 - s))
      (Real.rpow_nonneg ha s)
  have hsplit : m ^ s * m ^ (1 - s) = m := by
    have h := Real.rpow_add' (x := m) (y := s) (z := 1 - s) hm (by linarith : s + (1 - s) ≠ 0)
    have hsum : s + (1 - s) = 1 := by linarith
    rw [hsum, Real.rpow_one] at h
    exact h.symm
  change m ≤ a ^ s * b ^ (1 - s)
  rw [← hsplit]
  exact hmul

end QatlibQuantumMeasurement.Papers.QuantumChernoff
