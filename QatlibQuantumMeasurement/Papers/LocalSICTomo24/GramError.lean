module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalFisher
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- Scalar core: if `a`, `b` are bounded by `B` and `a'`, `b'` are within
`η` of them, then the corresponding Gram product changes by at most
`η * (2 * B + η)`. -/
lemma gram_mul_error
    {a a' b b' B η : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B)
    (ha' : |a' - a| ≤ η) (hb' : |b' - b| ≤ η)
    (hB : 0 ≤ B) (hη : 0 ≤ η) :
    |a' * b' - a * b| ≤ η * (2 * B + η) := by
  have hb'_bound : |b'| ≤ B + η := by
    have h : b' = (b' - b) + b := by ring
    rw [h]
    calc
      |(b' - b) + b| ≤ |b' - b| + |b| := abs_add_le _ _
      _ ≤ η + B := add_le_add hb' hb
      _ = B + η := by ring
  have hdecomp : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [hdecomp]
  calc
    |(a' - a) * b' + a * (b' - b)|
        ≤ |(a' - a) * b'| + |a * (b' - b)| := abs_add_le _ _
    _ = |a' - a| * |b'| + |a| * |b' - b| := by rw [abs_mul, abs_mul]
    _ ≤ η * (B + η) + B * η := by
      apply add_le_add
      · exact mul_le_mul ha' hb'_bound (abs_nonneg _) hη
      · exact mul_le_mul ha hb' (abs_nonneg _) hB
    _ = η * (2 * B + η) := by ring

variable {Sample Idx : Type*}

/-- Finite-sample Gram-entry bound.

For every observed draw `i`, assume the two coordinates of `s` are bounded
by `B` and the two coordinates of `ŝ` are within `η` of those of `s`. The corresponding `empFisher` entries differ by at most
`η * (2 * B + η)`, including when the fitted scores depend on the tuple. -/
theorem empFisher_error
    {M : ℕ} (hM : 0 < M)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (s ŝ : Sample → Idx → ℝ)
    (x : Fin M → Sample) (j k : Idx)
    (hsj : ∀ i : Fin M, |s (x i) j| ≤ B)
    (hŝj : ∀ i : Fin M, |ŝ (x i) j - s (x i) j| ≤ η)
    (hsk : ∀ i : Fin M, |s (x i) k| ≤ B)
    (hŝk : ∀ i : Fin M, |ŝ (x i) k - s (x i) k| ≤ η) :
    |empFisher ŝ x j k - empFisher s x j k| ≤ η * (2 * B + η) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [empFisher, empFisher, empMean, empMean, ← sub_div, abs_div, abs_of_pos hm]
  apply (div_le_iff₀ hm).mpr
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin M, (ŝ (x i) j * ŝ (x i) k - s (x i) j * s (x i) k)| ≤
        ∑ i : Fin M, |ŝ (x i) j * ŝ (x i) k - s (x i) j * s (x i) k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin M, η * (2 * B + η) :=
      Finset.sum_le_sum fun i _ => gram_mul_error (hsj i) (hsk i) (hŝj i) (hŝk i) hB hη
    _ = η * (2 * B + η) * (M : ℝ) := by simp [mul_comm (M : ℝ)]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
