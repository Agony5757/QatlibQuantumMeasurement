module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.NussCher09

/-- The elementary exact inequality used in the proof of Eq. (10): for nonnegative weights,
the minimum weight times the squared norm of the sum is bounded by twice the
weighted sum of the individual squared norms. -/
theorem min_mul_normSq_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℂ) :
    min a b * Complex.normSq (x + y) ≤
      2 * (a * Complex.normSq x + b * Complex.normSq y) := by
  have hxy :
      Complex.normSq (x + y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  have hx : min a b * Complex.normSq x ≤ a * Complex.normSq x :=
    mul_le_mul_of_nonneg_right (min_le_left a b) (Complex.normSq_nonneg x)
  have hy : min a b * Complex.normSq y ≤ b * Complex.normSq y :=
    mul_le_mul_of_nonneg_right (min_le_right a b) (Complex.normSq_nonneg y)
  calc
    min a b * Complex.normSq (x + y)
        ≤ min a b * (2 * (Complex.normSq x + Complex.normSq y)) :=
          mul_le_mul_of_nonneg_left hxy (le_min ha hb)
    _ = 2 * (min a b * Complex.normSq x + min a b * Complex.normSq y) := by
          ring
    _ ≤ 2 * (a * Complex.normSq x + b * Complex.normSq y) := by
          linarith

/-- Given the decomposition of the overlaps into two projection amplitudes, the
weighted sum of their squared norms bounds below the classical overlap sum
with coefficient one quarter, as in Eq. (10) of arXiv:quant-ph/0607216v2. -/
theorem quarter_min_overlap_le
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x y : ι → ℂ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (1 / 4 : ℝ) * (∑ i ∈ s, min (a i) (b i) * Complex.normSq (x i + y i)) ≤
      (1 / 2 : ℝ) * (∑ i ∈ s, (a i * Complex.normSq (x i) + b i * Complex.normSq (y i))) := by
  have hsum := Finset.sum_le_sum fun i hi => min_mul_normSq_add_le (ha i hi) (hb i hi) (x i) (y i)
  rw [← Finset.mul_sum] at hsum
  linarith

/-- The classical-overlap rewriting of the finite sum in Eq. (12) of
arXiv:quant-ph/0607216v2. The decomposition into the two projection amplitudes
is given as input. -/
theorem quarter_classical_overlap_le
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x y : ι → ℂ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (1 / 4 : ℝ) * (∑ i ∈ s, min (a i * Complex.normSq (x i + y i))
        (b i * Complex.normSq (x i + y i))) ≤
      (1 / 2 : ℝ) * (∑ i ∈ s, (a i * Complex.normSq (x i) + b i * Complex.normSq (y i))) := by
  have hsum :
      (∑ i ∈ s, min (a i * Complex.normSq (x i + y i))
          (b i * Complex.normSq (x i + y i))) =
        ∑ i ∈ s, min (a i) (b i) * Complex.normSq (x i + y i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (min_mul_of_nonneg (a i) (b i) (Complex.normSq_nonneg (x i + y i))).symm
  rw [hsum]
  exact quarter_min_overlap_le s a b x y ha hb

end QatlibQuantumMeasurement.Papers.NussCher09
