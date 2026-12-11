module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.HanGuoWang22

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Raw empirical multiplicity of the outcome `w` in the sample list `f`. -/
def count (n : ℕ) (f : Fin n → W) (w : W) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f i = w)).card

/-- 0/1 coordinate delta. -/
def oneHot (w v : W) : ℕ :=
  if v = w then 1 else 0

/-- Eq. (6) at the level of raw empirical multiplicities. -/
def histSum (n : ℕ) (f : Fin n → W) (w : W) : ℕ :=
  ∑ i : Fin n, oneHot w (f i)

omit [Fintype W] in
/-- Summing one-hot indicators counts the chosen outcome. -/
theorem histSum_eq_count (n : ℕ) (f : Fin n → W) (w : W) :
    histSum n f w = count n f w := by
  unfold histSum count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [oneHot]

/-- One observation contributes to exactly one outcome. -/
theorem sum_indicator (v : W) :
    (∑ w : W, (if v = w then (1 : ℕ) else 0)) = 1 := by
  simp

/-- The sum of all multiplicities is the sample size. -/
theorem sum_count (n : ℕ) (f : Fin n → W) :
    (∑ w : W, count n f w) = n := by
  have hcount : ∀ w : W, count n f w = ∑ i : Fin n, (if f i = w then 1 else 0) := by
    intro w
    unfold count
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ w : W, count n f w)
        = ∑ w : W, ∑ i : Fin n, (if f i = w then 1 else 0) := by
          exact Finset.sum_congr rfl (fun w _ => hcount w)
    _ = ∑ i : Fin n, ∑ w : W, (if f i = w then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ _i : Fin n, (1 : ℕ) := by
          simp
    _ = n := by
          simp

/-- Normalized empirical histogram of a finite tuple of observed outcomes. -/
def normHist (n : ℕ) (f : Fin n → W) : W → ℚ :=
  fun w => (count n f w : ℚ) / (n : ℚ)

omit [Fintype W] in
/-- Empirical probabilities are nonnegative. -/
theorem normHist_nonneg (n : ℕ) (f : Fin n → W) (w : W) :
    0 ≤ normHist n f w := by
  unfold normHist
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype W] in
/-- The empirical weight is the normalized sum of one-hot samples. -/
theorem normHist_eq_oneHot_sum (n : ℕ) (f : Fin n → W) (w : W) :
    normHist n f w =
      (∑ i : Fin n, (oneHot w (f i) : ℚ)) / (n : ℚ) := by
  unfold normHist
  have h : (count n f w : ℚ) = ∑ i : Fin n, (oneHot w (f i) : ℚ) := by
    calc
      (count n f w : ℚ) = ((histSum n f w : ℕ) : ℚ) := by
        rw [histSum_eq_count]
      _ = ∑ i : Fin n, (oneHot w (f i) : ℚ) := by
        unfold histSum
        push_cast
        rfl
  rw [h]

/-- A nonempty sample gives a normalized empirical histogram. -/
theorem normHist_sum_one (n : ℕ) (f : Fin n → W) (hn : n ≠ 0) :
    (∑ w : W, normHist n f w) = 1 := by
  have hsum : (∑ w : W, (count n f w : ℚ)) = (n : ℚ) := by
    calc
      (∑ w : W, (count n f w : ℚ)) = ((∑ w : W, count n f w : ℕ) : ℚ) := by
        push_cast
        rfl
      _ = (n : ℚ) := by
        rw [sum_count]
  unfold normHist
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [hsum]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)

/-- A nonempty empirical histogram is a probability vector. -/
theorem normHist_isProbability (n : ℕ) (f : Fin n → W) (hn : n ≠ 0) :
    (∀ w : W, 0 ≤ normHist n f w) ∧
      (∑ w : W, normHist n f w) = 1 :=
  ⟨fun w => normHist_nonneg n f w, normHist_sum_one n f hn⟩

end QatlibQuantumMeasurement.Papers.HanGuoWang22
