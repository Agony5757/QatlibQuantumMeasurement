module

public import Mathlib.Data.Nat.Factorial.Basic
public import QatlibQuantumMeasurement.Papers.MpoTomog24.CountConcentration

/-! Absolute and tilted moments of finite categorical scores. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- For a normalized score, absolute moment bounds follow from the even
moments. The odd case uses the mean of the adjacent even powers. -/
theorem absolute_moment_le_factorial {J : Type*} [Fintype J]
    {t j : ℕ} (p u : J → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hEven : ∀ m, 2 ≤ m → m+1 ≤ t → Even m →
      ∑ k, p k * u k ^ m ≤ ((m+1).factorial : ℝ))
    (hj : 2 ≤ j) (ht : j+2 ≤ t) :
    ∑ k, p k * |u k| ^ j ≤ ((j+2).factorial : ℝ) := by
  by_cases he : Even j
  · simp_rw [he.pow_abs]
    exact (hEven j hj (by omega) he).trans (by exact_mod_cast Nat.factorial_le (show j+1 ≤ j+2 by omega))
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hj₀ : Even (j-1) := ⟨m, by omega⟩
    have hj₁ : Even (j+1) := ⟨m+1, by omega⟩
    have hlo : (∑ k, p k * |u k| ^ (j-1)) ≤ ((j+2).factorial : ℝ) := by
      simp_rw [hj₀.pow_abs]
      exact (hEven (j-1) (by omega) (by omega) hj₀).trans
        (by exact_mod_cast Nat.factorial_le (show j-1+1 ≤ j+2 by omega))
    have hhi : (∑ k, p k * |u k| ^ (j+1)) ≤ ((j+2).factorial : ℝ) := by
      simp_rw [hj₁.pow_abs]
      exact hEven (j+1) (by omega) (by omega) hj₁
    have hpoint (a : ℝ) : 2 * |a| ^ j ≤ |a| ^ (j-1) + |a| ^ (j+1) := by
      have h : 0 ≤ |a| ^ (j-1) * (|a|-1)^2 := by positivity
      have hp₁ : |a| ^ j = |a| ^ (j-1) * |a| := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hp₂ : |a| ^ (j+1) = |a| ^ (j-1) * |a|^2 := by
        rw [← pow_add, show j-1+2 = j+1 by omega]
      rw [hp₁, hp₂]
      linarith only [h]
    have hsum : (∑ k, 2 * (p k * |u k| ^ j)) ≤
        ∑ k, (p k * |u k| ^ (j-1) + p k * |u k| ^ (j+1)) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = p k * (2 * |u k| ^ j) := by ring
        _ ≤ p k * (|u k| ^ (j-1) + |u k| ^ (j+1)) :=
          mul_le_mul_of_nonneg_left (hpoint (u k)) (hp k)
        _ = _ := by ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    linarith only [hsum, hlo, hhi]


/-- Weighting the categorical law by the square of the score gives the
positive-part moment estimate used in Eq. (79). -/
theorem tilted_positive_moment_le_factorial {J : Type*} [Fintype J]
    {t m : ℕ} (p u : J → ℝ) (hp : ∀ k, 0 ≤ p k)
    (ht : m+4 ≤ t)
    (hEven : ∀ j, 2 ≤ j → j+1 ≤ t → Even j →
      ∑ k, p k * u k ^ j ≤ ((j+1).factorial : ℝ))
    (hVar : (1:ℝ)/3 ≤ ∑ k, p k * u k ^ 2) :
    ∑ k, (p k * u k ^ 2 / (∑ l, p l * u l ^ 2)) * (max (u k) 0)^m ≤
      3 * ((m+4).factorial : ℝ) := by
  let v : ℝ := ∑ k, p k * u k^2
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hVar
  change (∑ k, (p k * u k^2 / v) * (max (u k) 0)^m) ≤ _
  calc
    _ ≤ ∑ k, (p k * |u k| ^ (m+2)) / v := by
      apply Finset.sum_le_sum
      intro k _
      have h := pow_le_pow_left₀ (le_max_right (u k) 0)
        (max_le (le_abs_self _) (abs_nonneg _)) m
      calc
        _ ≤ (p k * u k ^ 2 / v) * |u k|^m :=
          mul_le_mul_of_nonneg_left h (div_nonneg (mul_nonneg (hp k) (sq_nonneg _)) hv.le)
        _ = _ := by
          rw [pow_add, (by decide : Even 2).pow_abs]
          ring
    _ = (∑ k, p k * |u k| ^ (m+2)) / v := by
      rw [Finset.sum_div]
    _ ≤ ((m+4).factorial : ℝ) / v :=
      div_le_div_of_nonneg_right (absolute_moment_le_factorial p u hp hEven (by omega) ht) hv.le
    _ ≤ _ := by
      apply (div_le_iff₀ hv).2
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ)/3 ≤ v from hVar)
        (show 0 ≤ 3 * ((m+4).factorial : ℝ) by positivity)
      linarith only [h]

end QatlibQuantumMeasurement.Papers.MpoTomog24
