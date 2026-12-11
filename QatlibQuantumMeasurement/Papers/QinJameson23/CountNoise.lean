module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.QinJameson23

/-- Finite normalized nonnegative per-setting probability variance bound.

For a finite family of settings `I` and outcomes `W`, with `0 ≤ p i w` and
`∑ w, p i w = 1` for every setting, the average diagonal multinomial variance
budget over `|I|` settings is at most `|I| / M`. -/
theorem mpo_variance_budget
    {I W : Type*} [Fintype I] [Fintype W]
    (p : I → W → ℝ) (M : ℕ)
    (hp_nonneg : ∀ i w, 0 ≤ p i w)
    (hp_sum : ∀ i, ∑ w, p i w = 1)
    (hM : 0 < M) :
    ∑ i, ∑ w, p i w * (1 - p i w) / (M : ℝ) ≤
      (Fintype.card I : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hinner : ∀ i, ∑ w, p i w * (1 - p i w) ≤ 1 := by
    intro i
    calc
      ∑ w, p i w * (1 - p i w) ≤ ∑ w, p i w := by
        refine Finset.sum_le_sum ?_
        intro w _
        have hle : 1 - p i w ≤ 1 := sub_le_self _ (hp_nonneg i w)
        calc
          p i w * (1 - p i w) ≤ p i w * 1 :=
            mul_le_mul_of_nonneg_left hle (hp_nonneg i w)
          _ = p i w := by ring
      _ = 1 := hp_sum i
  have hsum : ∑ i, ∑ w, p i w * (1 - p i w) ≤ (Fintype.card I : ℝ) := by
    calc
      ∑ i, ∑ w, p i w * (1 - p i w) ≤ ∑ _i : I, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact hinner i
      _ = (Fintype.card I : ℝ) := by simp
  calc
    ∑ i, ∑ w, p i w * (1 - p i w) / (M : ℝ)
        = (∑ i, ∑ w, p i w * (1 - p i w)) / (M : ℝ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (Fintype.card I : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right hsum hMpos.le

/-- Per-setting variance identity: `∑ p (1 - p) = 1 - ∑ p²` under normalization. -/
theorem per_setting_variance_eq
    {W : Type*} [Fintype W]
    (p : W → ℝ) (hsum : ∑ w, p w = 1) :
    ∑ w, p w * (1 - p w) = 1 - ∑ w, p w ^ 2 := by
  calc
    ∑ w, p w * (1 - p w) = ∑ w, (p w - p w ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro w _
      ring
    _ = ∑ w, p w - ∑ w, p w ^ 2 := Finset.sum_sub_distrib _ _
    _ = 1 - ∑ w, p w ^ 2 := by rw [hsum]

end QatlibQuantumMeasurement.Papers.QinJameson23
