module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AdaptiveQubit13

/-- In the adaptive qubit protocol, if the per-trial success probability satisfies
`p ≤ C / N₀`, then after `n` remaining trials the binomial frequency variance
`p * (1 - p) / n` is at most `C / (N₀ * n)`. -/
theorem binomial_variance_le
    (C N₀ n p : ℝ) (hn : 0 < n)
    (hpC : p ≤ C / N₀) :
    p * (1 - p) / n ≤ C / (N₀ * n) := by
  have hp_le : p * (1 - p) ≤ p := by
    nlinarith [sq_nonneg p]
  calc
    p * (1 - p) / n ≤ p / n := by
      exact div_le_div_of_nonneg_right hp_le (le_of_lt hn)
    _ ≤ (C / N₀) / n := by
      exact div_le_div_of_nonneg_right hpC (le_of_lt hn)
    _ = C / (N₀ * n) := by
      rw [div_div]

end QatlibQuantumMeasurement.Papers.AdaptiveQubit13
