module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DeFinettiQST10.ImprovedDeFinettiAndCloning

open QatlibQuantumMeasurement.Papers.DeFinettiQST10

/-- Symmetric subspace projector idempotence/trace and Appendix Eq. (20) alternating binomial identity. -/
example (d m : ℕ) :
    symProj d m * symProj d m = symProj d m ∧
    (symProj d m).trace = (symDim d m : ℂ) :=
  ⟨(symProj_properties d m).2.1, (symProj_properties d m).2.2.2.2⟩

example (M s : ℕ) :
    (∑ n ∈ Finset.range (s + 1),
      ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((M + n).choose M : ℤ))) =
    (M.choose s : ℤ) :=
  appendix_eq20_beta_identity M s

/-- Theorem 2 linear de Finetti bound `4(1 - √(d_{M-k}/d_M)) ≤ 2kd/M` and Theorem 2 vs Theorem 1 crossover. -/
example :
    0 ≤ 4 * (1 - Real.sqrt ((symDim 2 (10 - 2) : ℝ) / (symDim 2 10 : ℝ))) ∧
    4 * (1 - Real.sqrt ((symDim 2 (10 - 2) : ℝ) / (symDim 2 10 : ℝ))) ≤
      2 * (2 : ℝ) * (2 : ℝ) / (10 : ℝ) :=
  theorem2_sqrt_and_linear_bound_eq12 2 10 2 (by norm_num) (by norm_num) (by norm_num)

example :
    diamondErrorBound 2 2 10 ≤ 2 * (2 : ℝ) * (2 : ℝ) / (10 : ℝ) ↔ 10 * (2 - 1) ≤ 2 ^ 2 :=
  theorem2_vs_theorem1_observation 2 10 2 (by norm_num) (by norm_num) (by norm_num)

/-- Theorem 3 symmetric broadcast de Finetti, capacity continuity limit, erratum `e001`, and copy complexity inversion. -/
example :
    Filter.Tendsto
      (fun M : ℕ => (16 * (2 : ℝ) * (2 : ℝ) / (M : ℝ)) * Real.logb 2 (symDim 2 2 : ℝ) +
        4 * binaryEntropy2 (2 * (2 : ℝ) * (2 : ℝ) / (M : ℝ)))
      Filter.atTop (nhds 0) :=
  (capacity_continuity_bound_eq16_tendsto_zero 2 2).2.2

example (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    x < Real.logb 2 (1 + x) :=
  corollary2_eq18_base2_erratum_e001.1 x hx0 hx1

example :
    2 * (2 : ℝ) * (2 : ℝ) / (1 / 10 : ℝ) ≤ (100 : ℝ) →
      2 * (2 : ℝ) * (2 : ℝ) / (100 : ℝ) ≤ (1 / 10 : ℝ) :=
  (copy_complexity_inversion 2 2 2 100 (by norm_num) (by norm_num)
    (ε := 1 / 10) (δ := 1 / 10) (by norm_num) (by norm_num)).1
