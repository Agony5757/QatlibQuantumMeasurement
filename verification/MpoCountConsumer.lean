module

import QatlibQuantumMeasurement.Papers.MpoTomog24.CountConcentration
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.MpoTomog24

private noncomputable def p (_ : Fin 2) : ℝ := 1 / 2

private def a (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The count bound applies to both signs of the score in a balanced binary experiment. -/
example (n : ℕ) (hn : 0 < n) :
    (∑ x : Fin n → Fin 2, if (1/2 : ℝ) <
      ∑ i, a i * ((∑ j, if x j = i then (1 : ℝ) else 0) / n - p i)
      then ∏ j, p (x j) else 0) ≤ Real.exp (-(n : ℝ) * (1/2)^2 / (4 * 1)) := by
  have hquarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  apply multinomial_count_tail p a (by intro i; norm_num [p])
    (by norm_num [p, Fin.sum_univ_two]) n hn 1
    (by norm_num [p, a, Fin.sum_univ_two]) (by norm_num [p, a, Fin.sum_univ_two]) (by norm_num)
  norm_num [p, a, Fin.sum_univ_two, max_def]
  linarith only [hquarter]
