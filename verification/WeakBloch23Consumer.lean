module

import QatlibQuantumMeasurement.Papers.WeakBloch23.AffineRisk
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.WeakBloch23

example : risk 1 1 1 (fun _ => 0) = 3 := by
  rw [bloch_mse (by decide) 1 (by norm_num)]
  norm_num [probability, Fin.sum_univ_three]

example {n : ℕ} (hn : 0 < n) (r : Fin 3 → ℝ) (hr : ∑ j, r j ^ 2 = 3 * (1 / 2) ^ 2) :
    risk n (6 / 5) (3 / 4) (fun _ => 1 / 2) ≤ risk n (6 / 5) (3 / 4) r :=
  diagonal_optimal hn _ (by norm_num) (by norm_num) (by norm_num) r hr
