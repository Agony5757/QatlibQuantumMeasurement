import QatlibQuantumMeasurement.Papers.HomRecursion21.PatternScaling
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.HomRecursion21

example : printed 0 1 2 = 0 := by simp [printed]

example : printed 0 1 2 - regular 0 1 2 = 1 / Real.sqrt 2 :=
  second_index_gap 0 1

example : pattern 2 (regular 2 3) (exterior 2 (3 : ℝ)⁻¹) 2 3 =
    pattern 2 (regular 2 (Real.exp (-4))) (exterior 2 (Real.exp 4)) 2 3 := by
  have h := exterior_pattern_unchanged 2 (β := 3) (by norm_num) 2 3
  norm_num at h ⊢
  exact h
