import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix QatlibQuantumMeasurement.Papers.AdaptiveDim20

private noncomputable def testState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 3, 1 / 6 - Complex.I / 12; 1 / 6 + Complex.I / 12, 2 / 3]

example : pairBorn testState 0 1 1 = 2 / 3 ∧ pairBorn testState 0 1 Complex.I = 7 / 12 := by
  obtain ⟨hreal, _, himag, _⟩ :=
    pair_born_quadratures testState 0 1 (1 / 3) (2 / 3) (1 / 3) (1 / 6)
      (by norm_num [testState]) (by norm_num [testState])
      (by norm_num [testState]; ring) (by norm_num [testState]; ring)
  norm_num at hreal himag
  exact ⟨hreal, himag⟩

example : pairFisher (1 / 3 + 2 / 3) 0 / 3 = 1 / 3 := by
  have h := equal_setting_fisher (mass := 1 / 3 + 2 / 3) (settings := 3)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example : basisFactor 10 = 19 / 11 := by norm_num [basisFactor]
