import QatlibQuantumMeasurement.Papers.RotorDiffract20.TwoLevelBlock
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix QatlibQuantumMeasurement.Papers.RotorDiffract20

private noncomputable def testRotor : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2]

example : blockSignal testRotor 1 1 = 1 := by
  norm_num [blockSignal_coefficients, testRotor]
  ring

example : (blockSignal testRotor 1 1 + blockSignal testRotor 1 (-1) -
    2 * blockSignal testRotor 0 1) / 3 = 1 / 2 := by
  simpa [testRotor] using recover_j1 testRotor

example : let a := blockSignal testRotor 1 1 - blockSignal testRotor 1 (-1)
    let b := blockSignal testRotor 1 Complex.I - blockSignal testRotor 1 (-Complex.I)
    (a - Complex.I * b) / (2 * ((Real.sqrt 3 : ℝ) : ℂ)) = -Complex.I / 2 := by
  simpa [testRotor] using (recover_coherences testRotor).2
