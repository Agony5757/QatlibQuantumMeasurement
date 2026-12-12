import Mathlib.LinearAlgebra.Matrix.Notation
import QatlibQuantumMeasurement.Papers.Microwave12.DualChannel

open Matrix QatlibQuantumMeasurement.Papers.Microwave12
open scoped Matrix

private def lower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def ground : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def excited : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

example :
    (fourModes excited ground ground excited *
      ((firstChannel lower lower lower)ᴴ * secondChannel lower lower lower)).trace = 1 := by
  rw [first_cross_moment]
  · simp only [excited, lower, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  · norm_num [ground, Matrix.trace, Fin.sum_univ_two]
  · norm_num [ground, Matrix.trace, Fin.sum_univ_two]
  · norm_num [excited, Matrix.trace, Fin.sum_univ_two]
  · change groundᴴ = ground
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ground, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ground, lower]
  · norm_num [ground, lower, Matrix.trace, Fin.sum_univ_two]
  · simp only [excited, lower, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
