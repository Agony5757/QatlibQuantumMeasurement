import QatlibQuantumMeasurement.Papers.BathPositive18.FiniteFrame

open Matrix QatlibQuantumMeasurement.Papers.BathPositive18
open scoped Matrix

private noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0

private def p0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def p1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

example : bathCoefficient p0 bell 0 0 = 1 / 2 := by
  rw [coefficient_apply]
  norm_num [p0, bell, systemBlock, Matrix.trace_fin_two, Matrix.vecHead, Matrix.vecTail]

example : bathCoefficient p1 bell 0 0 = 0 := by
  rw [coefficient_apply]
  norm_num [p1, bell, systemBlock, Matrix.trace_fin_two, Matrix.vecHead, Matrix.vecTail]
