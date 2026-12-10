module

import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryFromNet
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.MpoTomog24

/-- The reduction removes the off-diagonal anti-Hermitian component and the
scalar part of the diagonal while keeping the traceless signal. -/
example : centeredHermitian (!![3, Complex.I; Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ)
    = !![1, 0; 0, -1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [centeredHermitian, hermitianPart, Matrix.trace, Matrix.diag,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
