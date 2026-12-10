module

import QatlibQuantumMeasurement.Papers.MpoTomog24.ConstrainedMPO
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Kronecker
open QatlibQuantumMeasurement.Papers.MpoTomog24

private noncomputable def effects : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1/3, 0; 0, 0], !![0, 0; 0, 1/3],
    !![1/6, 1/6; 1/6, 1/6], !![1/6, -1/6; -1/6, 1/6],
    !![1/6, -Complex.I/6; Complex.I/6, 1/6], !![1/6, Complex.I/6; -Complex.I/6, 1/6]]

private theorem effects_hermitian (k : Fin 6) : (effects k).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [effects, Matrix.conjTranspose_apply]

private theorem effects_design : UniformSecondMoment effects := by
  unfold UniformSecondMoment
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [effects, copySwap, Matrix.one_apply, Matrix.kronecker_apply, Fin.sum_univ_succ,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]

/-- The six actual Pauli effects have the claimed isometry coefficient 1/9. -/
example (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXtr : X.trace = 1) (hYtr : Y.trace = 1) :
    (∑ k, (born (effects k) X - born (effects k) Y)^2) = (1/9) * frobeniusSq (X-Y) := by
  have h := born_difference_sq effects effects_hermitian effects_design X Y hX hY hXtr hYtr
  norm_num at h
  exact h

/-- Every one-site trace-one Hermitian qubit matrix is feasible with unit boundary bonds. -/
example (X : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (hX : X.IsHermitian)
    (htr : X.trace = 1) : X ∈ mpoFeasible 1 2 (fun _ => 1) := by
  refine ⟨rfl, rfl, hX, htr, (fun _ i j _ _ => X (fun _ => i) (fun _ => j)), ?_⟩
  apply Matrix.ext
  intro row col
  have hrow : (fun _ : Fin 1 => row 0) = row := funext fun i => by fin_cases i; rfl
  have hcol : (fun _ : Fin 1 => col 0) = col := funext fun i => by fin_cases i; rfl
  simp [mpoMatrix, hrow, hcol]
