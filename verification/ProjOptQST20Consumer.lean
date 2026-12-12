module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.ProjOptQST20.ProjectorOverlap

open Matrix QatlibQuantumMeasurement.Papers.ProjOptQST20

/-! The computational and plus-state projector pair instantiates the
mutual-unbiasedness and chordal-distance identities at half dimension. -/

private noncomputable def zeroProj : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private noncomputable def plusProj : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

private theorem zeroHerm : zeroProj.IsHermitian := by
  change zeroProj.conjTranspose = zeroProj
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zeroProj, Matrix.conjTranspose_apply]

private theorem plusHerm : plusProj.IsHermitian := by
  change plusProj.conjTranspose = plusProj
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plusProj, Matrix.conjTranspose_apply]

private theorem zeroIdem : zeroProj * zeroProj = zeroProj := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zeroProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem plusIdem : plusProj * plusProj = plusProj := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plusProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem zeroRank : zeroProj.rank = 1 := by
  have h := trace_rank zeroProj zeroHerm zeroIdem
  rw [show zeroProj.trace = 1 by norm_num [zeroProj, Matrix.trace_fin_two]] at h
  exact_mod_cast h.symm

private theorem plusRank : plusProj.rank = 1 := by
  have h := trace_rank plusProj plusHerm plusIdem
  rw [show plusProj.trace = 1 by norm_num [plusProj, Matrix.trace_fin_two]] at h
  exact_mod_cast h.symm

private example : chordalSq zeroProj plusProj 1 = 1 / 2 := by
  have hOrth := (orth_iff zeroProj plusProj 1 zeroHerm zeroIdem zeroRank
      plusHerm plusIdem plusRank).mpr (by
    norm_num [zeroProj, plusProj, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two])
  have h := chordal_half zeroProj plusProj 1 zeroHerm zeroIdem zeroRank
    plusHerm plusIdem plusRank hOrth (by decide)
  norm_num at h ⊢
  exact h
