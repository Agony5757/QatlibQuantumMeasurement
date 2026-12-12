import Mathlib.Analysis.Complex.Basic
import QatlibQuantumMeasurement.Papers.ReliableQST06.PosteriorSpread

open Matrix QatlibQuantumMeasurement.Papers.ReliableQST06
open scoped ComplexOrder

example :
    let likelihood := recordLikelihood qubitBasisState
    (∀ j, likelihood (qubitBasisState j) = 0) ∧
      (∀ k, ∃ j, (qubitBasisState k * qubitBasisState j).trace ≠ 0) := by
  exact ⟨two_point_prior_annihilated, two_point_prior_not_in_each_zero_set⟩

example :
    posteriorVariance (fun _ => 1 / 2) qubitBasisState 0 ≤ 1 / 4 := by
  have hpos (k : Fin 2) : (qubitBasisState k).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : i = k <;> simp [h]
  have htrace (k : Fin 2) : (qubitBasisState k).trace = 1 := by
    fin_cases k <;> norm_num [qubitBasisState, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hp : (1/2 : ℝ) = (posteriorMean (fun _ => 1 / 2) qubitBasisState 0 0).re := by
    norm_num [posteriorMean, qubitBasisState, Matrix.sum_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]
  have h := (posterior_variance_le (fun _ => 1 / 2) qubitBasisState 0
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) hpos htrace (1 / 2) hp).2.2.1
  norm_num at h ⊢
  exact h
