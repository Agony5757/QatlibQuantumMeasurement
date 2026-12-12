module

import QatlibQuantumMeasurement.Papers.BiasedTomog06.BiasedLikelihood

open scoped Matrix
open QatlibQuantumMeasurement.Papers.BiasedTomog06

private noncomputable def detector (j : Fin 2) : Operator (Fin 3) :=
  if j = 0 then Matrix.diagonal ![1, 0, 0]
  else Matrix.diagonal ![0, 1 / 4, 0]

private noncomputable def sensitivity : Fin 3 → ℝ := ![1, 1 / 4, 0]

private noncomputable def inputState : Operator (Fin 3) :=
  Matrix.diagonal ![1 / 2, 1 / 2, 0]

private def tangent : Operator (Fin 3) :=
  Matrix.diagonal ![1, -1, 0]

private theorem total_detector :
    totalEffect detector = Matrix.diagonal (fun i => (sensitivity i : ℂ)) := by
  rw [totalEffect, Fin.sum_univ_two]
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i <;> norm_num [detector, sensitivity]
  · simp [detector, hij]

/-- Unequal detector sensitivities with an unseen direction normalize to
the projector onto the two observed coordinates. -/
private theorem two_observed_coordinates :
    (∑ j, normalizedEffect detector sensitivity j) = Matrix.diagonal ![1, 1, 0] := by
  have hg (i : Fin 3) : 0 ≤ sensitivity i := by
    fin_cases i <;> norm_num [sensitivity]
  rw [normalized_effect_sum detector sensitivity hg total_detector, effectSupport]
  congr 1
  funext i
  fin_cases i <;> norm_num [sensitivity]

private theorem weights_input :
    bornPair (detector 0) inputState = 1 / 2 ∧ bornPair (detector 1) inputState = 1 / 8 := by
  constructor <;>
    norm_num [bornPair, detector, inputState, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.normSq]

private theorem weights_tangent :
    bornPair (detector 0) tangent = 1 ∧ bornPair (detector 1) tangent = -(1 / 4) := by
  constructor <;>
    norm_num [bornPair, detector, tangent, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.normSq]

private theorem total_input : totalWeight detector inputState = 5 / 8 := by
  rw [totalWeight, Fin.sum_univ_two, weights_input.1, weights_input.2]
  norm_num

private theorem total_tangent : totalWeight detector tangent = 3 / 4 := by
  rw [totalWeight, Fin.sum_univ_two, weights_tangent.1, weights_tangent.2]
  norm_num

private theorem input_total_ne : totalWeight detector inputState ≠ 0 := by
  rw [total_input]
  norm_num

private theorem input_weights_ne (j : Fin 2) : bornPair (detector j) inputState ≠ 0 := by
  fin_cases j
  · change bornPair (detector 0) inputState ≠ 0
    rw [weights_input.1]
    norm_num
  · change bornPair (detector 1) inputState ≠ 0
    rw [weights_input.2]
    norm_num

/-- Eq. (9) has a nonzero correction from the varying total detection
weight, and the exact conditional Fisher information is `64/25`. -/
private theorem conditional_fisher_detector : conditionalFisher detector inputState tangent = 64 / 25 := by
  rw [conditional_fisher_eq detector inputState tangent input_total_ne input_weights_ne, Fin.sum_univ_two,
    total_input, total_tangent, weights_input.1, weights_input.2, weights_tangent.1, weights_tangent.2]
  norm_num

private def observedCount : Fin 2 → ℝ := ![4, 1]

private theorem score_at_matching_frequencies :
    scoreOperator detector observedCount inputState = totalEffect detector := by
  simp only [scoreOperator, totalEffect, Fin.sum_univ_two, total_input, weights_input.1, weights_input.2]
  norm_num [observedCount]

/-- The conditional likelihood has vanishing score along the population
direction when the two recorded counts have the measured proportions. -/
private theorem matching_counts_stationary :
    HasDerivAt (fun t : ℝ => logLikelihood detector observedCount (inputState + (t : ℂ) • tangent))
      0 0 := by
  have hN : (∑ j, observedCount j) ≠ 0 := by norm_num [observedCount, Fin.sum_univ_two]
  have h := logLikelihood_derivative detector observedCount inputState tangent
    input_total_ne hN input_weights_ne
  simpa [score_at_matching_frequencies, bornPair] using h
