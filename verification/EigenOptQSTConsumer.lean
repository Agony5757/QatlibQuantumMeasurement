module

import QatlibQuantumMeasurement.Papers.EigenOptQST25.EigenvalueOptimization

open scoped ComplexOrder Matrix
open QatlibQuantumMeasurement.Papers.EigenOptQST25

private def phaseBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.I]

private noncomputable def reconstructed : Fin 2 → ℝ := ![5 / 4, -1 / 4]

private def candidate : Fin 2 → ℝ := ![1, 0]

private def measuredKet (_ : Unit) : Fin 2 → ℂ := ![0, Complex.I]

private noncomputable def exactData (j : Unit) : ℝ :=
  bornWeight (spectralMatrix phaseBasis reconstructed) (measuredKet j)

private theorem keep_one : keptIndices 2 1 = {0} := by decide

private theorem discard_one : (keptIndices 2 1)ᶜ = {1} := by decide

/-- Eq. (2) computes the nonzero contribution of an actual complex ket that
measures the direction whose eigenvalue was set to zero. -/
private theorem deleted_direction_has_cost :
    tomographyCost (spectralMatrix phaseBasis candidate) measuredKet exactData = 1 / 16 := by
  have htail (i : Fin 2) (hi : i ∈ (keptIndices 2 1)ᶜ) : candidate i = 0 := by
    rw [discard_one, Finset.mem_singleton] at hi
    subst i
    rfl
  rw [reduced_cost phaseBasis reconstructed candidate measuredKet exactData 1 (fun _ => rfl) htail]
  unfold costOffset
  rw [discard_one, keep_one]
  norm_num [reconstructed, candidate, overlapWeight,
    phaseBasis, measuredKet, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Complex.normSq,
    Complex.mul_re, Complex.mul_im]

private noncomputable def sortedSpectrum : Fin 4 → ℝ := ![1, 1 / 2, -1 / 4, -1 / 4]

private theorem weighted_singleton : weightedIndices 4 2 = {1} := by decide

private theorem discarded_pair : (keptIndices 4 2)ᶜ = {2, 3} := by decide

private theorem printed_normalizer_value : fitNormalization 4 2 = -(7299701 / 8857350) := by
  rw [fitNormalization, weighted_singleton, Finset.sum_singleton, fittedWeight]
  rw [show (((1 : Fin 4).val : ℝ) / ((2 : ℕ) - 1 / 2 : ℝ)) = 2 / 3 by norm_num]
  exact fitPolynomial_two_thirds

private theorem input_trace_one :
    (spectralMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) sortedSpectrum).trace = 1 := by
  rw [spectral_trace _ _ (by simp)]
  norm_num [sortedSpectrum, Fin.sum_univ_four]

private theorem nonpositive_tail (i : Fin 4) (hi : i ∈ (keptIndices 4 2)ᶜ) :
    sortedSpectrum i ≤ 0 := by
  rw [discarded_pair, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num [sortedSpectrum]

private theorem discarded_mass : negativeMass sortedSpectrum 2 = 1 / 2 := by
  rw [negativeMass, discarded_pair, Finset.sum_pair (by decide)]
  norm_num [sortedSpectrum]

/-- The literal polynomial and weighted update send a trace-one two-qubit
matrix to a matrix of trace two. -/
private theorem printed_example_trace_two :
    (spectralMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) (printedSpectrum sortedSpectrum 2)).trace = 2 := by
  have hN : fitNormalization 4 2 ≠ 0 := by rw [printed_normalizer_value]; norm_num
  rw [printed_trace _ _ (by simp) 2 hN input_trace_one nonpositive_tail, discarded_mass]
  norm_num

/-- For this input, the sole retained update can absorb the entire
discarded mass, so the subtraction variant gives a density matrix. -/
private theorem subtraction_example_density :
    let repaired := spectralMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) (subtractedSpectrum sortedSpectrum 2)
    repaired.trace = 1 ∧ repaired.PosSemidef := by
  have hN : fitNormalization 4 2 ≠ 0 := by rw [printed_normalizer_value]; norm_num
  apply subtracted_physical _ _ (by simp) 2 hN input_trace_one nonpositive_tail
  · intro i hi
    rw [show keptIndices 4 2 = {0, 1} by decide, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [sortedSpectrum]
  · intro i hi
    rw [weighted_singleton, Finset.mem_singleton] at hi
    subst i
    have hweight : fitNormalization 4 2 = fittedWeight 2 (1 : Fin 4) := by
      rw [fitNormalization, weighted_singleton, Finset.sum_singleton]
    rw [← hweight, div_mul_cancel₀ _ hN, discarded_mass]
    norm_num [sortedSpectrum]
