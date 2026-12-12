module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.RootEst03.ComplementaryLikelihood

/-! An ordinary application of the root estimator to two outcomes in each basis. -/

open scoped Matrix
open QatlibQuantumMeasurement.Papers.RootEst03

private noncomputable def a : ℂ := ⟨1 / 2, 1 / 2⟩

private noncomputable def b : ℂ := ⟨1 / 2, -(1 / 2)⟩

private noncomputable def fourier : Matrix (Fin 2) (Fin 2) ℂ := !![a, a; a, -a]

private noncomputable def state : Fin 2 → ℂ := ![a, b]

private def counts : Fin 2 → ℕ := fun _ => 1

private theorem fourier_unitary : fourierᴴ * fourier = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, fourier] <;>
    apply Complex.ext <;>
    norm_num [a, Complex.mul_re, Complex.mul_im]

private theorem fourier_state : fourier *ᵥ state = ![a, -b] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fourier, state] <;>
    apply Complex.ext <;>
    norm_num [a, b, Complex.mul_re, Complex.mul_im]

private theorem mass_a : Complex.normSq a = 1 / 2 := by
  norm_num [a, Complex.normSq_apply]

private theorem mass_b : Complex.normSq b = 1 / 2 := by
  norm_num [b, Complex.normSq_apply]

private theorem mass_state : amplitudeMass state = 1 := by
  norm_num [amplitudeMass, state, Fin.sum_univ_two, mass_a, mass_b]

private theorem positive_count_amplitudes : ActiveWeights fourier counts counts state := by
  rw [ActiveWeights, fourier_state]
  have ha : a ≠ 0 := Complex.normSq_pos.mp (by norm_num [mass_a])
  have hb : b ≠ 0 := Complex.normSq_pos.mp (by norm_num [mass_b])
  constructor <;> intro i _ <;> fin_cases i <;> simp [state, ha, hb]

private theorem binary_mass_product_bound (v : Fin 2 → ℂ) (hv : amplitudeMass v = 1) :
    Complex.normSq (v 0) * Complex.normSq (v 1) ≤ 1 / 4 := by
  rw [amplitudeMass, Fin.sum_univ_two] at hv
  have h : Complex.normSq (v 0) = 1 - Complex.normSq (v 1) := by linarith
  rw [h]
  nlinarith [sq_nonneg (Complex.normSq (v 1) - 1 / 2)]

private theorem binary_max :
    IsMaxOn (likelihoodProduct fourier counts counts) {v | amplitudeMass v = 1} state := by
  intro v hv
  change amplitudeMass v = 1 at hv
  have hUv : amplitudeMass (fourier *ᵥ v) = 1 :=
    (unitary_preserves_mass fourier fourier_unitary v).trans hv
  have hleft := binary_mass_product_bound v hv
  have hright := binary_mass_product_bound (fourier *ᵥ v) hUv
  have hprod := mul_le_mul hleft hright
    (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hbalanced : likelihoodProduct fourier counts counts state = (1 / 4) * (1 / 4) := by
    simp only [likelihoodProduct, counts, Fin.prod_univ_two, pow_one, fourier_state]
    norm_num [state, mass_a, mass_b]
  change likelihoodProduct fourier counts counts v ≤ likelihoodProduct fourier counts counts state
  rw [hbalanced]
  simpa only [likelihoodProduct, counts, Fin.prod_univ_two, pow_one] using hprod

example : (4⁻¹ : ℂ) • rootScore fourier counts counts state = state := by
  have htotal : (∑ i, (counts i : ℂ)) + ∑ j, (counts j : ℂ) = 4 := by
    norm_num [Fin.sum_univ_two, counts]
  have hne : (∑ i, (counts i : ℂ)) + ∑ j, (counts j : ℂ) ≠ 0 := by
    rw [htotal]
    norm_num
  simpa only [htotal] using
    likelihood_maximizer_root fourier counts counts state mass_state positive_count_amplitudes
      binary_max.isLocalMaxOn hne
