module

import QatlibQuantumMeasurement.Papers.WeakMeasQST12.PureStateTable

open QatlibQuantumMeasurement.Papers.WeakMeasQST12
open scoped Matrix

private noncomputable def dimRoot : ℂ := (Real.sqrt (2 : ℝ) : ℂ)

private def inputKet : Fin 2 → ℂ := Pi.single 1 1

private def overlapPhase (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

private noncomputable def selectedKet (i : Fin 2) : ℂ :=
  star (overlapPhase i / dimRoot)

private theorem basis_col (i : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).col i = Pi.single i 1 := by
  funext j
  simp [Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem overlap (i : Fin 2) :
    star selectedKet ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ).col i =
      overlapPhase i / dimRoot := by
  rw [basis_col, dotProduct_single_one]
  change star (star (overlapPhase i / dimRoot)) = _
  rw [star_star]

private theorem overlap_ne (i : Fin 2) :
    star selectedKet ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ).col i ≠ 0 := by
  have hr : dimRoot ≠ 0 := by
    unfold dimRoot
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ))).ne'
  rw [overlap]
  apply div_ne_zero _ hr
  unfold overlapPhase
  split_ifs <;> simp

private theorem input_unit : squaredNorm inputKet = 1 := by
  norm_num [squaredNorm, inputKet, Fin.sum_univ_two, Pi.single_apply]

private theorem selected_ne : star selectedKet ⬝ᵥ inputKet ≠ 0 := by
  simpa only [basis_col, inputKet] using overlap_ne 1

/-- Eq. (6) applies to the second computational ket and the postselection ket
whose coordinates are `(1, -I) / √2`. The second overlap phase is non-real. -/
private theorem second_coefficient :
    inputKet 1 = amplitudePhase (star selectedKet ⬝ᵥ inputKet) * (-Complex.I) *
      normalizedRow (pureWeakRow 1 inputKet selectedKet) 1 := by
  have hPhase (i : Fin 2) : Complex.normSq (overlapPhase i) = 1 := by
    unfold overlapPhase
    split_ifs <;> simp
  have hOverlap (i : Fin 2) : star selectedKet ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ).col i =
      overlapPhase i / (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) := by
    simpa only [dimRoot, Nat.cast_ofNat] using overlap i
  simpa [basisCoefficients, overlapPhase] using
    reconstruct_mutually_unbiased_row (by decide : 0 < 2)
      1 (by simp) inputKet selectedKet input_unit selected_ne overlapPhase hPhase hOverlap 1

/-- The same postselection row determines the whole pure density matrix
without supplying the phase of the original ket. -/
private theorem reconstructed_density :
    ketProjector inputKet = ketProjector (normalizedRow (overlapCorrectedRow 1 inputKet selectedKet)) := by
  simpa only [Matrix.one_mulVec] using
    reconstruct_pure_projector 1 (by simp) inputKet selectedKet input_unit selected_ne overlap_ne
