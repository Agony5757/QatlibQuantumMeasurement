module

import QatlibQuantumMeasurement.Papers.DefPtrQST16.DeformedPointer

open QatlibQuantumMeasurement.Papers.DefPtrQST16
open scoped Matrix

private noncomputable def phase : ℂ := (1 + Complex.I) / 2

private noncomputable def balancedBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![phase, phase; phase, -phase]

private noncomputable def inputDensity : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2]

private theorem phase_mul : starRingEnd ℂ phase * phase = (1 : ℂ) / 2 := by
  apply Complex.ext <;> norm_num [phase, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.normSq]

private theorem balancedBasis_unitary : balancedBasisᴴ * balancedBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      phase_mul] <;>
    norm_num

private theorem phase_ne : phase ≠ 0 := by
  intro h
  have hh := phase_mul
  rw [h, mul_zero] at hh
  norm_num at hh

/-- Eq. (22) reconstructs a genuinely imaginary coherence with a complete
balanced postselection basis and the Pauli pointer traces. -/
private theorem imaginary_coherence (g : ℝ) (hs : Real.sin g ≠ 0) :
    let D j := conditionedPointer (qubitCoordinates g)
      (qubitPostselectionCoefficients inputDensity (balancedBasis.col j) 0) (1 / 2)
    (Complex.I / 2 : ℂ) =
      (∑ j, (1 / 2 : ℂ) * (star (balancedBasis 1 j) / star (balancedBasis 0 j)) *
        (-(D j * scaledY g).trace + Complex.I * (D j * scaledX).trace)) /
          (2 * (Real.sin g : ℂ)) := by
  have hOverlap (j : Fin 2) : balancedBasis 0 j ≠ 0 := by
    fin_cases j <;> exact phase_ne
  change inputDensity 0 1 = _
  exact qubit_reconstruct_entry g hs inputDensity balancedBasis balancedBasis_unitary
    0 1 hOverlap (fun _ => 1 / 2) (by intro j; norm_num)
