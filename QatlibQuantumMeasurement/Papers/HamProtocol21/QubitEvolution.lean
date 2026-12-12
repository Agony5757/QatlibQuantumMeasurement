module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.HamProtocol21.Transverse

open scoped Matrix ComplexConjugate

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The two transverse Hamiltonian axes used for the finite illustration
of the source protocol. -/
inductive Axis where
  | x
  | y

/-- The one-qubit Hamiltonians X/2 and Y/2 with unit energy gap. -/
noncomputable def hamiltonian : Axis → QubitMatrix
  | .x => !![0, 1 / 2; 1 / 2, 0]
  | .y => !![0, -Complex.I / 2; Complex.I / 2, 0]

/-- The columns are the eigenvectors ordered by energies +1/2, −1/2. -/
noncomputable def eigenframe : Axis → QubitMatrix
  | .x =>
    let r : ℂ := Real.sqrt (1 / 2)
    !![r, r; r, -r]
  | .y =>
    let r : ℂ := Real.sqrt (1 / 2)
    !![r, r; Complex.I * r, -(Complex.I * r)]

private theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]

private theorem normalization_sq : ((↑(Real.sqrt 2) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  norm_num [inv_pow, sqrt_two_sq]

/-- Both eigenframes are unitary. -/
theorem eigenframe_unitary (a : Axis) : (eigenframe a)ᴴ * eigenframe a = 1 := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eigenframe, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [normalization_sq, sqrt_two_sq, Complex.I_sq]

/-- The physical transverse Hamiltonians have the stated eigenframes and
eigenenergies. -/
theorem hamiltonian_eq_spectral (a : Axis) :
    hamiltonian a = eigenframe a * (!![1 / 2, 0; 0, -1 / 2] : QubitMatrix) * (eigenframe a)ᴴ := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hamiltonian, eigenframe, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [normalization_sq, sqrt_two_sq, Complex.I_sq]

/-- The diagonal Hamiltonian time phases in Eq. (5). -/
noncomputable def spectralPhases (t : ℝ) : QubitMatrix :=
  !![Complex.exp ((↑(-(t / 2)) : ℂ) * Complex.I), 0;
     0, Complex.exp ((↑(t / 2) : ℂ) * Complex.I)]

/-- Eq. (5) on the actual one-qubit eigenframe. Negative t represents
evolution for |t| under the opposite Hamiltonian. -/
noncomputable def evolution (a : Axis) (t : ℝ) : QubitMatrix :=
  eigenframe a * spectralPhases t * (eigenframe a)ᴴ

/-- The trigonometric forms of the two physical rotations. -/
noncomputable def rotationEntries (a : Axis) (c s : ℝ) : QubitMatrix :=
  match a with
  | .x => !![c, -(Complex.I * s); -(Complex.I * s), c]
  | .y => !![c, -(s : ℂ); s, c]

private theorem phase_positive (t : ℝ) :
    Complex.exp ((↑(t / 2) : ℂ) * Complex.I) =
      Real.cos (t / 2) + Complex.I * Real.sin (t / 2) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ Complex.I]

private theorem phase_negative (t : ℝ) :
    Complex.exp ((↑(-(t / 2)) : ℂ) * Complex.I) =
      Real.cos (t / 2) - Complex.I * Real.sin (t / 2) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

/-- The spectral time-evolution operator has the stated physical rotation
entries at every finite time. -/
theorem evolution_eq_rotationEntries (a : Axis) (t : ℝ) :
    evolution a t = rotationEntries a (Real.cos (t / 2)) (Real.sin (t / 2)) := by
  have hPhases : spectralPhases t =
      !![(↑(Real.cos (t / 2)) : ℂ) - Complex.I * Real.sin (t / 2), 0;
        0, (↑(Real.cos (t / 2)) : ℂ) + Complex.I * Real.sin (t / 2)] := by
    rw [spectralPhases, phase_negative, phase_positive]
  rw [evolution, hPhases]
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eigenframe, rotationEntries, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [normalization_sq, sqrt_two_sq, Complex.I_sq] <;> ring

end QatlibQuantumMeasurement.Papers.HamProtocol21.Transverse
