module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # A four-mode realization of the one-photon instance of arXiv:1806.02436v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LinearPhoton18

open scoped Matrix

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev FourModes := Matrix (Fin 4) (Fin 4) ℂ

/-- The interferometer rows before normalizing their squared norms `4, 4, 12, 24`. -/
def rawPorts : FourModes :=
  !![1, 1, 1, 1;
     1, Complex.I, -1 - Complex.I, 0;
     1, 1, 1, -3;
     -1 - 3 * Complex.I, -1 + 3 * Complex.I, 2, 0]

/-- Positive real normalizers for the four orthogonal port rows. -/
noncomputable def rowScale (i : Fin 4) : ℝ :=
  ![(1 / 2 : ℝ), 1 / 2, (Real.sqrt 12)⁻¹, (Real.sqrt 24)⁻¹] i

/-- A concrete four-mode interferometer, written in Eq. (2)'s convention `U†ρU`. -/
noncomputable def interferometer : FourModes :=
  Matrix.diagonal (fun i => (rowScale i : ℂ)) * rawPorts

private theorem rawPorts_gram :
    rawPorts * rawPortsᴴ = Matrix.diagonal (![4, 4, 12, 24] : Fin 4 → ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rawPorts, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Complex.I_mul_I] <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im]

private theorem scaled_gram_one (i : Fin 4) :
    rowScale i * (![4, 4, 12, 24] : Fin 4 → ℝ) i * rowScale i = 1 := by
  fin_cases i <;> norm_num [rowScale]
  · have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
    nlinarith only [h]
  · have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 24)]
    nlinarith only [h]

/-- The completed four-mode transfer is unitary on the full one-photon space. -/
theorem interferometer_unitary : interferometer * interferometerᴴ = 1 := by
  let D : FourModes := Matrix.diagonal (fun i => (rowScale i : ℂ))
  have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose]
  change (D * rawPorts) * (D * rawPorts)ᴴ = 1
  rw [Matrix.conjTranspose_mul, hD, ← Matrix.mul_assoc _ rawPortsᴴ,
    Matrix.mul_assoc D rawPorts rawPortsᴴ, rawPorts_gram]
  dsimp [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change (rowScale i : ℂ) * (![4, 4, 12, 24] : Fin 4 → ℂ) i * (rowScale i : ℂ) = 1
  have hcast : ((![4, 4, 12, 24] : Fin 4 → ℝ) i : ℂ) =
      (![4, 4, 12, 24] : Fin 4 → ℂ) i := by
    fin_cases i <;> norm_num
  rw [← hcast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, scaled_gram_one, Complex.ofReal_one]

/-- Trace-one Hermitian two-mode state coordinates, with coherence `x+iy`. -/
def qubitState (p x y : ℝ) : Qubit :=
  !![(p : ℂ), (x : ℂ) + Complex.I * (y : ℂ);
     (x : ℂ) - Complex.I * (y : ℂ), (1 - p : ℝ)]

/-- Appending two unoccupied input modes in the one-photon sector, as in Fig. 1. -/
def appendVacuum (ρ : Qubit) : FourModes :=
  !![ρ 0 0, ρ 0 1, 0, 0;
     ρ 1 0, ρ 1 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The Eq. (2) probability of finding the single photon in output mode `j`. -/
noncomputable def photonCount (ρ : Qubit) (j : Fin 4) : ℝ :=
  ((interferometerᴴ * appendVacuum ρ * interferometer) j j).re

/-- Three actual photon-counting outputs determine the three independent state coordinates. -/
theorem photonCount_coordinates (p x y : ℝ) :
    photonCount (qubitState p x y) 0 = 1 / 4 + x / 2 ∧
    photonCount (qubitState p x y) 1 = 1 / 4 - y / 2 ∧
    photonCount (qubitState p x y) 3 = p / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [photonCount, appendVacuum, qubitState, interferometer, rawPorts, rowScale,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Recover the state from the single fixed interferometer's four-mode readout. -/
noncomputable def reconstructQubit (v : Fin 4 → ℝ) : Qubit :=
  qubitState (4 * v 3) (2 * v 0 - 1 / 2) (1 / 2 - 2 * v 1)

/-- One configuration with two ancillary vacuum modes gives exact reconstruction. -/
theorem reconstructQubit_photonCount (p x y : ℝ) :
    reconstructQubit (photonCount (qubitState p x y)) = qubitState p x y := by
  obtain ⟨h0, h1, h3⟩ := photonCount_coordinates p x y
  unfold reconstructQubit
  rw [h0, h1, h3]
  congr 1 <;> ring

private theorem qubitState_of_hermitian (ρ : Qubit) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    qubitState (ρ 0 0).re (ρ 0 1).re (ρ 0 1).im = ρ := by
  have hdiag : star (ρ 0 0) = ρ 0 0 := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.eq 0) 0
  have hoff : star (ρ 0 1) = ρ 1 0 := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hρ.eq 1) 0
  have hsum : ρ 0 0 + ρ 1 1 = 1 := by simpa only [Matrix.trace_fin_two] using ht
  have h00im : (ρ 0 0).im = 0 := by
    have h := congrArg Complex.im hdiag
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11re : (ρ 1 1).re = 1 - (ρ 0 0).re := by
    have h := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have h11im : (ρ 1 1).im = 0 := by
    have h := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.one_im, h00im, zero_add] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [qubitState, h00im]
  · apply Complex.ext <;> simp [qubitState, Complex.mul_re, Complex.mul_im]
  · change qubitState (ρ 0 0).re (ρ 0 1).re (ρ 0 1).im 1 0 = ρ 1 0
    rw [← hoff]
    apply Complex.ext <;> simp [qubitState, Complex.mul_re, Complex.mul_im]
  · apply Complex.ext <;> simp [qubitState, h11re, h11im]

/-- The fixed interferometer reconstructs every trace-one Hermitian input, including every
one-photon density operator on the two occupied modes. -/
theorem reconstructQubit_of_hermitian (ρ : Qubit) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    reconstructQubit (photonCount ρ) = ρ := by
  have h := reconstructQubit_photonCount (ρ 0 0).re (ρ 0 1).re (ρ 0 1).im
  rwa [qubitState_of_hermitian ρ hρ ht] at h

end QatlibQuantumMeasurement.Papers.LinearPhoton18
