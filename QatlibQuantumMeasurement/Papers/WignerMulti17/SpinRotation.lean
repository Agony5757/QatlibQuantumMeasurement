module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Common and local spin-half rotations used in arXiv:1707.08465v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WignerMulti17

open scoped Matrix Kronecker

abbrev Spin := Matrix (Fin 2) (Fin 2) ℂ
abbrev TwoSpin := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

inductive Axis where
  | x | y | z

/-- The Pauli matrix `σₐ = 2Iₐ` for each of the three Cartesian directions. -/
def pauli : Axis → Spin
  | .x => !![0, 1; 1, 0]
  | .y => !![0, -Complex.I; Complex.I, 0]
  | .z => !![1, 0; 0, -1]

private theorem pauli_adjoint (a : Axis) : (pauli a)ᴴ = pauli a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

private theorem pauli_square (a : Axis) : pauli a * pauli a = 1 := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- The spin-half pulse `exp(-i θ Iₐ)` in its closed trigonometric form. -/
noncomputable def rotation (a : Axis) (θ : ℝ) : Spin :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli a

private theorem rotation_adjoint (a : Axis) (θ : ℝ) :
    (rotation a θ)ᴴ = (Real.cos (θ / 2) : ℂ) • 1 +
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli a := by
  rw [rotation, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, pauli_adjoint, Matrix.conjTranspose_one]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, neg_smul, sub_neg_eq_add]

/-- Each closed-form local pulse is unitary. -/
theorem rotation_unitary (a : Axis) (θ : ℝ) : (rotation a θ)ᴴ * rotation a θ = 1 := by
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hcoef : c * c - (Complex.I * s) * (Complex.I * s) = 1 := by
    calc
      _ = c ^ 2 - Complex.I ^ 2 * s ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; simpa using hcs
  rw [rotation_adjoint, rotation]
  change (c • (1 : Spin) + (Complex.I * s) • pauli a) *
    (c • (1 : Spin) - (Complex.I * s) • pauli a) = 1
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    mul_one, pauli_square]
  calc
    _ = (c * c - (Complex.I * s) * (Complex.I * s)) • (1 : Spin) := by module
    _ = 1 := by rw [hcoef, one_smul]

/-- Conjugating an operator by the indicated pulse. -/
def conjugate {n : Type*} [Fintype n] (U Q : Matrix n n ℂ) : Matrix n n ℂ := U * Q * Uᴴ

/-- The simultaneous two-spin rotation applies the local `y` pulse before the `z` pulse. -/
noncomputable def commonRotation (β α : ℝ) : TwoSpin :=
  let U := rotation .z α * rotation .y β
  U ⊗ₖ U

private theorem kron_adjoint_mul {U V : Spin} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- The simultaneous angular rotation on the actual two-qubit space is unitary. -/
theorem commonRotation_unitary (β α : ℝ) :
    (commonRotation β α)ᴴ * commonRotation β α = 1 := by
  have h : (rotation .z α * rotation .y β)ᴴ * (rotation .z α * rotation .y β) = 1 := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation .z α)ᴴ,
      rotation_unitary]
  exact kron_adjoint_mul h h

/-- A normalized two-spin Cartesian product term `2IₐIᵦ`. -/
noncomputable def cartesian (a b : Axis) : TwoSpin :=
  (1 / 2 : ℂ) • (pauli a ⊗ₖ pauli b)

private theorem cartesian_adjoint (a b : Axis) : (cartesian a b)ᴴ = cartesian a b := by
  rw [cartesian, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, pauli_adjoint,
    pauli_adjoint]
  simp

private theorem conjugate_cartesian (U V : Spin) (a b a' b' : Axis)
    (hU : conjugate U (pauli a) = pauli a') (hV : conjugate V (pauli b) = pauli b') :
    conjugate (U ⊗ₖ V) (cartesian a b) = cartesian a' b' := by
  simp only [conjugate, cartesian, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [show U * pauli a * Uᴴ = pauli a' from hU,
    show V * pauli b * Vᴴ = pauli b' from hV]

private theorem conjugate_one (a : Axis) : conjugate 1 (pauli a) = pauli a := by
  simp [conjugate]

private theorem rotation_y_neg_x :
    conjugate (rotation .y (-(Real.pi / 2))) (pauli .x) = pauli .z := by
  unfold conjugate
  rw [rotation_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private theorem rotation_x_pos_y :
    conjugate (rotation .x (Real.pi / 2)) (pauli .y) = pauli .z := by
  unfold conjugate
  rw [rotation_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private theorem rotation_x_neg_z :
    conjugate (rotation .x (-(Real.pi / 2))) (pauli .z) = pauli .y := by
  unfold conjugate
  rw [rotation_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

/-- The ordered two-spin Table III terms needed by ranks 0, 1 and 2. -/
noncomputable def cartesianTerm (k : Fin 5) : TwoSpin :=
  ![cartesian .x .x, cartesian .y .y, cartesian .z .z,
    cartesian .x .y, cartesian .y .x] k

/-- The five Cartesian terms used in the two-spin detector scheme are Hermitian. -/
theorem cartesianTerm_adjoint (k : Fin 5) : (cartesianTerm k)ᴴ = cartesianTerm k := by
  fin_cases k <;> exact cartesian_adjoint _ _

/-- The local quarter-turns implementing the matching Table V detection transformations. -/
noncomputable def readoutPulse (k : Fin 5) : TwoSpin :=
  let Q := Real.pi / 2
  ![1 ⊗ₖ rotation .y (-Q), 1 ⊗ₖ rotation .x Q, rotation .x (-Q) ⊗ₖ 1,
    1 ⊗ₖ rotation .x Q, 1 ⊗ₖ rotation .y (-Q)] k

/-- The corresponding Table V operators, each with just one transverse factor. -/
noncomputable def measurableTerm (k : Fin 5) : TwoSpin :=
  ![cartesian .x .z, cartesian .y .z, cartesian .y .z,
    cartesian .x .z, cartesian .y .z] k

/-- The detector pulses are unitary on the full two-spin space. -/
theorem readoutPulse_unitary (k : Fin 5) : (readoutPulse k)ᴴ * readoutPulse k = 1 := by
  have h1 : (1 : Spin)ᴴ * 1 = 1 := by simp
  fin_cases k
  · exact kron_adjoint_mul h1 (rotation_unitary _ _)
  · exact kron_adjoint_mul h1 (rotation_unitary _ _)
  · exact kron_adjoint_mul (rotation_unitary _ _) h1
  · exact kron_adjoint_mul h1 (rotation_unitary _ _)
  · exact kron_adjoint_mul h1 (rotation_unitary _ _)

/-- Eq. (11) holds for the five displayed two-spin Cartesian detection pairs in Table V. -/
theorem conjugate_readout (k : Fin 5) :
    conjugate (readoutPulse k) (cartesianTerm k) = measurableTerm k := by
  fin_cases k
  · exact conjugate_cartesian _ _ _ _ _ _ (conjugate_one _) rotation_y_neg_x
  · exact conjugate_cartesian _ _ _ _ _ _ (conjugate_one _) rotation_x_pos_y
  · exact conjugate_cartesian _ _ _ _ _ _ rotation_x_neg_z (conjugate_one _)
  · exact conjugate_cartesian _ _ _ _ _ _ (conjugate_one _) rotation_x_pos_y
  · exact conjugate_cartesian _ _ _ _ _ _ (conjugate_one _) rotation_y_neg_x

end QatlibQuantumMeasurement.Papers.WignerMulti17
