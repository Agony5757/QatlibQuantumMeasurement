module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Shot-specific local rotations of the four-level measurement frame

Czerwinski, arXiv:2101.00016v1, Eqs. (3)–(5). The six real coordinates
specify the actual product of two printed local rotations. Their joint
distribution is left separate from this deterministic Born calculation.
-/

open scoped BigOperators Matrix Kronecker

namespace QatlibQuantumMeasurement.Papers.NoisyFour21

@[expose] public section

/-- The three real angles in one use of Eq. (3). -/
abbrev Angles := ℝ × ℝ × ℝ

/-- The two-qubit computational basis of the four-level system. -/
abbrev PairIndex := Fin 2 × Fin 2

/-- The scalar complex phase used by the one-site rotation. -/
noncomputable def phase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private theorem phase_star (θ : ℝ) : star (phase θ) = phase (-θ) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem phase_unit (θ : ℝ) : star (phase θ) * phase θ = 1 := by
  rw [phase_star]
  unfold phase
  rw [← Complex.exp_add]
  simp

/-- Assemble the printed two-level rotation from its two phases and trigonometric entries. -/
def rotatingBlock (p q c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p * c, -Complex.I * q * s; -Complex.I * star q * s, star p * c]

/-- The exact Eq. (3) matrix, with the negative phases represented by conjugation. -/
noncomputable def localRotation (θ : Angles) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotatingBlock (phase (θ.1 / 2)) (phase θ.2.1) (Real.cos θ.2.2) (Real.sin θ.2.2)

private theorem rotatingBlock_unitary (p q c s : ℂ)
    (hp : star p * p = 1) (hq : star q * q = 1)
    (hc : star c = c) (hs : star s = s) (htrig : c ^ 2 + s ^ 2 = 1) :
    (rotatingBlock p q c s)ᴴ * rotatingBlock p q c s = 1 := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rotatingBlock, star_mul, star_neg, hi, hc, hs]
  · calc
      _ = (star p * p) * c ^ 2 - (Complex.I * Complex.I) * (star q * q) * s ^ 2 := by
        simp only [starRingEnd_apply]
        ring
      _ = _ := by rw [hp, hq, Complex.I_mul_I]; simpa using htrig
  · ring
  · ring
  · calc
      _ = (star p * p) * c ^ 2 - (Complex.I * Complex.I) * (star q * q) * s ^ 2 := by
        simp only [starRingEnd_apply]
        ring
      _ = _ := by rw [hp, hq, Complex.I_mul_I]; simpa using htrig

/-- The angle-parameterized operator of Eq. (3) is unitary for all real angles. -/
theorem localRotation_unitary (θ : Angles) : (localRotation θ)ᴴ * localRotation θ = 1 := by
  unfold localRotation
  refine rotatingBlock_unitary _ _ _ _ (phase_unit _) (phase_unit _) ?_ ?_ ?_
  · exact Complex.conj_ofReal _
  · exact Complex.conj_ofReal _
  · exact_mod_cast Real.cos_sq_add_sin_sq θ.2.2

/-- Zero angles specialize Eq. (3) to the undistorted readout. -/
theorem localRotation_zero : localRotation (0, 0, 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localRotation, rotatingBlock, phase]

/-- A single nonzero mixing angle in Eq. (3) exchanges the two basis levels. -/
theorem localRotation_flip :
    localRotation (0, 0, Real.pi / 2) = !![0, -Complex.I; -Complex.I, 0] := by
  simp [localRotation, rotatingBlock, phase]

/-- The Eq. (4) product perturbation in the paper's computational basis. -/
noncomputable def perturbation (θ φ : Angles) : Matrix PairIndex PairIndex ℂ :=
  localRotation θ ⊗ₖ localRotation φ

/-- Every realization of the Eq. (4) product perturbation is unitary. -/
theorem perturbation_unitary (θ φ : Angles) :
    (perturbation θ φ)ᴴ * perturbation θ φ = 1 := by
  rw [perturbation, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    localRotation_unitary, localRotation_unitary, Matrix.one_kronecker_one]

/-- (|x⟩⟨x|) in the ordered product coordinates of the experiment. -/
def ketEffect (x : PairIndex → ℂ) : Matrix PairIndex PairIndex ℂ :=
  Matrix.vecMulVec x (star ∘ x)

/-- The exact Eq. (5) squared intensity for one independently chosen angle pair. -/
noncomputable def noisyIntensity (θ φ : Angles) (ξ ψ : PairIndex → ℂ) : ℝ :=
  Complex.normSq ((star ∘ (perturbation θ φ *ᵥ ξ)) ⬝ᵥ ψ)

/-- Eq. (5) is the Born trace of the rotated rank-one effect on the input pure density. -/
theorem noisyIntensity_eq_trace (θ φ : Angles) (ξ ψ : PairIndex → ℂ) :
    ((noisyIntensity θ φ ξ ψ : ℝ) : ℂ) =
      (ketEffect (perturbation θ φ *ᵥ ξ) * ketEffect ψ).trace := by
  let v := perturbation θ φ *ᵥ ξ
  change (Complex.normSq ((star ∘ v) ⬝ᵥ ψ) : ℂ) = (ketEffect v * ketEffect ψ).trace
  have hconj : v ⬝ᵥ (star ∘ ψ) = star ((star ∘ v) ⬝ᵥ ψ) := by
    simp [dotProduct, star_sum, star_mul, Function.comp_apply, mul_comm]
  rw [ketEffect, ketEffect, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, hconj]
  exact (Complex.mul_conj _).symm

end
end QatlibQuantumMeasurement.Papers.NoisyFour21
