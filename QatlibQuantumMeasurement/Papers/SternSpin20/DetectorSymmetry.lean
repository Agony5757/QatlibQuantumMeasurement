module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.SternSpin20

open scoped Matrix ComplexConjugate

abbrev Screen := ℝ × ℝ
abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev Amplitude := Screen → SpinMatrix

private def sigmaY : SpinMatrix := !![0, -Complex.I; Complex.I, 0]

/-- The spin-dependent Hamiltonian term in Eq. (A1), with the coupling
constant factored out. -/
noncomputable def fieldMatrix (q : Screen) : SpinMatrix :=
  !![-(q.2 : ℂ), (q.1 : ℂ); (q.1 : ℂ), (q.2 : ℂ)]

/-- Reflection across the screen line spanned by the unit vector `(u,v)`. -/
noncomputable def reflect (u v : ℝ) (q : Screen) : Screen :=
  let d := 2 * (u * q.1 + v * q.2)
  (d * u - q.1, d * v - q.2)

/-- The spin transformation paired with the coordinate reflection acts by
conjugation on the source quadrupole field. -/
theorem fieldMatrix_reflect (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (q : Screen) :
    fieldMatrix (u, v) * fieldMatrix (reflect u v q) = fieldMatrix q * fieldMatrix (u, v) := by
  have hc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast hUnit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldMatrix, reflect, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination (2 * (u * (q.1 : ℂ) + v * (q.2 : ℂ))) * hc

/-- Every point on the reflection line is fixed. -/
theorem reflect_on_line (u v t : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) :
    reflect u v (t * u, t * v) = (t * u, t * v) := by
  apply Prod.ext
  · dsimp [reflect]
    linear_combination (2 * t * u) * hUnit
  · dsimp [reflect]
    linear_combination (2 * t * v) * hUnit

private theorem reflect_norm (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (q : Screen) :
    (reflect u v q).1 ^ 2 + (reflect u v q).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  let d := u * q.1 + v * q.2
  change (2 * d * u - q.1) ^ 2 + (2 * d * v - q.2) ^ 2 = q.1 ^ 2 + q.2 ^ 2
  linear_combination (4 * d ^ 2) * hUnit

/-- The circular Gaussian of Eq. (A2) at λ = 1 is invariant under every
screen reflection. -/
noncomputable def circularGaussian (q : Screen) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4)

theorem circularGaussian_reflect (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (q : Screen) :
    circularGaussian (reflect u v q) = circularGaussian q := by
  unfold circularGaussian
  rw [reflect_norm u v hUnit]

private theorem field_self_adjoint (q : Screen) : (fieldMatrix q)ᴴ = fieldMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fieldMatrix]

private theorem field_square (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) :
    fieldMatrix (u, v) * fieldMatrix (u, v) = 1 := by
  have hc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast hUnit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination hc

private theorem field_sigmaY (q : Screen) :
    fieldMatrix q * sigmaY = -(sigmaY * fieldMatrix q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldMatrix, sigmaY, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem trace_sigmaY_zero (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1)
    (A : SpinMatrix) (hCommutes : fieldMatrix (u, v) * A = A * fieldMatrix (u, v)) :
    (A * sigmaY * Aᴴ).trace = 0 := by
  let S := fieldMatrix (u, v)
  let B := A * sigmaY * Aᴴ
  have hAdj : Aᴴ * S = S * Aᴴ := by
    simpa only [Matrix.conjTranspose_mul, field_self_adjoint] using
      congrArg Matrix.conjTranspose hCommutes
  have hNeg : S * B = -(B * S) := calc
    S * B = (S * A) * sigmaY * Aᴴ := by simp only [B, mul_assoc]
    _ = A * (S * sigmaY) * Aᴴ := by rw [hCommutes, mul_assoc A S sigmaY]
    _ = -(A * (sigmaY * S) * Aᴴ) := by rw [field_sigmaY, mul_neg, neg_mul]
    _ = -(B * S) := by simp only [B, mul_assoc, hAdj]
  have hSquare : S * S = 1 := field_square u v hUnit
  have hTrace : B.trace = -B.trace := calc
    B.trace = ((S * S) * B).trace := by rw [hSquare, one_mul]
    _ = (S * (S * B)).trace := by rw [mul_assoc]
    _ = -(S * (B * S)).trace := by rw [hNeg, mul_neg, Matrix.trace_neg]
    _ = -((S * B) * S).trace := by simp only [B, mul_assoc]
    _ = -(S * (S * B)).trace := by rw [Matrix.trace_mul_comm (S * B) S]
    _ = -B.trace := by rw [← mul_assoc, hSquare, one_mul]
  change B.trace = 0
  linear_combination (1 / 2 : ℂ) * hTrace

/-- Input spin density written in the source Bloch coordinates. -/
noncomputable def spinDensity (s₁ s₂ s₃ : ℝ) : SpinMatrix :=
  !![((1 : ℂ) + s₃) / 2, ((s₁ : ℂ) - Complex.I * s₂) / 2;
     ((s₁ : ℂ) + Complex.I * s₂) / 2, ((1 : ℂ) - s₃) / 2]

/-- The unobserved spin is traced out at the screen, as in Eq. (7) and
Eq. (A18). -/
noncomputable def intensity (A : SpinMatrix) (s₁ s₂ s₃ : ℝ) : ℝ :=
  (A * spinDensity s₁ s₂ s₃ * Aᴴ).trace.re

private theorem spinDensity_sub (s₁ s₂ s₂' s₃ : ℝ) :
    spinDensity s₁ s₂ s₃ - spinDensity s₁ s₂' s₃ = (((s₂ - s₂' : ℝ) : ℂ) / 2) • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinDensity, sigmaY, smul_eq_mul] <;> ring

/-- Commutation of the screen amplitude with the paired reflection spin
forces the σ₂ component of the actual partial trace to vanish. -/
theorem intensity_independent_of_s₂ (u v : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1) (A : SpinMatrix)
    (hCommutes : fieldMatrix (u, v) * A = A * fieldMatrix (u, v)) (s₁ s₂ s₂' s₃ : ℝ) :
    intensity A s₁ s₂ s₃ = intensity A s₁ s₂' s₃ := by
  have hZero := trace_sigmaY_zero u v hUnit A hCommutes
  have hTrace : (A * spinDensity s₁ s₂ s₃ * Aᴴ).trace =
      (A * spinDensity s₁ s₂' s₃ * Aᴴ).trace := by
    apply sub_eq_zero.mp
    rw [← Matrix.trace_sub, ← sub_mul, ← mul_sub, spinDensity_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, hZero, smul_zero]
  exact congrArg Complex.re hTrace

end QatlibQuantumMeasurement.Papers.SternSpin20
