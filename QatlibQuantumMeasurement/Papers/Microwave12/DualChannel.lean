module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# The leading cross moment of two detector channels

arXiv:1206.3405v1, Section V A, Eq. (34) and Eq. (35) with m=n=1.
The signal, the unused vacuum port and the two independent amplifier modes
are realized on four finite factors.
-/

namespace QatlibQuantumMeasurement.Papers.Microwave12

open Matrix
open scoped Kronecker Matrix

variable {A V H J : Type*}
variable [Fintype A] [Fintype V] [Fintype H] [Fintype J]
variable [DecidableEq A] [DecidableEq V] [DecidableEq H] [DecidableEq J]

local notation "Modes" => A × (V × (H × J))

/-- The state or operator tensor product in the order signal, vacuum, amplifier 1, amplifier 2. -/
public def fourModes (a : Matrix A A ℂ) (v : Matrix V V ℂ)
    (n₁ : Matrix H H ℂ) (n₂ : Matrix J J ℂ) : Matrix Modes Modes ℂ :=
  a ⊗ₖ (v ⊗ₖ (n₁ ⊗ₖ n₂))

/-- The gain-rescaled amplitude S₁ from Eq. (34). -/
public noncomputable def firstChannel (a : Matrix A A ℂ) (v : Matrix V V ℂ)
    (h₁ : Matrix H H ℂ) : Matrix Modes Modes ℂ :=
  fourModes a 1 1 1 + fourModes 1 v 1 1 + (Real.sqrt 2 : ℂ) • fourModes 1 1 h₁ᴴ 1

/-- The gain-rescaled amplitude S₂ from Eq. (34). -/
public noncomputable def secondChannel (a : Matrix A A ℂ) (v : Matrix V V ℂ)
    (h₂ : Matrix J J ℂ) : Matrix Modes Modes ℂ :=
  fourModes a 1 1 1 - fourModes 1 v 1 1 + (Real.sqrt 2 : ℂ) • fourModes 1 1 1 h₂ᴴ

omit [DecidableEq A] [DecidableEq V] [DecidableEq H] [DecidableEq J] in
private theorem fourModes_mul
    (a a' : Matrix A A ℂ) (v v' : Matrix V V ℂ) (h h' : Matrix H H ℂ) (j j' : Matrix J J ℂ) :
    fourModes a v h j * fourModes a' v' h' j' =
      fourModes (a * a') (v * v') (h * h') (j * j') := by
  simp only [fourModes, Matrix.mul_kronecker_mul]

omit [DecidableEq A] [DecidableEq V] [DecidableEq H] [DecidableEq J] in
private theorem fourModes_trace (a : Matrix A A ℂ) (v : Matrix V V ℂ)
    (n₁ : Matrix H H ℂ) (n₂ : Matrix J J ℂ) :
    (fourModes a v n₁ n₂).trace = a.trace * (v.trace * (n₁.trace * n₂.trace)) := by
  simp only [fourModes, Matrix.trace_kronecker]

omit [Fintype A] [Fintype V] [Fintype H] [Fintype J]
    [DecidableEq A] [DecidableEq V] [DecidableEq H] [DecidableEq J] in
private theorem fourModes_adjoint (a : Matrix A A ℂ) (v : Matrix V V ℂ)
    (n₁ : Matrix H H ℂ) (n₂ : Matrix J J ℂ) :
    (fourModes a v n₁ n₂)ᴴ = fourModes aᴴ vᴴ n₁ᴴ n₂ᴴ := by
  simp only [fourModes, Matrix.conjTranspose_kronecker]

/-- With a vacuum port and centered independent amplifiers, the first
dual-channel cross moment recovers the source occupation exactly. -/
public theorem first_cross_moment (a ρ : Matrix A A ℂ) (v ρv : Matrix V V ℂ)
    (h₁ ρ₁ : Matrix H H ℂ) (h₂ ρ₂ : Matrix J J ℂ)
    (hTv : ρv.trace = 1) (hT₁ : ρ₁.trace = 1) (hT₂ : ρ₂.trace = 1)
    (hHerm : ρv.IsHermitian) (hVac : v * ρv = 0)
    (h₁center : (ρ₁ * h₁).trace = 0) (h₂center : (ρ₂ * h₂ᴴ).trace = 0) :
    (fourModes ρ ρv ρ₁ ρ₂ *
      ((firstChannel (J := J) a v h₁)ᴴ * secondChannel (H := H) a v h₂)).trace =
      (ρ * (aᴴ * a)).trace := by
  have hvadj : ρv * vᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hVac
    rw [Matrix.conjTranspose_mul, hHerm.eq, Matrix.conjTranspose_zero] at h
    exact h
  have hvc : (ρv * v).trace = 0 := by rw [Matrix.trace_mul_comm, hVac, Matrix.trace_zero]
  have hvm : (ρv * (vᴴ * v)).trace = 0 := by
    rw [← Matrix.mul_assoc, hvadj, Matrix.zero_mul, Matrix.trace_zero]
  simp only [firstChannel, secondChannel, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    fourModes_adjoint, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, fourModes_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, fourModes_trace, hTv, hT₁, hT₂, hvadj,
    Matrix.trace_zero, hvc, hvm, h₁center, h₂center, mul_zero,
    mul_one, one_mul, sub_zero, add_zero, smul_zero]

end QatlibQuantumMeasurement.Papers.Microwave12
