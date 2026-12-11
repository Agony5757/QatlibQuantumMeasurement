module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Concepts.Purification

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder

variable {P K : Type*} [Fintype P] [Fintype K]

/-- The reduced density of a system with amplitude rows indexed by physical
basis states and columns indexed by an orthonormal purification basis. -/
def reducedDensity (ψ : Matrix P K ℂ) : Matrix P P ℂ := ψ * ψᴴ

/-- Summing over the purification labels gives a positive semidefinite
physical matrix. -/
theorem reducedDensity_posSemidef (ψ : Matrix P K ℂ) : (reducedDensity ψ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose ψ

/-- The trace of the reduced matrix is the squared norm of all amplitude
entries, hence is real before any normalization. -/
theorem trace_reducedDensity (ψ : Matrix P K ℂ) :
    (reducedDensity ψ).trace = (↑(∑ p, ∑ k, Complex.normSq (ψ p k)) : ℂ) := by
  simp only [reducedDensity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

end QatlibQuantumMeasurement.Concepts.Purification
