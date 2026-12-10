module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

public section

open scoped Kronecker

namespace QatlibQuantumMeasurement.Papers.FiniteDiscrimination.TensorTrace

/-- The trace of a Kronecker-product overlap factors into the product of the traces of its component overlaps. -/
theorem trace_overlap_kronecker {D E : Type*} [Fintype D] [Fintype E]
    (P Q : Matrix D D ℂ) (R S : Matrix E E ℂ) :
    ((P ⊗ₖ R) * (Q ⊗ₖ S)).trace = (P * Q).trace * (R * S).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- With tensor-product projection data, the weighted spectral overlap of two copies
factors into the two one-copy weighted overlaps. The projections and weights are
inputs, as in the construction following Eq. (6) of the source. -/
theorem weighted_overlap_kronecker {D E : Type*} [Fintype D] [Fintype E]
    (P Q : Matrix D D ℂ) (R S : Matrix E E ℂ) (b c : ℂ) :
    (b * c) * ((P ⊗ₖ R) * (Q ⊗ₖ S)).trace =
      (b * (P * Q).trace) * (c * (R * S).trace) := by
  rw [trace_overlap_kronecker]
  ac_rfl

end QatlibQuantumMeasurement.Papers.FiniteDiscrimination.TensorTrace

end
