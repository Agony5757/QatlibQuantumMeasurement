module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TensorDerivative

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {I : Type*} [Fintype I]

/-- The ratio denominator of Eq. (16) is the sum of the four candidate prefix
traces: the trace of the ordered product against the sum of the four local SIC
branch tensors of the fixed family `A` equals the sum of the four branch traces.
The prefix matrix L and suffix matrix R can encode different tensors at each site. -/
theorem trace_mul_sum_sicTensor
    (L R : Matrix (I × I) (I × I) ℂ)
    (A : Bool → Bool → Matrix (I × I) (I × I) ℂ) :
    (L * (∑ m : Fin 4, sicTensor m A) * R).trace
      = ∑ m : Fin 4, (L * sicTensor m A * R).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
