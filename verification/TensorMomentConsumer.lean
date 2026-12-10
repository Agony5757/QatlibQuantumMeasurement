module

import QatlibQuantumMeasurement.Papers.NussCher09.OperatorMoment
import QatlibQuantumMeasurement.Papers.NussCher09.TensorPower

open QatlibQuantumMeasurement.Papers.NussCher09
open scoped ComplexOrder MatrixOrder

/-- A two-copy consumer specializes the tensor trace identity at any admissible
Chernoff parameter. -/
example {I : Type*} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Matrix.trace ((tensorCopies A 2) ^ (1 - s) * (tensorCopies B 2) ^ s) =
      (Matrix.trace (A ^ (1 - s) * B ^ s)) ^ 2 :=
  trace_tensorCopies_rpow A B hA hB s hs₀ hs₁ 2
