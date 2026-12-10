module

import QatlibQuantumMeasurement.Papers.NussCher09.QuantumLimit

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set Filter
open QatlibQuantumMeasurement.Papers.NussCher09

example {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : {A : Matrix I I ℂ // A.PosSemidef ∧ A.trace = 1}) :
    ENNReal.log (ENNReal.ofReal (sInf
      ((fun s : ℝ => (Matrix.trace ((ρ : Matrix I I ℂ) ^ (1 - s) *
        (σ : Matrix I I ℂ) ^ s)).re) '' Icc 0 1))) ≤
      liminf (fun n => logRiskRate ((1 / 2 : ℝ) * (tensorCopies (σ : Matrix I I ℂ) n).trace.re) n) atTop := by
  have h := symmetric_chernoff_lower ρ σ (fun _ => 0) (fun _ => Matrix.conjTranspose_zero)
    (fun _ => Matrix.mul_zero 0)
  simpa [projectionRisk] using h
