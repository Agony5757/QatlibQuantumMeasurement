module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Fixed quantum-reservoir readouts

For a finite Kraus representation of the input-to-reservoir map, the measured
occupation readout is the trace pairing on the input in Eq. (8) of
arXiv:2008.06378v1. The expansion in Eq. (6) allows signed coefficients.
-/

namespace QatlibQuantumMeasurement.Papers.ReservoirQST20

open Matrix
open scoped BigOperators ComplexOrder Matrix

variable {d r k : ℕ}

/-- The reservoir output when the input-to-reservoir map has fixed Kraus matrices. -/
public def reservoirOutput (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  ∑ a, K a * ρ * (K a)ᴴ

/-- The input observable obtained by pulling back the measured reservoir operator. -/
public def inputEffect (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    (N : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a, (K a)ᴴ * N * K a

/-- The pulled-back effect in Eq. (8) is positive when the measured operator is positive. -/
public theorem inputEffect_posSemidef (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    {N : Matrix (Fin r) (Fin r) ℂ} (hN : N.PosSemidef) :
    (inputEffect K N).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun a _ => hN.conjTranspose_mul_mul_same (K a)

/-- Eq. (8) for a fixed finite Kraus representation, including rectangular Kraus matrices. -/
public theorem readout_eq_trace (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    (N : Matrix (Fin r) (Fin r) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (reservoirOutput K ρ * N).trace = (ρ * inputEffect K N).trace := by
  simp only [reservoirOutput, inputEffect, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (K a)]
  simp only [Matrix.mul_assoc]

/-- Applying the same readout to an expansion in Eq. (6) preserves its signed real weights. -/
public theorem readout_sum (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    (N : Matrix (Fin r) (Fin r) ℂ) {m : ℕ} (α : Fin m → ℝ)
    (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (reservoirOutput K (∑ i, (α i : ℂ) • ρ i) * N).trace =
      ∑ i, (α i : ℂ) * (reservoirOutput K (ρ i) * N).trace := by
  simp only [readout_eq_trace, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

end QatlibQuantumMeasurement.Papers.ReservoirQST20
