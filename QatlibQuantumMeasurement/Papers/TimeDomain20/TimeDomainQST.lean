module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Time-domain reconstruction of virtual measurement outcomes

The sampled random-unitary dynamics and the linear inversion in arXiv:2010.13777v1,
Section III, Eqs. (6), (8)–(10). State reconstruction also requires an
informationally complete family of virtual measurement effects.
-/

namespace QatlibQuantumMeasurement.Papers.TimeDomain20

open Matrix
open scoped BigOperators Matrix

variable {d k : ℕ}

/-- The density matrix evolved by the mixture in Eq. (6) at sampled time `j`. -/
public def sampledEvolution (P : Matrix (Fin k) (Fin k) ℝ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin k) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a, (P j a : ℂ) • (U a * ρ * (U a)ᴴ)

/-- The fixed measurement effect conjugated by the `a`-th unitary in Eq. (8). -/
public def virtualEffect (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (a : Fin k) : Matrix (Fin d) (Fin d) ℂ :=
  (U a)ᴴ * M * U a

/-- The sampled expectation of a fixed effect. -/
public def sampledReadout (P : Matrix (Fin k) (Fin k) ℝ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (M ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin k) : ℝ :=
  (M * sampledEvolution P U ρ j).trace.re

/-- Eq. (9) with the real coefficients evaluated at the sampled times. -/
public theorem sampled_system (P : Matrix (Fin k) (Fin k) ℝ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) (M ρ : Matrix (Fin d) (Fin d) ℂ) :
    sampledReadout P U M ρ = P.mulVec (fun a => (virtualEffect U M a * ρ).trace.re) := by
  funext j
  simp only [sampledReadout, sampledEvolution, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Complex.re_ofReal_mul, ← Matrix.mul_assoc M (U a * ρ) (U a)ᴴ, Matrix.trace_mul_comm]
  simp only [virtualEffect, Matrix.mul_assoc]

/-- Theorem 1. When the sampled coefficient matrix has nonzero determinant,
its inverse recovers each conjugated-effect expectation from the fixed-effect readings. -/
public theorem recover_virtual (P : Matrix (Fin k) (Fin k) ℝ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (M ρ : Matrix (Fin d) (Fin d) ℂ) (hP : P.det ≠ 0) :
    P⁻¹.mulVec (sampledReadout P U M ρ) = fun a => (virtualEffect U M a * ρ).trace.re := by
  rw [sampled_system, Matrix.mulVec_mulVec,
    P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP), Matrix.one_mulVec]

end QatlibQuantumMeasurement.Papers.TimeDomain20
