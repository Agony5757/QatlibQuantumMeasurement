module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordered pulse readout of a dark system

The finite-dimensional matrix form of arXiv:1901.11232v1, Eqs. (2)–(4).
Tracing the four dark-system blocks after coherently controlling the two pulse
orders yields the probe density matrix and its Pauli expectations.
-/

namespace QatlibQuantumMeasurement.Papers.DarkPulsed19

open Matrix
open scoped Matrix

variable {d : ℕ}

/-- Eq. (3), the conditional evolution for probe state zero. -/
public def pulse0 (A B : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) := (B * A) ^ N

/-- Eq. (3), the conditional evolution for probe state one. -/
public def pulse1 (A B : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) := (A * B) ^ N

/-- Trace each block of the controlled evolution of the initial plus probe
tensored with the dark-system matrix `ρ`. -/
public noncomputable def reducedProbe (U₀ U₁ ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(U₀ * ρ * U₀ᴴ).trace / 2, (U₀ * ρ * U₁ᴴ).trace / 2;
     (U₁ * ρ * U₀ᴴ).trace / 2, (U₁ * ρ * U₁ᴴ).trace / 2]

/-- Probe Pauli X. -/
public def probeX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Probe Pauli Y with the convention used in Eq. (4). -/
public def probeY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Probe Pauli Z. -/
public def probeZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The first identity of Eq. (4). The X measurement extracts the symmetric
part of the ordered overlap. -/
public theorem trace_probeX (U₀ U₁ ρ : Matrix (Fin d) (Fin d) ℂ) :
    (probeX * reducedProbe U₀ U₁ ρ).trace = ((U₀ᴴ * U₁ + U₁ᴴ * U₀) * ρ).trace / 2 := by
  simp [probeX, reducedProbe, Matrix.trace_fin_two,
    Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_cycle U₁ ρ U₀ᴴ,
    Matrix.trace_mul_cycle U₀ ρ U₁ᴴ, add_div]

/-- The second identity of Eq. (4). The Y measurement extracts the
antisymmetric part of the ordered overlap. -/
public theorem trace_probeY (U₀ U₁ ρ : Matrix (Fin d) (Fin d) ℂ) :
    (probeY * reducedProbe U₀ U₁ ρ).trace =
      ((U₀ᴴ * U₁ - U₁ᴴ * U₀) * ρ).trace / (2 * Complex.I) := by
  let z₀ := (U₁ᴴ * U₀ * ρ).trace
  let z₁ := (U₀ᴴ * U₁ * ρ).trace
  have hY : (probeY * reducedProbe U₀ U₁ ρ).trace =
      -Complex.I * (z₁ / 2) + Complex.I * (z₀ / 2) := by
    simp [probeY, reducedProbe, Matrix.trace_fin_two,
      Matrix.trace_mul_cycle U₁ ρ U₀ᴴ, Matrix.trace_mul_cycle U₀ ρ U₁ᴴ, z₀, z₁]
  rw [hY, sub_mul, Matrix.trace_sub]
  apply (eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).2
  change (-Complex.I * (z₁ / 2) + Complex.I * (z₀ / 2)) * (2 * Complex.I) = z₁ - z₀
  calc
    _ = (z₀ - z₁) * (Complex.I * Complex.I) := by ring
    _ = z₁ - z₀ := by rw [Complex.I_mul_I]; ring

/-- The two diagonal probe populations agree when both controlled branches
preserve the trace. -/
public theorem trace_probeZ (U₀ U₁ ρ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : U₀ᴴ * U₀ = 1) (h₁ : U₁ᴴ * U₁ = 1) :
    (probeZ * reducedProbe U₀ U₁ ρ).trace = 0 := by
  simp [probeZ, reducedProbe, Matrix.trace_fin_two,
    Matrix.trace_mul_cycle U₀ ρ U₀ᴴ, Matrix.trace_mul_cycle U₁ ρ U₁ᴴ, h₀, h₁]

/-- For a Hermitian dark state, the X and Y readouts are the real and imaginary
components of the ordered overlap expectation, with the sign of Eq. (4). -/
public theorem probe_components (U₀ U₁ ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρᴴ = ρ) :
    (probeX * reducedProbe U₀ U₁ ρ).trace = (↑(U₀ᴴ * U₁ * ρ).trace.re : ℂ) ∧
    (probeY * reducedProbe U₀ U₁ ρ).trace = (↑(U₀ᴴ * U₁ * ρ).trace.im : ℂ) := by
  let z := (U₀ᴴ * U₁ * ρ).trace
  have hz : star z = (U₁ᴴ * U₀ * ρ).trace := by
    calc
      star z = ((U₀ᴴ * U₁ * ρ)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = _ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hρ, Matrix.trace_mul_comm ρ]
  constructor
  · rw [trace_probeX, add_mul, Matrix.trace_add, ← hz]
    exact (Complex.re_eq_add_conj z).symm
  · rw [trace_probeY, sub_mul, Matrix.trace_sub, ← hz]
    change (z - (starRingEnd ℂ) z) / (2 * Complex.I) = (z.im : ℂ)
    rw [Complex.sub_conj]
    push_cast
    field_simp [Complex.I_ne_zero]

end QatlibQuantumMeasurement.Papers.DarkPulsed19
