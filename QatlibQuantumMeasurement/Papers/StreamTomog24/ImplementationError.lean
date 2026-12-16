module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MeasurementIsometry
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.NoncommRing

/-! Perturbation of the failure probability by the unitary implementation
error, Appendix C, Lemma 26. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

open Matrix
open QatlibQuantumMeasurement.Papers.MpoTomog24
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The trace norm of the output perturbation from two unitary
implementations is at most twice their Euclidean operator distance. -/
theorem unitary_output_trace_perturbation
    (U V ρ : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (V * ρ * Vᴴ - U * ρ * Uᴴ).traceNorm ≤ 2 * ‖V-U‖ := by
  have hρ₁eq := hρ.traceNorm_eq_trace
  have hρ₁ : ρ.traceNorm = 1 := by
    rw [htr] at hρ₁eq
    exact Complex.ofReal_injective (hρ₁eq.trans Complex.ofReal_one.symm)
  have hProduct (A B : Matrix I I ℂ) : (A * ρ * B).traceNorm ≤ ‖A‖ * ‖B‖ := by
    calc
      _ ≤ (A * ρ).traceNorm * ‖B‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (‖A‖ * ρ.traceNorm) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
      _ = _ := by rw [hρ₁, mul_one]
  have hsum : V * ρ * Vᴴ - U * ρ * Uᴴ = (V-U)*ρ*Vᴴ + U*ρ*(V-U)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hsum]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  have hV₁ : ‖Vᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose V).trans_le (l2_norm_unitary_le_one hV)
  have hL := (hProduct (V-U) Vᴴ).trans (mul_le_of_le_one_right (norm_nonneg _) hV₁)
  have hR := (hProduct U (V-U)ᴴ).trans (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hU))
  rw [Matrix.l2_opNorm_conjTranspose] at hR
  linarith only [hL,hR]

/-- For any effect of operator norm at most one the change in its Born
probability is bounded by twice the unitary implementation error. -/
theorem unitary_born_perturbation (U V ρ E : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hE : ‖E‖ ≤ 1) :
    |born E (V*ρ*Vᴴ) - born E (U*ρ*Uᴴ)| ≤ 2 * ‖V-U‖ := by
  let Δ := V*ρ*Vᴴ - U*ρ*Uᴴ
  have h : born E (V*ρ*Vᴴ) - born E (U*ρ*Uᴴ) = (E*Δ).trace.re := by
    simp only [Δ, born, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [h]
  calc
    _ ≤ ‖(E*Δ).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (E*Δ).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖E‖ * Δ.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ Δ.traceNorm := mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) hE
    _ ≤ _ := unitary_output_trace_perturbation U V ρ hU hV hρ htr

/-- A failure projector with exact probability at most ξ has approximate
probability at most 3ξ when the implementing unitary is ξ-close in operator norm. -/
theorem approximate_failure_probability_le (U V ρ E : Matrix I I ℂ) {ξ : ℝ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hEH : E.IsHermitian) (hE : E*E = E)
    (hApprox : ‖V-U‖ ≤ ξ)
    (hExact : born E (U*ρ*Uᴴ) ≤ ξ) :
    born E (V*ρ*Vᴴ) ≤ 3*ξ := by
  have hNorm : ‖E‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [hEH.eq, hE] at h
    nlinarith only [h, norm_nonneg E]
  have h := (le_abs_self _).trans (unitary_born_perturbation U V ρ E hU hV hρ htr hNorm)
  linarith only [h, hExact, hApprox]

end QatlibQuantumMeasurement.Papers.StreamTomog24
