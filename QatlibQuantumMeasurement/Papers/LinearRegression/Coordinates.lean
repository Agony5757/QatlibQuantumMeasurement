module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

/-!
# Born coordinates for linear-regression tomography

The two lemmas implement the trace expansion and centered observations in
[Qi et al.](https://arxiv.org/abs/1304.6827v2), equations (1)–(4).
-/

namespace QatlibQuantumMeasurement.Papers.LinearRegression

/-- Given the density operator's coordinates and a unit-trace measurement projector,
the real part of its Born trace is the identity offset plus the coordinate inner product. -/
theorem born_coordinates {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]
    (ρ P : Matrix D D ℂ) (Ω : K → Matrix D D ℂ) (θ : K → ℝ)
    (hρ : ρ = ((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) +
      ∑ k, (θ k : ℂ) • Ω k)
    (hP : P.trace = 1) :
    (P * ρ).trace.re =
      1 / (Fintype.card D : ℝ) + ∑ k, (P * Ω k).trace.re * θ k := by
  simp only [hρ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sum,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hP, mul_one,
    Complex.add_re, Complex.re_sum, Complex.ofReal_re]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re, mul_comm]

/-- Subtracting the identity offset from observed frequencies expresses the data as
the real Born coordinates plus empirical-minus-exact residuals, as in equation (4). -/
theorem regression_coordinates {K : Type*} [Fintype K] (d : ℝ) (x θ : K → ℝ)
    (p f : ℝ) (h : p = 1 / d + ∑ k, x k * θ k) :
    f - 1 / d = (∑ k, x k * θ k) + (f - p) := by
  rw [h]
  ring

/-- With the density-model expansion and the unit-trace projector, the empirical
frequency obeys the centered regression relation with its actual Born residual. -/
theorem regression_from_born_trace {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]
    (ρ P : Matrix D D ℂ) (Ω : K → Matrix D D ℂ) (θ : K → ℝ) (f : ℝ)
    (hρ : ρ = ((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) +
      ∑ k, (θ k : ℂ) • Ω k)
    (hP : P.trace = 1) :
    f - 1 / (Fintype.card D : ℝ) =
      (∑ k, (P * Ω k).trace.re * θ k) + (f - (P * ρ).trace.re) := by
  exact regression_coordinates (Fintype.card D) (fun k => (P * Ω k).trace.re) θ
    (P * ρ).trace.re f (born_coordinates ρ P Ω θ hρ hP)

end QatlibQuantumMeasurement.Papers.LinearRegression
