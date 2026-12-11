module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Quadeer18

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The gradient of the quadratic generator `f(t) = t^2` at `y`, namely
`i ↦ 2 * y i`. -/
def quadraticGradient (y : ι → ℝ) : ι → ℝ :=
  fun i => 2 * y i

/-- The quadratic Bregman generator on finite real coordinates:
`∑ i, (x i ^ 2 - y i ^ 2 - (2 * y i) * (x i - y i))`.
This is Definition III.3 with `f(t) = t^2` and `∇f(y) = 2y`. -/
def quadraticBregman (x y : ι → ℝ) : ℝ :=
  ∑ i, (x i ^ 2 - y i ^ 2 - quadraticGradient y i * (x i - y i))

/-- For `f(t) = t^2`, the Bregman divergence is the squared Euclidean
distance in coordinates:
`d_f(x,y) = ∑ i, (x i - y i)^2`. -/
theorem quadraticBregman_eq_sq_distance (x y : ι → ℝ) :
    quadraticBregman x y = ∑ i, (x i - y i) ^ 2 := by
  simp only [quadraticBregman, quadraticGradient]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- The quadratic Bregman divergence is nonnegative. -/
theorem quadraticBregman_nonneg (x y : ι → ℝ) :
    0 ≤ quadraticBregman x y := by
  rw [quadraticBregman_eq_sq_distance]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i - y i))

variable {A : Type*} [Ring A] [Module ℝ A]

/-- The trace of the quadratic Bregman generator on an abstract finite-trace
algebra: `τ (ρ * ρ - σ * σ - 2 • (σ * (ρ - σ)))`. -/
def quadraticTraceBregman (τ : A →ₗ[ℝ] ℝ) (ρ σ : A) : ℝ :=
  τ (ρ * ρ - σ * σ - (2 : ℝ) • (σ * (ρ - σ)))

/-- If `τ` is cyclic, `τ (x * y) = τ (y * x)`, then the quadratic Bregman
trace equals `τ ((ρ - σ) * (ρ - σ))`.  Cyclicity is exactly the step that
handles noncommutativity of the operator product. -/
theorem quadraticTraceBregman_eq_trace_sq
    (τ : A →ₗ[ℝ] ℝ)
    (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (ρ σ : A) :
    quadraticTraceBregman τ ρ σ = τ ((ρ - σ) * (ρ - σ)) := by
  have hsq : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by
    noncomm_ring
  unfold quadraticTraceBregman
  rw [hsq]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, mul_sub]
  rw [hτ σ ρ]
  ring

end

end QatlibQuantumMeasurement.Papers.Quadeer18
