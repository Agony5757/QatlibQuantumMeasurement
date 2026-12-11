module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Mu19

variable {d : Type*} [Fintype d]
variable {ι : Type*} [Fintype ι]

/-- A finite real-coordinate expansion of a complex matrix in a family `B`. -/
def HasRealCoordinates (ρ : Matrix d d ℂ) (B : ι → Matrix d d ℂ)
    (θ : ι → ℝ) : Prop :=
  ρ = ∑ i, (θ i : ℂ) • B i

/-- If `ρ = ∑ i, θ i • B i` with real `θ i`, then the real trace of the Born
weight `E * ρ` is the corresponding real linear combination of the weights
`E * B i`. This establishes only the directly derived linear Born map, not a
state-fitting or tomography theorem. -/
theorem real_trace_born_eq_sum
    {ρ E : Matrix d d ℂ} {B : ι → Matrix d d ℂ} {θ : ι → ℝ}
    (hρ : HasRealCoordinates ρ B θ) :
    (E * ρ).trace.re = ∑ i, θ i * (E * B i).trace.re := by
  change ρ = ∑ i, (θ i : ℂ) • B i at hρ
  rw [hρ, Matrix.mul_sum, Matrix.trace_sum]
  change Complex.reAddGroupHom (∑ i, (E * ((θ i : ℂ) • B i)).trace) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [Complex.mul_re]

end QatlibQuantumMeasurement.Papers.Mu19
