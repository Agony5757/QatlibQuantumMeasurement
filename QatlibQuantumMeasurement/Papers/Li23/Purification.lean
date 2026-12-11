module

public import QatlibQuantumMeasurement.Concepts.Purification

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Li23

open Matrix
open scoped ComplexConjugate ComplexOrder

variable {P K : Type*} [Fintype P] [Fintype K]

/-- After contracting the virtual bonds in the locally purified ansatz of
arXiv:2308.06900v1, Eq. (1), this sum contracts the common purification word. -/
def purifiedState (ψ : Matrix P K ℂ) : Matrix P P ℂ :=
  fun p q => ∑ k, ψ p k * conj (ψ q k)

/-- The purification contraction in Eq. (1) is positive semidefinite.
Unit squared norm of the amplitudes gives unit trace. -/
theorem purifiedState_physical (ψ : Matrix P K ℂ)
    (hn : (∑ p, ∑ k, Complex.normSq (ψ p k)) = 1) :
    (purifiedState ψ).PosSemidef ∧ (purifiedState ψ).trace = 1 := by
  have h : purifiedState ψ = Concepts.Purification.reducedDensity ψ := by
    ext p q
    simp only [purifiedState, Concepts.Purification.reducedDensity, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def]
  rw [h]
  exact ⟨Concepts.Purification.reducedDensity_posSemidef ψ, by
    rw [Concepts.Purification.trace_reducedDensity, hn, Complex.ofReal_one]⟩

end QatlibQuantumMeasurement.Papers.Li23
