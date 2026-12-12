module

import QatlibQuantumMeasurement.Papers.WeakMoment21.TwoSelections

open QatlibQuantumMeasurement.Papers.WeakMoment21
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : Module.End ℂ H) (φ ψ : H)

/-- Reconstruct a third moment from two second moments and the first on the original branch. -/
example (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0) (hp : ⟪partner A φ, ψ⟫_ℂ ≠ 0) :
    moment A φ ψ 3 =
      ⟪φ, A φ⟫_ℂ * (moment A φ ψ 2 - moment A (partner A φ) ψ 2) +
      moment A (partner A φ) ψ 2 * moment A φ ψ 1 :=
  step A φ ψ hA h hp 2

/-- An eigenstate postselection needs no orthogonal readout. -/
example (hA : A.IsSymmetric) (h : ⟪φ, ψ⟫_ℂ ≠ 0)
    (he : A φ = ⟪φ, A φ⟫_ℂ • φ) : moment A φ ψ 3 = ⟪φ, A φ⟫_ℂ ^ 3 :=
  zero_spread A φ ψ hA h (sub_eq_zero.mpr he) 3
