module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.NoisyFour21.LocalRotation
import QatlibQuantumMeasurement.Papers.NoisyFour21.MUBReadout

/-! Concrete outcomes and trace-one reconstruction in the paper's printed frame. -/

open scoped Matrix Kronecker
open QatlibQuantumMeasurement.Papers.NoisyFour21

example : (mubEffect 4 * mubEffect 8).trace = (1 / 4 : ℂ) := by
  simpa using mub_overlap (4 : Fin 20) (8 : Fin 20)

example : (∑ j : Fin 4, mubEffect (groupedOutcome 2 j)) =
    (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  mub_basis_sum 2

example (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : ρ.trace = 1) :
    (∑ k : Fin 20, mubReadout ρ k • mubEffect k) - 1 = ρ := by
  rw [mub_synthesis, hρ, one_smul, add_sub_cancel_right]

private def ket (q : PairIndex) : PairIndex → ℂ :=
  fun i => if i = q then 1 else 0

example : noisyIntensity (0, 0, Real.pi / 2) (0, 0, 0) (ket (0, 0)) (ket (1, 0)) = 1 := by
  let P := perturbation (0, 0, Real.pi / 2) (0, 0, 0)
  have hdot : (star ∘ (P *ᵥ ket (0, 0))) ⬝ᵥ ket (1, 0) = star (P (1, 0) (0, 0)) := by
    simp [ket, Matrix.mulVec, dotProduct, mul_ite]
  change Complex.normSq ((star ∘ (P *ᵥ ket (0, 0))) ⬝ᵥ ket (1, 0)) = 1
  rw [hdot]
  simp [P, perturbation, localRotation_flip, localRotation_zero, Complex.normSq_apply]
