module

import QatlibQuantumMeasurement.Papers.HamProtocol21.FiniteHamiltonian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.HamProtocol21
open scoped Matrix ComplexOrder

example (a b : ℂ) :
    twoRateChannel a b (!![0, 1; 1, 0] : Operator 2) = a • (!![0, 1; 1, 0] : Operator 2) ∧
    twoRateChannel a b (Matrix.diagonal ![1, -1] : Operator 2) =
      b • (Matrix.diagonal ![1, -1] : Operator 2) := by
  constructor
  · apply twoRateChannel_offDiagonal
    intro i
    fin_cases i <;> rfl
  · apply twoRateChannel_tracelessDiagonal
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · intro i j hij
      exact Matrix.diagonal_apply_ne _ hij

example (w : Fin 3 → ℝ) (H : Fin 3 → Operator 2) (hH : ∀ j, (H j).IsHermitian)
    (t r₁ r₂ : ℝ) (ha : offTransmission 2 r₁ r₂ ≠ 0) (hb : diagTransmission 2 r₁ r₂ ≠ 0)
    (ρ : Operator 2) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (haveraged : averageSnapshot w (fun j => evolution (H j) (hH j) t) ρ =
      twoRateChannel (offTransmission 2 r₁ r₂) (diagTransmission 2 r₁ r₂) ρ) :
    (∑ j, ∑ b, jointWeight w (fun j => evolution (H j) (hH j) t) ρ j b) = 1 ∧
    averageReconstruction (offTransmission 2 r₁ r₂) (diagTransmission 2 r₁ r₂)
      w (fun j => evolution (H j) (hH j) t) ρ = ρ :=
  ⟨(jointWeight_probability w _ ρ hw hsum hρ htrace).2,
    hamiltonianReconstruction_unbiased w H hH t r₁ r₂ ha hb ρ haveraged⟩
