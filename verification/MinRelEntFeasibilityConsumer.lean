module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.MinRelEnt13.Feasibility

open Matrix QatlibQuantumMeasurement.Papers.MinRelEnt13
open scoped ComplexOrder

/-! The two-level family fixes the diagonal to `(1,0)` and leaves a real
off-diagonal direction unmeasured. All feasible unshifted states are singular. -/

private def base : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

private def direction (_ : Fin 1) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem attained : IsMinShift base direction 0 := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · have hBase : base.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by
        fin_cases i <;> simp
    simpa [shiftedState, affineState] using hBase
  · intro u s hs
    have hEntry : (shiftedState base direction u s) 1 1 =
        ((s / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [shiftedState, affineState, base, direction]
    have hDiag := Matrix.PosSemidef.diag_nonneg hs (i := 1)
    rw [hEntry] at hDiag
    have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simpa using (le_div_iff₀ hRoot).mp (Complex.zero_le_real.mp hDiag)

private example (u : Fin 1 → ℝ) : (affineState base direction u).trace = 1 := by
  have hDir : ∀ i, (direction i * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
    intro i
    norm_num [direction, Matrix.trace_fin_two]
  simpa [base, Matrix.trace_fin_two] using affine_moment base 1 direction u hDir

private example :
    (∃ u, (affineState base direction u).PosSemidef) ∧
      ∀ u, (affineState base direction u).PosSemidef →
        (affineState base direction u).det = 0 :=
  (feasibility31 (by decide) base direction 0 attained).2.2 rfl
