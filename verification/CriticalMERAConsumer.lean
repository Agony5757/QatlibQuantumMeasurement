module

import QatlibQuantumMeasurement.Papers.CriticalMERA14.AscendingOverhead
import QatlibQuantumMeasurement.Papers.CriticalMERA14.FrozenEnvironment
import QatlibQuantumMeasurement.Papers.CriticalMERA14.LayerCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace QatlibQuantumMeasurement.Verification.CriticalMERA14

open Matrix QatlibQuantumMeasurement.Papers.CriticalMERA14

private def phaseSigns : Fin 4 → ℂ := ![1, -1, 1, -1]

private def phaseGate : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨diagonal phaseSigns, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h : (fun i => phaseSigns i * (star phaseSigns) i) = fun _ => (1 : ℂ) := by
      funext i
      fin_cases i <;> simp [phaseSigns, Pi.star_apply]
    rw [h, Matrix.diagonal_one]⟩

private def singularValues : Fin 4 → ℝ := ![3, 2, 1, 0]

private def environment : Matrix (Fin 4) (Fin 4) ℂ :=
  phaseGate.val * diagonal (fun i => (singularValues i : ℂ)) * (1 : Matrix.unitaryGroup (Fin 4) ℂ).valᴴ

/-- For the fixed two-qubit environment with diagonal entries (3, −2, 1, 0),
the phase-gate update attains the optimal score 6 over all two-qubit gates. -/
theorem fourDimensionalUpdate (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    frozenObjective environment U ≤ 6 ∧ frozenObjective environment phaseGate⁻¹ = 6 := by
  have hUpdate :
      frozenObjective environment (svdUpdate phaseGate 1) = 6 := by
    rw [frozenObjective_update environment phaseGate 1 singularValues rfl]
    norm_num [singularValues, Fin.sum_univ_four]
  refine ⟨?_, by simpa [svdUpdate] using hUpdate⟩
  have hNonneg (i : Fin 4) : 0 ≤ singularValues i := by fin_cases i <;> norm_num [singularValues]
  exact (frozenObjective_le_update environment phaseGate 1 singularValues rfl hNonneg U).trans
    hUpdate.le

private noncomputable def initialState : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![3 / 4, 1 / 4, 0, 0]

private def keptState : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 0, 0, 0]

private theorem phase_preserves_diagonal (v : Fin 4 → ℂ) :
    layerConjugation phaseGate (diagonal v) = diagonal v := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  change diagonal phaseSigns * diagonal v * (diagonal phaseSigns)ᴴ = _
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [phaseSigns]

/-- Two explicit layers, one with a rank-one truncation and then one retaining
the whole kept state, have the first layer's state distance as their error budget. -/
theorem twoLayerCertificate :
    stateDistance initialState (reconstructed initialState [(phaseGate, keptState), (1, keptState)]) ≤
      stateDistance initialState keptState := by
  have hDiag : layerConjugation phaseGate initialState = initialState := phase_preserves_diagonal _
  have h := trace_distance_certificate initialState [(phaseGate, keptState), (1, keptState)]
  simpa [errorBudget, hDiag, stateDistance] using h

/-- A factor-two ascending gain requires a fourfold shot budget
in the source's statistical model. -/
theorem twofoldGainFourfoldShots (scale : ℝ) :
    2 * shotError scale 400 = shotError scale 100 := by
  convert shot_multiplier scale 2 100 (by norm_num) (by norm_num) using 1
  norm_num

end QatlibQuantumMeasurement.Verification.CriticalMERA14
