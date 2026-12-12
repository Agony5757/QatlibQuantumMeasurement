module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.GaussPNR20.PhotonProbe

/-! Applying the one-mode photon-number recovery formula and its baseline requirement. -/

open scoped Matrix
open QatlibQuantumMeasurement.Papers.GaussPNR20

example :
    displacedMean 1 (![2, -1] : Fin 2 → ℝ) (!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) 1 -
        numberMean 1 (![2, -1] : Fin 2 → ℝ) (!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) -
        1 / 2 = -1 := by
  simpa using recover_mean 1 (![2, -1] : Fin 2 → ℝ)
    (!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) 1

example : ∃ A B A' B' : Matrix (Fin 2) (Fin 2) ℝ, admissible A B ∧ admissible A' B' ∧
    reducedData A B = reducedData A' B' ∧ A ≠ A' := by
  obtain ⟨A, B, A', B', hAB, hAB', hdata, hmean, _⟩ := reduced_protocol_collision
  exact ⟨A, B, A', B', hAB, hAB', hdata,
    fun h => hmean (congrArg (fun M => coherentMean M 1) h)⟩
