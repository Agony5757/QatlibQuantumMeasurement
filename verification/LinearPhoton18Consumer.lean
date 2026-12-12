module

import QatlibQuantumMeasurement.Papers.LinearPhoton18.TwoModePhases
import QatlibQuantumMeasurement.Papers.LinearPhoton18.VacuumInterferometer

open QatlibQuantumMeasurement.Papers.LinearPhoton18
open scoped Matrix

/-- Four phase settings cannot fill the five-column highest-order N=2 phase matrix. -/
example (nodes : Fin 4 → ℂ) (response : Band 2 → ℂ) :
    ¬ Function.Injective (phaseMatrix nodes response).mulVecLin := by
  intro h
  have hbound := phase_row_bound nodes response h
  norm_num at hbound

/-- Five actual source-grid settings recover these two-photon phase coefficients. -/
example :
    let A := phaseMatrix (sourceNodes 2) (fun _ => 1)
    let c : Band 2 → ℂ := ![1, 0, 2, 0, 1]
    A⁻¹ *ᵥ (A *ᵥ c) = c :=
  reconstruct_phase_coefficients 2 (fun _ => 1) ![1, 0, 2, 0, 1] (by simp)

/-- One fixed four-mode interferometer recovers the state with coherence `-i/2`. -/
example : reconstructQubit (photonCount (qubitState (1 / 2) 0 (-1 / 2))) =
    qubitState (1 / 2) 0 (-1 / 2) :=
  reconstructQubit_photonCount _ _ _

example : photonCount (qubitState (1 / 2) 0 (-1 / 2)) 1 = 1 / 2 := by
  have h := (photonCount_coordinates (1 / 2) 0 (-1 / 2)).2.1
  norm_num at h ⊢
  exact h

/-- The Eq. (5) row test excludes three output modes for the two-photon case. -/
example : ¬ 2 * 2 + 1 ≤ (2 + 3 - 2).choose 2 := by
  intro h
  have himpossible := (ancillary_row_count_iff (N := 2) (P := 3) (by decide) (by decide)).mp h
  norm_num at himpossible
