module

import QatlibQuantumMeasurement.Papers.CavityDecay16.DisplacedSeries
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.CavityDecay16 Real

example {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (θ Γ t : ℝ) :
    polarization p 1 π θ Γ t = (π / 2) * sin (2 * θ) * exp (-Γ * t) * quasi p 0 := by
  have h := (reconstructed hp hs (by norm_num : (0 : ℝ) ≤ 1) le_rfl θ Γ t).2
  simpa [corrected] using h

example :
    let p : ℕ → ℝ := fun k => if k = 1 then 1 else 0
    moment p (1 / 2) ≠ moment p (-(1 / 2)) := by
  have h := one_photon_gap (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [printed_ratio (by norm_num : (1 : ℝ) / 2 ≠ 1)] at h
  exact h
