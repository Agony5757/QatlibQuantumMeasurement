module

import QatlibQuantumMeasurement.Papers.UnseenPhoton22.FringeRecovery
import Mathlib.Tactic.NormNum

open QatlibQuantumMeasurement.Papers.UnseenPhoton22

example (p q r ξ : ℝ) (hp : 0 ≤ p) :
    (visibility (horizontal 1 p) : ℂ) * phasor (vertical 1 q r ξ) =
      ((r * Real.sqrt (p * q) : ℝ) : ℂ) * Complex.exp (ξ * Complex.I) := by
  simpa using recover_entry (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) hp q r ξ

example (a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (phasor (fringe b ξ) / (visibility (fringe b ξ) : ℂ)) /
      (phasor (fringe a 0) / (visibility (fringe a 0) : ℂ)) = Complex.exp (ξ * Complex.I) := by
  simpa using relative_phase ha hb 0 ξ
