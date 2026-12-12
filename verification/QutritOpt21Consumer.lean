module

import QatlibQuantumMeasurement.Papers.QutritOpt21.OpticalSignals

open QatlibQuantumMeasurement.Papers.QutritOpt21
open scoped Real

/-- A resonant measurement still separates the two quadratures despite unequal damping. -/
example (ρ : Qutrit) (γ t : ℝ) :
    let g := Real.exp (-γ * t)
    (readOsc 1 0 g (signals 1 0 g (π / 2) ρ) : ℂ) -
      (readOsc 1 0 1 (signals 1 0 1 0 ρ) : ℂ) * Complex.I = ρ 0 2 :=
  recover_outer 1 0 ρ 1 _ zero_lt_one one_ne_zero (Real.exp_ne_zero _)

/-- Calibration at the two phases suffices even if the gain varies at all other times. -/
example (ρ σ : Qutrit) (Δ γ : ℝ)
    (h : ∀ x, signals 1 Δ (Real.exp (-γ * x)) x ρ = signals 1 Δ (Real.exp (-γ * x)) x σ) :
    contrast ρ = contrast σ :=
  ((trace_iff 1 Δ ρ σ (fun x => Real.exp (-γ * x)) zero_lt_one
    (Real.exp_ne_zero _) (Real.exp_ne_zero _)).mp h).2
