module

import QatlibQuantumMeasurement.Papers.QuartitNmr14.Conditioning

open QatlibQuantumMeasurement.Papers.QuartitNmr14
open scoped Matrix Polynomial
open Polynomial

example (ρ : Matrix Level Level ℂ) (hρ : ρ.IsHermitian) :
    populationReadout ρ (0, true, true) = (design *ᵥ stateCoordinates ρ) (0, true, true) :=
  populationReadout_eq_design ρ hρ _

example : normal.charpoly = (X - C (6 : ℝ)) * (X - C (2 : ℝ)) ^ 15 ∧ conditionNumber = 3 :=
  ⟨normal_charpoly, conditionNumber_eq_three⟩
