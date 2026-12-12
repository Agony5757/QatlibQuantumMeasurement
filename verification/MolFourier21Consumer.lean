module

import QatlibQuantumMeasurement.Papers.MolFourier21.Azimuthal

open QatlibQuantumMeasurement.Papers.MolFourier21
open scoped Real

/-- At zero order the whole trace integrates to the total diagonal contribution. -/
example (s : Finset Block) (b : Block → ℂ) :
    (∫ φ in (0 : ℝ)..2 * π, profile s b φ) = ∑ p ∈ s with p.1 = p.2, b p := by
  simpa [mode, sector, order, sub_eq_zero] using angular_integral s b 0

/-- Two distinct projection pairs of difference one cannot be separated
by measuring the angular profile at more azimuths. -/
example (b b' : Block → ℂ) (h : b (1, 0) + b (0, -1) = b' (1, 0) + b' (0, -1)) :
    profile {(1, 0), (0, -1)} b = profile {(1, 0), (0, -1)} b' :=
  collision b (1, 0) (0, -1) (by decide) (by decide) b' h
