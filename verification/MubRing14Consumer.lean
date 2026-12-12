module

import QatlibQuantumMeasurement.Papers.MubRing14.MutualUnbiasedness

open QatlibQuantumMeasurement.Papers.MubRing14
open scoped Matrix

example : Complex.normSq ((((evaluate fieldCircuit) ^ (2 : ℕ))ᴴ * (evaluate fieldCircuit) ^ (7 : ℕ)) 1 4) =
    1 / 8 := by
  rw [evaluate_fieldCircuit]
  exact basisMatrix_mutuallyUnbiased 2 7 (by decide) 1 4

example : ∃ ζ : ℂ, Complex.normSq ζ = 1 ∧
    (evaluate fieldCircuit) ^ (9 : ℕ) = ζ • (1 : Matrix Register Register ℂ) := by
  rw [evaluate_fieldCircuit]
  exact generator_cycle
