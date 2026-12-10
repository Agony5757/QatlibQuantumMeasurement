module

import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalRisk

open QatlibQuantumMeasurement.Papers.NussCher09

example {I : Type*} [Fintype I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, p i = 0 ∨ q i = 0) (n : ℕ) : productOverlap p q (n + 1) / 2 = 0 := by
  rw [productOverlap_eq_zero_of_disjoint p q hp hq h n, zero_div]
