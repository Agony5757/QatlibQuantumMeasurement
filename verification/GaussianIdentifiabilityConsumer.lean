module

import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneIdentifiability

open Matrix
open QatlibQuantumMeasurement.Papers.GaussianDyn26

-- The same evolution can identify both parts of the state for a fixed
-- phase-space coordinate, despite the other measurement coefficient being zero.
example :
    ∃ T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (t : ℕ) (x y : Fin 2 → ℝ),
        (∀ i < 2, homodyne T (Pi.single 1 1) x (t+i) = homodyne T (Pi.single 1 1) y (t+i)) → x = y) ∧
      (∀ (t : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℝ), A.IsSymm → B.IsSymm →
        (∀ i < 3, homodyneCov T (Pi.single 1 1) A (t+i) =
          homodyneCov T (Pi.single 1 1) B (t+i)) → A = B) := by
  have h : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
    intro hz
    have h1 := congrFun hz 1
    simp at h1
  simpa only [Fintype.card_fin, show (2 + 1 : ℕ).choose 2 = 3 by decide]
    using exists_identifying_evolution _ h
