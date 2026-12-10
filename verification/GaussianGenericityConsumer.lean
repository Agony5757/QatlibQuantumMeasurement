module

import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneGenericity

open MeasureTheory Matrix
open QatlibQuantumMeasurement.Papers.GaussianDyn26

-- A fixed single-coordinate readout in one mode identifies the two
-- first moments and three symmetric entries for almost every transfer.
example (b : Fin 2 → ℝ) (hb : b ≠ 0) :
    ∀ᵐ z : Fin 2 × Fin 2 → ℝ, ∀ t : ℕ,
      let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => z (i,j)
      (∀ x y : Fin 2 → ℝ,
        (∀ i < 2, homodyne T b x (t+i) = homodyne T b y (t+i)) → x = y) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
        (∀ i < 3, homodyneCov T b A (t+i) = homodyneCov T b B (t+i)) → A = B) := by
  simpa only [Fintype.card_fin, show (2 + 1 : ℕ).choose 2 = 3 by decide] using
    ae_identifying_windows b hb
