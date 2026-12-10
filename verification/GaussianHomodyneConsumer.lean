module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneRecurrence

open Matrix
open QatlibQuantumMeasurement.Papers.GaussianDyn26

-- A single mode has two first moments and three independent covariance entries.
example (T : Matrix (Fin 2) (Fin 2) ℝ) (b x y : Fin 2 → ℝ) (t : ℕ)
    (hdata : ∀ i < 2, homodyne T b x (t + i) = homodyne T b y (t + i)) (k : ℕ) :
    homodyne T b x (t + k) = homodyne T b y (t + k) :=
  homodyne_forward T b x y t (by simpa using hdata) k

example (T A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (b : Fin 2 → ℝ) (t : ℕ)
    (hdata : ∀ i < 3, homodyneCov T b A (t + i) = homodyneCov T b B (t + i)) (k : ℕ) :
    homodyneCov T b A (t + k) = homodyneCov T b B (t + k) :=
  homodyne_cov_forward T A B hA hB b t (by
    simpa only [Fintype.card_fin, show (2 + 1 : ℕ).choose 2 = 3 by decide] using hdata) k
