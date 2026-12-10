module

import QatlibQuantumMeasurement.Papers.GaussianDyn26.HomodyneExceptions

open Matrix
open scoped Matrix
open QatlibQuantumMeasurement.Papers.GaussianDyn26

example : oneModeSqueezeᵀ * oneModeSymplectic * oneModeSqueeze = oneModeSymplectic :=
  one_mode_symplectic_identifies_covariance.1

example (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ i < 3, homodyneCov oneModeSqueeze oneModeDirection A i =
      homodyneCov oneModeSqueeze oneModeDirection B i) :
    A = B :=
  one_mode_symplectic_identifies_covariance.2.2 A B hA hB h

example (T : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ)
    (hT : ∀ i : Fin 4, (i : ℕ) < 2 → ∀ j : Fin 4, 2 ≤ (j : ℕ) → T i j = 0)
    (hb : ∀ j : Fin 4, 2 ≤ (j : ℕ) → b j = 0) :
    ¬ Function.Injective (fun x : Fin 4 → ℝ => homodyne T b x) := by
  let S : Set (Fin 4) := { j | (j : ℕ) < 2 }
  exact block_decoupled_not_identifying T b S
    (fun i hi j hj => hT i hi j (Nat.le_of_not_lt hj))
    (fun j hj => hb j (Nat.le_of_not_lt hj)) ⟨2, by decide⟩
