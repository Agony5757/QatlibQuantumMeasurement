module

import QatlibQuantumMeasurement.Papers.IonSideband22.JointResponse

open QatlibQuantumMeasurement.Papers.IonSideband22

example {P : (Fin 3 → ℕ) → ℝ} (hp : ∀ k, 0 ≤ P k) (hs : HasSum P 1)
    (Ω : Fin 3 → ℝ) (t : ℝ) :
    |spinLaw P Ω t (fun _ => false) - P (fun _ => 0) * response Ω t (fun _ => 0)| ≤
      1 - P (fun _ => 0) := by
  simpa using cutoff_error hp hs Ω t {fun _ => 0}

example (ω t : ℝ) :
    response (fun _ : Fin 2 => ω) t (fun j => if j = 0 then 1 else 0) =
      response (fun _ : Fin 2 => ω) t (fun j => if j = 0 then 0 else 1) :=
  swap_collision ω t 1 0
