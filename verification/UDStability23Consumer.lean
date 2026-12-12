module

import QatlibQuantumMeasurement.Papers.UDStability23.SecantGain

open QatlibQuantumMeasurement.Papers.UDStability23
open scoped Matrix.Norms.Frobenius ComplexOrder

/-- A perfect fit in the qubit density cone recovers the target exactly.
The estimate also covers the zero-noise case where the ratio is undefined. -/
example (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (σ Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : σ.PosSemidef ∧ σ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (K : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (cover : secants {X : Matrix (Fin 2) (Fin 2) ℂ | X.PosSemidef ∧ X.trace = 1} σ ⊆ K)
    (hg : 0 < gain (measure A) K) (h : measure A Y = measure A σ) :
    Y = σ := by
  have bound := density_recovery A σ Y hσ hY K cover hg 0 (by
    intro X _
    simp [h])
  simpa [sub_eq_zero] using bound

/-- Perturb two readout tables on the same feasible directions. -/
example (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) (σ Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hY : Y ∈ S) (ε : ℝ) (small : ε < gain (measure A) (secants S σ))
    (close : ∀ X ∈ secants S σ, ‖measure A X - measure B X‖ ≤ ε)
    (fit : measure B Y = measure B σ) : Y = σ :=
  stable_unique (measure A) (measure B) (Set.Subset.refl _) small close hY fit
