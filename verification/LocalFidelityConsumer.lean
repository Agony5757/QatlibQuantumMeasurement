module

import QatlibQuantumMeasurement.Papers.CramerMPS10.LocalWitness

open scoped Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath (PartialTrace)
open QatlibQuantumMeasurement.Papers.CramerMPS10

example {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (d e : B → ℕ) (split : ∀ i, Fin (d i) × Fin (e i) ≃ I)
    (L σ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (ε : B → ℝ)
    (ρ H : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hH : H.IsHermitian) (hsum : H = ∑ i, liftObservable (split i) (L i))
    (hL : ∀ i, IsStarProjection (L i))
    (hε : ∀ i, (PartialTrace (ρ.submatrix (split i) (split i)) - σ i).traceNorm ≤ ε i)
    (g : I) (Δ : ℝ) (hΔ : 0 < Δ) (hz : hH.eigenvalues g = 0)
    (hg : ∀ i, i ≠ g → Δ ≤ hH.eigenvalues i) :
    1 - (∑ i, ((L i * σ i).trace.re + ε i)) / Δ ≤
      ((Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary)) ρ g g).re := by
  obtain ⟨hActual, hEstimated⟩ :=
    fidelity_ge_of_local_estimates d e split L σ ε ρ H hρ ht hH hsum hL hε g Δ hΔ hz hg
  exact hEstimated.trans hActual
