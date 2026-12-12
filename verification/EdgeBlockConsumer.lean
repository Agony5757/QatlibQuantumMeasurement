module

import QatlibQuantumMeasurement.Papers.EdgeBlock08.SpectralReconstruction

namespace QatlibQuantumMeasurement.Verification.EdgeBlock08

open Matrix QatlibQuantumMeasurement.Papers.EdgeBlock08

private def edgeFlip : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i.1 ≠ j.1 ∧ i.2 = j.2 then 1 else 0

/-- An ideal flip of the measured spin between the first two readouts
makes a second up outcome impossible, for any initial state and first rotation. -/
theorem flippedEdgeNeverSucceeds
    (R ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    jointTrace edgeFlip R ρ 1 = 0 := by
  rw [joint_eq_reduced]
  have hV : transition edgeFlip = 0 := by
    ext i j
    simp [transition_apply, edgeFlip]
  simp [hV, reducedTrace]

/-- Four successful-record probabilities suffice for any two-spin input's
conditioned block when the compressed transition meets the source spectral conditions. -/
theorem twoSpinConditionedRecovery
    (W R ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (S L : Matrix (Fin 2) (Fin 2) ℂ) (eigenvalues : Fin 2 → ℂ)
    (hV : transition W * S = S * diagonal eigenvalues) (hSL : S * L = 1)
    (hDistinct : Function.Injective (spectralNode eigenvalues))
    (hNonzero : ∀ p : Fin 2 × Fin 2, spectralNode eigenvalues p * (Sᴴ * S) p.2 p.1 ≠ 0)
    (hData : ∀ k < 4, jointTrace W R ρ k = jointTrace W R σ k) :
    initialBlock R ρ = initialBlock R σ := by
  apply reducedTrace_injective _ S L eigenvalues hV hSL hDistinct hNonzero
  intro k hk
  rw [← joint_eq_reduced, ← joint_eq_reduced]
  apply hData k
  simpa using hk

end QatlibQuantumMeasurement.Verification.EdgeBlock08
