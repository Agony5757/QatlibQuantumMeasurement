import QatlibQuantumMeasurement.Papers.FerrieMLE18.PauliAdmissibility

open QatlibQuantumMeasurement.Papers.FerrieMLE18

/-- The exact matrix loss of the pure z estimate exceeds that of the mixed estimate. -/
example : 1 - matrixPauliReward (QatlibQuantumMeasurement.Papers.SelfCalTomog12.bloch 0 0 0) <
    1 - matrixPauliReward (projector ![(1 : ℂ), 0]) :=
  matrix_pauli_pure_loss_strict _ (by
    simp [dotProduct, Fin.sum_univ_two, Pi.star_apply])

/-- The concrete experiment never rules out any state at either outcome. -/
example (ρ : Density) : 0 < likelihood true ρ ∧ 0 < likelihood false ρ :=
  ⟨likelihood_pos true ρ, likelihood_pos false ρ⟩

/-- Any estimator reducing the risk at one state raises it elsewhere. -/
example (δ : Bool → Density) (ρ : Density) (h : risk δ ρ < risk mixedPureEstimator ρ) :
    ∃ σ, risk mixedPureEstimator σ < risk δ σ := by
  by_contra! hdom
  exact mixed_pure_admissible ⟨δ, hdom, ρ, h⟩
