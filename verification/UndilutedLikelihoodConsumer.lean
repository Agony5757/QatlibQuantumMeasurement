import QatlibQuantumMeasurement.Papers.DilutedMLE06.LikelihoodCycle

open Matrix QatlibQuantumMeasurement.Papers.DilutedMLE06

example :
    let iterate := fun ρ => undilutedStep (qubitScore ρ) ρ
    let first := iterate initialQubit
    let second := iterate first
    second = initialQubit ∧ qubitLikelihood second < qubitLikelihood first := by
  dsimp only
  rw [undiluted_first_step]
  exact ⟨undiluted_second_step, likelihood_drops_on_return⟩

open scoped ComplexOrder in
example (R ρ : Matrix (Fin 2) (Fin 2) ℂ) (hR : R.IsHermitian) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hRρ : (R * ρ).trace = 1) :
    0 ≤ 2 * ((R * ρ * R).trace.re - 1) :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (score_trace_ge_one R ρ hR hρ htr hRρ))
