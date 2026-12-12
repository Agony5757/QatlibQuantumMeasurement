module

import QatlibQuantumMeasurement.Papers.RigMLE25.TracePenalizedMLE

open scoped ComplexOrder

open QatlibQuantumMeasurement.Concepts.DualFrameTomography (bornProb)
open QatlibQuantumMeasurement.Papers.RigMLE25

private example {d : ℕ} (data : Data d (Fin 3)) (hweight : 0 < totalFrequency data)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hmin : IsPenalizedMLE data ρ) :
    ρ.PosSemidef ∧ ρ.trace = 1 := by
  have h := (traceOneMLE_iff_penalizedMLE data hweight ρ).mpr hmin
  exact ⟨h.1.1, h.2.1⟩

/-- A two-outcome measurement with a positive count for the identity effect and zero
counts for the zero effect. The zero-Born outcome does not obstruct admissibility. -/
private def oneObservedOutcome : Data 1 (Fin 2) where
  effect i := if i = 0 then 1 else 0
  effect_psd i := by
    by_cases hi : i = 0
    · simpa [hi] using (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef)
    · simpa [hi] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef)
  frequency i := if i = 0 then 3 else 0
  frequency_nonneg i := by by_cases hi : i = 0 <;> norm_num [hi]

private example : IsPenalizedMLE oneObservedOutcome (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hweight : 0 < totalFrequency oneObservedOutcome := by
    norm_num [totalFrequency, oneObservedOutcome, Fin.sum_univ_two]
  have htrace : (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1 := by
    simp [Matrix.trace_one]
  apply (traceOneMLE_iff_penalizedMLE oneObservedOutcome hweight 1).mp
  refine ⟨⟨Matrix.PosSemidef.one, ?_⟩, htrace, ?_⟩
  · intro i hi
    by_cases his : i = 0
    · simp [oneObservedOutcome, his, bornProb, htrace]
    · simp [oneObservedOutcome, his] at hi
  · intro σ _ hσ
    have hσone : σ = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simpa [Matrix.trace, Fin.sum_univ_one] using hσ
    rw [hσone]
