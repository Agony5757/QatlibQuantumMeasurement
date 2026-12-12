module

import QatlibQuantumMeasurement.Papers.WignerMin05.NoisyHomodyne

open MeasureTheory ProbabilityTheory
open QatlibQuantumMeasurement.Papers.WignerMin05

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X ξ : Ω → ℝ}
    (hX : Measurable X) (hξ : HasLaw ξ (gaussianReal 0 1) μ) (hind : X ⟂ᵢ[μ] ξ) (t : ℝ) :
    charFun (μ.map (fun ω => noisyReading (1 / 2) (X ω) (ξ ω) / Real.sqrt (1 / 2))) t =
      charFun (μ.map X) t * (Real.exp (-(1 / 4) * t ^ 2) : ℂ) := by
  have hγ : noiseExponent (1 / 2) = 1 / 4 := by norm_num [noiseExponent]
  rw [charFun_corrected_reading hX hξ hind (by norm_num) (by norm_num), hγ]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → ℝ × ℝ)
    (hobs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample μ) :
    variance (fun ω => estimate (1 / 2) 1 0 0 (fun i => sample i ω)) μ ≤
      Real.exp (1 / 2) / ((1 / 2 : ℝ) * n) := by
  have h := variance_estimate_le_proposition_one hn sample hobs hind
    (η := 1 / 2) (h := 1) (by norm_num) (by norm_num) (by norm_num) 0 0
  norm_num [noiseExponent] at h ⊢
  exact h
