import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PluginFisher

open QatlibQuantumMeasurement.Papers.LocalSICTomo24
open MeasureTheory

example (C : Fin 2 → Unit → Bool → Matrix Unit Unit ℂ)
    (hz : 0 < (mpdoRaw C).trace.re)
    (q : (Fin 2 → (Fin 2 → Fin 4)) → (Fin 2 → Fin 4) → ℝ)
    (dHat : (Fin 2 → (Fin 2 → Fin 4)) → (Fin 2 → Fin 4) →
      (Fin 2 × KrausAxis Unit Unit) → ℝ)
    (badFit : Set (Fin 2 → (Fin 2 → Fin 4))) {κ B η δ ε : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hg : ∀ x ∉ badFit, ∀ i, sicBornWeight (mpdoNorm C) (x i) ≠ 0 →
      κ ≤ sicBornWeight (mpdoNorm C) (x i) ∧ κ ≤ q x (x i) ∧
      |sicBornWeight (mpdoNorm C) (x i) - q x (x i)| ≤ δ ∧
      ∀ j, |sicNormInsert C j.1 j.2 (x i)| ≤ B ∧
        |sicNormInsert C j.1 j.2 (x i) - dHat x (x i) j| ≤ η) :
    let γ := η / κ + B * δ / κ ^ 2
    (mpdoShotLaw 2 C hz).real
      {x | ∃ j k, ε + γ * (2 * (B / κ) + γ) ≤
        |empFisher (fun w j => supportScore (q x w) (dHat x w j)) x j k - mpdoFisher C j k|} ≤
      (∑ j, ∑ k, mpdoFisherVar C j k) / (2 * ε ^ 2) + (mpdoShotLaw 2 C hz).real badFit :=
  mpdoPluginRatio_tail 2 C (by decide) hz q dHat badFit hκ hB hη hδ hε hg
