module

import QatlibQuantumMeasurement.Papers.SingleSIC22.PauliShadows
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Real QatlibQuantumMeasurement.Papers.SingleSIC22

/-- Three two-qubit Pauli predictions from the same independent shots. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {Y : Fin M → Ω → Shot 2} (hM : 0 < M) (hm : ∀ i, Measurable (Y i))
    (hi : iIndepFun Y μ) (r : Fin 2 → Axis → ℝ)
    (law : ∀ i o, (μ.map (Y i)).real {o} = ∏ j, weight (r j) (o j))
    (W : Fin 3 → Fin 2 → Axis) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hd1 : δ < 1)
    (budget : 96 * log (6 / δ) / ε ^ 2 ≤ (M : ℝ)) :
    μ.real {ω | ∃ l, ε ≤ |(∑ i, score (W l) (Y i ω)) / M - ∏ j, r j (W l j)|} ≤ δ := by
  apply product_prediction hM hm hi r law W (by decide) he hd hd1
  norm_num
  exact budget
