module

public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Concepts.FiniteEvent

open MeasureTheory

/-- A bad event covered by finitely many error events has probability
bounded by the sum of their individual upper bounds. -/
theorem measureReal_le_sum_of_cover {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : Set Ω) (err : I → Set Ω)
    (hcover : bad ⊆ ⋃ i, err i) (bound : I → ℝ)
    (hbound : ∀ i, μ.real (err i) ≤ bound i) :
    μ.real bad ≤ ∑ i, bound i :=
  (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le err).trans (Finset.sum_le_sum fun i _ => hbound i))

end QatlibQuantumMeasurement.Concepts.FiniteEvent
