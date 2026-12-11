module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.BlumeKohout12

open MeasureTheory

/-- Coverage of the strict likelihood-ratio region of Definition 1 of
arXiv:1202.5270v1. A strictly greater tail bound, as in Lemma 1, requires
an additional budget for outcomes lying exactly on the cutoff. -/
theorem strict_region_coverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (stat : Ω → ℝ) (hs : Measurable stat)
    (cut α tail atom : ℝ)
    (ht : μ.real {ω | cut < stat ω} ≤ tail)
    (ha : μ.real {ω | stat ω = cut} ≤ atom)
    (hbudget : tail + atom ≤ 1 - α) :
    α ≤ μ.real {ω | stat ω < cut} := by
  have hgood : MeasurableSet {ω | stat ω < cut} := measurableSet_lt hs measurable_const
  have hcover : {ω | stat ω < cut}ᶜ ⊆ {ω | cut < stat ω} ∪ {ω | stat ω = cut} := by
    intro ω hw
    change ¬ stat ω < cut at hw
    rcases lt_or_eq_of_le (le_of_not_gt hw) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq.symm
  have hbad := (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ht ha).trans hbudget))
  rw [probReal_compl_eq_one_sub hgood] at hbad
  linarith

end QatlibQuantumMeasurement.Papers.BlumeKohout12
