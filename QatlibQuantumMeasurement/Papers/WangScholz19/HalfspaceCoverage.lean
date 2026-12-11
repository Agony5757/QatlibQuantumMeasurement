module

public import QatlibQuantumMeasurement.Concepts.FiniteEvent
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.WangScholz19

open MeasureTheory

/-- Simultaneous one-sided coverage in Theorem 1 of arXiv:1808.09988v1,
with the Clopper–Pearson marginal bounds supplied. Independence between
the outcome counts for different POVM elements is unnecessary. -/
theorem halfspace_coverage {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (truth : I → ℝ) (threshold : I → Ω → ℝ)
    (hmeas : ∀ i, Measurable (threshold i)) (budget : I → ℝ)
    (htail : ∀ i, μ.real {ω | threshold i ω < truth i} ≤ budget i) :
    1 - ∑ i, budget i ≤ μ.real {ω | ∀ i, truth i ≤ threshold i ω} := by
  let good : Set Ω := {ω | ∀ i, truth i ≤ threshold i ω}
  have hgood : MeasurableSet good := by
    have hg : good = ⋂ i, {ω | truth i ≤ threshold i ω} := by ext ω; simp [good]
    rw [hg]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hmeas i)
  have hcover : goodᶜ ⊆ ⋃ i, {ω | threshold i ω < truth i} := by
    intro ω hω
    simpa [good, not_le] using hω
  have hbad := Concepts.FiniteEvent.measureReal_le_sum_of_cover μ goodᶜ
    (fun i => {ω | threshold i ω < truth i}) hcover budget htail
  rw [probReal_compl_eq_one_sub hgood] at hbad
  linarith

end QatlibQuantumMeasurement.Papers.WangScholz19
