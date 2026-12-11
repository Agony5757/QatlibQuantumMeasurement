module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.ErrorEvents
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem abs_tail_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) := by
  have hn : HasSubgaussianMGF (fun ω => -X ω) c μ := h.neg
  have hs : {ω | ε ≤ |X ω|} ⊆ {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} := by
    intro ω hw
    change ε ≤ |X ω| at hw
    rcases le_abs.mp hw with hp | hm
    · exact Or.inl hp
    · exact Or.inr hm
  calc
    _ ≤ μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω}) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ _ := (measureReal_union_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (h.measure_ge_le hε) (hn.measure_ge_le hε))

/-- Transfer of sub-Gaussian coordinate confidence bounds to the ENM
estimator. The loss is half the squared Bloch error as in Appendix A.
Only the coordinate MGF bounds for the unconstrained estimator are supplied. -/
theorem enm_subgaussian_error_le (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : Convex ℝ V)
    {truth : EuclideanSpace ℝ (Fin d)} (ht : truth ∈ V)
    (lls enm : Ω → EuclideanSpace ℝ (Fin d))
    (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2)
    {c : Fin d → ℝ≥0}
    (hmgf : ∀ i, HasSubgaussianMGF (fun ω => (lls ω - truth) i) (c i) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | (d : ℝ) * ε ^ 2 / 2 < ‖enm ω - truth‖ ^ 2 / 2} ≤
      ∑ i, 2 * Real.exp (-ε ^ 2 / (2 * c i)) := by
  let B (i : Fin d) : Set Ω := {ω | ε ≤ |(lls ω - truth) i|}
  have hcover : {ω | (d : ℝ) * ε ^ 2 / 2 < ‖lls ω - truth‖ ^ 2 / 2} ⊆ ⋃ i, B i := by
    intro ω hω
    by_contra hout
    have hcoord (i : Fin d) : |(lls ω - truth) i| ≤ ε :=
      le_of_lt (lt_of_not_ge fun hi => hout (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have hsq : ‖lls ω - truth‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
      have hsum : (∑ _ : Fin d, ε ^ 2) = (d : ℝ) * ε ^ 2 := by
        simp [nsmul_eq_mul]
      rw [EuclideanSpace.real_norm_sq_eq, ← hsum]
      exact Finset.sum_le_sum fun i _ => (sq_le_sq).mpr (by simpa [abs_of_nonneg hε] using hcoord i)
    change (d : ℝ) * ε ^ 2 / 2 < ‖lls ω - truth‖ ^ 2 / 2 at hω
    linarith
  calc
    _ ≤ μ.real {ω | (d : ℝ) * ε ^ 2 / 2 < ‖lls ω - truth‖ ^ 2 / 2} :=
      measureReal_mono (enm_error_subset hV ht lls enm _ hmem hmin) (measure_ne_top _ _)
    _ ≤ μ.real (⋃ i, B i) := measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ i, μ.real (B i) := measureReal_iUnion_fintype_le B
    _ ≤ _ := Finset.sum_le_sum fun i _ => abs_tail_le μ (hmgf i) hε

end QatlibQuantumMeasurement.Papers.Sugiyama13
