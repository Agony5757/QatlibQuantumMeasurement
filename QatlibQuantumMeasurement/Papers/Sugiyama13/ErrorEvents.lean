module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.Projection
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise squared-loss implication (A4). In the paper's Bloch
coordinates the Hilbert–Schmidt loss is half the squared Euclidean error. -/
theorem enm_error_subset {V : Set E} (hV : Convex ℝ V) {truth : E} (ht : truth ∈ V)
    (lls enm : Ω → E) (δ : ℝ) (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2) :
    {ω | δ < ‖enm ω - truth‖ ^ 2 / 2} ⊆ {ω | δ < ‖lls ω - truth‖ ^ 2 / 2} := by
  intro ω hw
  exact lt_of_lt_of_le hw (div_le_div_of_nonneg_right
    (projection_nonexpansive_sq hV (hmem ω) ht (hmin ω)) (by norm_num))

/-- The error-event comparison (A2) for the projected estimator (A3), under
the supplied sample law. Every upper bound on the LLS event transfers to ENM. -/
theorem enm_error_measure_le [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Set E} (hV : Convex ℝ V) {truth : E} (ht : truth ∈ V)
    (lls enm : Ω → E) (δ : ℝ) (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2) :
    μ {ω | δ < ‖enm ω - truth‖ ^ 2 / 2} ≤ μ {ω | δ < ‖lls ω - truth‖ ^ 2 / 2} :=
  measure_mono (enm_error_subset hV ht lls enm δ hmem hmin)

end QatlibQuantumMeasurement.Papers.Sugiyama13
