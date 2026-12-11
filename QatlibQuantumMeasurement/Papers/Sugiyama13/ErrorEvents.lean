module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.Projection
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared-error form of the projection argument. Threshold conversion
recovers (A4) for half the Euclidean distance. -/
theorem enm_error_subset {V : Set E} (hV : Convex ℝ V) {truth : E} (ht : truth ∈ V)
    (lls enm : Ω → E) (δ : ℝ) (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2) :
    {ω | δ < ‖enm ω - truth‖ ^ 2 / 2} ⊆ {ω | δ < ‖lls ω - truth‖ ^ 2 / 2} := by
  intro ω hw
  exact lt_of_lt_of_le hw (div_le_div_of_nonneg_right
    (projection_nonexpansive_sq hV (hmem ω) ht (hmin ω)) (by norm_num))

/-- The squared-error event comparison for the projected estimator (A3).
This is an intermediate form of (A2) under the supplied sample law. -/
theorem enm_error_measure_le [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Set E} (hV : Convex ℝ V) {truth : E} (ht : truth ∈ V)
    (lls enm : Ω → E) (δ : ℝ) (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2) :
    μ {ω | δ < ‖enm ω - truth‖ ^ 2 / 2} ≤ μ {ω | δ < ‖lls ω - truth‖ ^ 2 / 2} :=
  measure_mono (enm_error_subset hV ht lls enm δ hmem hmin)

/-- The literal threshold event in (A2) for the paper's Hilbert–Schmidt
distance. In Bloch coordinates this distance is half the Euclidean norm. -/
theorem enm_hs_error_measure_le [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Set E} (hV : Convex ℝ V) {truth : E} (ht : truth ∈ V)
    (lls enm : Ω → E) (δ : ℝ) (hmem : ∀ ω, enm ω ∈ V)
    (hmin : ∀ ω x, x ∈ V → ‖lls ω - enm ω‖ ^ 2 ≤ ‖lls ω - x‖ ^ 2) :
    μ {ω | δ < ‖enm ω - truth‖ / 2} ≤ μ {ω | δ < ‖lls ω - truth‖ / 2} := by
  apply measure_mono
  intro ω hω
  change δ < ‖enm ω - truth‖ / 2 at hω
  have hsq := projection_nonexpansive_sq hV (hmem ω) ht (hmin ω)
  have hnorm := (sq_le_sq₀ (norm_nonneg (enm ω - truth))
    (norm_nonneg (lls ω - truth))).mp hsq
  exact hω.trans_le (div_le_div_of_nonneg_right hnorm (by norm_num))

end QatlibQuantumMeasurement.Papers.Sugiyama13
