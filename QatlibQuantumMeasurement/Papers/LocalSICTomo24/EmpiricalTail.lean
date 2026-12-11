module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory

/-- Finite weighted Markov inequality. For a finite set `s`, nonnegative
weights `q`, nonnegative scores `e`, and `δ > 0`, the `q`-mass of the
event `δ ≤ e x` is at most `δ⁻¹` times the `q`-weighted sum of `e`. -/
private theorem empiricalTail_markov
    {α : Type*}
    (s : Finset α) (q e : α → ℝ) (δ : ℝ)
    (hq : ∀ x ∈ s, 0 ≤ q x)
    (he : ∀ x ∈ s, 0 ≤ e x)
    (hδ : 0 < δ) :
    (∑ x ∈ s.filter (fun x => δ ≤ e x), q x)
      ≤ (∑ x ∈ s, q x * e x) / δ := by
  have hstep :
      δ * (∑ x ∈ s.filter (fun x => δ ≤ e x), q x)
        ≤ ∑ x ∈ s, q x * e x := by
    calc
      δ * (∑ x ∈ s.filter (fun x => δ ≤ e x), q x)
          = ∑ x ∈ s.filter (fun x => δ ≤ e x), δ * q x := by
              rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s.filter (fun x => δ ≤ e x), q x * e x := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hx' : x ∈ s ∧ δ ≤ e x := Finset.mem_filter.mp hx
            have hqe : q x * δ ≤ q x * e x :=
              mul_le_mul_of_nonneg_left hx'.2 (hq x hx'.1)
            simpa [mul_comm] using hqe
      _ ≤ ∑ x ∈ s, q x * e x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun x => δ ≤ e x) s) ?_
            intro x hxS _
            exact mul_nonneg (hq x hxS) (he x hxS)
  rw [le_div_iff₀ hδ]
  simpa [mul_comm] using hstep

/-- A finite probability law obeys Markov's inequality for every
nonnegative real statistic at a positive threshold. -/
theorem measureReal_ge_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : Ω → ℝ) (he : ∀ x, 0 ≤ e x) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {x | δ ≤ e x} ≤ (∫ x, e x ∂μ) / δ := by
  classical
  have hs : ((Finset.univ.filter (fun x => δ ≤ e x) : Finset Ω) : Set Ω) = {x | δ ≤ e x} := by
    ext x
    simp
  rw [← hs, ← sum_measureReal_singleton, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]
  exact empiricalTail_markov Finset.univ (fun x => μ.real {x}) e δ
    (fun _ _ => measureReal_nonneg) (fun x _ => he x) hδ

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
