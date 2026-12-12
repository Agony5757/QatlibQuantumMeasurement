module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Tactic.Linarith

/-! The credible-content layer integral in Eq. (2) of arXiv:1902.02599v1. -/

@[expose] public section

open MeasureTheory Set

namespace QatlibQuantumMeasurement.Papers.IntrinBayes19

/-- For a normalized likelihood bounded above by one, the weighted content of a
threshold region is the threshold times its prior mass plus the integrated
prior mass of higher level sets. -/
public theorem threshold_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (likelihood : α → ℝ)
    (hL : Measurable likelihood) (hInt : Integrable likelihood μ)
    (hmax : ∀ x, likelihood x ≤ 1) (level : ℝ) (hlevel : level ≤ 1) :
    (∫ x in {x | level ≤ likelihood x}, likelihood x ∂μ) =
      level * μ.real {x | level ≤ likelihood x} +
      ∫ t in level..1, μ.real {x | t ≤ likelihood x} := by
  let region := {x | level ≤ likelihood x}
  have hregion : MeasurableSet region := measurableSet_le measurable_const hL
  have hrest : Integrable likelihood (μ.restrict region) := hInt.restrict
  have hexcess : Integrable (fun x => likelihood x - level) (μ.restrict region) :=
    hrest.sub (integrable_const level)
  have hnonneg : 0 ≤ᵐ[μ.restrict region] (fun x => likelihood x - level) := by
    filter_upwards [ae_restrict_mem hregion] with x hx
    exact sub_nonneg.mpr hx
  have hbounded : (fun x => likelihood x - level) ≤ᵐ[μ.restrict region] (fun _ => 1 - level) :=
    Filter.Eventually.of_forall fun x => sub_le_sub_right (hmax x) level
  have htail :
      ∀ t ∈ Ioc 0 (1 - level),
        (μ.restrict region).real {x | t ≤ likelihood x - level} =
          μ.real {x | t + level ≤ likelihood x} := by
    intro t ht
    rw [measureReal_restrict_apply (measurableSet_le measurable_const (hL.sub_const level))]
    have ht0 := ht.1
    congr 1
    ext x
    change (t ≤ likelihood x - level ∧ level ≤ likelihood x) ↔ t + level ≤ likelihood x
    constructor
    · rintro ⟨hx, _⟩
      linarith
    · intro hx
      constructor <;> linarith
  have hshift :
      (∫ x, (likelihood x - level) ∂(μ.restrict region)) =
        ∫ t in level..1, μ.real {x | t ≤ likelihood x} := by
    calc
      _ = ∫ t in Ioc 0 (1 - level), (μ.restrict region).real {x | t ≤ likelihood x - level} :=
        hexcess.integral_eq_integral_Ioc_meas_le hnonneg hbounded
      _ = ∫ t in Ioc 0 (1 - level), μ.real {x | t + level ≤ likelihood x} :=
        setIntegral_congr_fun measurableSet_Ioc htail
      _ = ∫ t in 0..(1 - level), μ.real {x | t + level ≤ likelihood x} :=
        (intervalIntegral.integral_of_le (sub_nonneg.mpr hlevel)).symm
      _ = ∫ t in level..1, μ.real {x | t ≤ likelihood x} := by
        simpa only [zero_add, sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right
            (a := 0) (b := 1 - level) (fun t => μ.real {x | t ≤ likelihood x}) level)
  rw [integral_sub hrest (integrable_const level), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul] at hshift
  change (∫ x, likelihood x ∂(μ.restrict region)) = level * μ.real region + _
  linarith [hshift]

/-- Eq. (2) of arXiv:1902.02599v1 for a normalized likelihood with positive
evidence. Posterior content is obtained from the prior masses of nested threshold
regions through the exact layer integral. -/
public theorem credibility_eq_layer_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (likelihood : α → ℝ)
    (hL : Measurable likelihood) (hInt : Integrable likelihood μ)
    (hnonneg : ∀ x, 0 ≤ likelihood x) (hmax : ∀ x, likelihood x ≤ 1)
    (level : ℝ) (_hle0 : 0 ≤ level) (hle1 : level ≤ 1)
    (_hevidence : (0 : ℝ) < ∫ x, likelihood x ∂μ) :
    (∫ x in {x | level ≤ likelihood x}, likelihood x ∂μ) / (∫ x, likelihood x ∂μ) =
      (level * μ.real {x | level ≤ likelihood x} +
        ∫ t in level..1, μ.real {x | t ≤ likelihood x}) /
        (∫ t in (0 : ℝ)..1, μ.real {x | t ≤ likelihood x}) := by
  have hall : {x | 0 ≤ likelihood x} = (univ : Set α) := eq_univ_of_forall hnonneg
  have hevidence : (∫ x, likelihood x ∂μ) = ∫ t in (0 : ℝ)..1, μ.real {x | t ≤ likelihood x} := by
    simpa only [hall, Measure.restrict_univ, zero_mul, zero_add] using
      threshold_moment μ likelihood hL hInt hmax 0 zero_le_one
  exact congrArg₂ (· / ·) (threshold_moment μ likelihood hL hInt hmax level hle1) hevidence

end QatlibQuantumMeasurement.Papers.IntrinBayes19
