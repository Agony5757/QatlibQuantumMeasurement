module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

/-- The cutoff equivalence: for positive `Γ`, `R`, and `n`, the condition
`n ≤ Γ / R²` is equivalent to the radius condition `R ≤ sqrt (Γ / n)`. -/
theorem cutoff_iff_sqrt {Γ R n : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) (hn : 0 < n) :
    n ≤ Γ / R ^ 2 ↔ R ≤ Real.sqrt (Γ / n) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hΓn : 0 ≤ Γ / n := by positivity
  constructor
  · intro h
    have h1 : n * R ^ 2 ≤ Γ := (le_div_iff₀ hR2).mp h
    have h1' : R ^ 2 * n ≤ Γ := by nlinarith
    have h2 : R ^ 2 ≤ Γ / n := (le_div_iff₀ hn).mpr h1'
    have h3 : Real.sqrt (R ^ 2) ≤ Real.sqrt (Γ / n) := Real.sqrt_le_sqrt h2
    simpa [Real.sqrt_sq hR.le] using h3
  · intro h
    have hsq : R ^ 2 ≤ (Real.sqrt (Γ / n)) ^ 2 := by
      have hself := mul_self_le_mul_self hR.le h
      nlinarith
    have h2 : R ^ 2 ≤ Γ / n := by
      simpa [Real.sq_sqrt hΓn] using hsq
    have h1' : R ^ 2 * n ≤ Γ := (le_div_iff₀ hn).mp h2
    have h1 : n * R ^ 2 ≤ Γ := by nlinarith
    exact (le_div_iff₀ hR2).mpr h1

/-- The two-term risk envelope `min R (sqrt (Γ / n))`. -/
noncomputable def cutoffBound (Γ R n : ℝ) : ℝ :=
  min R (Real.sqrt (Γ / n))

/-- The risk bound of the pointwise rule that returns the center exactly when
`n ≤ Γ / R²`, and uses the high-count measurement otherwise. -/
noncomputable def piecewiseRisk (rCenter rHigh Γ R n : ℝ) : ℝ :=
  if n ≤ Γ / R ^ 2 then rCenter else rHigh

/-- The pointwise rule takes the center branch exactly in the low-count
regime. -/
theorem piecewiseRisk_eq_center {Γ R n rCenter rHigh : ℝ}
    (h : n ≤ Γ / R ^ 2) : piecewiseRisk rCenter rHigh Γ R n = rCenter := by
  unfold piecewiseRisk
  exact ite_eq_left h

/-- The pointwise rule takes the high-count branch outside the low-count
regime. -/
theorem piecewiseRisk_eq_high {Γ R n rCenter rHigh : ℝ}
    (h : ¬ n ≤ Γ / R ^ 2) : piecewiseRisk rCenter rHigh Γ R n = rHigh := by
  unfold piecewiseRisk
  exact ite_eq_right h

/-- In the low-count regime the envelope equals the radius term `R`. -/
theorem cutoffBound_eq_radius {Γ R n : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) (hn : 0 < n)
    (h : n ≤ Γ / R ^ 2) : cutoffBound Γ R n = R := by
  unfold cutoffBound
  exact min_eq_left ((cutoff_iff_sqrt hΓ hR hn).mp h)

/-- In the high-count regime the envelope equals the rate term
`sqrt (Γ / n)`. -/
theorem cutoffBound_eq_rate {Γ R n : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) (hn : 0 < n)
    (h : ¬ n ≤ Γ / R ^ 2) : cutoffBound Γ R n = Real.sqrt (Γ / n) := by
  unfold cutoffBound
  have hlt : Real.sqrt (Γ / n) < R := by
    refine lt_of_not_ge ?_
    intro hle
    exact h ((cutoff_iff_sqrt hΓ hR hn).mpr hle)
  exact min_eq_right hlt.le

/-- The cutoff rule combines the center risk and the large-sample risk.
The large-sample estimate is used only where that procedure is selected. -/
theorem piecewiseRisk_le_cutoffBound {Γ R n rCenter rHigh C : ℝ}
    (hΓ : 0 < Γ) (hR : 0 < R) (hn : 0 < n) (hC : 1 ≤ C)
    (hCenter : rCenter ≤ R)
    (hHighCountRate : Γ / R ^ 2 < n → rHigh ≤ C * Real.sqrt (Γ / n)) :
    piecewiseRisk rCenter rHigh Γ R n ≤ C * cutoffBound Γ R n := by
  by_cases h : n ≤ Γ / R ^ 2
  · rw [piecewiseRisk_eq_center h, cutoffBound_eq_radius hΓ hR hn h]
    exact hCenter.trans (by simpa using mul_le_mul_of_nonneg_right hC hR.le)
  · rw [piecewiseRisk_eq_high h, cutoffBound_eq_rate hΓ hR hn h]
    exact hHighCountRate (lt_of_not_ge h)

/-- The confidence-inflated threshold `Γδ = Γ + log (1 / δ)`. -/
noncomputable def gammaDelta (Γ δ : ℝ) : ℝ :=
  Γ + Real.log (1 / δ)

/-- The confidence-radius cutoff uses Γ plus log(1/δ) and preserves the
constant in the large-sample confidence bound, including the constant 16
of (56) when the corresponding large-sample hypothesis is available. -/
theorem piecewiseRisk_le_confidenceBound {Γ R n δ rCenter rHigh C : ℝ}
    (hΓ : 0 < Γ) (hR : 0 < R) (hn : 0 < n) (hC : 1 ≤ C)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 3)
    (hCenter : rCenter ≤ R)
    (hHighCountRate : gammaDelta Γ δ / R ^ 2 < n →
      rHigh ≤ C * Real.sqrt (gammaDelta Γ δ / n)) :
    piecewiseRisk rCenter rHigh (gammaDelta Γ δ) R n
      ≤ C * cutoffBound (gammaDelta Γ δ) R n := by
  have hδ1 : δ < 1 := by linarith
  have hlog : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    linarith
  have hΓδ : 0 < gammaDelta Γ δ := by
    unfold gammaDelta
    linarith
  exact piecewiseRisk_le_cutoffBound hΓδ hR hn hC hCenter hHighCountRate

end QatlibQuantumMeasurement.Papers.LocalMinimax26
