module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- If `M` and `Z` are differentiable at `θ` and positive there, then the
log-ratio `fun t => Real.log (M t / Z t)` has derivative
`M' / M θ - Z' / Z θ` at `θ`. Positivity is assumed only at the base point;
no global positivity, continuity, or smoothness is assumed beyond the two
`HasDerivAt` hypotheses. -/
theorem hasDerivAt_log_div
    {M Z : ℝ → ℝ} {M' Z' θ : ℝ}
    (hM : HasDerivAt M M' θ) (hZ : HasDerivAt Z Z' θ)
    (hMpos : 0 < M θ) (hZpos : 0 < Z θ) :
    HasDerivAt (fun t => Real.log (M t / Z t))
      (M' / M θ - Z' / Z θ) θ := by
  have hquot : HasDerivAt (fun t => M t / Z t)
      ((M' * Z θ - M θ * Z') / (Z θ) ^ 2) θ :=
    hM.div hZ hZpos.ne'
  have hne : M θ / Z θ ≠ 0 := (div_pos hMpos hZpos).ne'
  have hlog := hquot.log hne
  convert hlog using 1
  field_simp [hMpos.ne', hZpos.ne']

/-- Trace-one specialization: when the normalizing mass is identically one,
the derivative of `Real.log (M t / 1)` is `M' / M θ`. This is the
`Z ≡ 1`, `Z' = 0` case of `hasDerivAt_log_div`. -/
theorem hasDerivAt_log_div_traceOne
    {M : ℝ → ℝ} {M' θ : ℝ}
    (hM : HasDerivAt M M' θ) (hMpos : 0 < M θ) :
    HasDerivAt (fun t => Real.log (M t / 1)) (M' / M θ) θ := by
  simpa using hM.log hMpos.ne'

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
