module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Fujiwara16

/-- The logit coordinate `θ = log ((1 + ξ) / (1 - ξ))` from (7). -/
noncomputable def logit (ξ : ℝ) : ℝ :=
  Real.log ((1 + ξ) / (1 - ξ))

/-- The dual mean coordinate `η = (1 + ξ) / 2` from (9). -/
noncomputable def meanCoordinate (ξ : ℝ) : ℝ :=
  (1 + ξ) / 2

/-- Scalar form of (9): on `-1 < ξ < 1`, the logistic transform of the
logit coordinate is exactly the mean coordinate `(1 + ξ) / 2`. -/
theorem exp_logit_div_one_add_exp_logit (ξ : ℝ) (hξ : -1 < ξ ∧ ξ < 1) :
    Real.exp (logit ξ) / (1 + Real.exp (logit ξ)) = meanCoordinate ξ := by
  unfold logit meanCoordinate
  have hpos : 0 < (1 + ξ) / (1 - ξ) := by
    apply div_pos <;> linarith [hξ.1, hξ.2]
  have hne : (1 - ξ) ≠ 0 := by linarith [hξ.2]
  have hden : 1 + (1 + ξ) / (1 - ξ) ≠ 0 := by
    have hrewrite : 1 + (1 + ξ) / (1 - ξ) = 2 / (1 - ξ) := by
      field_simp [hne]
      ring
    rw [hrewrite]
    exact div_ne_zero (by norm_num) hne
  rw [Real.exp_log hpos]
  field_simp [hne, hden]
  ring

/-- Derivative form of (7): on `-1 < ξ < 1`,
`d/dξ log ((1 + ξ) / (1 - ξ)) = 2 / (1 - ξ^2)`. -/
theorem hasDerivAt_logit (ξ : ℝ) (hξ : -1 < ξ ∧ ξ < 1) :
    HasDerivAt logit (2 / (1 - ξ ^ 2)) ξ := by
  unfold logit
  have h1 : (1 + ξ) ≠ 0 := by linarith [hξ.1]
  have h2 : (1 - ξ) ≠ 0 := by linarith [hξ.2]
  have h3 : 1 - ξ ^ 2 ≠ 0 := by
    have hprod : 0 < (1 - ξ) * (1 + ξ) := by
      exact mul_pos (by linarith [hξ.2]) (by linarith [hξ.1])
    intro hzero
    nlinarith
  have hq : (1 + ξ) / (1 - ξ) ≠ 0 := div_ne_zero h1 h2
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 ξ := (hasDerivAt_id ξ).const_add 1
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) ξ := (hasDerivAt_id ξ).const_sub 1
  have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x))
      ((1 * (1 - ξ) - (1 + ξ) * -1) / (1 - ξ) ^ 2) ξ := hnum.fun_div hden h2
  have hlog := hdiv.log hq
  convert hlog using 1
  field_simp [h1, h2, h3]
  ring

/-- Componentwise finite-k form of (7)--(9): for `ξ : Fin k → ℝ` with every
component in `(-1, 1)`, the dual coordinate at each component is
`(1 + ξ_i) / 2`. -/
theorem finite_stokes_mean_eq (k : ℕ) (ξ : Fin k → ℝ)
    (hξ : ∀ i, -1 < ξ i ∧ ξ i < 1) :
    (fun i : Fin k => Real.exp (logit (ξ i)) /
      (1 + Real.exp (logit (ξ i)))) = fun i => meanCoordinate (ξ i) := by
  funext i
  exact exp_logit_div_one_add_exp_logit (ξ i) (hξ i)

end QatlibQuantumMeasurement.Papers.Fujiwara16
