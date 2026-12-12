module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2301.11121v1, Section 2.1. The single-meter Fisher
quantity here is per shot. Its physical domain excludes zero coupling. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.OneObs23

open scoped Real Topology
open Filter

/-- Single-parameter inverse Fisher error for a pure qubit with polar
amplitude angle α, after dropping the sample-size factor in Eq. (6). -/
def error (θ α : ℝ) : ℝ :=
  4 * Real.sin α ^ 2 * ((Real.sin (θ / 2) ^ 2)⁻¹ - Real.sin α ^ 2)

/-- The doubly integrated pure-state average from Eq. (10), retaining
the full phase interval and the polar Jacobian. -/
def average (θ : ℝ) : ℝ :=
  (1 / π) * ∫ α in (0 : ℝ)..π / 2, ∫ _β in (0 : ℝ)..π, error θ α * Real.sin (2 * α)

/-- On the source domain the calibrated coupling has a nonzero sine. -/
theorem coupling_pos {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.1, hθ.2])

/-- Substituting the binary meter probabilities into Eq. (6) yields the
phase-independent error used for the continuous average. -/
theorem binary_error {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) (α : ℝ) :
    let p := Real.sin α ^ 2 * Real.sin (θ / 2) ^ 2
    4 * (1 - p) * p / Real.sin (θ / 2) ^ 4 = error θ α := by
  have h := (coupling_pos hθ).ne'
  dsimp only [error]
  field_simp

private def primitive (θ α : ℝ) : ℝ :=
  (2 * (Real.sin (θ / 2) ^ 2)⁻¹) * Real.sin α ^ 4 - (4 / 3) * Real.sin α ^ 6

private theorem deriv_primitive (θ α : ℝ) :
    HasDerivAt (primitive θ) (error θ α * Real.sin (2 * α)) α := by
  have h := Real.hasDerivAt_sin α
  have h' := ((h.pow 4).const_mul (2 * (Real.sin (θ / 2) ^ 2)⁻¹)).sub
    ((h.pow 6).const_mul (4 / 3))
  convert h' using 1
  · rfl
  · rw [error, Real.sin_two_mul]
    norm_num
    ring

/-- Integrating the inverse Fisher quantity itself against the pure-state
prior gives 2 csc²(θ/2) − 4/3. -/
theorem integral_value (θ : ℝ) : average θ = 2 / Real.sin (θ / 2) ^ 2 - 4 / 3 := by
  have hi : (∫ α in (0 : ℝ)..π / 2, error θ α * Real.sin (2 * α)) =
      primitive θ (π / 2) - primitive θ 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => deriv_primitive θ α)
    apply Continuous.intervalIntegrable
    unfold error
    fun_prop
  simp only [average, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hi, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero,
    one_mul]
  simp [primitive]
  ring

/-- The exact trigonometric form displayed after Eq. (10). -/
theorem average_formula {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) :
    average θ = (2 / 3) * (2 + Real.cos θ) / Real.sin (θ / 2) ^ 2 := by
  have h := (coupling_pos hθ).ne'
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hd := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hd
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [integral_value, hc]
  field_simp
  ring

/-- The pure-state average decreases strictly on the whole physical interval. -/
theorem strict_decrease : StrictAntiOn average (Set.Ioc (0 : ℝ) π) := by
  intro x hx y hy hxy
  have hs : Real.sin (x / 2) < Real.sin (y / 2) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
    · linarith
  rw [integral_value, integral_value]
  exact sub_lt_sub_right (div_lt_div_of_pos_left (by norm_num)
    (sq_pos_of_pos (coupling_pos hx)) (by nlinarith [coupling_pos hx])) _

/-- The optimal coupling attains 2/3 and is unique. -/
theorem minimum {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) :
    2 / 3 ≤ average θ ∧ (average θ = 2 / 3 ↔ θ = π) := by
  have hπ : average π = 2 / 3 := by norm_num [integral_value]
  rw [← hπ]
  rcases hθ.2.eq_or_lt with h | h
  · simp [h]
  · have he := strict_decrease hθ ⟨Real.pi_pos, le_rfl⟩ h
    exact ⟨he.le, iff_of_false he.ne' h.ne⟩

/-- The zero-coupling endpoint is singular from the right. -/
theorem diverges : Tendsto average (𝓝[>] (0 : ℝ)) atTop := by
  have hs : Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun θ : ℝ => Real.sin (θ / 2) ^ 2) := by fun_prop
      simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact sq_pos_of_pos (coupling_pos ⟨hθ.1, hθ.2.le⟩)
  have hinv := tendsto_inv_nhdsGT_zero.comp hs
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hinv.eventually (eventually_ge_atTop ((z + 4 / 3) / 2))] with x hx
  rw [integral_value, div_eq_mul_inv]
  change (z + 4 / 3) / 2 ≤ (Real.sin (x / 2) ^ 2)⁻¹ at hx
  linarith

end QatlibQuantumMeasurement.Papers.OneObs23
