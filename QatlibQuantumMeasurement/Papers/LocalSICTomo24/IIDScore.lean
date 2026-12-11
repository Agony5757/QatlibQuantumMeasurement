module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SupportScore

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open scoped Topology
open Filter

variable {W : Type*}
variable [Fintype W]

variable [DecidableEq W] in
/-- The product path over a finite outcome space is differentiable, with
derivative the sum over outcomes of the path derivative times the product of
the remaining paths. -/
theorem hasDerivAt_finsetProd (p : W → ℝ → ℝ) (p' : W → ℝ) (θ : ℝ)
    (hd : ∀ w, HasDerivAt (p w) (p' w) θ) :
    HasDerivAt (fun t => ∏ w, p w t)
      (∑ w, p' w * ∏ i ∈ Finset.univ.erase w, p i θ) θ := by
  simpa only [smul_eq_mul, mul_comm] using (HasDerivAt.fun_finsetProd (u := Finset.univ) fun w _ => hd w)

variable [DecidableEq W] in
/-- Pointwise comparison behind the product rule: each summand of the product
derivative equals the product value times the corresponding support score.
Local nonnegativity is used only to kill the derivative at zero outcomes. -/
theorem prod_deriv_term_eq_prod_mul_supportScore (p : W → ℝ → ℝ) (p' : W → ℝ)
    (θ : ℝ) (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hnn : ∀ w, ∀ᶠ t in 𝓝 θ, 0 ≤ p w t) (w : W) :
    p' w * ∏ i ∈ Finset.univ.erase w, p i θ
      = (∏ i, p i θ) * supportScore (p w θ) (p' w) := by
  by_cases hp : p w θ = 0
  · have hp' : p' w = 0 := zeroProb_deriv_eq_zero (hd w) hp (hnn w)
    have hprod : (∏ i, p i θ) = 0 := Finset.prod_eq_zero (Finset.mem_univ w) hp
    rw [hp', zero_mul, hprod, zero_mul]
  · have hsplit : (∏ i, p i θ) = p w θ * ∏ i ∈ Finset.univ.erase w, p i θ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p i θ) (Finset.mem_univ w)]
    have hcancel : p w θ * (p' w / p w θ) = p' w := by
      rw [mul_comm]
      exact div_mul_cancel₀ (p' w) hp
    have hmain : (p w θ * ∏ i ∈ Finset.univ.erase w, p i θ) * (p' w / p w θ)
        = p' w * ∏ i ∈ Finset.univ.erase w, p i θ := by
      calc (p w θ * ∏ i ∈ Finset.univ.erase w, p i θ) * (p' w / p w θ)
          = (p w θ * (p' w / p w θ)) * ∏ i ∈ Finset.univ.erase w, p i θ := by
            ring
        _ = p' w * ∏ i ∈ Finset.univ.erase w, p i θ := by rw [hcancel]
    rw [supportScore, hsplit]
    exact hmain.symm

variable [DecidableEq W] in
/-- The product-rule derivative equals the product value times the sum of
support scores, including outcomes of zero probability. -/
theorem sum_prod_deriv_eq_prod_mul_sum_supportScore (p : W → ℝ → ℝ) (p' : W → ℝ)
    (θ : ℝ) (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hnn : ∀ w, ∀ᶠ t in 𝓝 θ, 0 ≤ p w t) :
    (∑ w, p' w * ∏ i ∈ Finset.univ.erase w, p i θ)
      = (∏ i, p i θ) * ∑ w, supportScore (p w θ) (p' w) := by
  calc (∑ w, p' w * ∏ i ∈ Finset.univ.erase w, p i θ)
      = ∑ w, (∏ i, p i θ) * supportScore (p w θ) (p' w) :=
        Finset.sum_congr rfl fun w _ =>
          prod_deriv_term_eq_prod_mul_supportScore p p' θ hd hnn w
    _ = (∏ i, p i θ) * ∑ w, supportScore (p w θ) (p' w) := by
        rw [Finset.mul_sum]

variable [DecidableEq W] in
/-- IID product-path derivative: for a finite outcome space and a family of
locally nonnegative differentiable paths, the derivative of `t ↦ ∏ w, p w t`
at `θ` is the product times the sum of support scores, with zero-weight
outcomes contributing zero. -/
theorem hasDerivAt_prod_eq_prod_mul_sum_supportScore (p : W → ℝ → ℝ) (p' : W → ℝ)
    (θ : ℝ) (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hnn : ∀ w, ∀ᶠ t in 𝓝 θ, 0 ≤ p w t) :
    HasDerivAt (fun t => ∏ w, p w t)
      ((∏ w, p w θ) * ∑ w, supportScore (p w θ) (p' w)) θ := by
  have h := hasDerivAt_finsetProd p p' θ hd
  rw [sum_prod_deriv_eq_prod_mul_sum_supportScore p p' θ hd hnn] at h
  exact h

/-- Normalization of a finite family forces its parameter derivatives to sum
to zero at `θ`, by uniqueness of derivatives of eventually constant paths. -/
theorem sum_deriv_eq_zero (p : W → ℝ → ℝ) (p' : W → ℝ) (θ : ℝ)
    (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hn : (fun t => ∑ w, p w t) =ᶠ[𝓝 θ] fun _ => 1) :
    ∑ w, p' w = 0 := by
  have hn' : HasDerivAt (fun t => ∑ w, p w t) (∑ w, p' w) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun w _ => hd w
  exact hn'.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hn)

/-- One-draw score mean zero: for a normalized family `∑ w, p w t = 1`
eventually at `θ`, the probability-weighted sum of support scores vanishes.
Neither global strict positivity nor pointwise positivity at `θ` is assumed. -/
theorem sum_prob_mul_supportScore_eq_zero (p : W → ℝ → ℝ) (p' : W → ℝ) (θ : ℝ)
    (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hnn : ∀ w, ∀ᶠ t in 𝓝 θ, 0 ≤ p w t)
    (hn : (fun t => ∑ w, p w t) =ᶠ[𝓝 θ] fun _ => 1) :
    (∑ w, p w θ * supportScore (p w θ) (p' w)) = 0 := by
  have hz : ∑ w, p' w = 0 := sum_deriv_eq_zero p p' θ hd hn
  have hswap : (∑ w, p w θ * supportScore (p w θ) (p' w)) = ∑ w, p' w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hp : p w θ = 0
    · have hp' : p' w = 0 := zeroProb_deriv_eq_zero (hd w) hp (hnn w)
      simp [hp, hp']
    · rw [supportScore, mul_comm]
      exact div_mul_cancel₀ (p' w) hp
  rw [hswap, hz]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
