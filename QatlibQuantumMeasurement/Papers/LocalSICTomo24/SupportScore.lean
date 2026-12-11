module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {W : Type*}

/-- The support score `p' / p`, declared to be `0` at outcomes of zero
probability so that the score is total on the finite outcome space. -/
noncomputable def supportScore (p p' : ℝ) : ℝ := p' / p

/-- On positive-probability outcomes the support score agrees with the
derivative of the log-likelihood path. -/
theorem supportScore_eq_deriv_log (p : W → ℝ → ℝ) (p' : W → ℝ) (θ : ℝ) (w : W)
    (hd : HasDerivAt (p w) (p' w) θ) (hp : p w θ ≠ 0) :
    supportScore (p w θ) (p' w) = deriv (fun t => Real.log (p w t)) θ := by
  exact ((hd.log hp).deriv).symm

/-- A locally nonnegative differentiable zero-probability outcome path has
`p' = 0` at any interior parameter, since the zero is a local minimum of the
path itself. -/
theorem zeroProb_deriv_eq_zero {p : ℝ → ℝ} {p' θ : ℝ} (hd : HasDerivAt p p' θ)
    (h0 : p θ = 0) (hnn : ∀ᶠ t in 𝓝 θ, 0 ≤ p t) : p' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (hnn.mono fun t ht => by rw [h0]; exact ht) hd

variable [Fintype W]

/-- For a locally nonnegative finite law, normalization and local unbiasedness
give the contrast score moment. At zero-probability outcomes the derivative
vanishes by Fermat's theorem, so the weighted moment discards those terms. -/
theorem supportScore_moment (p : W → ℝ → ℝ) (p' v : W → ℝ) (f : ℝ → ℝ)
    (f' θ : ℝ) (hd : ∀ w, HasDerivAt (p w) (p' w) θ)
    (hp : ∀ w, ∀ᶠ t in 𝓝 θ, 0 ≤ p w t)
    (hn : (fun t => ∑ w, p w t) =ᶠ[𝓝 θ] fun _ => 1)
    (hu : (fun t => ∑ w, v w * p w t) =ᶠ[𝓝 θ] f) (hf : HasDerivAt f f' θ) :
    (∑ w, p w θ * (v w - f θ) * supportScore (p w θ) (p' w)) = f' := by
  have hn' : HasDerivAt (fun t => ∑ w, p w t) (∑ w, p' w) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun w _ => hd w
  have hu' : HasDerivAt (fun t => ∑ w, v w * p w t) (∑ w, v w * p' w) θ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun w _ => (hd w).const_mul (v w)
  have hz : ∑ w, p' w = 0 :=
    hn'.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hn)
  have hb : ∑ w, v w * p' w = f' := hu'.unique (hf.congr_of_eventuallyEq hu)
  calc
    (∑ w, p w θ * (v w - f θ) * supportScore (p w θ) (p' w)) =
        ∑ w, (v w * p' w - f θ * p' w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h0 : p w θ = 0
      · simp [h0, zeroProb_deriv_eq_zero (hd w) h0 (hp w)]
      · rw [supportScore]
        field_simp [h0]
    _ = f' := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb, hz, mul_zero, sub_zero]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
