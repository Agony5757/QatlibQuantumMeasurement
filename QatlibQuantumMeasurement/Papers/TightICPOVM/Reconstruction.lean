module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

/-!
# Reconstruction from a finite tight rank-one measurement

Equation (56) of [Scott](https://arxiv.org/abs/quant-ph/0604049v6) follows by
evaluating the left-right frame action of Eq. (55) at a trace-one operator.
-/

namespace QatlibQuantumMeasurement.Papers.TightICPOVM

/-- In the finite-outcome setting, the tight rank-one frame action recovers a
trace-one operator from the probability-weighted projector moment. The identity
operator, trace map, projectors and outcome weights are supplied inputs. -/
theorem reconstruct_from_frame_action {O V : Type*} [Fintype O]
    [AddCommGroup V] [Module ℝ V] (d : ℕ) (trace : V →ₗ[ℝ] ℝ)
    (identity ρ : V) (π : O → V) (prob : V → O → ℝ)
    (hframe : ∀ X, ∑ o, prob X o • π o =
      ((d : ℝ) + 1)⁻¹ • (X + trace X • identity))
    (htrace : trace ρ = 1) :
    ρ = ((d : ℝ) + 1) • (∑ o, prob ρ o • π o) - identity := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [hframe, htrace, one_smul, smul_smul, mul_inv_cancel₀ hd, one_smul,
    add_sub_cancel_right]

end QatlibQuantumMeasurement.Papers.TightICPOVM
