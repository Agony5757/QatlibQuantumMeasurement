module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Innocenti23

open scoped BigOperators
open Finset

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Unbiasedness of the shadow observable estimator.**

Assume the dual measurement frame `dual` reconstructs the state `x` from the
outcome weights `p`, i.e. `x = ∑ a, p a • dual a` (the finite dual-frame
reconstruction identity, taken as the premise and not as a final scalar
equality).  Then for any target observable `O` the weighted average of the
per-outcome shadow estimates `⟪O, dual a⟫` equals the true expectation
`⟪O, x⟫`:

`∑ a, p a * ⟪O, dual a⟫ = ⟪O, x⟫`.

Only `ℝ`-linearity of the inner product in its second argument is used, so the
normalization `∑ a, p a = 1` is not needed for the identity itself. -/
theorem sum_prob_mul_inner_dual_eq_inner
    (p : ι → ℝ) (dual : ι → V) (x O : V)
    (hrec : x = ∑ a, p a • dual a) :
    ∑ a, p a * inner ℝ O (dual a) = inner ℝ O x := by
  rw [hrec, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact (real_inner_smul_right _ _ _).symm

/-- **Weighted variance identity for the shadow estimator.**

With weights `p` summing to one and mean `m = ∑ a, p a * v a`, the weighted
mean squared deviation of the values `v` around `m` equals the second moment
minus the squared mean:

`∑ a, p a * (v a - m)^2 = ∑ a, p a * (v a)^2 - m^2`.

Instantiating `v a = ⟪O, dual a⟫` gives the single-shot variance of the shadow
estimate from its first two moments; positivity of `p` is not needed for this
algebraic identity. -/
theorem sum_prob_mul_sq_sub_mean
    (p v : ι → ℝ) (m : ℝ)
    (hp : ∑ a, p a = 1) (hm : m = ∑ a, p a * v a) :
    ∑ a, p a * (v a - m) ^ 2 = ∑ a, p a * (v a) ^ 2 - m ^ 2 := by
  have hterm : ∀ a, p a * (v a - m) ^ 2
      = p a * (v a) ^ 2 - 2 * m * (p a * v a) + m ^ 2 * p a := by
    intro a
    ring
  calc ∑ a, p a * (v a - m) ^ 2
      = ∑ a, (p a * (v a) ^ 2 - 2 * m * (p a * v a) + m ^ 2 * p a) :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = (∑ a, p a * (v a) ^ 2) - 2 * m * (∑ a, p a * v a)
          + m ^ 2 * (∑ a, p a) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∑ a, p a * (v a) ^ 2 - m ^ 2 := by
        rw [← hm, hp]
        ring

end QatlibQuantumMeasurement.Papers.Innocenti23
