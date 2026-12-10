module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

/-!
# Finite weighted overlap laws

This module proves the finite-sum normalization and pointwise positivity identities for
abstract weighted overlap kernels. The kernel entries represent squared overlaps, while
the row and column normalization hypotheses represent the identities supplied by
orthonormal bases through Parseval's theorem. The spectral application is discussed in the proof of Theorem 2.2 in
[Nussbaum and Szkoła](https://arxiv.org/abs/quant-ph/0607216v2).
-/

namespace QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- The mass obtained by weighting a kernel entry by its left index weight. -/
def leftMass {I J : Type*} (a : I → ℝ) (k : I → J → ℝ) (i : I) (j : J) : ℝ :=
  a i * k i j

/-- The mass obtained by weighting a kernel entry by its right index weight. -/
def rightMass {I J : Type*} (b : J → ℝ) (k : I → J → ℝ) (i : I) (j : J) : ℝ :=
  b j * k i j

/-- Summing the left-weighted masses over both finite indices gives the sum of the
left weights when every kernel row has unit total mass. -/
theorem sum_leftMass {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (k : I → J → ℝ)
    (hrow : ∀ i, ∑ j, k i j = 1) :
    ∑ i, ∑ j, leftMass a k i j = ∑ i, a i := by
  calc
    ∑ i, ∑ j, leftMass a k i j
        = ∑ i, a i * ∑ j, k i j := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp only [leftMass, ← Finset.mul_sum]
    _ = ∑ i, a i := by
            simp_rw [hrow, mul_one]

/-- Summing the right-weighted masses over both finite indices gives the sum of the
right weights when every kernel column has unit total mass. -/
theorem sum_rightMass {I J : Type*} [Fintype I] [Fintype J]
    (b : J → ℝ) (k : I → J → ℝ)
    (hcol : ∀ j, ∑ i, k i j = 1) :
    ∑ i, ∑ j, rightMass b k i j = ∑ j, b j := by
  calc
    ∑ i, ∑ j, rightMass b k i j
        = ∑ j, ∑ i, rightMass b k i j := Finset.sum_comm
    _ = ∑ j, b j * ∑ i, k i j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            simp only [rightMass, ← Finset.mul_sum]
    _ = ∑ j, b j := by
            simp_rw [hcol, mul_one]

/-- A left-weighted mass is nonnegative when its weight and kernel entry are
pointwise nonnegative. -/
theorem leftMass_nonneg {I J : Type*}
    (a : I → ℝ) (k : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hk : ∀ i j, 0 ≤ k i j) (i : I) (j : J) :
    0 ≤ leftMass a k i j :=
  mul_nonneg (ha i) (hk i j)

/-- A right-weighted mass is nonnegative when its weight and kernel entry are
pointwise nonnegative. -/
theorem rightMass_nonneg {I J : Type*}
    (b : J → ℝ) (k : I → J → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hk : ∀ i j, 0 ≤ k i j) (i : I) (j : J) :
    0 ≤ rightMass b k i j :=
  mul_nonneg (hb j) (hk i j)

end QatlibQuantumMeasurement.Concepts.OverlapLaws
