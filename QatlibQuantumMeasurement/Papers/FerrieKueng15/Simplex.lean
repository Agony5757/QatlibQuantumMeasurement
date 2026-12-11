module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.FerrieKueng15


/-- Every entry of a nonnegative real vector summing to one is at most one.
This is the elementary bound used to compare `p i ^ 2` with `p i`. -/
theorem le_one_of_sum_eq_one {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (i : Fin d) : p i ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := p) (fun j _ => hp j)
    (Finset.mem_univ i)
  rwa [hsum] at h

/-- Equation (63): a nonnegative real vector summing to one has squared sum at
most one.  In the notation of (61)--(62) this is the coordinate form of the
inclusion of the standard simplex in the ellipsoid relaxation. -/
theorem sum_sq_le_one {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, (p i) ^ 2 ≤ 1 := by
  calc
    ∑ i, (p i) ^ 2 ≤ ∑ i, p i := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 := le_one_of_sum_eq_one p hp hsum i
      have h2 : 0 ≤ p i * (1 - p i) := mul_nonneg (hp i) (sub_nonneg.mpr h1)
      nlinarith
    _ = 1 := hsum

/-- Exact converse of (63) in dimension two: if two reals sum to one and their
squared sum is at most one, then both are nonnegative.  Consequently, for
`d = 2` the ellipsoid relaxation (62) contains no points outside the simplex
(61); the inclusion is an equality there. -/
theorem converse_two (a b : ℝ) (hsum : a + b = 1) (hsq : a ^ 2 + b ^ 2 ≤ 1) :
    0 ≤ a ∧ 0 ≤ b := by
  have hsq' : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  have hone : (a + b) ^ 2 = 1 := by rw [hsum]; norm_num
  have hprod : 0 ≤ a * b := by nlinarith
  have hpos : 0 < a + b := by linarith
  rcases mul_nonneg_iff.mp hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ha, hb⟩
  · exfalso
    linarith

/-- The `d = 2` converse in vector form, matching the notation of (61)--(63):
a vector summing to one with squared sum at most one is a probability vector. -/
theorem converse_two_fin (p : Fin 2 → ℝ) (hsum : ∑ i, p i = 1)
    (hsq : ∑ i, (p i) ^ 2 ≤ 1) : ∀ i, 0 ≤ p i := by
  rw [Fin.sum_univ_two] at hsum hsq
  have h := converse_two (p 0) (p 1) hsum hsq
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

end QatlibQuantumMeasurement.Papers.FerrieKueng15
