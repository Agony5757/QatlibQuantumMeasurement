module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

/-- The final outcome-average step of Theorem 1 in arXiv:1108.5329v2.
A reference law normalized to one, a supplied domination inequality,
and the reference conditional test bounds yield the total failure bound. -/
theorem failure_average_le {I : Type*} [Fintype I]
    (w q exactFail referenceFail : I → ℝ) {c ε : ℝ} (hc : 0 < c)
    (hq : ∀ i, 0 ≤ q i) (hqn : (∑ i, q i) = 1)
    (hdom : ∀ i, w i * exactFail i ≤ q i * (c * referenceFail i))
    (href : ∀ i, referenceFail i ≤ ε / c) :
    (∑ i, w i * exactFail i) ≤ ε := by
  have hcancel : c * (ε / c) = ε := by field_simp [hc.ne']
  calc
    _ ≤ ∑ i, q i * (c * referenceFail i) := Finset.sum_le_sum fun i _ => hdom i
    _ ≤ ∑ i, q i * ε := Finset.sum_le_sum fun i _ => by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (href i) hc.le) (hq i)
    _ = ε := by rw [← Finset.sum_mul, hqn, one_mul]

end QatlibQuantumMeasurement.Papers.ChrRenner12
