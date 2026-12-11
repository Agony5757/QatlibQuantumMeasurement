module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Zambrano26

/-- At each history, normalized conditional weights and a prescribed recovery
mean give zero conditional mean for the centered one-shot reconstruction. -/
theorem conditional_algebra {ι α V : Type*} [Fintype α]
    [AddCommGroup V] [Module ℝ V]
    (p : ι → α → ℝ) (X : ι → α → V) (state : ι → V) (h : ι)
    (hnorm : ∑ a, p h a = 1) (hmean : ∑ a, p h a • X h a = state h) :
    ∑ a, p h a • (X h a - state h) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, hmean, ← Finset.sum_smul, hnorm, one_smul, sub_self]

end QatlibQuantumMeasurement.Papers.Zambrano26
