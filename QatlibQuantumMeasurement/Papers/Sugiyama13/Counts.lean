module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

variable {J : Type*} {M : J → Type*} [Fintype J] [∀ j, Fintype (M j)]
  [∀ j, DecidableEq (M j)]

/-- The trials are partitioned by measurement setting. Setting `j` has
`n j` trials and its own finite outcome type. -/
abbrev Trial (n : J → ℕ) := (j : J) × Fin (n j)

/-- The observed count for a setting and one of its outcomes. -/
def outcomeCount (n : J → ℕ) (y : (t : Trial n) → M t.1) (j : J) (m : M j) : ℕ :=
  ∑ q : Fin (n j), if y ⟨j, q⟩ = m then 1 else 0

/-- The empirical outcome frequency within a setting. -/
noncomputable def outcomeFrequency (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (j : J) (m : M j) : ℝ := (outcomeCount n y j m : ℝ) / n j

/-- The weighted-frequency expression (A9) equals the sum of the individual
recorded scores (A10), with each measurement setting divided by its own
number of trials. -/
theorem weighted_frequency_eq_trial_sum (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (B : (j : J) → M j → ℝ) :
    (∑ j, ∑ k, B j k * outcomeFrequency n y j k) =
      ∑ t : Trial n, B t.1 (y t) / n t.1 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [outcomeFrequency, outcomeCount, Nat.cast_sum, div_eq_mul_inv]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (y ⟨j, q⟩)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

omit [Fintype J] in
/-- Summing the proportional weights of one setting yields one whenever
at least one trial was performed in that setting. -/
theorem sum_outcomeFrequency (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (j : J) (hn : n j ≠ 0) : (∑ m, outcomeFrequency n y j m) = 1 := by
  unfold outcomeFrequency outcomeCount
  simp only [Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Nat.cast_ne_zero.mpr hn]

end QatlibQuantumMeasurement.Papers.Sugiyama13
