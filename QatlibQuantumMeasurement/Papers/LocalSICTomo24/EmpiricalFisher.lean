module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDFisher
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {W J : Type*} {M : ℕ}

/-- The average of a statistic across the recorded observations. -/
noncomputable def empMean (f : W → ℝ) (x : Fin M → W) : ℝ :=
  (∑ i, f (x i)) / M

/-- The empirical Fisher entry is the average of the two-score products. -/
noncomputable def empFisher (s : W → J → ℝ) (x : Fin M → W) (j k : J) : ℝ :=
  empMean (fun w => s w j * s w k) x

/-- The iid expected sample mean is the one-shot mean. -/
theorem empiricalMean_expectation [Fintype W] (P : W → ℝ) (hn : ∑ w, P w = 1)
    (hM : M ≠ 0) (f : W → ℝ) :
    ∑ x : Fin M → W, iidMass P x * empMean f x = ∑ w, P w * f w := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  calc
    (∑ x : Fin M → W, iidMass P x * empMean f x)
        = (∑ x : Fin M → W, ∑ i, iidMass P x * f (x i)) / M := by
          simp only [empMean, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (∑ i : Fin M, ∑ x : Fin M → W, iidMass P x * f (x i)) / M := by
          rw [Finset.sum_comm]
    _ = ∑ w, P w * f w := by
          simp_rw [sum_iidMass_mul P hn]
          simp [hM', mul_comm (M : ℝ)]

/-- Every realized empirical Fisher matrix has a nonnegative quadratic
form, by the score Gram identity on its sample rows. -/
theorem empFisher_quadratic_nonneg [Fintype J] (s : W → J → ℝ)
    (x : Fin M → W) (v : J → ℝ) :
    0 ≤ ∑ j, ∑ k, v j * empFisher s x j k * v k := by
  have he (j k : J) : empFisher s x j k =
      fisherEntry (fun _ : Fin M => (M : ℝ)⁻¹) (fun i => s (x i)) j k := by
    simp only [empFisher, empMean, fisherEntry, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
  simp_rw [he]
  exact fisherEntry_quadratic_nonneg _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) v

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
