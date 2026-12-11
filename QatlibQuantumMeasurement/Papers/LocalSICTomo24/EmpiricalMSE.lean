module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalFisher
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- The mean squared error of an iid sample mean is the one-shot variance
divided by the number of observations. The centered statistic uses the
existing diagonal and cross-draw identities for iid Fisher information. -/
theorem empiricalMean_mse {W : Type*} [Fintype W] {M : ℕ}
    (P : W → ℝ) (hn : ∑ w, P w = 1) (hM : M ≠ 0) (f : W → ℝ) :
    let μ := ∑ w, P w * f w
    (∑ x : Fin M → W, iidMass P x * (empMean f x - μ) ^ 2) =
      (∑ w, P w * (f w - μ) ^ 2) / M := by
  let μ := ∑ w, P w * f w
  let g : W → Unit → ℝ := fun w _ => f w - μ
  have hcenter (j : Unit) : ∑ w, P w * g w j = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul]
    exact sub_self μ
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hs := fisherEntry_iid (n := M) P hn g hcenter () ()
  have hvar :
      (∑ x : Fin M → W, iidMass P x * (iidScore g x ()) ^ 2) =
        (M : ℝ) * ∑ w, P w * (f w - μ) ^ 2 := by
    simpa only [fisherEntry, pow_two, mul_assoc, g] using hs
  have he (x : Fin M → W) : empMean f x - μ = iidScore g x () / M := by
    unfold empMean iidScore
    change (∑ i, f (x i)) / M - μ = (∑ i, (f (x i) - μ)) / M
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  change (∑ x : Fin M → W, iidMass P x * (empMean f x - μ) ^ 2) =
    (∑ w, P w * (f w - μ) ^ 2) / M
  calc
    (∑ x : Fin M → W, iidMass P x * (empMean f x - μ) ^ 2)
        = (∑ x : Fin M → W, iidMass P x * (iidScore g x ()) ^ 2) / (M : ℝ) ^ 2 := by
          simp only [he, div_pow, mul_div_assoc, Finset.sum_div]
    _ = (∑ w, P w * (f w - μ) ^ 2) / M := by
          rw [hvar]
          field_simp

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
