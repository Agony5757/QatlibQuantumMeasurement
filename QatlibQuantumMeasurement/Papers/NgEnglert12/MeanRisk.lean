module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NgEnglert12

/-- A finite probability vector.  Nonnegativity is part of the probability
interpretation; the algebraic identities below only use `sum_eq_one`. -/
def IsProbabilityWeights {ι : Type*} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Posterior mean of a scalar random variable `x` under finite weights `w`. -/
def posteriorMean {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ :=
  ∑ i, w i * x i

/-- Posterior weighted squared error.  `w` is posterior mass after data; this
is not the paper's prior-average risk `F(ρ̂, dµ)`. -/
def posteriorRisk {ι : Type*} [Fintype ι] (w x : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, w i * (x i - a) ^ 2

/-- The posterior mean is a fixed point of the weighted first moment:
the weighted sum of deviations from the posterior mean vanishes. -/
theorem posteriorMean_centered
    {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    ∑ i, w i * (x i - posteriorMean w x) = 0 := by
  unfold posteriorMean
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hconst : ∑ i, w i * (∑ j, w j * x j) = ∑ j, w j * x j := by
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hconst, sub_self]

/-- Weighted squared-error decomposition around the posterior mean:
for any scalar estimate `a`, the posterior risk at `a` equals the posterior
risk at the posterior mean plus the squared distance from the mean to `a`. -/
theorem posteriorRisk_decomposition
    {ι : Type*} [Fintype ι] (w x : ι → ℝ) (a : ℝ)
    (hw : IsProbabilityWeights w) :
    posteriorRisk w x a =
      posteriorRisk w x (posteriorMean w x) + (posteriorMean w x - a) ^ 2 := by
  unfold posteriorRisk
  let m := posteriorMean w x
  change ∑ i, w i * (x i - a) ^ 2 =
      ∑ i, w i * (x i - m) ^ 2 + (m - a) ^ 2
  have hcenter : ∑ i, w i * (x i - m) = 0 := by
    dsimp [m]
    exact posteriorMean_centered w x hw.2
  have hdecomp : ∀ b : ℝ,
      ∑ i, w i * (x i - b) ^ 2 =
        ∑ i, w i * (x i - m) ^ 2 + (m - b) ^ 2 := by
    intro b
    calc
      ∑ i, w i * (x i - b) ^ 2
          = ∑ i, w i *
              ((x i - m) ^ 2 + 2 * (x i - m) * (m - b) + (m - b) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (∑ i, w i * (x i - m) ^ 2) +
            (∑ i, w i * (2 * (x i - m) * (m - b))) +
            (∑ i, w i * (m - b) ^ 2) := by
            simp only [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i, w i * (x i - m) ^ 2) +
            (2 * (m - b)) * (∑ i, w i * (x i - m)) +
            (m - b) ^ 2 * (∑ i, w i) := by
            have hB : ∑ i, w i * (2 * (x i - m) * (m - b)) =
                (2 * (m - b)) * ∑ i, w i * (x i - m) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
            have hC : ∑ i, w i * (m - b) ^ 2 =
                (m - b) ^ 2 * ∑ i, w i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [hB, hC]
      _ = (∑ i, w i * (x i - m) ^ 2) +
            (2 * (m - b)) * 0 + (m - b) ^ 2 * 1 := by
            rw [hcenter, hw.2]
      _ = ∑ i, w i * (x i - m) ^ 2 + (m - b) ^ 2 := by
            ring
  exact hdecomp a

/-- The posterior mean minimizes posterior weighted squared error among all
scalar estimates `a`.  This proves attainment of the minimum; uniqueness is
not asserted here. -/
theorem posteriorMean_minimizes_posteriorRisk
    {ι : Type*} [Fintype ι] (w x : ι → ℝ) (a : ℝ)
    (hw : IsProbabilityWeights w) :
    posteriorRisk w x (posteriorMean w x) ≤ posteriorRisk w x a := by
  rw [posteriorRisk_decomposition w x a hw]
  nlinarith [sq_nonneg (posteriorMean w x - a)]

end QatlibQuantumMeasurement.Papers.NgEnglert12
