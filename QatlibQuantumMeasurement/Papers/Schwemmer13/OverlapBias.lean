module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

set_option autoImplicit false

/-!
# Overlap and physical estimation

The finite endpoint argument in the Proposition of arXiv:1310.8465v1,
specialized to a statistic bounded between zero and one.
-/

namespace QatlibQuantumMeasurement.Papers.Schwemmer13

open scoped BigOperators ComplexOrder

/-- At a positive-mass point, a nonnegative statistic with zero weighted
expectation vanishes. -/
private theorem zeroOnSupport {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hmean : ∑ x, p x * f x = 0) (x : Ω) (hx : 0 < p x) :
    f x = 0 := by
  have hterm : ∀ y ∈ Finset.univ, 0 ≤ p y * f y := fun y _ => mul_nonneg (hp y) (hf y)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hmean x (Finset.mem_univ x)
  exact (mul_eq_zero.mp hzero).resolve_left hx.ne'

/-- Two finite laws sharing a positive-mass record cannot yield the two
opposite endpoint means for the same statistic valued in the unit interval. -/
theorem noEndpointMeans {Ω : Type*} [Fintype Ω] (p q f : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (hn : ∑ x, p x = 1) (x : Ω) (hpx : 0 < p x) (hqx : 0 < q x) :
    ¬ ((∑ y, p y * f y) = 1 ∧ (∑ y, q y * f y) = 0) := by
  rintro ⟨h₁, h₀⟩
  have hdef : ∑ y, p y * (1 - f y) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hn, h₁, sub_self]
  have hd := zeroOnSupport p (fun y => 1 - f y) hp (fun y => sub_nonneg.mpr (hf₁ y)) hdef x hpx
  have hz := zeroOnSupport q f hq hf₀ h₀ x hqx
  exact one_ne_zero ((sub_eq_zero.mp hd).trans hz)

/-- The real part of any diagonal entry of a trace-one PSD matrix lies
in the unit interval. -/
theorem realDiag_unit {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (htr : A.trace = 1) (i : ι) :
    0 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
  have hnonneg (j : ι) : 0 ≤ (A j j).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
  have hsum : ∑ j, (A j j).re = 1 := by
    change ∑ j, Complex.reAddGroupHom (A j j) = 1
    rw [← map_sum]
    change A.trace.re = 1
    rw [htr, Complex.one_re]
  exact ⟨hnonneg i, hsum ▸ Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)⟩

end QatlibQuantumMeasurement.Papers.Schwemmer13
