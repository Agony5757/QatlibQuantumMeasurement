module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- The density-matrix entry `ρ i j = x i * conj (x j)` of a pure state vector `x`. -/
def pureDensity {ι : Type*} (x : ι → ℂ) (i j : ι) : ℂ := x i * conj (x j)

/-- Pointwise expansion of the squared magnitude of a difference of two pure density
entries into the two diagonal contributions and the cross term. -/
private lemma normSq_pureDensity_sub {ι : Type*} (x y : ι → ℂ) (i j : ι) :
    Complex.normSq (pureDensity x i j - pureDensity y i j) =
      Complex.normSq (x i) * Complex.normSq (x j) +
        Complex.normSq (y i) * Complex.normSq (y j) -
        2 * Complex.re ((x i * conj (y i)) * (conj (x j) * y j)) := by
  rw [pureDensity, pureDensity, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_conj]
  congr 1
  have h : conj (y i * conj (y j)) = conj (y i) * y j := by simp
  rw [h]
  ring_nf

/-- The cross-term double sum factors as `conj c * c`, where `c = ∑ i, conj (x i) * y i`. -/
private lemma sum_sum_cross {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (∑ i, ∑ j, Complex.re ((x i * conj (y i)) * (conj (x j) * y j))) =
      Complex.normSq (∑ i, conj (x i) * y i) := by
  have hre : Complex.re (∑ i, ∑ j, (x i * conj (y i)) * (conj (x j) * y j)) =
      ∑ i, ∑ j, Complex.re ((x i * conj (y i)) * (conj (x j) * y j)) := by
    simp
  rw [← hre]
  have hfactor : (∑ i, ∑ j, (x i * conj (y i)) * (conj (x j) * y j)) =
      (∑ i, x i * conj (y i)) * (∑ j, conj (x j) * y j) := by
    rw [Finset.sum_mul_sum]
  rw [hfactor]
  have hconj : (∑ i, x i * conj (y i)) = conj (∑ i, conj (x i) * y i) := by
    simp [map_sum, map_mul]
  rw [hconj, ← Complex.normSq_eq_conj_mul_self]
  simp

/-- General (not necessarily normalized) expansion of the squared Hilbert–Schmidt
distance between two pure-state density matrices. -/
theorem sum_normSq_pureDensity_sub {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (∑ i, ∑ j, Complex.normSq (pureDensity x i j - pureDensity y i j)) =
      (∑ i, Complex.normSq (x i)) * (∑ j, Complex.normSq (x j)) +
        (∑ i, Complex.normSq (y i)) * (∑ j, Complex.normSq (y j)) -
        2 * Complex.normSq (∑ i, conj (x i) * y i) := by
  simp_rw [normSq_pureDensity_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross : (∑ i, ∑ j, (2 : ℝ) *
      Complex.re ((x i * conj (y i)) * (conj (x j) * y j))) =
      2 * Complex.normSq (∑ i, conj (x i) * y i) := by
    simp_rw [← Finset.mul_sum]
    rw [sum_sum_cross]
  rw [hcross]
  rw [← Fintype.sum_mul_sum, ← Fintype.sum_mul_sum]

/-- The exact pure-state squared Hilbert–Schmidt distance identity of
arXiv:2408.07115v1 Eq. (9): for normalized complex vectors `x` and `y`, the sum of
squared magnitudes of the entries of `ρ - σ` equals `2 * (1 - |⟨x, y⟩|²)`. -/
theorem pure_state_sq_hilbert_schmidt_eq {ι : Type*} [Fintype ι] (x y : ι → ℂ)
    (hx : ∑ i, Complex.normSq (x i) = 1) (hy : ∑ i, Complex.normSq (y i) = 1) :
    (∑ i, ∑ j, Complex.normSq (pureDensity x i j - pureDensity y i j)) =
      2 * (1 - Complex.normSq (∑ i, conj (x i) * y i)) := by
  rw [sum_normSq_pureDensity_sub, hx, hy]
  ring

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
