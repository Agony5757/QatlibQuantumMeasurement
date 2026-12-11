module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

set_option autoImplicit false

/-!
# Fock-population tail estimate (Eq. (S170))

This file formalizes the scalar Fock-population tail estimate of Supplement
Lemma S28, Eq. (S170), of arXiv:2405.01431v4.

The paper bounds the population outside the first `m` Fock levels by the
`k`-th photon-number moment divided by `m ^ k`, then combines the moment
hypothesis with the definition of `m` to reach `ε ^ 2`.

The argument is formalized in two layers.

* Finite populations: an arbitrary finite index set `s`, a retained tail
  `t ⊆ s`, a population weight `p` and a photon number `ν`, both `ℝ≥0`-valued.
* Countable populations: an arbitrary index type `ι`, `ℝ≥0∞`-valued weights
  and photon numbers, and `ENNReal.tsum`.  Since `ℝ≥0∞`-valued `tsum` is
  defined for every family, no summability hypothesis is needed; only the
  pointwise domination `m ≤ ν i` on the support of `p` enters.

The operator-level steps are *not* formalized here: the spectral
identification of the photon-number operator `N̂` and of the projections `Π_m`,
the gentle-measurement bound (S171), the effective dimension and the copy
bounds remain open.  The operator inequality `m ^ k • (1 - Π_m) ≤ N̂ ^ k`
enters the scalar estimate as the pointwise hypothesis `m ≤ ν i` on the
support of the population.
-/

open scoped BigOperators NNReal ENNReal

namespace QatlibQuantumMeasurement.Papers.MeleCV24

/-! ### Finite populations -/

/-- Finite Fock-tail estimate, multiplied form.

If every index of the tail `t ⊆ s` carries photon number at least `m`, then
`m ^ k` times the tail population is at most the `k`-th moment over `s`.
This is the scalar inequality behind Eq. (S170) before dividing by `m ^ k`. -/
theorem fock_tail_mul_le_moment
    {ι : Type*} (s t : Finset ι) (p ν : ι → ℝ≥0) (m : ℝ≥0) (k : ℕ)
    (hts : t ⊆ s) (hν : ∀ i ∈ t, m ≤ ν i) :
    m ^ k * (∑ i ∈ t, p i) ≤ ∑ i ∈ s, ν i ^ k * p i := by
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ t, m ^ k * p i
        ≤ ∑ i ∈ t, ν i ^ k * p i := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ zero_le (hν i hi) k) zero_le
    _ ≤ ∑ i ∈ s, ν i ^ k * p i := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hts
            (by intro i _ _; exact zero_le)

/-- Finite Fock-tail estimate, divided form.

This is the form of Eq. (S170), step (v): the tail population is at most the
`k`-th photon-number moment divided by `m ^ k`.  The hypothesis `0 < m` is
exactly what is needed to divide by `m ^ k`. -/
theorem fock_tail_sum_le_moment_div
    {ι : Type*} (s t : Finset ι) (p ν : ι → ℝ≥0) (m : ℝ≥0) (k : ℕ)
    (hm : 0 < m) (hts : t ⊆ s) (hν : ∀ i ∈ t, m ≤ ν i) :
    (∑ i ∈ t, p i) ≤ (∑ i ∈ s, ν i ^ k * p i) / m ^ k := by
  rw [le_div_iff₀ (pow_pos hm k)]
  simpa [mul_comm] using fock_tail_mul_le_moment s t p ν m k hts hν

/-- Final `ε ^ 2` specialization of the finite Fock-tail estimate.

If the `k`-th moment is bounded by `ε ^ 2 * m ^ k`, as obtained in Eq. (S170)
from the moment hypothesis and the definition of `m`, then the tail
population is at most `ε ^ 2`.  This is step (vi). -/
theorem fock_tail_sum_le_eps_sq
    {ι : Type*} (s t : Finset ι) (p ν : ι → ℝ≥0) (m ε : ℝ≥0) (k : ℕ)
    (hm : 0 < m) (hts : t ⊆ s) (hν : ∀ i ∈ t, m ≤ ν i)
    (hmoment : ∑ i ∈ s, ν i ^ k * p i ≤ ε ^ 2 * m ^ k) :
    (∑ i ∈ t, p i) ≤ ε ^ 2 := by
  calc
    (∑ i ∈ t, p i) ≤ (∑ i ∈ s, ν i ^ k * p i) / m ^ k :=
      fock_tail_sum_le_moment_div s t p ν m k hm hts hν
    _ ≤ ε ^ 2 := by
      rw [div_le_iff₀ (pow_pos hm k)]
      simpa [mul_comm] using hmoment

/-! ### Countable populations -/

/-- Pointwise monotonicity of the countable Fock population.

The `ℝ≥0∞`-valued population sum is monotone in the pointwise population
weights; no summability or measurability assumption is involved. -/
theorem fock_tail_tsum_mono {ι : Type*} {p q : ι → ℝ≥0∞} (h : ∀ i, p i ≤ q i) :
    (∑' i, p i) ≤ (∑' i, q i) :=
  ENNReal.tsum_le_tsum h

/-- Countable Fock-tail estimate, multiplied form.

Only the support of the population matters: the pointwise domination
`m ≤ ν i` is required exactly where `p i ≠ 0`.  Off the support the weight
vanishes, so the estimate is insensitive to the photon number there. -/
theorem fock_tail_tsum_mul_le_moment
    {ι : Type*} (p ν : ι → ℝ≥0∞) (m : ℝ≥0∞) (k : ℕ)
    (hν : ∀ i, p i ≠ 0 → m ≤ ν i) :
    m ^ k * (∑' i, p i) ≤ ∑' i, ν i ^ k * p i := by
  calc
    m ^ k * (∑' i, p i) = ∑' i, m ^ k * p i := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' i, ν i ^ k * p i := by
      refine ENNReal.tsum_le_tsum ?_
      intro i
      by_cases hp : p i = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ zero_le (hν i hp) k) zero_le

/-- `m ^ k` is nonzero for a positive `ℝ≥0` parameter `m`. -/
private lemma nnreal_coe_pow_ne_zero {m : ℝ≥0} (k : ℕ) (hm : 0 < m) :
    (m : ℝ≥0∞) ^ k ≠ 0 :=
  pow_ne_zero k (ENNReal.coe_pos.mpr hm).ne'

/-- `m ^ k` is finite for an `ℝ≥0` parameter `m`. -/
private lemma nnreal_coe_pow_ne_top {m : ℝ≥0} (k : ℕ) : (m : ℝ≥0∞) ^ k ≠ ⊤ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      exact ENNReal.mul_ne_top ih ENNReal.coe_ne_top

/-- Countable Fock-tail estimate, divided form.

Division by `m ^ k` in `ℝ≥0∞` is available exactly when `m ^ k` is a nonzero
finite scalar; this is ensured by `0 < m` (so `m ≠ 0`) together with `m ≠ ⊤`.
No further countable hypothesis is needed: `tsum` over `ℝ≥0∞` is always
defined, and the estimate holds support-wise. -/
theorem fock_tail_tsum_le_moment_div
    {ι : Type*} (p ν : ι → ℝ≥0∞) (m : ℝ≥0) (k : ℕ)
    (hm : 0 < m) (hν : ∀ i, p i ≠ 0 → (m : ℝ≥0∞) ≤ ν i) :
    (∑' i, p i) ≤ (∑' i, ν i ^ k * p i) / (m : ℝ≥0∞) ^ k := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (nnreal_coe_pow_ne_zero k hm))
    (Or.inl (nnreal_coe_pow_ne_top k))]
  simpa [mul_comm] using fock_tail_tsum_mul_le_moment p ν (m : ℝ≥0∞) k hν

/-- Countable `ε ^ 2` specialization (Eq. (S170), step (vi)).

From a bound of the countable `k`-th moment by `ε ^ 2 * m ^ k` we conclude
that the countable tail population is at most `ε ^ 2`. -/
theorem fock_tail_tsum_le_eps_sq
    {ι : Type*} (p ν : ι → ℝ≥0∞) (m ε : ℝ≥0) (k : ℕ)
    (hm : 0 < m) (hν : ∀ i, p i ≠ 0 → (m : ℝ≥0∞) ≤ ν i)
    (hmoment : (∑' i, ν i ^ k * p i) ≤ (ε : ℝ≥0∞) ^ 2 * (m : ℝ≥0∞) ^ k) :
    (∑' i, p i) ≤ (ε : ℝ≥0∞) ^ 2 := by
  calc
    (∑' i, p i) ≤ (∑' i, ν i ^ k * p i) / (m : ℝ≥0∞) ^ k :=
      fock_tail_tsum_le_moment_div p ν m k hm hν
    _ ≤ (ε : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (nnreal_coe_pow_ne_zero k hm))
        (Or.inl (nnreal_coe_pow_ne_top k))]
      exact hmoment

/-- The countable mass above a positive photon cutoff is bounded by the full
number moment divided by the cutoff power, as in Eq. (S170). -/
theorem fock_cutoff_le {ι : Type*} (p ν : ι → ℝ≥0∞) (m : ℝ≥0) (k : ℕ)
    (hm : 0 < m) :
    (∑' i, if (m : ℝ≥0∞) ≤ ν i then p i else 0) ≤
      (∑' i, ν i ^ k * p i) / (m : ℝ≥0∞) ^ k := by
  let tail i := if (m : ℝ≥0∞) ≤ ν i then p i else 0
  have support i (hi : tail i ≠ 0) : (m : ℝ≥0∞) ≤ ν i := by
    by_contra! h
    exact hi (ite_eq_right (not_le.mpr h))
  calc
    (∑' i, tail i) ≤ (∑' i, ν i ^ k * tail i) / (m : ℝ≥0∞) ^ k :=
      fock_tail_tsum_le_moment_div tail ν m k hm support
    _ ≤ (∑' i, ν i ^ k * p i) / (m : ℝ≥0∞) ^ k := by
      gcongr with i
      change (if (m : ℝ≥0∞) ≤ ν i then p i else 0) ≤ p i
      split_ifs <;> simp

end QatlibQuantumMeasurement.Papers.MeleCV24
