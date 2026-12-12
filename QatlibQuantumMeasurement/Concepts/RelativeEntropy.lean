module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-Support Relative Entropy and Gibbs' Inequality

Shared finite-dimensional algebraic and analytic inequalities for classical /
diagonal quantum relative entropy (Kullback–Leibler divergence) and Gibbs states:

* Pointwise Gibbs term `q * log (q / p) - (q - p) ≥ 0` for `q ≥ 0`, `p > 0`,
  with equality iff `q = p`;
* Finite-support relative entropy `relEntropy q p = ∑ i, q i * log (q i / p i)`;
* Nonnegativity `0 ≤ relEntropy q p` for nonnegative vectors with equal total
  mass (`∑ q = ∑ p`) and strictly positive reference `p`;
* Strictness `relEntropy q p = 0 ↔ q = p`;
* Cross-entropy / Shannon-entropy form `∑ i, q i * log (p i) ≤ ∑ i, q i * log (q i)`.
-/

namespace QatlibQuantumMeasurement.Concepts.RelativeEntropy

noncomputable section

/-- Pointwise Gibbs inequality: `0 ≤ q * log (q / p) - (q - p)` for `q ≥ 0` and `p > 0`. -/
public theorem gibbsTerm_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    0 ≤ q * Real.log (q / p) - (q - p) := by
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · simp
    linarith
  · have hqne : q ≠ 0 := ne_of_gt hqpos
    have hpne : p ≠ 0 := ne_of_gt hp
    have hx : 0 < p / q := div_pos hp hqpos
    have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos hx
    have hmul : q * Real.log (p / q) ≤ q * (p / q - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hqpos)
    have hqval : q * (p / q - 1) = p - q := by field_simp [hqne]
    have hsplit : Real.log (q / p) = -Real.log (p / q) := by
      rw [Real.log_div hqne hpne, Real.log_div hpne hqne]
      ring
    rw [hsplit]
    linarith

/-- Pointwise Gibbs equality: `q * log (q / p) - (q - p) = 0` forces `q = p`. -/
public theorem gibbsTerm_eq_zero_imp {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p)
    (heq : q * Real.log (q / p) - (q - p) = 0) : q = p := by
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · simp at heq
    linarith
  · have hqne : q ≠ 0 := ne_of_gt hqpos
    have hpne : p ≠ 0 := ne_of_gt hp
    have hx : 0 < p / q := div_pos hp hqpos
    by_contra hne
    have hne1 : p / q ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hqne).mp h1).symm
    have hlt : Real.log (p / q) < p / q - 1 := Real.log_lt_sub_one_of_pos hx hne1
    have hmul : q * Real.log (p / q) < q * (p / q - 1) :=
      mul_lt_mul_of_pos_left hlt hqpos
    have hqval : q * (p / q - 1) = p - q := by field_simp [hqne]
    have hsplit : Real.log (q / p) = -Real.log (p / q) := by
      rw [Real.log_div hqne hpne, Real.log_div hpne hqne]
      ring
    rw [hsplit] at heq
    linarith

/-- Finite-support relative entropy (Kullback–Leibler divergence)
`D(q ‖ p) = ∑ i, q i * log (q i / p i)`. -/
public def relEntropy {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i / p i)

/-- Relative entropy of a nonzero-entry vector with itself vanishes. -/
public theorem relEntropy_self {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, q i ≠ 0) : relEntropy q q = 0 := by
  unfold relEntropy
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [div_self (hq i), Real.log_one, mul_zero]

/-- Gibbs' (Klein's) inequality: `0 ≤ relEntropy q p` for any nonnegative `q`
and strictly positive `p` having equal total mass `∑ i, q i = ∑ i, p i`. -/
public theorem relEntropy_nonneg {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hp0 : ∀ i, 0 < p i)
    (hsum : ∑ i, q i = ∑ i, p i) :
    0 ≤ relEntropy q p := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      q i - p i ≤ q i * Real.log (q i / p i) := fun i _ => by
    linarith [gibbsTerm_nonneg (hq0 i) (hp0 i)]
  have hle : ∑ i, (q i - p i) ≤ ∑ i, q i * Real.log (q i / p i) :=
    Finset.sum_le_sum hterm
  have hzero : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  unfold relEntropy
  linarith

/-- Strictness of Gibbs' inequality: vanishing relative entropy forces `q = p`. -/
public theorem relEntropy_eq_zero_imp {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hp0 : ∀ i, 0 < p i)
    (hsum : ∑ i, q i = ∑ i, p i) (h : relEntropy q p = 0) :
    q = p := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ q i * Real.log (q i / p i) - (q i - p i) :=
    fun i _ => gibbsTerm_nonneg (hq0 i) (hp0 i)
  have hsumzero : ∑ i, (q i * Real.log (q i / p i) - (q i - p i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hdiff : ∑ i, (q i - p i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    rw [hdiff, sub_zero]
    exact h
  have htermzero : ∀ i, q i * Real.log (q i / p i) - (q i - p i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumzero i (Finset.mem_univ i)
  funext i
  exact gibbsTerm_eq_zero_imp (hq0 i) (hp0 i) (htermzero i)

/-- Cross-entropy form of Gibbs' inequality: for strictly positive `q` and `p` with
equal total mass, `∑ i, q i * log (p i) ≤ ∑ i, q i * log (q i)`. -/
public theorem sum_mul_log_le_sum_mul_log {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hp0 : ∀ i, 0 < p i)
    (hsum : ∑ i, q i = ∑ i, p i) :
    ∑ i, q i * Real.log (p i) ≤ ∑ i, q i * Real.log (q i) := by
  have hrel := relEntropy_nonneg (fun i => (hq0 i).le) hp0 hsum
  have hsplit : relEntropy q p =
      (∑ i, q i * Real.log (q i)) - (∑ i, q i * Real.log (p i)) := by
    unfold relEntropy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hq0 i).ne' (hp0 i).ne']
    ring
  linarith

end

end QatlibQuantumMeasurement.Concepts.RelativeEntropy
