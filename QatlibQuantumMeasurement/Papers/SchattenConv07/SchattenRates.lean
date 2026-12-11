module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence rates in Schatten p-norms

Finite-dimensional diagonal-basis formalization of Theorem 1, Eq. (1) (pp. 4-5), and
Corollary 1 (p. 5) of P. Albini, A. Toigo and V. Umanità, *Relations between convergence
rates in Schatten p-norms*, fixed edition `0711.0721v1`.

For a diagonal operator the Schatten 1-norm and the Schatten p-norm are the `ℓ¹`- and
`ℓᵖ`-norms of the eigenvalue vector `v : Fin d → ℂ`. The support `S` of Theorem 1 is an
arbitrary finite set of `N = S.card` indices, and the tail sum `∑_{n ≥ N} |µ_n(A₀)|`
becomes the complementary mass `∑_{i ∉ S} ‖a₀ i‖`.
-/

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

open Finset Filter Topology

variable {d : ℕ}

/-- The Schatten 1-norm (trace norm) of the diagonal operator with entries `v`. -/
public noncomputable def l1Norm (v : Fin d → ℂ) : ℝ :=
  ∑ i, ‖v i‖

/-- The Schatten p-norm of the diagonal operator with entries `v`, for a real exponent `p`. -/
public noncomputable def lpNorm (p : ℝ) (v : Fin d → ℂ) : ℝ :=
  (∑ i, ‖v i‖ ^ p) ^ (1 / p)

/-! ### Elementary lemmas on indicator sums and norms -/

private lemma norm_sub_norm_le' (x y : ℂ) : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := by
  have h : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    simpa using norm_add_le (y - x) x
  linarith

private lemma sum_ite_mem_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (h : α → ℝ) :
    ∑ i, (if i ∈ S then h i else 0) = ∑ i ∈ S, h i := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
  exact Finset.sum_congr rfl (fun i hi => by simp [hi])

private lemma sum_ite_one_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    ∑ i, (if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  rw [sum_ite_mem_eq_sum S (fun _ => (1 : ℝ))]
  simp

private lemma sum_ite_one_rpow_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {q : ℝ} (hq : q ≠ 0) :
    ∑ i, (if i ∈ S then (1 : ℝ) else 0) ^ q = (S.card : ℝ) := by
  have h : ∀ i, (if i ∈ S then (1 : ℝ) else 0) ^ q
      = (if i ∈ S then (1 : ℝ) else 0) := by
    intro i
    split_ifs with hi
    · simp
    · simp [Real.zero_rpow hq]
  calc ∑ i, (if i ∈ S then (1 : ℝ) else 0) ^ q
      = ∑ i, (if i ∈ S then (1 : ℝ) else 0) := Finset.sum_congr rfl (fun i _ => h i)
    _ = (S.card : ℝ) := sum_ite_one_eq_card S

private lemma sum_ite_norm_rpow_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℂ) {p : ℝ} (hp : p ≠ 0) :
    ∑ i, (if i ∈ S then ‖w i‖ else 0) ^ p = ∑ i ∈ S, ‖w i‖ ^ p := by
  have h : ∀ i, (if i ∈ S then ‖w i‖ else 0) ^ p
      = (if i ∈ S then ‖w i‖ ^ p else 0) := by
    intro i
    split_ifs with hi
    · simp
    · simp [Real.zero_rpow hp]
  calc ∑ i, (if i ∈ S then ‖w i‖ else 0) ^ p
      = ∑ i, (if i ∈ S then ‖w i‖ ^ p else 0) := Finset.sum_congr rfl (fun i _ => h i)
    _ = ∑ i ∈ S, ‖w i‖ ^ p := sum_ite_mem_eq_sum S (fun i => ‖w i‖ ^ p)

private lemma sum_ite_norm_mul_ite_one {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℂ) :
    ∑ i, (if i ∈ S then ‖w i‖ else 0) * (if i ∈ S then (1 : ℝ) else 0)
      = ∑ i ∈ S, ‖w i‖ := by
  have h : ∀ i, (if i ∈ S then ‖w i‖ else 0) * (if i ∈ S then (1 : ℝ) else 0)
      = (if i ∈ S then ‖w i‖ else 0) := by
    intro i
    split_ifs <;> simp
  calc ∑ i, (if i ∈ S then ‖w i‖ else 0) * (if i ∈ S then (1 : ℝ) else 0)
      = ∑ i, (if i ∈ S then ‖w i‖ else 0) := Finset.sum_congr rfl (fun i _ => h i)
    _ = ∑ i ∈ S, ‖w i‖ := sum_ite_mem_eq_sum S (fun i => ‖w i‖)

/-! ### Theorem 1 and Corollary 1 of 0711.0721v1 -/

/-- The Schatten 1-norm is nonnegative (Sec. II, p. 3, `‖A‖₁ = tr |A|`). -/
public theorem l1Norm_nonneg (v : Fin d → ℂ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg (fun i _ => norm_nonneg (v i))

/-- The Schatten p-norm is nonnegative (Sec. II, p. 3, `‖A‖ₚ = [tr (|A|ᵖ)]^{1/p}`). -/
public theorem lpNorm_nonneg (p : ℝ) (v : Fin d → ℂ) : 0 ≤ lpNorm p v :=
  Real.rpow_nonneg
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) p)) (1 / p)

/-- Hölder's inequality on a support set: for `p > 1` the `ℓ¹`-mass of `w` on a finite set
`S` is at most `|S|^{(p-1)/p}` times the `ℓᵖ`-norm of `w`.  This is the estimate applied on
the support `S` of size `N` in the proof of Theorem 1 of `0711.0721v1` (p. 4). -/
public theorem sum_norm_le_card_rpow_mul_lpNorm
    {p : ℝ} (hp : 1 < p) (S : Finset (Fin d)) (w : Fin d → ℂ) :
    ∑ i ∈ S, ‖w i‖ ≤ (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p w := by
  classical
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with hq
  have hq0 : (0 : ℝ) < q := by
    rw [hq]
    exact div_pos hp0 hp1
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hexp : 1 / q = (p - 1) / p := by
    rw [hq]
    field_simp
  have hq1 : 1 < q := by
    rw [hq]
    have h : p / (p - 1) - 1 = 1 / (p - 1) := by
      field_simp
      ring
    have h2 : (0 : ℝ) < 1 / (p - 1) := one_div_pos.mpr hp1
    linarith
  have hsum : 1 / p + 1 / q = 1 := by
    rw [hexp, ← add_div]
    rw [show (1 : ℝ) + (p - 1) = p by ring]
    exact div_self hpne
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hsum⟩
  have hH_raw :=
    Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i => if i ∈ S then ‖w i‖ else 0)
      (fun i => if i ∈ S then (1 : ℝ) else 0)
      hconj
  have hH : (∑ i, (if i ∈ S then ‖w i‖ else 0) * (if i ∈ S then (1 : ℝ) else 0)) ≤
      (∑ i, (if i ∈ S then ‖w i‖ else 0) ^ p) ^ (1 / p) *
        (∑ i, (if i ∈ S then (1 : ℝ) else 0) ^ q) ^ (1 / q) := by
    have habs1 : ∀ i, |if i ∈ S then ‖w i‖ else 0| = if i ∈ S then ‖w i‖ else 0 := fun i =>
      abs_of_nonneg (by split_ifs <;> positivity)
    have habs2 : ∀ i, |if i ∈ S then (1 : ℝ) else 0| = if i ∈ S then (1 : ℝ) else 0 := fun i =>
      abs_of_nonneg (by split_ifs <;> positivity)
    simpa [habs1, habs2] using hH_raw
  have hleft : ∑ i, (if i ∈ S then ‖w i‖ else 0) * (if i ∈ S then (1 : ℝ) else 0)
      = ∑ i ∈ S, ‖w i‖ := sum_ite_norm_mul_ite_one S w
  have hright1 : ∑ i, (if i ∈ S then ‖w i‖ else 0) ^ p = ∑ i ∈ S, ‖w i‖ ^ p :=
    sum_ite_norm_rpow_eq S w hpne
  have hright2 : ∑ i, (if i ∈ S then (1 : ℝ) else 0) ^ q = (S.card : ℝ) :=
    sum_ite_one_rpow_eq_card S hqne
  have hstep : ∑ i ∈ S, ‖w i‖
      ≤ (∑ i ∈ S, ‖w i‖ ^ p) ^ (1 / p) * (S.card : ℝ) ^ (1 / q) := by
    rw [← hleft, ← hright1, ← hright2]
    exact hH
  have hmono : (∑ i ∈ S, ‖w i‖ ^ p) ^ (1 / p) ≤ (∑ i, ‖w i‖ ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow ?_ ?_ ?_
    · exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (w i)) p)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => Real.rpow_nonneg (norm_nonneg (w i)) p)
    · exact div_nonneg zero_le_one hp0.le
  calc ∑ i ∈ S, ‖w i‖
      ≤ (∑ i ∈ S, ‖w i‖ ^ p) ^ (1 / p) * (S.card : ℝ) ^ (1 / q) := hstep
    _ ≤ (∑ i, ‖w i‖ ^ p) ^ (1 / p) * (S.card : ℝ) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (Nat.cast_nonneg S.card) _)
    _ = (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p w := by
        rw [hexp]
        simp only [lpNorm]
        ring

/-- The tail-mass complement inequality used in the proof of Theorem 1 of `0711.0721v1`
(p. 4): if `‖a₀‖₁ = ‖a‖₁ = 1`, then the `ℓ¹`-distance is bounded by twice the mass of
`a₀ - a` on the support `S` plus twice the mass of `a₀` on the complement of `S`. -/
public theorem l1Norm_sub_le_two_support
    (a₀ a : Fin d → ℂ) (S : Finset (Fin d))
    (h₀ : l1Norm a₀ = 1) (ha : l1Norm a = 1) :
    l1Norm (fun i => a₀ i - a i) ≤
      2 * (∑ i ∈ S, ‖a₀ i - a i‖) + 2 * (∑ i ∈ Sᶜ, ‖a₀ i‖) := by
  classical
  have hsplit : l1Norm (fun i => a₀ i - a i)
      = ∑ i ∈ S, ‖a₀ i - a i‖ + ∑ i ∈ Sᶜ, ‖a₀ i - a i‖ := by
    simp only [l1Norm]
    exact (Finset.sum_add_sum_compl S (fun i => ‖a₀ i - a i‖)).symm
  have hcomp : ∑ i ∈ Sᶜ, ‖a₀ i - a i‖ ≤ ∑ i ∈ Sᶜ, ‖a₀ i‖ + ∑ i ∈ Sᶜ, ‖a i‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => norm_sub_le (a₀ i) (a i))
  have hS : ∑ i ∈ S, ‖a i‖ ≤ ∑ i ∈ S, ‖a₀ i‖ + ∑ i ∈ S, ‖a₀ i - a i‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc ‖a i‖ = ‖a₀ i + (a i - a₀ i)‖ := by
          rw [show a₀ i + (a i - a₀ i) = a i by ring]
      _ ≤ ‖a₀ i‖ + ‖a i - a₀ i‖ := norm_add_le _ _
      _ = ‖a₀ i‖ + ‖a₀ i - a i‖ := by rw [norm_sub_rev]
  have h1a : ∑ i ∈ S, ‖a i‖ + ∑ i ∈ Sᶜ, ‖a i‖ = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact ha
  have h1₀ : ∑ i ∈ S, ‖a₀ i‖ + ∑ i ∈ Sᶜ, ‖a₀ i‖ = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact h₀
  have hdiff : ∑ i ∈ S, ‖a₀ i‖ - ∑ i ∈ S, ‖a i‖ ≤ ∑ i ∈ S, ‖a₀ i - a i‖ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => norm_sub_norm_le' (a i) (a₀ i))
  have hcomp_le : ∑ i ∈ Sᶜ, ‖a i‖ ≤ ∑ i ∈ Sᶜ, ‖a₀ i‖ + ∑ i ∈ S, ‖a₀ i - a i‖ := by
    linarith
  rw [hsplit]
  linarith

/-- **Theorem 1 of `0711.0721v1`, sharpened form** (p. 4): if `‖a₀‖₁ = ‖a‖₁ = 1` and
`p > 1`, then
`‖a₀ - a‖₁ ≤ 2 N^{(p-1)/p} ‖a₀ - a‖ₚ + 2 ∑_{i ∉ S} ‖a₀ i‖`, with `N = |S|`; this is
Eq. (1) with the constant `2` in place of `3`. -/
public theorem l1Norm_sub_le_two_mul
    {p : ℝ} (hp : 1 < p) (a₀ a : Fin d → ℂ) (S : Finset (Fin d))
    (h₀ : l1Norm a₀ = 1) (ha : l1Norm a = 1) :
    l1Norm (fun i => a₀ i - a i) ≤
      2 * (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i) +
        2 * ∑ i ∈ Sᶜ, ‖a₀ i‖ := by
  classical
  have htail := l1Norm_sub_le_two_support a₀ a S h₀ ha
  have hholder := sum_norm_le_card_rpow_mul_lpNorm hp S (fun i => a₀ i - a i)
  have hmul : 2 * (∑ i ∈ S, ‖a₀ i - a i‖)
      ≤ 2 * (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i) := by
    calc 2 * (∑ i ∈ S, ‖a₀ i - a i‖)
        ≤ 2 * ((S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i)) := by
          exact mul_le_mul_of_nonneg_left hholder (by norm_num)
      _ = 2 * (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i) := by ring
  linarith

/-- **Theorem 1 of `0711.0721v1`, Eq. (1)** (p. 4): if `‖a₀‖₁ = ‖a‖₁ = 1` and `p > 1`,
then `‖a₀ - a‖₁ ≤ 3 N^{(p-1)/p} ‖a₀ - a‖ₚ + 2 ∑_{i ∉ S} ‖a₀ i‖` for every finite set
`S` of `N` indices, the diagonal finite-dimensional form of Eq. (1). -/
public theorem l1Norm_sub_le_three_mul
    {p : ℝ} (hp : 1 < p) (a₀ a : Fin d → ℂ) (S : Finset (Fin d))
    (h₀ : l1Norm a₀ = 1) (ha : l1Norm a = 1) :
    l1Norm (fun i => a₀ i - a i) ≤
      3 * (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i) +
        2 * ∑ i ∈ Sᶜ, ‖a₀ i‖ := by
  classical
  have h2 := l1Norm_sub_le_two_mul hp a₀ a S h₀ ha
  have hN0 : (0 : ℝ) ≤ (S.card : ℝ) ^ ((p - 1) / p) :=
    Real.rpow_nonneg (Nat.cast_nonneg S.card) _
  have hL0 : 0 ≤ lpNorm p (fun i => a₀ i - a i) := lpNorm_nonneg p _
  have hNL : 0 ≤ (S.card : ℝ) ^ ((p - 1) / p) * lpNorm p (fun i => a₀ i - a i) :=
    mul_nonneg hN0 hL0
  nlinarith [h2, hNL]

/-- **Corollary 1 of `0711.0721v1`** (p. 5): if `‖a₀‖₁ = 1`, `‖aₙ‖₁ = 1` for every `n`,
`p > 1` and `‖a₀ - aₙ‖ₚ → 0`, then `‖a₀ - aₙ‖₁ → 0`. -/
public theorem l1Norm_tendsto_zero_of_lpNorm_tendsto_zero
    {p : ℝ} (hp : 1 < p) (a₀ : Fin d → ℂ) (a : ℕ → Fin d → ℂ)
    (h₀ : l1Norm a₀ = 1) (ha : ∀ n, l1Norm (a n) = 1)
    (h : Tendsto (fun n => lpNorm p (fun i => a₀ i - a n i)) atTop (𝓝 0)) :
    Tendsto (fun n => l1Norm (fun i => a₀ i - a n i)) atTop (𝓝 0) := by
  classical
  have hbound : ∀ n, l1Norm (fun i => a₀ i - a n i)
      ≤ 3 * (Fintype.card (Fin d) : ℝ) ^ ((p - 1) / p) *
          lpNorm p (fun i => a₀ i - a n i) := by
    intro n
    have hle := l1Norm_sub_le_three_mul hp a₀ (a n) (Finset.univ : Finset (Fin d)) h₀ (ha n)
    simpa using hle
  have hconst : Tendsto
      (fun n => 3 * (Fintype.card (Fin d) : ℝ) ^ ((p - 1) / p) *
        lpNorm p (fun i => a₀ i - a n i)) atTop (𝓝 0) := by
    have hmul := h.const_mul (3 * (Fintype.card (Fin d) : ℝ) ^ ((p - 1) / p))
    simpa using hmul
  exact squeeze_zero (fun n => l1Norm_nonneg (fun i => a₀ i - a n i)) hbound hconst

end QatlibQuantumMeasurement.Papers.SchattenConv07

end
