module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- Equation (145), for Taylor's remainder at both positive and negative inputs. -/
theorem exp_le_linear_plus_quadratic (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (max x 0) / 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hne : (0 : ℝ) ≠ x := Ne.symm hx
  have hzero : (0 : ℝ) ∈ Set.uIcc 0 x := by simp
  have huniq := uniqueDiffOn_uIcc hne 0 hzero
  have hd : iteratedDerivWithin 1 Real.exp (Set.uIcc 0 x) 0 = 1 := by
    rw [iteratedDerivWithin_one, (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin huniq,
      Real.exp_zero]
  obtain ⟨c, hc, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 1) hne Real.contDiff_exp.contDiffOn
  have hc' : c ≤ max x 0 := le_of_lt (show c < max 0 x from hc.2) |>.trans (le_of_eq (max_comm _ _))
  have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc') (sq_nonneg x)
  norm_num [hd, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, smul_eq_mul] at he
  nlinarith only [he, hb]

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Equation (146): the moment under the actual product of categorical trials. -/
theorem sample_exp_moment (p : I → ℝ) (u : I → ℝ) (n : ℕ) :
    (∑ x : Fin n → I, (∏ j, p (x j)) * Real.exp (∑ j, u (x j))) =
      (∑ i, p i * Real.exp (u i)) ^ n := by
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun i : I => p i * Real.exp (u i)) n).symm

/-- A one-trial moment bound retaining the positive part of each score. -/
theorem categorical_exp_moment_le (p : I → ℝ) (u : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    (∑ i, p i * Real.exp (u i)) ≤
      Real.exp ((∑ i, p i * u i) + (∑ i, p i * (u i)^2 * Real.exp (max (u i) 0)) / 2) := by
  calc
    _ ≤ ∑ i, p i * (1 + u i + (u i)^2 * Real.exp (max (u i) 0) / 2) := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (exp_le_linear_plus_quadratic (u i)) (hp i)
    _ = 1 + ((∑ i, p i * u i) + (∑ i, p i * (u i)^2 * Real.exp (max (u i) 0)) / 2) := by
      simp only [mul_add, div_eq_mul_inv, ← mul_assoc, Finset.sum_add_distrib, mul_one, hp₁]
      rw [Finset.sum_mul]
      ring
    _ ≤ _ := by
      rw [add_comm]
      exact Real.add_one_le_exp _

/-- The exponential Markov bound on a finite categorical product law. -/
theorem sample_tail_le_exp_moment (p u : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (n : ℕ) (h : ℝ) :
    (∑ x : Fin n → I, if h < ∑ j, u (x j) then ∏ j, p (x j) else 0) ≤
      Real.exp (-h) * (∑ i, p i * Real.exp (u i)) ^ n := by
  rw [← sample_exp_moment p u n, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  rw [← mul_assoc, mul_comm (Real.exp (-h)), mul_assoc, ← Real.exp_add]
  split_ifs with hx
  · calc
      _ = (∏ j, p (x j)) * Real.exp 0 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm
  · exact mul_nonneg hm (Real.exp_nonneg _)

/-- A nonnegative exponential parameter scales the weighted positive-part moment. -/
theorem categorical_scaled_exp_le (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, p i * Real.exp (t * a i)) ≤
      Real.exp (t * (∑ i, p i * a i) +
        t^2 * (∑ i, p i * (a i)^2 * Real.exp (t * max (a i) 0)) / 2) := by
  have h := categorical_exp_moment_le p (fun i => t * a i) hp hp₁
  have hmean : (∑ i, p i * (t * a i)) = t * (∑ i, p i * a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsecond :
      (∑ i, p i * (t * a i)^2 * Real.exp (max (t * a i) 0)) =
        t^2 * (∑ i, p i * (a i)^2 * Real.exp (t * max (a i) 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmax : max (t * a i) 0 = t * max (a i) 0 := by
      by_cases hi : 0 ≤ a i
      · rw [max_eq_left hi, max_eq_left (mul_nonneg ht hi)]
      · have hi' : a i ≤ 0 := le_of_not_ge hi
        rw [max_eq_right hi', max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hi'), mul_zero]
    rw [hmax]
    ring
  rwa [hmean, hsecond] at h

/-- The single-batch bound of Appendix H, with the tail written on total scores.
The categories are counts from the same trial sequence, with independence across trials. -/
theorem categorical_sample_tail (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (n : ℕ) (S : ℝ) (hS : S = ∑ i, p i * (a i)^2) (hpos : 0 < ∑ i, p i * (a i)^2)
    {τ : ℝ} (hτ : 0 < τ)
    (hweight : (∑ i, p i * (a i)^2 * Real.exp (τ / (2 * S) * max (a i) 0)) ≤ 2 * S) :
    (∑ x : Fin n → I,
      if (n : ℝ) * (τ + ∑ i, p i * a i) < ∑ j, a (x j) then ∏ j, p (x j) else 0) ≤
      Real.exp (-(n : ℝ) * τ^2 / (4 * S)) := by
  have hS₀ : 0 < S := hS.symm ▸ hpos
  let t := τ / (2 * S)
  let m := ∑ i, p i * a i
  have ht : 0 < t := div_pos hτ (by linarith)
  have hm : (∑ i, p i * Real.exp (t * a i)) ≤ Real.exp (t * m + t^2 * S) := by
    refine (categorical_scaled_exp_le p a hp hp₁ t ht.le).trans (Real.exp_le_exp.mpr ?_)
    dsimp [m]
    have h := mul_le_mul_of_nonneg_left hweight (sq_nonneg t)
    linarith only [h]
  have hnonneg : 0 ≤ ∑ i, p i * Real.exp (t * a i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_nonneg _)
  have htau (x : Fin n → I) :
      t * ((n : ℝ) * (τ + m)) < (∑ j, t * a (x j)) ↔
        (n : ℝ) * (τ + m) < ∑ j, a (x j) := by
    rw [← Finset.mul_sum]
    exact mul_lt_mul_iff_right₀ ht
  have h := sample_tail_le_exp_moment p (fun i => t * a i) hp n (t * ((n : ℝ) * (τ + m)))
  simp only [htau] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hm n)
    (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  dsimp [t]
  field_simp [hS₀.ne']
  ring

/-- The observed category counts reproduce the sum of the per-trial scores. -/
theorem weighted_counts_eq_scores [DecidableEq I] (a : I → ℝ) {n : ℕ} (x : Fin n → I) :
    (∑ i, a i * (∑ j, if x j = i then (1 : ℝ) else 0)) = ∑ j, a (x j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

/-- Appendix H, Eqs. (143)–(144) for one multinomial count vector constructed
from independent categorical trials. -/
theorem multinomial_count_tail [DecidableEq I] (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (n : ℕ) (hn : 0 < n)
    (S : ℝ) (hS : S = ∑ i, p i * (a i)^2) (hpos : 0 < ∑ i, p i * (a i)^2)
    {τ : ℝ} (hτ : 0 < τ)
    (hweight : (∑ i, p i * (a i)^2 * Real.exp (τ / (2 * S) * max (a i) 0)) ≤ 2 * S) :
    (∑ x : Fin n → I, if τ < ∑ i, a i * ((∑ j, if x j = i then (1 : ℝ) else 0) / n - p i)
       then ∏ j, p (x j) else 0) ≤ Real.exp (-(n : ℝ) * τ^2 / (4 * S)) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hh (x : Fin n → I) :
      (τ < ∑ i, a i * ((∑ j, if x j = i then (1 : ℝ) else 0) / n - p i)) ↔
        (↑n : ℝ) * (τ + ∑ i, p i * a i) < ∑ j, a (x j) := by
    have hm : (∑ i, a i * p i) = ∑ i, p i * a i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, weighted_counts_eq_scores, hm, lt_sub_iff_add_lt,
      lt_div_iff₀ hn₀, mul_comm (τ + ∑ i, p i * a i) (n : ℝ)]
  simp only [hh]
  exact categorical_sample_tail p a hp hp₁ n S hS hpos hτ hweight

end QatlibQuantumMeasurement.Papers.MpoTomog24
