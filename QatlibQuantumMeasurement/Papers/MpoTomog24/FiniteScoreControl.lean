module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.CountConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-family control of the empirical score for Appendix C, Eqs. (50)–(55). -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

variable {I W : Type*} [Fintype I] [DecidableEq I]

/-- The frequency error of an outcome in a sample of independent finite trials. -/
@[expose] noncomputable def empiricalResidual (p : I → ℝ) {n : ℕ} (x : Fin n → I) (i : I) : ℝ :=
  (∑ j, if x j = i then (1 : ℝ) else 0) / n - p i

/-- The centered score of the observed categorical counts. -/
@[expose] noncomputable def weightedResidual (p a : I → ℝ) {n : ℕ} (x : Fin n → I) : ℝ :=
  ∑ i, a i * empiricalResidual p x i

/-- Bounds on each true frequency and each score give the explicit pointwise
tail used in Appendix C. Here Q is the squared norm of the score vector. -/
theorem bounded_score_tail (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {n : ℕ} (hn : 0 < n) {pMin pMax B Q τ : ℝ} (hMin : 0 < pMin) (hB : 0 ≤ B)
    (hQ : 0 < Q) (hτ : 0 < τ)
    (hlo : ∀ i, pMin ≤ p i) (hhi : ∀ i, p i ≤ pMax)
    (ha : ∀ i, a i ≤ B) (henergy : ∑ i, (a i)^2 = Q)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * Q)) :
    (∑ x : Fin n → I, if τ < weightedResidual p a x then ∏ j, p (x j) else 0) ≤
      Real.exp (-(n : ℝ) * τ^2 / (4 * (pMax * Q))) := by
  let S := ∑ i, p i * (a i)^2
  have hlow : pMin * Q ≤ S := by
    rw [← henergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  have hhigh : S ≤ pMax * Q := by
    rw [← henergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
  have hS : 0 < S := (mul_pos hMin hQ).trans_le hlow
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hw (i : I) : Real.exp (τ / (2 * S) * max (a i) 0) ≤ 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (show (0 : ℝ) < 2 by norm_num))
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * S by linarith)]
    calc
      _ ≤ τ * B := mul_le_mul_of_nonneg_left (max_le (ha i) hB) hτ.le
      _ ≤ 2 * Real.log 2 * (pMin * Q) := hsmall
      _ ≤ Real.log 2 * (2 * S) := by
        nlinarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 * Real.log 2 by linarith)]
  have hweight : (∑ i, p i * (a i)^2 * Real.exp (τ / (2 * S) * max (a i) 0)) ≤ 2 * S := by
    calc
      _ ≤ ∑ i, (p i * (a i)^2) * 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (mul_nonneg (hp i) (sq_nonneg _))
      _ = 2 * S := by rw [← Finset.sum_mul]; exact mul_comm _ _
  refine (multinomial_count_tail p a hp hp₁ n hn S rfl hS hτ hweight).trans ?_
  apply Real.exp_le_exp.mpr
  simp only [neg_mul, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (show 0 < 4 * S by linarith) (by linarith only [hhigh])

omit [DecidableEq I] in
/-- The mass of a finite union is bounded by the sum of its indicator masses. -/
theorem finite_sample_union [Fintype W] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {n : ℕ}
    (E : W → (Fin n → I) → Prop) [DecidableRel E] :
    (∑ x, if ∃ w, E w x then ∏ j, p (x j) else 0)
      ≤ ∑ w, ∑ x, if E w x then ∏ j, p (x j) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hx : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with he
  · obtain ⟨w, hw⟩ := he
    have h := Finset.single_le_sum
      (f := fun w => if E w x then ∏ j, p (x j) else 0)
      (fun w _ => by split_ifs <;> positivity) (Finset.mem_univ w)
    simpa only [ite_eq_left hw] using h
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> positivity

/-- The fixed-score tail simultaneously controls every score in a finite net. -/
theorem finite_score_tail [Fintype W] (p : I → ℝ) (a : W → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {n : ℕ} (hn : 0 < n) {pMin pMax B Q τ : ℝ} (hMin : 0 < pMin) (hB : 0 ≤ B)
    (hQ : 0 < Q) (hτ : 0 < τ)
    (hlo : ∀ i, pMin ≤ p i) (hhi : ∀ i, p i ≤ pMax)
    (ha : ∀ w i, a w i ≤ B) (henergy : ∀ w, ∑ i, (a w i)^2 = Q)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * Q)) :
    (∑ x : Fin n → I,
      if ∃ w, τ < weightedResidual p (a w) x then ∏ j, p (x j) else 0) ≤
        (Fintype.card W : ℝ) * Real.exp (-(n : ℝ) * τ^2 / (4 * (pMax * Q))) := by
  calc
    _ ≤ ∑ w, ∑ x : Fin n → I, if τ < weightedResidual p (a w) x then ∏ j, p (x j) else 0 :=
      finite_sample_union p hp (fun w x => τ < weightedResidual p (a w) x)
    _ ≤ ∑ _w : W, Real.exp (-(n : ℝ) * τ^2 / (4 * (pMax * Q))) :=
      Finset.sum_le_sum fun w _ =>
        bounded_score_tail p (a w) hp hp₁ hn hMin hB hQ hτ hlo hhi (ha w) (henergy w) hsmall
    _ = _ := by simp

end QatlibQuantumMeasurement.Papers.MpoTomog24
