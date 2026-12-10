module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.UniformTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining the empirical tail with the global constrained least-squares
basic inequality on the same finite sample space. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- A tail bound on the chosen normalized differences yields the corresponding
Frobenius recovery bound for the empirical constrained MPO estimator. -/
theorem mpo_recovery_tail_from_score {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d : ℕ} (hd : 0 < d) (r s : Fin (n + 1) → ℕ)
    (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (truth : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (htruth : truth ∈ mpoFeasible n d r)
    (p : J → ℝ) (hprob : p = fun k => born (A k) truth)
    (hp : ∀ k, 0 ≤ p k) {M : ℕ}
    (estimate : (Fin M → J) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hadm : ∀ x, estimate x ∈ mpoFeasible n d r)
    (hfit : ∀ x, IsMinOn (fitLoss A (fun k => empiricalResidual p x k + p k))
      (mpoFeasible n d r) (estimate x))
    (select : (Fin M → J) → MpoFactors n d s)
    (hrep : ∀ x, estimate x - truth = ‖estimate x - truth‖ • mpoMatrix (select x))
    {τ U : ℝ} (hτ : 0 < τ)
    (hscore :
      (∑ x : Fin M → J, if 2 * τ < bornScore A (empiricalResidual p x) (mpoMatrix (select x))
        then ∏ j, p (x j) else 0) ≤ U) :
    (∑ x : Fin M → J, if 4 * τ / designScale (Fin n → Fin d) J < ‖estimate x - truth‖
      then ∏ j, p (x j) else 0) ≤ U := by
  let : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  let C := designScale (Fin n → Fin d) J
  have hC : 0 < C := designScale_pos
  have himp (x : Fin M → J) (hx : 4 * τ / C < ‖estimate x - truth‖) :
      2 * τ < bornScore A (empiricalResidual p x) (mpoMatrix (select x)) := by
    let Z := estimate x - truth
    let score := bornScore A (empiricalResidual p x)
    have hcoeff : C = (d : ℝ)^n / ((Fintype.card J : ℝ) * ((d : ℝ)^n + 1)) := by
      simp only [C, designScale, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hlinear : score Z = ‖Z‖ * score (mpoMatrix (select x)) := by
      have h := congrArg score (hrep x)
      simpa only [map_smul, smul_eq_mul] using h
    have hdet := mpo_least_squares_direction r A (fun k => empiricalResidual p x k + p k)
      hA hDesign truth (estimate x) htruth (hadm x) (hfit x)
    have he (k : J) : p k = born (A k) truth := congrFun hprob k
    have hsq : C * ‖Z‖^2 ≤ 2 * score Z := by
      change C * ‖Z‖^2 ≤ 2 * bornScore A (empiricalResidual p x) Z
      rw [hcoeff, ← frobeniusSq_eq_norm_sq, bornScore_apply]
      simpa only [← he, add_sub_cancel_right, mul_comm (empiricalResidual p x _)] using hdet
    have hlarge : 4 * τ < C * ‖Z‖ := by
      simpa only [mul_comm C ‖Z‖] using (div_lt_iff₀ hC).mp hx
    have hZ : 0 < ‖Z‖ := by
      by_contra hz
      have hz0 := le_of_not_gt hz
      have h := mul_nonpos_of_nonneg_of_nonpos hC.le hz0
      linarith only [h, hlarge, hτ]
    have hbound : C * ‖Z‖ ≤ 2 * score (mpoMatrix (select x)) := by
      rw [hlinear] at hsq
      apply (mul_le_mul_iff_left₀ hZ).mp
      nlinarith only [hsq]
    linarith only [hlarge, hbound]
  refine le_trans ?_ hscore
  refine Finset.sum_le_sum fun x _ => ?_
  have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (himp x hx)).elim
  · exact hm
  · exact le_rfl

/-- A factored net for normalized differences yields a high-probability
Frobenius recovery bound for the empirical constrained MPO estimator. -/
theorem mpo_recovery_tail_of_net {J W : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    [Fintype W] {n d : ℕ} (hd : 0 < d) (r s : Fin (n + 1) → ℕ)
    (A : J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c)
    (truth : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (htruth : truth ∈ mpoFeasible n d r)
    (p : J → ℝ) (hprob : p = fun k => born (A k) truth)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1) {M : ℕ} (hM : 0 < M)
    (estimate : (Fin M → J) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hadm : ∀ x, estimate x ∈ mpoFeasible n d r)
    (hfit : ∀ x, IsMinOn (fitLoss A (fun k => empiricalResidual p x k + p k))
      (mpoFeasible n d r) (estimate x))
    (P : ∀ i : Fin n,
      (Fin d → Fin d → Matrix (Fin (s i.castSucc)) (Fin (s i.succ)) ℂ) → Prop)
    (select : (Fin M → J) → MpoFactors n d s) (net : W → MpoFactors n d s)
    (hrep : ∀ x, estimate x - truth = ‖estimate x - truth‖ • mpoMatrix (select x))
    {ξ : ℝ} (hξ : 0 < ξ) (hhalf : (n : ℝ) * ξ = 1 / 2)
    (hselect : ∀ x i, P i (select x i)) (hnet : ∀ w i, P i (net w i))
    (hcover : ∀ T : MpoFactors n d s, (∀ i, P i (T i)) →
      ∃ w, ∀ i, P i (ξ⁻¹ • (T i - net w i)))
    (hunit : ∀ T : MpoFactors n d s, (∀ i, P i (T i)) → ‖mpoMatrix T‖ ≤ 1)
    {pMin pMax B τ : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hpoint : ∀ w k, born (A k) (unitCentered (mpoMatrix (net w))) ≤ B)
    (hsmall : τ * B ≤ 2 * Real.log 2 * (pMin * designScale (Fin n → Fin d) J)) :
    (∑ x : Fin M → J, if 4 * τ / designScale (Fin n → Fin d) J < ‖estimate x - truth‖
      then ∏ j, p (x j) else 0) ≤
        (Fintype.card W : ℝ) *
          Real.exp (-(M : ℝ) * τ^2 / (4 * (pMax * designScale (Fin n → Fin d) J))) := by
  exact mpo_recovery_tail_from_score hd r s A hA hDesign truth htruth p hprob hp
    estimate hadm hfit select hrep hτ
    (mpo_uniform_score_tail hd A hA hDesign c hc p hp hp₁ hM P net select
      hξ hhalf hselect hnet hcover hunit hpMin hB hτ hlo hhi hpoint hsmall)

end QatlibQuantumMeasurement.Papers.MpoTomog24
