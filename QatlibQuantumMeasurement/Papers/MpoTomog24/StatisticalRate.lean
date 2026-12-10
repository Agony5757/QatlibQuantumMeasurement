module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.OpenChainNorm
public import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryWithCoverBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The explicit sample threshold and statistical radius from the entropy
bound and the multinomial tail in Appendix C. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- A logarithmic upper bound for the size of the radius-1/(2n) factor net. -/
@[expose] noncomputable def mpoEntropy (n d R : ℕ) : ℝ :=
  ((2 * n * d^2 * R^2 : ℕ) : ℝ) * Real.log (1 + 4 * (n : ℝ))

/-- The entropy union bound can use a threshold giving failure mass exp(-L)
when the sample count meets the explicit small-threshold requirement. -/
theorem recovery_threshold_from_entropy {C pMin pMax B M L : ℝ} (hC : 0 < C)
    (hpMin : 0 < pMin) (hpMax : 0 < pMax) (hB : 0 ≤ B) (hM : 0 < M) (hL : 0 < L)
    (hcount : 2 * pMax * L * B^2 ≤ M * (Real.log 2)^2 * pMin^2 * C) :
    ∃ τ : ℝ, 0 < τ ∧ τ * B ≤ 2 * Real.log 2 * (pMin * C) ∧
      4 * τ / C = 4 * Real.sqrt (8 * pMax * L / (M * C)) ∧
      Real.exp L * Real.exp (-M * τ^2 / (4 * (pMax * C))) = Real.exp (-L) := by
  let S := 8 * (pMax * C) * L / M
  let τ := Real.sqrt S
  have hS : 0 < S := by dsimp [S]; positivity
  have hτ : 0 < τ := Real.sqrt_pos_of_pos hS
  have hsq : τ^2 = S := Real.sq_sqrt hS.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 2 * Real.log 2 * (pMin * C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmul : τ * B ≤ A := by
    apply (sq_le_sq₀ (mul_nonneg hτ.le hB) hA).mp
    rw [mul_pow, hsq]
    dsimp [S]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    have h := mul_le_mul_of_nonneg_left hcount (show (0 : ℝ) ≤ 4*C by positivity)
    dsimp [A]
    nlinarith only [h]
  have hrad : 4 * τ / C = 4 * Real.sqrt (8 * pMax * L / (M * C)) := by
    rw [mul_div_assoc]
    congr 1
    have hratio : 0 ≤ τ / C := div_nonneg hτ.le hC.le
    rw [← Real.sqrt_sq hratio, div_pow, hsq]
    congr 1
    dsimp [S]
    field_simp [hM.ne', hC.ne']
  have hpow : -M * τ^2 / (4 * (pMax * C)) = -2 * L := by
    rw [hsq]
    dsimp [S]
    field_simp [hM.ne', hpMax.ne', hC.ne']
    ring
  refine ⟨τ, hτ, hmul, hrad, ?_⟩
  rw [hpow, ← Real.exp_add, show L + -2 * L = -L by ring]

/-- The entropy-adjusted sample threshold yields the Frobenius radius and
exponential failure bound for the actual constrained least-squares estimator,
assuming that normalized differences have admissible factors. -/
theorem mpo_recovery_rate_with_factor_bounds {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R : ℕ} (hn : 0 < n) (hd : 0 < d) (hR₀ : 0 < R) (r s : Fin (n + 1) → ℕ)
    (hR : ∀ i, s i ≤ R)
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
    (select : (Fin M → J) → MpoFactors n d s)
    (hrep : ∀ x, estimate x - truth = ‖estimate x - truth‖ • mpoMatrix (select x))
    (hselect : ∀ x i, mpoFactorNorm i (select x i) ≤ 1)
    (hsleft : s 0 = 1) (hsright : s (Fin.last n) = 1)
    {pMin pMax B : ℝ} (hpMin : 0 < pMin) (hB : 0 ≤ B)
    (hlo : ∀ k, pMin ≤ p k) (hhi : ∀ k, p k ≤ pMax)
    (hpoint : ∀ T : MpoFactors n d s, (∀ i, mpoFactorNorm i (T i) ≤ 1) →
      ∀ k, born (A k) (unitCentered (mpoMatrix T)) ≤ B)
    (hcount : 2 * pMax * mpoEntropy n d R * B^2 ≤
      (M : ℝ) * (Real.log 2)^2 * pMin^2 * designScale (Fin n → Fin d) J) :
    (∑ x : Fin M → J, if
      4 * Real.sqrt (8 * pMax * mpoEntropy n d R / ((M : ℝ) * designScale (Fin n → Fin d) J)) <
        ‖estimate x - truth‖ then ∏ j, p (x j) else 0) ≤ Real.exp (-mpoEntropy n d R) := by
  let : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  have hC : 0 < designScale (Fin n → Fin d) J := designScale_pos
  let j : J := Classical.choice inferInstance
  have hpMax : 0 < pMax := hpMin.trans_le ((hlo j).trans (hhi j))
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < mpoEntropy n d R := by
    unfold mpoEntropy
    apply mul_pos
    · exact_mod_cast (show 0 < 2 * n * d^2 * R^2 by positivity)
    · exact Real.log_pos (by linarith)
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨τ, hτ, hsmall, hrad, htail⟩ :=
    recovery_threshold_from_entropy hC hpMin hpMax hB hM₀ hL hcount
  have hunit (T : MpoFactors n d s) (hT : ∀ i, mpoFactorNorm i (T i) ≤ 1) : ‖mpoMatrix T‖ ≤ 1 :=
    mpoMatrix_norm_le_one hn T hsleft hsright hT
  have h := mpo_recovery_tail_with_cover_bound hn hd r s hR A hA hDesign c hc truth htruth
    p hprob hp hp₁ hM estimate hadm hfit select hrep hselect hunit hpMin hB hτ hlo hhi hpoint hsmall
  have he : (1 + 4 * (n : ℝ)) ^ (2 * n * d^2 * R^2) = Real.exp (mpoEntropy n d R) := by
    rw [mpoEntropy, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hrad, he, htail] at h
  exact h

end QatlibQuantumMeasurement.Papers.MpoTomog24
