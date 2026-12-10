module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.TwoDesignRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-design recovery rate in the normalized outcome parameters
of Appendix C, Eqs. (19), (56), and (59). -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

private theorem scaled_recovery_parameters {D K γmin γmax β M L : ℝ}
    (hD : 1 ≤ D) (hK : 0 < K) (hγmax : 0 ≤ γmax) (hM : 0 < M) (hL : 0 ≤ L)
    (hCount : 4 * γmax * L * β^2 ≤ M * (Real.log 2)^2 * γmin^2) :
    2 * (γmax/K) * L * (β/K)^2 ≤
      M * (Real.log 2)^2 * (γmin/K)^2 * (D / (K*(D+1))) ∧
    4 * Real.sqrt (8 * (γmax/K) * L / (M * (D / (K*(D+1))))) ≤
      16 * Real.sqrt (γmax * L / M) := by
  let C := D / (K*(D+1))
  have hBase : 1 / (2*K) ≤ C := by
    dsimp [C]
    apply (div_le_div_iff₀ (by positivity) (by
      exact mul_pos hK (by linarith))).2
    have hh := mul_le_mul_of_nonneg_left hD hK.le
    nlinarith only [hh]
  constructor
  · change 2 * (γmax/K) * L * (β/K)^2 ≤ M * (Real.log 2)^2 * (γmin/K)^2 * C
    calc
      _ = (4 * γmax * L * β^2) / (2*K^3) := by field_simp [hK.ne']; ring
      _ ≤ (M * (Real.log 2)^2 * γmin^2) / (2*K^3) :=
        div_le_div_of_nonneg_right hCount (by positivity)
      _ = M * (Real.log 2)^2 * (γmin/K)^2 * (1/(2*K)) := by field_simp [hK.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hBase (by positivity)
  · change 4 * Real.sqrt (8 * (γmax/K) * L / (M*C)) ≤ 16 * Real.sqrt (γmax*L/M)
    have hr : 8 * (γmax/K) * L / (M*C) ≤ 16 * γmax * L / M := by
      calc
        _ ≤ 8 * (γmax/K) * L / (M*(1/(2*K))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hBase hM.le)
        _ = _ := by field_simp [hK.ne',hM.ne']; ring
    calc
      _ ≤ 4 * Real.sqrt (16*γmax*L/M) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (by norm_num)
      _ = _ := by
        rw [show 16*γmax*L/M = 16*(γmax*L/M) by ring, Real.sqrt_mul (by norm_num)]
        have h16 : Real.sqrt (16 : ℝ) = 4 := by
          convert Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num) using 1
          norm_num
        rw [h16]
        ring

/-- For chains of length at least two, the logarithmic net size is
comparable with the paper's n d² R² log n factor. -/
theorem entropy_between {n d R : ℕ} (hn : 2 ≤ n) :
    8 * (n : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log n ≤ mpoEntropy n d (2*R) ∧
      mpoEntropy n d (2*R) ≤ 32 * (n : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log n := by
  have hn₀ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlow : Real.log n ≤ Real.log (1+4*(n : ℝ)) := Real.log_le_log hnpos (by linarith)
  have hpow : 1+4*(n : ℝ) ≤ (n : ℝ)^4 := by
    have hsq : (4 : ℝ) ≤ (n : ℝ)^2 := by
      have h := (sq_le_sq₀ (show (0 : ℝ) ≤ 2 by norm_num) hnpos.le).2 hn₀
      norm_num at h
      exact h
    calc
      _ ≤ 8*(n : ℝ) := by linarith
      _ ≤ 4*(n : ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hn₀ hnpos.le]
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))]
  have hhigh := Real.log_le_log (show 0 < 1+4*(n : ℝ) by positivity) hpow
  rw [Real.log_pow] at hhigh
  norm_num at hhigh
  have hm : 0 ≤ 8 * (n : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 := by positivity
  have he : mpoEntropy n d (2*R) =
      (8 * (n : ℝ) * (d : ℝ)^2 * (R : ℝ)^2) * Real.log (1+4*(n : ℝ)) := by
    simp only [mpoEntropy, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_left hlow hm, ?_⟩
  have h := mul_le_mul_of_nonneg_left hhigh hm
  nlinarith only [h]

open scoped Matrix.Norms.Frobenius in
set_option maxHeartbeats 800000 in
/-- Theorem 1, with explicit constants in the normalized Born-frequency
parameters, for n+1 ≥ 2 sites. The factor representations used by the
concentration argument are derived from the feasible set. -/
theorem mpo_two_design_sample_rate {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R : ℕ} (hn : 2 ≤ n+1) (hd : 0 < d) (hR₀ : 0 < R) (r : Fin (n+2) → ℕ)
    (hR : ∀ i, r i ≤ R)
    (A : J → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hDesign : UniformSecondMoment A)
    (c : ℝ) (hc : ∀ k, (A k).trace.re = c)
    (truth : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (htruth : truth ∈ mpoFeasible (n+1) d r)
    (p : J → ℝ) (hprob : p = fun k => born (A k) truth)
    (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1) {M : ℕ} (hM : 0 < M)
    (estimate : (Fin M → J) → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hadm : ∀ x, estimate x ∈ mpoFeasible (n+1) d r)
    (hfit : ∀ x, IsMinOn (fitLoss A (fun k => empiricalResidual p x k + p k))
      (mpoFeasible (n+1) d r) (estimate x))
    {γmin γmax β : ℝ} (hγmin : 0 < γmin) (hβ : 0 ≤ β)
    (hlo : ∀ k, γmin ≤ (Fintype.card J : ℝ) * p k)
    (hhi : ∀ k, (Fintype.card J : ℝ) * p k ≤ γmax)
    (hcoherence : ∀ Y : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ,
      Y.IsHermitian → Y.trace = 0 → ‖Y‖ = 1 → HasMpoBondProfile (fun i => 4*r i+1) Y →
      ∀ k, (Fintype.card J : ℝ) * |born (A k) Y| ≤ β)
    (hcount : 128 * γmax * (n+1 : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 *
      Real.log (n+1 : ℝ) * β^2 ≤ (M : ℝ) * (Real.log 2)^2 * γmin^2) :
    (∑ x : Fin M → J, if
      16 * Real.sqrt (32 * γmax * (n+1 : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log (n+1 : ℝ) / M) <
        ‖estimate x - truth‖ then ∏ j, p (x j) else 0) ≤
      Real.exp (-(8 * (n+1 : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log (n+1 : ℝ))) := by
  let : Nonempty (Fin (n+1) → Fin d) := ⟨fun _ => ⟨0,hd⟩⟩
  let K := (Fintype.card J : ℝ)
  let D := (Fintype.card (Fin (n+1) → Fin d) : ℝ)
  let L := mpoEntropy (n+1) d (2*R)
  have hK : 0 < K := by
    change (0 : ℝ) < Fintype.card J
    exact_mod_cast (Fintype.card_pos (α := J))
  have hD : 1 ≤ D := by
    change (1 : ℝ) ≤ Fintype.card (Fin (n+1) → Fin d)
    exact_mod_cast (Fintype.card_pos (α := Fin (n+1) → Fin d))
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  let k₀ : J := Classical.choice inferInstance
  have hγmax : 0 ≤ γmax := (mul_nonneg hK.le (hp k₀)).trans (hhi k₀)
  obtain ⟨hLlo, hLhi⟩ := entropy_between (d := d) (R := R) hn
  push_cast at hLlo hLhi
  have hlog : 0 ≤ Real.log (n+1 : ℝ) := Real.log_nonneg (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hL : 0 ≤ L := le_trans (by positivity :
    0 ≤ 8 * (n+1 : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log (n+1 : ℝ)) hLlo
  have hCount : 4 * γmax * L * β^2 ≤ (M : ℝ) * (Real.log 2)^2 * γmin^2 := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hLhi (sq_nonneg β)) (show 0 ≤ 4*γmax by positivity)
    exact (by
      change 4 * γmax * mpoEntropy (n+1) d (2*R) * β^2 ≤ _
      nlinarith only [hh, hcount])
  obtain ⟨hSample, hRadius⟩ := scaled_recovery_parameters hD hK hγmax hM₀ hL hCount
  have hpLo (k : J) : γmin/K ≤ p k := (div_le_iff₀ hK).2 (by simpa [mul_comm] using hlo k)
  have hpHi (k : J) : p k ≤ γmax/K := (le_div_iff₀ hK).2 (by simpa [mul_comm] using hhi k)
  have hCoherence Y hY htrace hnorm hcap (k : J) : |born (A k) Y| ≤ β/K :=
    (le_div_iff₀ hK).2 (by simpa [mul_comm] using hcoherence Y hY htrace hnorm hcap k)
  have hModel := mpo_two_design_recovery hd hR₀ r hR A hA hDesign c hc truth htruth
    p hprob hp hp₁ hM estimate hadm hfit (div_pos hγmin hK) (div_nonneg hβ hK.le)
    hpLo hpHi hCoherence hSample
  have hrad : 4 * Real.sqrt (8 * (γmax/K) * L / ((M : ℝ) * designScale (Fin (n+1) → Fin d) J)) ≤
      16 * Real.sqrt (32 * γmax * (n+1 : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log (n+1 : ℝ) / M) := by
    refine hRadius.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    apply div_le_div_of_nonneg_right _ hM₀.le
    have h := mul_le_mul_of_nonneg_left hLhi hγmax
    dsimp [L]
    nlinarith only [h]
  refine (le_trans ?_ hModel).trans (Real.exp_le_exp.mpr (neg_le_neg hLlo))
  refine Finset.sum_le_sum fun x _ => ?_
  have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (lt_of_le_of_lt hrad hx)).elim
  · exact hm
  · exact le_rfl

end QatlibQuantumMeasurement.Papers.MpoTomog24
