module

public import QatlibQuantumMeasurement.Papers.AbstainQST12.ExactSU2Abstention
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Gendra, Ronco-Bonvehi, Calsamiglia, Muñoz-Tapia & Bagan (2012) — Asymptotic Regime (`N → ∞`),
Effective Copies/Purity, `r = a / √N` Scaling Regime, and Confirmed Erratum `e001`

Extends `QatlibQuantumMeasurement.Papers.AbstainQST12.ExactSU2Abstention` across Sections 3.2–3.4
of arXiv:1205.5479v1 ("Beating noise with abstention in state estimation", 2012).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AbstainQST12

open scoped BigOperators
open Filter Topology Real MeasureTheory

private lemma tendsto_floor_ratio {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun N : ℕ => ((Nat.floor (c * (N : ℝ)) : ℕ) : ℝ) / (N : ℝ)) atTop (nhds c) := by
  have h1 : Tendsto (fun N : ℕ => c - 1 / (N : ℝ)) atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlt : c * (N : ℝ) - 1 < (Nat.floor (c * (N : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (N : ℝ))]
    rw [le_div_iff₀ hNp]
    have : (c - 1 / (N : ℝ)) * (N : ℝ) = c * (N : ℝ) - 1 := by field_simp [hNp.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hNp]
    exact Nat.floor_le (by positivity)

private lemma tendsto_floor_atTop {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun N : ℕ => Nat.floor (c * (N : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨Nat.ceil (((M : ℝ) + 1) / c), fun N hN => ?_⟩
  have h1 : ((M : ℝ) + 1) / c ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h2 : (M : ℝ) + 1 ≤ c * (N : ℝ) := by rwa [div_le_iff₀' hc0] at h1
  exact Nat.le_floor (by linarith)

private lemma tendsto_N_sub_floor_atTop {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun N : ℕ => N - Nat.floor (c * (N : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have h1mc : 0 < 1 - c := by linarith
  refine ⟨Nat.ceil (((M : ℝ) + 1) / (1 - c)), fun N hN => ?_⟩
  have h1 : ((M : ℝ) + 1) / (1 - c) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h2 : (M : ℝ) + 1 ≤ (1 - c) * (N : ℝ) := by rwa [div_le_iff₀' h1mc] at h1
  have hfl : (Nat.floor (c * (N : ℝ)) : ℝ) ≤ c * (N : ℝ) := Nat.floor_le (by positivity)
  have hleN : Nat.floor (c * (N : ℝ)) ≤ N := by
    exact_mod_cast (show (Nat.floor (c * (N : ℝ)) : ℝ) ≤ (N : ℝ) by nlinarith)
  have hsub : (M : ℝ) ≤ ((N - Nat.floor (c * (N : ℝ)) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hleN]; linarith
  exact_mod_cast hsub

private lemma binomial_stirling_identity {N k : ℕ} (hk0 : 0 < k) (hkN : k < N)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (N.choose k : ℝ) * p ^ (N - k) * q ^ k =
      (Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
        Real.sqrt ((N : ℝ) / (2 * (k : ℝ) * ((N : ℝ) - (k : ℝ)))) *
        Real.exp (-(N : ℝ) * binaryKL (((N : ℝ) - (k : ℝ)) / (N : ℝ)) p) := by
  have hN0 : 0 < N := lt_trans hk0 hkN
  have hNmk0 : 0 < N - k := Nat.sub_pos_of_lt hkN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hNmkR : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast hNmk0
  have hNmk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN.le
  have hNmk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by linarith
  have hstN : 0 < Stirling.stirlingSeq N := lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hN0.ne')
  have hstk : 0 < Stirling.stirlingSeq k := lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hk0.ne')
  have hstNmk : 0 < Stirling.stirlingSeq (N - k) :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hNmk0.ne')
  have hch_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN.le
  have hLHS_pos : 0 < (N.choose k : ℝ) * p ^ (N - k) * q ^ k := by positivity
  have hRHS_pos : 0 <
      (Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
        Real.sqrt ((N : ℝ) / (2 * (k : ℝ) * ((N : ℝ) - (k : ℝ)))) *
        Real.exp (-(N : ℝ) * binaryKL (((N : ℝ) - (k : ℝ)) / (N : ℝ)) p) := by positivity
  apply Real.log_injOn_pos hLHS_pos hRHS_pos
  have hch_fact : (N.choose k : ℝ) =
      (N.factorial : ℝ) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hkN.le
    have hR : ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc] at hR
    exact eq_div_of_mul_eq (by positivity) hR
  have hlog_fact : ∀ m : ℕ, 0 < m →
      Real.log (m.factorial : ℝ) =
        Real.log (Stirling.stirlingSeq m) + (1 / 2) * Real.log (2 * (m : ℝ)) +
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) := by
    intro m hm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h := Stirling.log_stirlingSeq_formula m
    rw [Real.log_div hmR.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hlog_lhs : Real.log ((N.choose k : ℝ) * p ^ (N - k) * q ^ k) =
      Real.log (N.factorial : ℝ) - Real.log (k.factorial : ℝ) - Real.log ((N - k).factorial : ℝ) +
        ((N - k : ℕ) : ℝ) * Real.log p + (k : ℝ) * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity),
      hch_fact, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  have hlog_rhs :
      Real.log ((Stirling.stirlingSeq N / (Stirling.stirlingSeq k * Stirling.stirlingSeq (N - k))) *
        Real.sqrt ((N : ℝ) / (2 * (k : ℝ) * ((N : ℝ) - (k : ℝ)))) *
        Real.exp (-(N : ℝ) * binaryKL (((N : ℝ) - (k : ℝ)) / (N : ℝ)) p)) =
      Real.log (Stirling.stirlingSeq N) - Real.log (Stirling.stirlingSeq k) -
        Real.log (Stirling.stirlingSeq (N - k)) +
        (1 / 2) * (Real.log (N : ℝ) - Real.log 2 - Real.log (k : ℝ) - Real.log ((N : ℝ) - (k : ℝ))) -
        (N : ℝ) * binaryKL (((N : ℝ) - (k : ℝ)) / (N : ℝ)) p := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div hstN.ne' (by positivity), Real.log_mul hstk.ne' hstNmk.ne',
      Real.log_sqrt (by positivity), Real.log_div hNR.ne' (by positivity),
      Real.log_mul (by positivity) hNmk_pos.ne', Real.log_mul (by norm_num) hkR.ne',
      Real.log_exp]
    ring
  have hkl_exp : (N : ℝ) * binaryKL (((N : ℝ) - (k : ℝ)) / (N : ℝ)) p =
      ((N : ℝ) - (k : ℝ)) * (Real.log ((N : ℝ) - (k : ℝ)) - Real.log (N : ℝ) - Real.log p) +
        (k : ℝ) * (Real.log (k : ℝ) - Real.log (N : ℝ) - Real.log q) := by
    unfold binaryKL
    have h1ms : 1 - ((N : ℝ) - (k : ℝ)) / (N : ℝ) = (k : ℝ) / (N : ℝ) := by
      field_simp [hNR.ne']; ring
    have h1mp : 1 - p = q := by linarith
    rw [h1ms, h1mp,
      Real.log_div (by positivity) hp.ne', Real.log_div hNmk_pos.ne' hNR.ne',
      Real.log_div (by positivity) hq.ne', Real.log_div hkR.ne' hNR.ne']
    field_simp [hNR.ne']
  rw [hlog_lhs, hlog_rhs, hlog_fact N hN0, hlog_fact k hk0, hlog_fact (N - k) hNmk0,
    hkl_exp, hNmk_cast,
    Real.log_mul (by norm_num) hNR.ne', Real.log_mul (by norm_num) hkR.ne',
    Real.log_mul (by norm_num) hNmk_pos.ne']
  ring

private noncomputable def binomTerm (N : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * ((1 + r) / 2) ^ (N - k) * ((1 - r) / 2) ^ k

private lemma blockProb_factor_form {N k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 2 * k ≤ N) :
    let p := (1 + r) / 2
    let q := (1 - r) / 2
    blockProb N r k =
      (((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1)) *
        (p / r) * (1 - (q / p) ^ (N - 2 * k + 1)) * binomTerm N r k := by
  intro p q
  have hp : 0 < p := by simp only [p]; linarith
  have hq : 0 < q := by simp only [q]; linarith
  rw [blockProb, blockMult_eq11 N k hk, binomTerm]
  have hqp : (q / p) ^ (N - 2 * k + 1) * (p ^ (N - k + 1) * q ^ k) =
      p ^ k * q ^ (N - k + 1) := by
    rw [div_pow]
    have hsplit : p ^ (N - k + 1) = p ^ (N - 2 * k + 1) * p ^ k := by
      rw [← pow_add, show N - 2 * k + 1 + k = N - k + 1 by omega]
    have hqsplit : q ^ (N - 2 * k + 1) * q ^ k = q ^ (N - k + 1) := by
      rw [← pow_add, show N - 2 * k + 1 + k = N - k + 1 by omega]
    have hne : p ^ (N - 2 * k + 1) ≠ 0 := by positivity
    rw [hsplit]
    calc
      q ^ (N - 2 * k + 1) / p ^ (N - 2 * k + 1) * (p ^ (N - 2 * k + 1) * p ^ k * q ^ k)
        = (q ^ (N - 2 * k + 1) / p ^ (N - 2 * k + 1) * p ^ (N - 2 * k + 1)) *
            (p ^ k * q ^ k) := by ring
      _ = q ^ (N - 2 * k + 1) * (p ^ k * q ^ k) := by rw [div_mul_cancel₀ _ hne]
      _ = p ^ k * (q ^ (N - 2 * k + 1) * q ^ k) := by ring
      _ = p ^ k * q ^ (N - k + 1) := by rw [hqsplit]
  have hdiff : p ^ (N - k + 1) * q ^ k - p ^ k * q ^ (N - k + 1) =
      p * (1 - (q / p) ^ (N - 2 * k + 1)) * (p ^ (N - k) * q ^ k) := by
    rw [← hqp]
    have hp1 : p ^ (N - k + 1) = p * p ^ (N - k) := pow_succ' p (N - k)
    rw [hp1]; ring
  change ((N.choose k : ℝ) * ((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1)) *
      (p ^ (N - k + 1) * q ^ k - p ^ k * q ^ (N - k + 1)) / r =
    (((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1)) *
      (p / r) * (1 - (q / p) ^ (N - 2 * k + 1)) * ((N.choose k : ℝ) * p ^ (N - k) * q ^ k)
  rw [hdiff]
  ring

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma binomTerm_ldp_rate {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto
      (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (binomTerm N r (Nat.floor ((1 - x) * (N : ℝ) / 2))))
      atTop (nhds (binaryKL ((1 + x) / 2) ((1 + r) / 2))) := by
  set c : ℝ := (1 - x) / 2
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : c < 1 / 2 := by simp only [c]; linarith
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have hpq : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  let k : ℕ → ℕ := fun N => Nat.floor ((1 - x) * (N : ℝ) / 2)
  have hk_eq : ∀ N, k N = Nat.floor (c * (N : ℝ)) := fun N => by
    dsimp only [k, c]; congr 1; ring
  have hk_ratio : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (nhds c) := by
    simpa only [hk_eq] using tendsto_floor_ratio hc0
  have hk_atTop : Tendsto k atTop atTop := by
    exact (tendsto_floor_atTop hc0).congr (fun N => (hk_eq N).symm)
  have hNmk_atTop : Tendsto (fun N => N - k N) atTop atTop := by
    simpa only [hk_eq] using tendsto_N_sub_floor_atTop hc0.le (by linarith)
  have hNmk_ratio : Tendsto (fun N : ℕ => ((N : ℝ) - (k N : ℝ)) / (N : ℝ)) atTop
      (nhds ((1 + x) / 2)) := by
    have hsub : Tendsto (fun N : ℕ => 1 - (k N : ℝ) / (N : ℝ)) atTop (nhds (1 - c)) :=
      tendsto_const_nhds.sub hk_ratio
    have h1mc : 1 - c = (1 + x) / 2 := by simp only [c]; ring
    rw [h1mc] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hNp]
  have hkl_tendsto :
      Tendsto (fun N : ℕ => binaryKL (((N : ℝ) - (k N : ℝ)) / (N : ℝ)) ((1 + r) / 2))
        atTop (nhds (binaryKL ((1 + x) / 2) ((1 + r) / 2))) := by
    have hcont : ContinuousAt (fun s => binaryKL s ((1 + r) / 2)) ((1 + x) / 2) := by
      unfold binaryKL
      have hs0 : (1 + x) / 2 ≠ 0 := by linarith
      have hs1 : 1 - (1 + x) / 2 ≠ 0 := by linarith
      have ht0 : (1 + r) / 2 ≠ 0 := hp.ne'
      have ht1 : 1 - (1 + r) / 2 ≠ 0 := by linarith
      fun_prop (disch := positivity)
    exact hcont.tendsto.comp hNmk_ratio
  have hst_N : Tendsto (fun N => Real.log (Stirling.stirlingSeq N)) atTop
      (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst_k : Tendsto (fun N => Real.log (Stirling.stirlingSeq (k N))) atTop
      (nhds (Real.log (Real.sqrt Real.pi))) := hst_N.comp hk_atTop
  have hst_Nmk : Tendsto (fun N => Real.log (Stirling.stirlingSeq (N - k N))) atTop
      (nhds (Real.log (Real.sqrt Real.pi))) := hst_N.comp hNmk_atTop
  have hst_div : Tendsto
      (fun N : ℕ => (Real.log (Stirling.stirlingSeq N) - Real.log (Stirling.stirlingSeq (k N)) -
        Real.log (Stirling.stirlingSeq (N - k N))) / (N : ℝ)) atTop (nhds 0) := by
    have hdiff := (hst_N.sub hst_k).sub hst_Nmk
    have h0 := hdiff.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [div_eq_mul_inv] using h0
  have hsqrt_div : Tendsto
      (fun N : ℕ => (1 / (2 * (N : ℝ))) *
        Real.log ((N : ℝ) / (2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ))))) atTop (nhds 0) := by
    have hratio : Tendsto (fun N : ℕ => 2 * ((k N : ℝ) / (N : ℝ)) * (((N : ℝ) - (k N : ℝ)) / (N : ℝ)))
        atTop (nhds (2 * c * ((1 + x) / 2))) :=
      (tendsto_const_nhds.mul hk_ratio).mul hNmk_ratio
    have hlog_ratio : Tendsto
        (fun N : ℕ => Real.log (2 * ((k N : ℝ) / (N : ℝ)) * (((N : ℝ) - (k N : ℝ)) / (N : ℝ))))
        atTop (nhds (Real.log (2 * c * ((1 + x) / 2)))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp hratio
    have hterm1 : Tendsto (fun N : ℕ => -(1 / 2) * (Real.log (N : ℝ) / (N : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_div_self_atTop.const_mul (-(1 / 2 : ℝ))
    have hterm2 : Tendsto
        (fun N : ℕ => -(1 / 2) * (Real.log (2 * ((k N : ℝ) / (N : ℝ)) *
          (((N : ℝ) - (k N : ℝ)) / (N : ℝ))) * (1 / (N : ℝ)))) atTop (nhds 0) := by
      simpa using (hlog_ratio.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (-(1 / 2 : ℝ))
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hk_atTop.eventually_ge_atTop 1, hNmk_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop 2] with N hk1 hNmk1 hN2
    have hk_lt : k N < N := by
      have hk_le : (k N : ℝ) ≤ c * (N : ℝ) := by rw [hk_eq]; exact Nat.floor_le (by positivity)
      have : (k N : ℝ) < (N : ℝ) := by
        have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        nlinarith
      exact_mod_cast this
    have hkR : (0 : ℝ) < (k N : ℝ) := by exact_mod_cast hk1
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNmkR : (0 : ℝ) < (N : ℝ) - (k N : ℝ) := by
      have : (k N : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
      linarith
    have hid : (N : ℝ) / (2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ))) =
        1 / ((N : ℝ) * (2 * ((k N : ℝ) / (N : ℝ)) * (((N : ℝ) - (k N : ℝ)) / (N : ℝ)))) := by
      field_simp [hNR.ne', hkR.ne', hNmkR.ne']
    rw [hid, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul hNR.ne' (by positivity)]
    ring
  have htot := (hkl_tendsto.sub hst_div).sub hsqrt_div
  rw [sub_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hk_atTop.eventually_ge_atTop 1, hNmk_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N hk1 hNmk1 hN2
  have hk_lt : k N < N := by
    have hk_le : (k N : ℝ) ≤ c * (N : ℝ) := by rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact_mod_cast (show (k N : ℝ) < (N : ℝ) by nlinarith)
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hkR : (0 : ℝ) < (k N : ℝ) := by exact_mod_cast hk1
  have hNmkR : (0 : ℝ) < (N : ℝ) - (k N : ℝ) := by
    have : (k N : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
    linarith
  have hstN : 0 < Stirling.stirlingSeq N :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hN0.ne')
  have hstk : 0 < Stirling.stirlingSeq (k N) :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hstNmk : 0 < Stirling.stirlingSeq (N - k N) :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  change binaryKL (((N : ℝ) - (k N : ℝ)) / (N : ℝ)) ((1 + r) / 2) -
      (Real.log (Stirling.stirlingSeq N) - Real.log (Stirling.stirlingSeq (k N)) -
        Real.log (Stirling.stirlingSeq (N - k N))) / (N : ℝ) -
      (1 / (2 * (N : ℝ))) * Real.log ((N : ℝ) / (2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ)))) =
    -(1 / (N : ℝ)) * Real.log (binomTerm N r (k N))
  rw [binomTerm, binomial_stirling_identity hk1 hk_lt hp hq hpq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div hstN.ne' (by positivity), Real.log_mul hstk.ne' hstNmk.ne',
    Real.log_sqrt (by positivity), Real.log_exp]
  field_simp [hNR.ne']
  ring

/-- Sec. 3.3 (Eq. 42 & Eq. 48): **Exact Stirling asymptotic formula for `p(x) = J p_{j=xJ}`**
(with exact prefactor `√(N / (2π (1 - x²))) * x(1 + r) / (r(1 + x))`) and exact exponential
large-deviation rate `-(1/N) log p_{⌊(1-x)N/2⌋} → H((1 + x)/2 ‖ (1 + r)/2)`. -/
theorem stirling_blockProb_eq42 {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let k : ℕ → ℕ := fun N => Nat.floor ((1 - x) * (N : ℝ) / 2)
    let xN : ℕ → ℝ := fun N => ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ)
    Tendsto (fun N : ℕ =>
      ((N : ℝ) / 2 * blockProb N r (k N)) /
        (Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - (xN N) ^ 2))) *
          ((xN N) * (1 + r) / (r * (1 + xN N))) *
          Real.exp (-(N : ℝ) * binaryKL ((1 + xN N) / 2) ((1 + r) / 2))))
      atTop (nhds 1) ∧
    Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (blockProb N r (k N)))
      atTop (nhds (binaryKL ((1 + x) / 2) ((1 + r) / 2))) := by
  intro k xN
  set c : ℝ := (1 - x) / 2
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : c < 1 / 2 := by simp only [c]; linarith
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have hpq : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  have hqp_lt1 : ((1 - r) / 2) / ((1 + r) / 2) < 1 := by
    rw [div_lt_one hp]; linarith
  have hqp_nn : 0 ≤ ((1 - r) / 2) / ((1 + r) / 2) := by positivity
  have hk_eq : ∀ N, k N = Nat.floor (c * (N : ℝ)) := fun N => by
    dsimp only [k, c]; congr 1; ring
  have hk_ratio : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (nhds c) := by
    simpa only [hk_eq] using tendsto_floor_ratio hc0
  have hk_atTop : Tendsto k atTop atTop := by
    exact (tendsto_floor_atTop hc0).congr (fun N => (hk_eq N).symm)
  have hNmk_atTop : Tendsto (fun N => N - k N) atTop atTop := by
    simpa only [hk_eq] using tendsto_N_sub_floor_atTop hc0.le (by linarith)
  have hxN_tendsto : Tendsto xN atTop (nhds x) := by
    have h1 : Tendsto (fun N : ℕ => 1 - 2 * ((k N : ℝ) / (N : ℝ))) atTop (nhds (1 - 2 * c)) :=
      tendsto_const_nhds.sub (hk_ratio.const_mul 2)
    have h1c : 1 - 2 * c = x := by simp only [c]; ring
    rw [h1c] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    dsimp only [xN]; field_simp [hNp]
  have hN2k_atTop : Tendsto (fun N : ℕ => N - 2 * k N + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.ceil (((M : ℝ) + 1) / x), fun N hN => ?_⟩
    have h1 : ((M : ℝ) + 1) / x ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    have h2 : (M : ℝ) + 1 ≤ x * (N : ℝ) := by rwa [div_le_iff₀' hx0] at h1
    have hfl : (k N : ℝ) ≤ (1 - x) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * k N ≤ N := by
      exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by linarith)
    have hcast : ((N - 2 * k N + 1 : ℕ) : ℝ) = (N : ℝ) - 2 * (k N : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact_mod_cast (show (M : ℝ) ≤ ((N - 2 * k N + 1 : ℕ) : ℝ) by rw [hcast]; linarith)
  have hfac1 : Tendsto
      (fun N : ℕ => (Stirling.stirlingSeq N /
        (Stirling.stirlingSeq (k N) * Stirling.stirlingSeq (N - k N))) * Real.sqrt Real.pi)
      atTop (nhds 1) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
    have h2 := h1.comp hk_atTop
    have h3 := h1.comp hNmk_atTop
    have hlim := (h1.div (h2.mul h3) (by positivity)).mul_const (Real.sqrt Real.pi)
    have heq : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt Real.pi = 1 := by
      have hne : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hne]
    rwa [heq] at hlim
  have hfac2 : Tendsto
      (fun N : ℕ => (((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1)) *
        ((1 + xN N) / (2 * xN N))) atTop (nhds 1) := by
    have hnum : Tendsto (fun N : ℕ => xN N + 1 / (N : ℝ)) atTop (nhds x) := by
      simpa using hxN_tendsto.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hden : Tendsto (fun N : ℕ => (1 + xN N) / 2 + 1 / (N : ℝ)) atTop (nhds ((1 + x) / 2)) := by
      simpa using ((tendsto_const_nhds.add hxN_tendsto).div_const 2).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq1 : Tendsto (fun N : ℕ => (xN N + 1 / (N : ℝ)) / ((1 + xN N) / 2 + 1 / (N : ℝ)))
        atTop (nhds (x / ((1 + x) / 2))) := hnum.div hden (by positivity)
    have hq2 : Tendsto (fun N : ℕ => (1 + xN N) / (2 * xN N)) atTop
        (nhds ((1 + x) / (2 * x))) :=
      (tendsto_const_nhds.add hxN_tendsto).div (hxN_tendsto.const_mul 2) (by positivity)
    have hprod := hq1.mul hq2
    have hval : x / ((1 + x) / 2) * ((1 + x) / (2 * x)) = 1 := by
      field_simp [hx0.ne', (show (1 + x : ℝ) ≠ 0 by linarith)]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hxN_tendsto.eventually (Ioo_mem_nhds hx0 hx1)] with N hN hxN_mem
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h2k : (2 * (k N : ℝ)) < (N : ℝ) := by
      have : 0 < ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ) := hxN_mem.1
      rw [lt_div_iff₀ hNp, zero_mul] at this; linarith
    have hden1 : (N : ℝ) - (k N : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (k N)]
    have hden2 : (1 + ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ)) / 2 + 1 / (N : ℝ) ≠ 0 := by
      have : (1 + ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ)) / 2 + 1 / (N : ℝ) =
          ((N : ℝ) - (k N : ℝ) + 1) / (N : ℝ) := by field_simp [hNp.ne']; ring
      rw [this]; positivity
    dsimp only [xN]
    congr 1
    field_simp [hNp.ne', hden1, hden2]
    ring
  have hfac3 : Tendsto
      (fun N : ℕ => 1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1))
      atTop (nhds 1) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hqp_nn hqp_lt1).comp hN2k_atTop
    simpa using tendsto_const_nhds.sub hpow
  have hratio_eq : ∀ᶠ (N : ℕ) in atTop,
      ((N : ℝ) / 2 * blockProb N r (k N)) /
        (Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - (xN N) ^ 2))) *
          ((xN N) * (1 + r) / (r * (1 + xN N))) *
          Real.exp (-(N : ℝ) * binaryKL ((1 + xN N) / 2) ((1 + r) / 2))) =
      ((Stirling.stirlingSeq N /
        (Stirling.stirlingSeq (k N) * Stirling.stirlingSeq (N - k N))) * Real.sqrt Real.pi) *
      ((((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1)) *
        ((1 + xN N) / (2 * xN N))) *
      (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1)) := by
    filter_upwards [hk_atTop.eventually_ge_atTop 1, hNmk_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop 2, hxN_tendsto.eventually (Ioo_mem_nhds hx0 hx1)] with N hk1 hNmk1 hN2 hxN_mem
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hkR : (0 : ℝ) < (k N : ℝ) := by exact_mod_cast hk1
    have hxN0 : 0 < xN N := hxN_mem.1
    have hxN1 : xN N < 1 := hxN_mem.2
    have h2k_le : 2 * k N ≤ N := by
      have : (0 : ℝ) < ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ) := hxN0
      rw [lt_div_iff₀ hNR, zero_mul] at this
      exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by linarith)
    have hk_lt : k N < N := by omega
    have hNmkR : (0 : ℝ) < (N : ℝ) - (k N : ℝ) := by
      have : (k N : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
      linarith
    have h1pxN : ((N : ℝ) - (k N : ℝ)) / (N : ℝ) = (1 + xN N) / 2 := by
      dsimp only [xN]; field_simp [hNR.ne']; ring
    have h1mxN2 : 0 < 1 - (xN N) ^ 2 := by nlinarith
    have hsqrt_rel :
        ((N : ℝ) / 2) * Real.sqrt ((N : ℝ) / (2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ)))) /
          Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - (xN N) ^ 2))) = Real.sqrt Real.pi := by
      have hprod_k : 2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ)) =
          (N : ℝ) ^ 2 * (1 - (xN N) ^ 2) / 2 := by
        dsimp only [xN]; field_simp [hNR.ne']; ring
      have hsq : ((N : ℝ) / 2) * Real.sqrt ((N : ℝ) / (2 * (k N : ℝ) * ((N : ℝ) - (k N : ℝ)))) =
          Real.sqrt ((N : ℝ) / (2 * (1 - (xN N) ^ 2))) := by
        rw [← Real.sqrt_sq (show 0 ≤ (N : ℝ) / 2 by positivity),
          ← Real.sqrt_mul (by positivity), hprod_k]
        congr 1; field_simp [hNR.ne', h1mxN2.ne']
      rw [hsq, ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hNR.ne', h1mxN2.ne', Real.pi_pos.ne']
    rw [blockProb_factor_form hr0 hr1 h2k_le, binomTerm,
      binomial_stirling_identity hk1 hk_lt hp hq hpq, h1pxN]
    have hexp_ne : Real.exp (-(N : ℝ) * binaryKL ((1 + xN N) / 2) ((1 + r) / 2)) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hsq_ne : Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - (xN N) ^ 2))) ≠ 0 := by positivity
    have h1px_ne : 1 + xN N ≠ 0 := by linarith
    have h1pr_ne : 1 + r ≠ 0 := by linarith
    rw [← hsqrt_rel]
    field_simp [hexp_ne, hsq_ne, h1px_ne, h1pr_ne, hxN0.ne', hr0.ne']
  constructor
  · have hprod := (hfac1.mul hfac2).mul hfac3
    rw [one_mul, one_mul] at hprod
    exact hprod.congr' (hratio_eq.mono fun _ h => h.symm)
  · have hbt := binomTerm_ldp_rate hr0 hr1 hx0 hx1
    have hpref_tendsto : Tendsto
        (fun N : ℕ =>
          (((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1)) *
            (((1 + r) / 2) / r) *
            (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1)))
        atTop (nhds ((2 * x / (1 + x)) * (((1 + r) / 2) / r) * 1)) := by
      have hnum : Tendsto (fun N : ℕ => xN N + 1 / (N : ℝ)) atTop (nhds x) := by
        simpa using hxN_tendsto.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hden : Tendsto (fun N : ℕ => (1 + xN N) / 2 + 1 / (N : ℝ)) atTop (nhds ((1 + x) / 2)) := by
        simpa using ((tendsto_const_nhds.add hxN_tendsto).div_const 2).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hq1 : Tendsto (fun N : ℕ => ((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1))
          atTop (nhds (2 * x / (1 + x))) := by
        have h := hnum.div hden (by positivity)
        have hval : x / ((1 + x) / 2) = 2 * x / (1 + x) := by field_simp
        rw [hval] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hnum_eq : xN N + 1 / (N : ℝ) = ((N : ℝ) - 2 * (k N : ℝ) + 1) / (N : ℝ) := by
          dsimp only [xN]; field_simp [hNp.ne']
        have hden_eq : (1 + xN N) / 2 + 1 / (N : ℝ) = ((N : ℝ) - (k N : ℝ) + 1) / (N : ℝ) := by
          dsimp only [xN]; field_simp [hNp.ne']; ring
        simp only [Pi.div_apply]
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hNp.ne']
      exact (hq1.mul tendsto_const_nhds).mul hfac3
    have hpref_pos : 0 < (2 * x / (1 + x)) * (((1 + r) / 2) / r) * 1 := by positivity
    have hlog_pref_div : Tendsto
        (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (
          (((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1)) *
            (((1 + r) / 2) / r) *
            (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1))))
        atTop (nhds 0) := by
      have hlog := (Real.continuousAt_log hpref_pos.ne').tendsto.comp hpref_tendsto
      have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul hlog
      simpa using h0
    have hcomb := hlog_pref_div.add hbt
    rw [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hxN_tendsto.eventually (Ioo_mem_nhds hx0 hx1)] with N hN2 hxN_mem
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h2k_le : 2 * k N ≤ N := by
      have : (0 : ℝ) < ((N : ℝ) - 2 * (k N : ℝ)) / (N : ℝ) := hxN_mem.1
      rw [lt_div_iff₀ hNR, zero_mul] at this
      exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by linarith)
    rw [blockProb_factor_form hr0 hr1 h2k_le]
    have hbt_pos : 0 < binomTerm N r (k N) := by
      rw [binomTerm]
      have hch : (0 : ℝ) < (N.choose (k N) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      positivity
    have hpref_posN : 0 < (((N : ℝ) - 2 * (k N : ℝ) + 1) / ((N : ℝ) - (k N : ℝ) + 1)) *
        (((1 + r) / 2) / r) * (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1)) := by
      have h1 : (0 : ℝ) < (N : ℝ) - 2 * (k N : ℝ) + 1 := by
        have : (2 * k N : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2k_le
        linarith
      have h2 : (0 : ℝ) < (N : ℝ) - (k N : ℝ) + 1 := by
        have : (k N : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k N ≤ N by omega)
        linarith
      have h3 : 0 < 1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1) := by
        have : (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k N + 1) < 1 :=
          pow_lt_one₀ hqp_nn hqp_lt1 (Nat.succ_ne_zero _)
        linarith
      positivity
    rw [Real.log_mul hpref_posN.ne' hbt_pos.ne']
    ring

private lemma binomTerm_mono_left {N j : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hj : j < N) (hcond : ((j : ℝ) + 1) * ((1 + r) / 2) ≤ ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2)) :
    binomTerm N r j ≤ binomTerm N r (j + 1) := by
  have hrec : (N.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (N.choose j : ℝ) * ((N : ℝ) - (j : ℝ)) := by
    have h := Nat.choose_succ_right_eq N j
    have hR : ((N.choose j * (N - j) : ℕ) : ℝ) = ((N.choose (j + 1) * (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hR
    exact hR.symm
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsub : N - j = (N - (j + 1)) + 1 := by omega
  have hmul : binomTerm N r (j + 1) * ((j : ℝ) + 1) - binomTerm N r j * ((j : ℝ) + 1) =
      (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
        (((N : ℝ) - (j : ℝ)) * ((1 - r) / 2) - ((j : ℝ) + 1) * ((1 + r) / 2)) := by
    simp only [binomTerm]
    rw [hsub, pow_succ ((1 + r) / 2) (N - (j + 1)), pow_succ ((1 - r) / 2) j]
    calc
      (N.choose (j + 1) : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * (((1 - r) / 2) ^ j * ((1 - r) / 2)) *
          ((j : ℝ) + 1) -
        (N.choose j : ℝ) * (((1 + r) / 2) ^ (N - (j + 1)) * ((1 + r) / 2)) * ((1 - r) / 2) ^ j *
          ((j : ℝ) + 1)
        = ((N.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * ((1 + r) / 2) ^ (N - (j + 1)) *
            ((1 - r) / 2) ^ j * ((1 - r) / 2) -
          (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
            (((j : ℝ) + 1) * ((1 + r) / 2)) := by ring
      _ = ((N.choose j : ℝ) * ((N : ℝ) - (j : ℝ))) * ((1 + r) / 2) ^ (N - (j + 1)) *
            ((1 - r) / 2) ^ j * ((1 - r) / 2) -
          (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
            (((j : ℝ) + 1) * ((1 + r) / 2)) := by rw [hrec]
      _ = _ := by ring
  have hnn : 0 ≤ (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
      (((N : ℝ) - (j : ℝ)) * ((1 - r) / 2) - ((j : ℝ) + 1) * ((1 + r) / 2)) := by
    have hch : (0 : ℝ) ≤ (N.choose j : ℝ) := Nat.cast_nonneg _
    have hdiff : 0 ≤ ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2) - ((j : ℝ) + 1) * ((1 + r) / 2) := by
      linarith
    positivity
  nlinarith

private lemma binomTerm_anti_right {N j : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hj : j < N) (hcond : ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2) ≤ ((j : ℝ) + 1) * ((1 + r) / 2)) :
    binomTerm N r (j + 1) ≤ binomTerm N r j := by
  have hrec : (N.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (N.choose j : ℝ) * ((N : ℝ) - (j : ℝ)) := by
    have h := Nat.choose_succ_right_eq N j
    have hR : ((N.choose j * (N - j) : ℕ) : ℝ) = ((N.choose (j + 1) * (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hR
    exact hR.symm
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsub : N - j = (N - (j + 1)) + 1 := by omega
  have hmul : binomTerm N r j * ((j : ℝ) + 1) - binomTerm N r (j + 1) * ((j : ℝ) + 1) =
      (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
        (((j : ℝ) + 1) * ((1 + r) / 2) - ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2)) := by
    simp only [binomTerm]
    rw [hsub, pow_succ ((1 + r) / 2) (N - (j + 1)), pow_succ ((1 - r) / 2) j]
    calc
      (N.choose j : ℝ) * (((1 + r) / 2) ^ (N - (j + 1)) * ((1 + r) / 2)) * ((1 - r) / 2) ^ j *
          ((j : ℝ) + 1) -
        (N.choose (j + 1) : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * (((1 - r) / 2) ^ j * ((1 - r) / 2)) *
          ((j : ℝ) + 1)
        = (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
            (((j : ℝ) + 1) * ((1 + r) / 2)) -
          ((N.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * ((1 + r) / 2) ^ (N - (j + 1)) *
            ((1 - r) / 2) ^ j * ((1 - r) / 2) := by ring
      _ = (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
            (((j : ℝ) + 1) * ((1 + r) / 2)) -
          ((N.choose j : ℝ) * ((N : ℝ) - (j : ℝ))) * ((1 + r) / 2) ^ (N - (j + 1)) *
            ((1 - r) / 2) ^ j * ((1 - r) / 2) := by rw [hrec]
      _ = _ := by ring
  have hnn : 0 ≤ (N.choose j : ℝ) * ((1 + r) / 2) ^ (N - (j + 1)) * ((1 - r) / 2) ^ j *
      (((j : ℝ) + 1) * ((1 + r) / 2) - ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2)) := by
    have hch : (0 : ℝ) ≤ (N.choose j : ℝ) := Nat.cast_nonneg _
    have hdiff : 0 ≤ ((j : ℝ) + 1) * ((1 + r) / 2) - ((N : ℝ) - (j : ℝ)) * ((1 - r) / 2) := by
      linarith
    positivity
  nlinarith

private lemma blockProb_le_pref_mul_binomTerm {N k : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hk : 2 * k ≤ N) :
    blockProb N r k ≤ (((1 + r) / 2) / r) * binomTerm N r k := by
  rw [blockProb_factor_form hr0 hr1 hk]
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  have hratio_le : ((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1) ≤ 1 := by
    have hden : (0 : ℝ) < (N : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
      linarith
    rw [div_le_one hden]; linarith
  have hratio_nn : 0 ≤ ((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1) := by
    have hnum : (0 : ℝ) ≤ (N : ℝ) - 2 * (k : ℝ) + 1 := by
      have : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      linarith
    have hden : (0 : ℝ) < (N : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
      linarith
    positivity
  have h1m_le : 1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1) ≤ 1 := by
    have : 0 ≤ (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1) := by positivity
    linarith
  have h1m_nn : 0 ≤ 1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1) := by
    have hlt : ((1 - r) / 2) / ((1 + r) / 2) < 1 := by rw [div_lt_one hp]; linarith
    have : (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) hlt.le
    linarith
  have hbt_nn : 0 ≤ binomTerm N r k := by
    rw [binomTerm]; positivity
  have hpr_nn : 0 ≤ ((1 + r) / 2) / r := by positivity
  have h1 : (((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1)) * (((1 + r) / 2) / r) *
      (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1)) ≤ ((1 + r) / 2) / r := by
    calc
      (((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1)) * (((1 + r) / 2) / r) *
          (1 - (((1 - r) / 2) / ((1 + r) / 2)) ^ (N - 2 * k + 1))
        ≤ 1 * (((1 + r) / 2) / r) * 1 := by
          gcongr
      _ = ((1 + r) / 2) / r := by ring
  exact mul_le_mul_of_nonneg_right h1 hbt_nn

private lemma left_tail_sum_le {N kStar : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : (kStar : ℝ) ≤ ((1 - r) / 2) * (N : ℝ)) :
    ∑ j ∈ Finset.range (kStar + 1), blockProb N r j ≤
      ((kStar : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r kStar := by
  have hk2 : 2 * kStar ≤ N := by
    have : (2 * kStar : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hmono : ∀ j ≤ kStar, binomTerm N r j ≤ binomTerm N r kStar := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    subst hd
    have hstep_all : ∀ t ≤ d, binomTerm N r j ≤ binomTerm N r (j + t) := by
      intro t ht
      induction t with
      | zero => exact le_refl _
      | succ t ih =>
        have hstep : binomTerm N r (j + t) ≤ binomTerm N r (j + t + 1) := by
          apply binomTerm_mono_left hr0 hr1 (by omega)
          have hjle : ((j + t + 1 : ℕ) : ℝ) ≤ ((j + d : ℕ) : ℝ) := by
            exact_mod_cast (show j + t + 1 ≤ j + d by omega)
          have hjle' : ((j + t : ℕ) : ℝ) + 1 ≤ ((1 - r) / 2) * (N : ℝ) := by
            push_cast at hjle hk ⊢; linarith
          nlinarith
        exact le_trans (ih (by omega)) hstep
    exact hstep_all d (le_refl d)
  have hterm : ∀ j ∈ Finset.range (kStar + 1),
      blockProb N r j ≤ (((1 + r) / 2) / r) * binomTerm N r kStar := by
    intro j hj
    have hjle : j ≤ kStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      blockProb N r j ≤ (((1 + r) / 2) / r) * binomTerm N r j :=
        blockProb_le_pref_mul_binomTerm hr0 hr1 (by omega)
      _ ≤ (((1 + r) / 2) / r) * binomTerm N r kStar :=
        mul_le_mul_of_nonneg_left (hmono j hjle) (by positivity)
  calc
    ∑ j ∈ Finset.range (kStar + 1), blockProb N r j
      ≤ ∑ _j ∈ Finset.range (kStar + 1), (((1 + r) / 2) / r) * binomTerm N r kStar :=
        Finset.sum_le_sum hterm
    _ = ((kStar : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r kStar := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma right_tail_sum_le {N kLo : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hkLo : ((1 - r) / 2) * ((N : ℝ) + 1) ≤ (kLo : ℝ)) (_hk_le : kLo ≤ N / 2) :
    ∑ j ∈ Finset.Ico kLo (N / 2 + 1), blockProb N r j ≤
      ((N : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r kLo := by
  have hanti : ∀ j, kLo ≤ j → j ≤ N / 2 → binomTerm N r j ≤ binomTerm N r kLo := by
    intro j hge hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    subst hd
    have hstep_all : ∀ t ≤ d, binomTerm N r (kLo + t) ≤ binomTerm N r kLo := by
      intro t ht
      induction t with
      | zero => exact le_refl _
      | succ t ih =>
        have hstep : binomTerm N r (kLo + t + 1) ≤ binomTerm N r (kLo + t) := by
          apply binomTerm_anti_right hr0 hr1 (by omega)
          have hge' : (kLo : ℝ) ≤ ((kLo + t : ℕ) : ℝ) := by
            exact_mod_cast (show kLo ≤ kLo + t by omega)
          nlinarith
        exact le_trans hstep (ih (by omega))
    exact hstep_all d (le_refl d)
  have hterm : ∀ j ∈ Finset.Ico kLo (N / 2 + 1),
      blockProb N r j ≤ (((1 + r) / 2) / r) * binomTerm N r kLo := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp hj'.2
    calc
      blockProb N r j ≤ (((1 + r) / 2) / r) * binomTerm N r j :=
        blockProb_le_pref_mul_binomTerm hr0 hr1 (by omega)
      _ ≤ (((1 + r) / 2) / r) * binomTerm N r kLo :=
        mul_le_mul_of_nonneg_left (hanti j hj'.1 hjle) (by positivity)
  have hbt_nn : 0 ≤ (((1 + r) / 2) / r) * binomTerm N r kLo := by
    rw [binomTerm]; positivity
  have hcard : ((Finset.Ico kLo (N / 2 + 1)).card : ℝ) ≤ (N : ℝ) + 1 := by
    have : (Finset.Ico kLo (N / 2 + 1)).card ≤ N + 1 := by simp; omega
    exact_mod_cast this
  calc
    ∑ j ∈ Finset.Ico kLo (N / 2 + 1), blockProb N r j
      ≤ ∑ _j ∈ Finset.Ico kLo (N / 2 + 1), (((1 + r) / 2) / r) * binomTerm N r kLo :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico kLo (N / 2 + 1)).card : ℝ) * ((((1 + r) / 2) / r) * binomTerm N r kLo) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * ((((1 + r) / 2) / r) * binomTerm N r kLo) :=
        mul_le_mul_of_nonneg_right hcard hbt_nn
    _ = ((N : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r kLo := by ring

/-- Sec. 3.3 (Eq. 48): **Exact large-deviation exponential rate of the discrete tail acceptance
probability `Q̄_N = ∑_{j ≥ j*} p_j`**. For every `0 < r < x* < 1`,
`-(1 / N) log Q̄_N → H((1 + x*)/2 ‖ (1 + r)/2)` as `N → ∞`. -/
theorem tail_acceptance_ldp_eq48 {r xstar : ℝ} (hr0 : 0 < r) (hrx : r < xstar) (hx1 : xstar < 1) :
    let k : ℕ → ℕ := fun N => Nat.floor ((1 - xstar) * (N : ℝ) / 2)
    let Qbar : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (k N + 1), blockProb N r j
    Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (Qbar N))
      atTop (nhds (binaryKL ((1 + xstar) / 2) ((1 + r) / 2))) := by
  intro k Qbar
  have hr1 : r < 1 := lt_trans hrx hx1
  have hx0 : 0 < xstar := lt_trans hr0 hrx
  have hsingle := (stirling_blockProb_eq42 hr0 hr1 hx0 hx1).2
  have hbt := binomTerm_ldp_rate hr0 hr1 hx0 hx1
  have hlog_poly : Tendsto
      (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (((k N : ℝ) + 1) * (((1 + r) / 2) / r)))
      atTop (nhds 0) := by
    have hC : 0 < ((1 + r) / 2) / r := by positivity
    have hupper : Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (((1 + r) / 2) / r)) atTop (nhds 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul
        (tendsto_const_nhds (x := Real.log (((1 + r) / 2) / r)))
    have hlower : Tendsto
        (fun N : ℕ => -(1 / (N : ℝ)) * (Real.log ((N : ℝ) + 1) + Real.log (((1 + r) / 2) / r)))
        atTop (nhds 0) := by
      have hlogN1 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_log_div_self_atTop.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          have h : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) := tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [add_zero] at h
          refine h.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          push_cast; field_simp [hNp]
        have h3 := h1.mul h2
        rw [zero_mul] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hN1]
      have hcomb := hlogN1.neg.add hupper
      rw [neg_zero, zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hk_leN : (k N : ℝ) ≤ (N : ℝ) := by
        have h1 : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        nlinarith
      have hlog_le : Real.log (((k N : ℝ) + 1) * (((1 + r) / 2) / r)) ≤
          Real.log ((N : ℝ) + 1) + Real.log (((1 + r) / 2) / r) := by
        rw [Real.log_mul (by positivity) hC.ne']
        gcongr
      nlinarith [show 0 < 1 / (N : ℝ) by positivity]
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hlog_ge : Real.log (((1 + r) / 2) / r) ≤
          Real.log (((k N : ℝ) + 1) * (((1 + r) / 2) / r)) := by
        apply Real.log_le_log hC
        have : (1 : ℝ) ≤ (k N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k N)]
        nlinarith
      nlinarith [show 0 < 1 / (N : ℝ) by positivity]
  have hlow := hlog_poly.add hbt
  rw [zero_add] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hsingle ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hk_le : (k N : ℝ) ≤ ((1 - r) / 2) * (N : ℝ) := by
      have h1mx : 0 ≤ 1 - xstar := by linarith
      have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      nlinarith
    have hk2 : 2 * k N ≤ N := by
      have : (2 * k N : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast this
    have hQpos : 0 < Qbar N := by
      dsimp only [Qbar]
      exact Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    have hQle := left_tail_sum_le hr0 hr1 hk_le
    have hbt_pos : 0 < binomTerm N r (k N) := by
      rw [binomTerm]
      have hch : (0 : ℝ) < (N.choose (k N) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hp : 0 < (1 + r) / 2 := by linarith
      have hq : 0 < (1 - r) / 2 := by linarith
      positivity
    have hlog := Real.log_le_log hQpos hQle
    rw [Real.log_mul (by positivity) hbt_pos.ne'] at hlog
    have hinv : 0 < 1 / (N : ℝ) := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hk2 : 2 * k N ≤ N := by
      have h1mx : 0 ≤ 1 - xstar := by linarith
      have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      have : (2 * k N : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast this
    have hp_pos : 0 < blockProb N r (k N) := blockProb_pos N (k N) hr0 hr1 hk2
    have hp_le : blockProb N r (k N) ≤ Qbar N := by
      dsimp only [Qbar]
      exact Finset.single_le_sum (f := fun j => blockProb N r j)
        (fun j hj => (blockProb_pos N j hr0 hr1 (by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)).le)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hlog := Real.log_le_log hp_pos hp_le
    have hinv : 0 < 1 / (N : ℝ) := by positivity
    nlinarith

private lemma exp_rate_beats_linear {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_pos : ∀ᶠ N in atTop, 0 < f N)
    (hldp : Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (f N)) atTop (nhds c)) :
    Tendsto (fun N : ℕ => (N : ℝ) * f N) atTop (nhds 0) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (Real.exp (-(c / 2))) ^ N) atTop (nhds 0) := by
    have hbase : 1 < Real.exp (c / 2) := Real.one_lt_exp_iff.mpr hc2
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
    refine h.congr (fun N => ?_)
    rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hf_pos] with N hpos
    exact mul_nonneg (Nat.cast_nonneg N) hpos.le
  · filter_upwards [hf_pos, hldp.eventually (Ioi_mem_nhds (show c / 2 < c by linarith)),
      eventually_ge_atTop 1] with N hpos hgt hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlog : Real.log (f N) ≤ -(c / 2) * (N : ℝ) := by
      have : c / 2 < -(1 / (N : ℝ)) * Real.log (f N) := hgt
      have hmul := mul_lt_mul_of_pos_left this hNR
      have hsimp : (N : ℝ) * (-(1 / (N : ℝ)) * Real.log (f N)) = -Real.log (f N) := by
        field_simp [hNR.ne']
      rw [hsimp] at hmul
      linarith
    have hfle : f N ≤ (Real.exp (-(c / 2))) ^ N := by
      rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hfle hNR.le

private lemma single_block_deficit_limit {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (nhds c)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - (1 + blockDelta (M N) (Rparam r)) / 2))
      atTop (nhds ((r + 1) / (2 * c * r))) := by
  have hR : 1 < Rparam r := Rparam_gt_one hr0 hr1
  have hM_atTop : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hM.eventually (Ioi_mem_nhds (show c / 2 < c by linarith)))
    refine ⟨max N0 (max 1 (Nat.ceil ((K : ℝ) / (c / 2)))), fun N hN => ?_⟩
    have hN_ge0 : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge1 : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_geK : Nat.ceil ((K : ℝ) / (c / 2)) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    have hratio : c / 2 < (M N : ℝ) / (N : ℝ) := hN0 N hN_ge0
    have hMN : (c / 2) * (N : ℝ) < (M N : ℝ) := (lt_div_iff₀ hNp).mp hratio
    have hK : (K : ℝ) ≤ (c / 2) * (N : ℝ) := by
      have h1 : (K : ℝ) / (c / 2) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN_geK)
      rwa [div_le_iff₀' (by linarith : 0 < c / 2)] at h1
    exact_mod_cast (show (K : ℝ) ≤ (M N : ℝ) by linarith)
  have hNM : Tendsto (fun N : ℕ => (N : ℝ) / ((M N : ℝ) + 2)) atTop (nhds (1 / c)) := by
    have hden : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ) + 2 / (N : ℝ)) atTop (nhds c) := by
      have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      have h := hM.add h2
      rw [mul_zero, add_zero] at h
      exact h.congr (fun N => by ring)
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((M N : ℝ) / (N : ℝ) + 2 / (N : ℝ))) atTop (nhds (1 / c)) := tendsto_const_nhds.div hden hc.ne'
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hNp]
  have hexp_term : Tendsto (fun N : ℕ => ((M N : ℝ) + 1) / ((Rparam r) ^ (M N + 1) - 1))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) / (Rparam r) ^ n) atTop (nhds 0) := by
      simpa [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hR
    have hcomp : Tendsto (fun N : ℕ => ((M N + 1 : ℕ) : ℝ) / (Rparam r) ^ (M N + 1)) atTop (nhds 0) :=
      hpow.comp ((tendsto_add_atTop_nat 1).comp hM_atTop)
    have hinvR : Tendsto (fun N : ℕ => 1 / (1 - ((Rparam r) ^ (M N + 1))⁻¹)) atTop (nhds 1) := by
      have hzero : Tendsto (fun N : ℕ => ((Rparam r)⁻¹) ^ (M N + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)).comp
          ((tendsto_add_atTop_nat 1).comp hM_atTop)
      have hden : Tendsto (fun N : ℕ => (1 : ℝ) - ((Rparam r)⁻¹) ^ (M N + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hzero
      rw [sub_zero] at hden
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (1 - ((Rparam r)⁻¹) ^ (M N + 1))) atTop (nhds (1 / 1)) :=
        tendsto_const_nhds.div hden one_ne_zero
      rw [div_one] at h1
      refine h1.congr (fun N => ?_)
      rw [inv_pow]
    have hprod := hcomp.mul hinvR
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have hRp : 0 < (Rparam r) ^ (M N + 1) := pow_pos (lt_trans zero_lt_one hR) _
    have hR1 : 1 < (Rparam r) ^ (M N + 1) := one_lt_pow₀ hR (Nat.succ_ne_zero _)
    have hden1 : (Rparam r) ^ (M N + 1) - 1 ≠ 0 := by linarith
    have hden2 : 1 - ((Rparam r) ^ (M N + 1))⁻¹ ≠ 0 := by
      have : ((Rparam r) ^ (M N + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
      linarith
    push_cast
    field_simp [hRp.ne', hden1, hden2]
  have hRratio : Rparam r / (Rparam r - 1) = (r + 1) / (2 * r) := by
    rw [Rparam]
    have h1mr : 1 - r ≠ 0 := by linarith
    have hsub : (1 + r) / (1 - r) - 1 ≠ 0 := by
      have := Rparam_gt_one hr0 hr1; rw [Rparam] at this; linarith
    field_simp [h1mr, hr0.ne', hsub]
    ring
  have hsub_lim : Tendsto (fun N : ℕ => Rparam r / (Rparam r - 1) - ((M N : ℝ) + 1) / ((Rparam r) ^ (M N + 1) - 1)) atTop (nhds (Rparam r / (Rparam r - 1) - 0)) := tendsto_const_nhds.sub hexp_term
  have hlim := hNM.mul hsub_lim
  have hval : (1 / c) * (Rparam r / (Rparam r - 1) - 0) = (r + 1) / (2 * c * r) := by
    rw [sub_zero, hRratio]; ring
  rw [hval] at hlim
  refine hlim.congr (fun N => ?_)
  have hdef : 1 - (1 + blockDelta (M N) (Rparam r)) / 2 = (1 - blockDelta (M N) (Rparam r)) / 2 := by
    ring
  rw [hdef, one_sub_blockDelta_eq (M N) hR]
  ring

/-- Sec. 3.3 (Eq. 50): **Maximum asymptotic fidelity `F_max = 1 - (r + 1) / (2 N r) + o(1/N)`**
for `Q ≥ Q_crit` (retaining only the maximal-angular-momentum block `j = J`). -/
theorem fmax_asymptotic_eq50 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - (1 + blockDelta N (Rparam r)) / 2))
      atTop (nhds ((r + 1) / (2 * r))) := by
  have hM : Tendsto (fun N : ℕ => (N : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (div_self (by exact_mod_cast (show N ≠ 0 by omega) : (N : ℝ) ≠ 0)).symm
  simpa using single_block_deficit_limit hr0 hr1 one_pos hM

/-- Discrete conditional fidelity when accepting all blocks `j ≥ j*` (equivalently `k ≤ k*`)
with total acceptance probability `Q̄ = ∑_{k=0}^{k*} p_k` (Eqs. 29–30). -/
noncomputable def condFidelityThreshold (N : ℕ) (r : ℝ) (kStar : ℕ) : ℝ :=
  (1 / 2) * (1 +
    (∑ k ∈ Finset.range (kStar + 1), blockProb N r k * blockDelta (N - 2 * k) (Rparam r)) /
      (∑ k ∈ Finset.range (kStar + 1), blockProb N r k))

/-- Discrete no-abstention optimal fidelity `F(Q = 0) = (1/2)(1 + ∑_{k=0}^{N/2} p_k Δ_{N/2 - k})`
of Eq. (16). -/
noncomputable def detFidelityDiscrete (N : ℕ) (r : ℝ) : ℝ :=
  (1 / 2) * (1 +
    ∑ k ∈ Finset.range (N / 2 + 1), blockProb N r k * blockDelta (N - 2 * k) (Rparam r))

/-- Sec. 3.3 (Eq. 49): **Asymptotic optimal fidelity with abstention threshold `x* ∈ (r, 1)`**:
`N * (1 - F_N(x*)) → (r + 1) / (2 x* r)` directly from the finite-`N` discrete conditional fidelity
of Eqs. (13), (17)–(18), and (29)–(30). -/
theorem threshold_fidelity_asymptotic_eq49 {r xstar : ℝ}
    (hr0 : 0 < r) (hrx : r < xstar) (hx1 : xstar < 1) :
    let k : ℕ → ℕ := fun N => Nat.floor ((1 - xstar) * (N : ℝ) / 2)
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - condFidelityThreshold N r (k N)))
      atTop (nhds ((r + 1) / (2 * xstar * r))) := by
  intro k
  have hr1 : r < 1 := lt_trans hrx hx1
  have hx0 : 0 < xstar := lt_trans hr0 hrx
  have hR : 1 < Rparam r := Rparam_gt_one hr0 hr1
  have hMk_ratio : Tendsto (fun N : ℕ => ((N - 2 * k N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds xstar) := by
    have hk_eq : ∀ N, k N = Nat.floor (((1 - xstar) / 2) * (N : ℝ)) := fun N => by
      dsimp only [k]; congr 1; ring
    have hfl := tendsto_floor_ratio (show 0 < (1 - xstar) / 2 by linarith)
    have hsub : Tendsto (fun N : ℕ => 1 - 2 * ((k N : ℝ) / (N : ℝ))) atTop (nhds xstar) := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) - 2 * _) atTop (nhds (1 - 2 * _)) := tendsto_const_nhds.sub (hfl.const_mul 2)
      have heq : 1 - 2 * ((1 - xstar) / 2) = xstar := by ring
      rw [heq] at h
      simpa only [hk_eq] using h
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h2k : 2 * k N ≤ N := by
      have hfl_le : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hNR.ne']
  have hupper_lim := single_block_deficit_limit hr0 hr1 hx0 hMk_ratio
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_pos : 0 < (r + 1) / (2 * xstar * r) := by positivity
  -- Choose `x'` slightly above `xstar` in `(xstar, 1)` so `(r+1)/(2 x' r) > (r+1)/(2 xstar r) - ε/2`
  have hx'_exists : ∃ x' : ℝ, xstar < x' ∧ x' < 1 ∧
      (r + 1) / (2 * xstar * r) - ε / 2 < (r + 1) / (2 * x' * r) := by
    have hcont : ContinuousAt (fun u : ℝ => (r + 1) / (2 * u * r)) xstar := by
      have : 2 * xstar * r ≠ 0 := by positivity
      fun_prop (disch := assumption)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
    let x' := min ((xstar + 1) / 2) (xstar + δ / 2)
    refine ⟨x', ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have hdist : dist x' xstar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min (by linarith) (by linarith)))]
        have : x' ≤ xstar + δ / 2 := min_le_right _ _
        linarith
      have hval := hball hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
  obtain ⟨x', hxx', hx'1, hval_gt⟩ := hx'_exists
  let k' : ℕ → ℕ := fun N => Nat.floor ((1 - x') * (N : ℝ) / 2)
  have hMk'_ratio : Tendsto (fun N : ℕ => ((N - 2 * k' N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds x') := by
    have hk_eq : ∀ N, k' N = Nat.floor (((1 - x') / 2) * (N : ℝ)) := fun N => by
      dsimp only [k']; congr 1; ring
    have hfl := tendsto_floor_ratio (show 0 < (1 - x') / 2 by linarith)
    have hsub : Tendsto (fun N : ℕ => 1 - 2 * ((k' N : ℝ) / (N : ℝ))) atTop (nhds x') := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) - 2 * _) atTop (nhds (1 - 2 * _)) := tendsto_const_nhds.sub (hfl.const_mul 2)
      have heq : 1 - 2 * ((1 - x') / 2) = x' := by ring
      rw [heq] at h
      simpa only [hk_eq] using h
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h2k : 2 * k' N ≤ N := by
      have hfl_le : (k' N : ℝ) ≤ (1 - x') * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      exact_mod_cast (show (2 * k' N : ℝ) ≤ (N : ℝ) by nlinarith)
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hNR.ne']
  have hlower_block := single_block_deficit_limit hr0 hr1 (lt_trans hx0 hxx') hMk'_ratio
  have hkl_lt : binaryKL ((1 + xstar) / 2) ((1 + r) / 2) < binaryKL ((1 + x') / 2) ((1 + r) / 2) :=
    (binaryKL_peak_and_gaussian_eq44 hr0 hr1).2.2.1 ⟨hrx.le, hx1⟩ ⟨(lt_trans hrx hxx').le, hx'1⟩ hxx'
  let Qbar : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (k N + 1), blockProb N r j
  let Qbar' : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (k' N + 1), blockProb N r j
  have hldp := tail_acceptance_ldp_eq48 hr0 hrx hx1
  have hldp' := tail_acceptance_ldp_eq48 hr0 (lt_trans hrx hxx') hx'1
  have hratio_zero : Tendsto (fun N : ℕ => Qbar' N / Qbar N) atTop (nhds 0) := by
    have hdiff_ldp : Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (Qbar' N / Qbar N)) atTop
        (nhds (binaryKL ((1 + x') / 2) ((1 + r) / 2) - binaryKL ((1 + xstar) / 2) ((1 + r) / 2))) := by
      have h := hldp'.sub hldp
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hQpos : 0 < Qbar N := Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have h1mx : 0 ≤ 1 - xstar := by linarith
        have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      have hQ'pos : 0 < Qbar' N := Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have hfl : (k' N : ℝ) ≤ (1 - x') * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * k' N ≤ N := by exact_mod_cast (show (2 * k' N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      rw [Real.log_div hQ'pos.ne' hQpos.ne']
      ring
    have hpos : ∀ᶠ N in atTop, 0 < Qbar' N / Qbar N := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hQpos : 0 < Qbar N := Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have h1mx : 0 ≤ 1 - xstar := by linarith
        have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      have hQ'pos : 0 < Qbar' N := Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have hfl : (k' N : ℝ) ≤ (1 - x') * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * k' N ≤ N := by exact_mod_cast (show (2 * k' N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      exact div_pos hQ'pos hQpos
    have hlin := exp_rate_beats_linear (sub_pos.mpr hkl_lt) hpos hdiff_ldp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
    · filter_upwards [hpos] with N h; exact h.le
    · filter_upwards [hpos, eventually_ge_atTop 1] with N h hN
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
  have hlower_lim : Tendsto
      (fun N : ℕ => (1 - Qbar' N / Qbar N) * ((N : ℝ) * (1 - (1 + blockDelta (N - 2 * k' N) (Rparam r)) / 2)))
      atTop (nhds ((r + 1) / (2 * x' * r))) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - Qbar' N / Qbar N) atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hratio_zero
    have h := h1.mul hlower_block
    simpa using h
  have hev_up := hupper_lim.eventually (Iio_mem_nhds (show (r + 1) / (2 * xstar * r) <
    (r + 1) / (2 * xstar * r) + ε by linarith))
  have hev_lo := hlower_lim.eventually (Ioi_mem_nhds (show (r + 1) / (2 * xstar * r) - ε <
    (r + 1) / (2 * x' * r) by linarith))
  have hev_k' : ∀ᶠ N in atTop, k' N ≤ k N := by
    filter_upwards [eventually_ge_atTop 1] with N _
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact Nat.floor_mono (by nlinarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((hev_up.and hev_lo).and (hev_k'.and (eventually_ge_atTop 2)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨⟨hup_N, hlo_N⟩, ⟨hk'le, hN2⟩⟩ := hN0 N hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2k : 2 * k N ≤ N := by
    have h1mx : 0 ≤ 1 - xstar := by linarith
    have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
  have hQpos : 0 < Qbar N := Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hdef : 1 - condFidelityThreshold N r (k N) =
      (∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) / Qbar N := by
    rw [condFidelityThreshold]
    have hnum : Qbar N - ∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * blockDelta (N - 2 * j) (Rparam r) =
        ∑ j ∈ Finset.range (k N + 1),
          blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r)) := by
      dsimp only [Qbar]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hdiv2 : ∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) =
        (∑ j ∈ Finset.range (k N + 1),
          blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r))) / 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hdiv2, ← hnum]
    dsimp only [Qbar] at hQpos ⊢
    field_simp [hQpos.ne']
    ring
  have hle_up : (N : ℝ) * (1 - condFidelityThreshold N r (k N)) ≤
      (N : ℝ) * (1 - (1 + blockDelta (N - 2 * k N) (Rparam r)) / 2) := by
    rw [hdef]
    have hsum_le : ∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤
        Qbar N * ((1 - blockDelta (N - 2 * k N) (Rparam r)) / 2) := by
      dsimp only [Qbar]; rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have hjle : j ≤ k N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
      have hD : blockDelta (N - 2 * k N) (Rparam r) ≤ blockDelta (N - 2 * j) (Rparam r) :=
        (blockDelta_strictMono hR).monotone (by omega)
      nlinarith
    have hdiv : (∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) / Qbar N ≤
        (1 - blockDelta (N - 2 * k N) (Rparam r)) / 2 := by
      rw [div_le_iff₀ hQpos]; linarith
    have heq : 1 - (1 + blockDelta (N - 2 * k N) (Rparam r)) / 2 =
        (1 - blockDelta (N - 2 * k N) (Rparam r)) / 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hdiv hNR.le
  have hge_lo : (1 - Qbar' N / Qbar N) *
      ((N : ℝ) * (1 - (1 + blockDelta (N - 2 * k' N) (Rparam r)) / 2)) ≤
      (N : ℝ) * (1 - condFidelityThreshold N r (k N)) := by
    rw [hdef]
    have hsplit : Finset.range (k N + 1) =
        Finset.range (k' N + 1) ∪ Finset.Ico (k' N + 1) (k N + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k' N + 1)) (Finset.Ico (k' N + 1) (k N + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hsum_ge : (Qbar N - Qbar' N) * ((1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2) ≤
        ∑ j ∈ Finset.range (k N + 1),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
      have hQdiff : Qbar N - Qbar' N = ∑ j ∈ Finset.Ico (k' N + 1) (k N + 1), blockProb N r j := by
        dsimp only [Qbar, Qbar']
        rw [hsplit, Finset.sum_union hdisj]; ring
      rw [hsplit, Finset.sum_union hdisj, hQdiff, Finset.sum_mul]
      have hnn1 : 0 ≤ ∑ j ∈ Finset.range (k' N + 1),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
        apply Finset.sum_nonneg; intro j hj
        have hjle : j ≤ k' N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
        have hlt1 : blockDelta (N - 2 * j) (Rparam r) < 1 := (blockDelta_bounds _ hR).2.2
        nlinarith
      have hmid : ∑ j ∈ Finset.Ico (k' N + 1) (k N + 1),
          blockProb N r j * ((1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2) ≤
          ∑ j ∈ Finset.Ico (k' N + 1) (k N + 1),
            blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' := Finset.mem_Ico.mp hj
        have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
        have hD : blockDelta (N - 2 * j) (Rparam r) ≤ blockDelta (N - 2 * k' N) (Rparam r) :=
          (blockDelta_strictMono hR).monotone (by omega)
        nlinarith
      linarith
    have hdiv : (1 - Qbar' N / Qbar N) * ((1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2) ≤
        (∑ j ∈ Finset.range (k N + 1),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) / Qbar N := by
      have heq1 : 1 - Qbar' N / Qbar N = (Qbar N - Qbar' N) / Qbar N := by
        field_simp [hQpos.ne']
      rw [heq1, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum_ge hQpos.le
    have heq : 1 - (1 + blockDelta (N - 2 * k' N) (Rparam r)) / 2 =
        (1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2 := by ring
    rw [heq]
    calc
      (1 - Qbar' N / Qbar N) * ((N : ℝ) * ((1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2))
        = (N : ℝ) * ((1 - Qbar' N / Qbar N) * ((1 - blockDelta (N - 2 * k' N) (Rparam r)) / 2)) := by
          ring
      _ ≤ (N : ℝ) * ((∑ j ∈ Finset.range (k N + 1),
            blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) / Qbar N) :=
          mul_le_mul_of_nonneg_left hdiv hNR.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma right_tail_linear_decay {r xlo : ℝ} (hx0 : 0 < xlo) (hxr : xlo < r) (hr1 : r < 1) :
    let kLo : ℕ → ℕ := fun N => Nat.floor ((1 - xlo) * (N : ℝ) / 2)
    Tendsto (fun N : ℕ => (N : ℝ) * ∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1), blockProb N r j)
      atTop (nhds 0) := by
  intro kLo
  have hr0 : 0 < r := lt_trans hx0 hxr
  have hbt := binomTerm_ldp_rate hr0 hr1 hx0 (lt_trans hxr hr1)
  have hkl_pos : 0 < binaryKL ((1 + xlo) / 2) ((1 + r) / 2) := by
    have h := binaryKL_nonneg_and_eq_zero_iff (show 0 < (1 + xlo) / 2 by linarith)
      (show (1 + xlo) / 2 < 1 by linarith) (show 0 < (1 + r) / 2 by linarith)
      (show (1 + r) / 2 < 1 by linarith)
    have hne : binaryKL ((1 + xlo) / 2) ((1 + r) / 2) ≠ 0 := mt h.2.mp (by linarith)
    exact lt_of_le_of_ne h.1 hne.symm
  have hbt_pos : ∀ᶠ N in atTop, 0 < binomTerm N r (kLo N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h1mx : 0 ≤ 1 - xlo := by linarith
    have hfl : (kLo N : ℝ) ≤ (1 - xlo) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * kLo N ≤ N := by
      exact_mod_cast (show (2 * kLo N : ℝ) ≤ (N : ℝ) by nlinarith)
    rw [binomTerm]
    have hch : (0 : ℝ) < (N.choose (kLo N) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hp : 0 < (1 + r) / 2 := by linarith
    have hq : 0 < (1 - r) / 2 := by linarith
    positivity
  have hN2_bt : Tendsto (fun N : ℕ => (N : ℝ) * (((N : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r (kLo N)))
      atTop (nhds 0) := by
    have hldp_N2 : Tendsto
        (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (((N : ℝ) + 1) * (((1 + r) / 2) / r) * binomTerm N r (kLo N)))
        atTop (nhds (binaryKL ((1 + xlo) / 2) ((1 + r) / 2))) := by
      have hlogN1 : Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (((N : ℝ) + 1) * (((1 + r) / 2) / r)))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_log_div_self_atTop.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          have h : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) := tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [add_zero] at h
          refine h.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          push_cast; field_simp [hNp]
        have h3 := (h1.mul h2).neg
        rw [zero_mul, neg_zero] at h3
        have h4 : Tendsto (fun N : ℕ => -(1 / (N : ℝ)) * Real.log (((1 + r) / 2) / r)) atTop (nhds 0) := by
          simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul
            (tendsto_const_nhds (x := Real.log (((1 + r) / 2) / r)))
        have hsum := h3.add h4
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have hC : ((1 + r) / 2) / r ≠ 0 := by positivity
        rw [Real.log_mul hN1 hC]
        push_cast; field_simp [hNp, hN1]; ring
      have hcomb := hlogN1.add hbt
      rw [zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hbt_pos, eventually_ge_atTop 1] with N hpos _
      rw [Real.log_mul (by positivity) hpos.ne']
      ring
    exact exp_rate_beats_linear hkl_pos (hbt_pos.mono fun N h => by positivity) hldp_N2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN2_bt ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N _
    apply mul_nonneg (Nat.cast_nonneg N)
    apply Finset.sum_nonneg; intro j hj
    have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    exact (blockProb_pos N j hr0 hr1 (by omega)).le
  · have hratio := tendsto_floor_ratio (show 0 < (1 - xlo) / 2 by linarith)
    have hgt_cond : ∀ᶠ (N : ℕ) in atTop, ((1 - r) / 2) * ((N : ℝ) + 1) ≤ (kLo N : ℝ) := by
      have h1 : Tendsto (fun N : ℕ => (kLo N : ℝ) / (N : ℝ) - ((1 - r) / 2) * (1 + 1 / (N : ℝ)))
          atTop (nhds ((1 - xlo) / 2 - (1 - r) / 2)) := by
        have hk_eq : ∀ N, kLo N = Nat.floor (((1 - xlo) / 2) * (N : ℝ)) := fun N => by
          dsimp only [kLo]; congr 1; ring
        have hfl : Tendsto (fun N : ℕ => (kLo N : ℝ) / (N : ℝ)) atTop (nhds ((1 - xlo) / 2)) := by
          simpa only [hk_eq] using hratio
        have h2a : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h2 := h2a.const_mul ((1 - r) / 2)
        rw [add_zero, mul_one] at h2
        exact hfl.sub h2
      filter_upwards [h1.eventually (Ioi_mem_nhds (show (0 : ℝ) < (1 - xlo) / 2 - (1 - r) / 2 by linarith)),
        eventually_ge_atTop 1] with N hpos hN
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hmul := mul_lt_mul_of_pos_left hpos hNR
      rw [mul_zero] at hmul
      have hsimp : (N : ℝ) * ((kLo N : ℝ) / (N : ℝ) - ((1 - r) / 2) * (1 + 1 / (N : ℝ))) =
          (kLo N : ℝ) - ((1 - r) / 2) * ((N : ℝ) + 1) := by field_simp [hNR.ne']
      linarith
    filter_upwards [hgt_cond, eventually_ge_atTop 2] with N hcond hN
    have h1mx : 0 ≤ 1 - xlo := by linarith
    have hfl : (kLo N : ℝ) ≤ (1 - xlo) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * kLo N ≤ N := by
      exact_mod_cast (show (2 * kLo N : ℝ) ≤ (N : ℝ) by nlinarith)
    exact mul_le_mul_of_nonneg_left (right_tail_sum_le hr0 hr1 hcond (by omega)) (Nat.cast_nonneg N)

/-- Sec. 2 (Eq. 19) & Sec. 3.3 (Eq. 45): **Asymptotic no-abstention fidelity**
`N * (1 - F_N(Q = 0)) → (r + 1) / (2 r²)`, AND for any below-peak threshold `0 < x* < r`,
the acceptance probability `Q̄_N → 1` and `N * (1 - F_N(x*)) → (r + 1) / (2 r²)` (Eq. 45). -/
private lemma det_fidelity_asymptotic_eq19_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - detFidelityDiscrete N r))
      atTop (nhds ((r + 1) / (2 * r ^ 2))) := by
  have hR : 1 < Rparam r := Rparam_gt_one hr0 hr1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun u : ℝ => (r + 1) / (2 * u * r)) r := by
    have : 2 * r * r ≠ 0 := by positivity
    fun_prop (disch := assumption)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  let η := min (min (r / 2) ((1 - r) / 2)) (δ / 2)
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  let xlo := r - η
  let xhi := r + η
  have hxlo0 : 0 < xlo := by
    have : η ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hxlor : xlo < r := by linarith
  have hrhix : r < xhi := by linarith
  have hxhi1 : xhi < 1 := by
    have : η ≤ (1 - r) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hval_lo : (r + 1) / (2 * xlo * r) < (r + 1) / (2 * r ^ 2) + ε / 2 := by
    have hdist : dist xlo r < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : η ≤ δ / 2 := min_le_right _ _
      linarith
    have h := hball hdist
    rw [Real.dist_eq, abs_lt] at h
    have hsq : 2 * r * r = 2 * r ^ 2 := by ring
    rw [hsq] at h; linarith
  have hval_hi : (r + 1) / (2 * r ^ 2) - ε / 2 < (r + 1) / (2 * xhi * r) := by
    have hdist : dist xhi r < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : η ≤ δ / 2 := min_le_right _ _
      linarith
    have h := hball hdist
    rw [Real.dist_eq, abs_lt] at h
    have hsq : 2 * r * r = 2 * r ^ 2 := by ring
    rw [hsq] at h; linarith
  let kHi : ℕ → ℕ := fun N => Nat.floor ((1 - xhi) * (N : ℝ) / 2)
  let kLo : ℕ → ℕ := fun N => Nat.floor ((1 - xlo) * (N : ℝ) / 2)
  let Wleft : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (kHi N + 1), blockProb N r j
  let Wright : ℕ → ℝ := fun N => ∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1), blockProb N r j
  have hN_Wleft : Tendsto (fun N : ℕ => (N : ℝ) * Wleft N) atTop (nhds 0) := by
    have hkl_pos : 0 < binaryKL ((1 + xhi) / 2) ((1 + r) / 2) := by
      have h := binaryKL_nonneg_and_eq_zero_iff (show 0 < (1 + xhi) / 2 by linarith)
        (show (1 + xhi) / 2 < 1 by linarith) (show 0 < (1 + r) / 2 by linarith)
        (show (1 + r) / 2 < 1 by linarith)
      exact lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp (by linarith)))
    have hpos : ∀ᶠ N in atTop, 0 < Wleft N := by
      filter_upwards [eventually_ge_atTop 2] with N _
      exact Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have h1m : 0 ≤ 1 - xhi := by linarith
        have hfl : (kHi N : ℝ) ≤ (1 - xhi) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * kHi N ≤ N := by exact_mod_cast (show (2 * kHi N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    exact exp_rate_beats_linear hkl_pos hpos (tail_acceptance_ldp_eq48 hr0 hrhix hxhi1)
  have hN_Wright : Tendsto (fun N : ℕ => (N : ℝ) * Wright N) atTop (nhds 0) :=
    right_tail_linear_decay hxlo0 hxlor hr1
  have hWleft_zero : Tendsto Wleft atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_Wleft ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N _
      exact Finset.sum_nonneg (fun j hj => (blockProb_pos N j hr0 hr1 (by
        have h1m : 0 ≤ 1 - xhi := by linarith
        have hfl : (kHi N : ℝ) ≤ (1 - xhi) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * kHi N ≤ N := by exact_mod_cast (show (2 * kHi N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)).le)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hnn : 0 ≤ Wleft N := Finset.sum_nonneg (fun j hj => (blockProb_pos N j hr0 hr1 (by
        have h1m : 0 ≤ 1 - xhi := by linarith
        have hfl : (kHi N : ℝ) ≤ (1 - xhi) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2k : 2 * kHi N ≤ N := by exact_mod_cast (show (2 * kHi N : ℝ) ≤ (N : ℝ) by nlinarith)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)).le)
      nlinarith
  have hWright_zero : Tendsto Wright atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_Wright ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N _
      exact Finset.sum_nonneg (fun j hj => (blockProb_pos N j hr0 hr1 (by
        have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hnn : 0 ≤ Wright N := Finset.sum_nonneg (fun j hj => (blockProb_pos N j hr0 hr1 (by
        have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le)
      nlinarith
  have hMhi : Tendsto (fun N : ℕ => ((N - 2 * kHi N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds xhi) := by
    have hk_eq : ∀ N, kHi N = Nat.floor (((1 - xhi) / 2) * (N : ℝ)) := fun N => by
      dsimp only [kHi]; congr 1; ring
    have hfl := tendsto_floor_ratio (show 0 < (1 - xhi) / 2 by linarith)
    have hsub : Tendsto (fun N : ℕ => 1 - 2 * ((kHi N : ℝ) / (N : ℝ))) atTop (nhds xhi) := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) - 2 * _) atTop (nhds (1 - 2 * _)) :=
        tendsto_const_nhds.sub (hfl.const_mul 2)
      have heq : 1 - 2 * ((1 - xhi) / 2) = xhi := by ring
      rw [heq] at h; simpa only [hk_eq] using h
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1m : 0 ≤ 1 - xhi := by linarith
    have h2k : 2 * kHi N ≤ N := by
      have hfl_le : (kHi N : ℝ) ≤ (1 - xhi) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      exact_mod_cast (show (2 * kHi N : ℝ) ≤ (N : ℝ) by nlinarith)
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hNR.ne']
  have hMlo : Tendsto (fun N : ℕ => ((N - 2 * kLo N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds xlo) := by
    have hk_eq : ∀ N, kLo N = Nat.floor (((1 - xlo) / 2) * (N : ℝ)) := fun N => by
      dsimp only [kLo]; congr 1; ring
    have hfl := tendsto_floor_ratio (show 0 < (1 - xlo) / 2 by linarith)
    have hsub : Tendsto (fun N : ℕ => 1 - 2 * ((kLo N : ℝ) / (N : ℝ))) atTop (nhds xlo) := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) - 2 * _) atTop (nhds (1 - 2 * _)) :=
        tendsto_const_nhds.sub (hfl.const_mul 2)
      have heq : 1 - 2 * ((1 - xlo) / 2) = xlo := by ring
      rw [heq] at h; simpa only [hk_eq] using h
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1m : 0 ≤ 1 - xlo := by linarith
    have h2k : 2 * kLo N ≤ N := by
      have hfl_le : (kLo N : ℝ) ≤ (1 - xlo) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
      exact_mod_cast (show (2 * kLo N : ℝ) ≤ (N : ℝ) by nlinarith)
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hNR.ne']
  have hlim_hi := single_block_deficit_limit hr0 hr1 (lt_trans hr0 hrhix) hMhi
  have hlim_lo := single_block_deficit_limit hr0 hr1 hxlo0 hMlo
  have hup_seq : Tendsto (fun N : ℕ =>
      (N : ℝ) * (1 - (1 + blockDelta (N - 2 * kLo N) (Rparam r)) / 2) +
        (1 / 2) * ((N : ℝ) * Wright N)) atTop (nhds ((r + 1) / (2 * xlo * r))) := by
    have h := hlim_lo.add (hN_Wright.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h
    exact h
  have hlo_seq : Tendsto (fun N : ℕ =>
      (1 - Wleft N - Wright N) *
        ((N : ℝ) * (1 - (1 + blockDelta (N - 2 * kHi N) (Rparam r)) / 2)))
      atTop (nhds ((r + 1) / (2 * xhi * r))) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - Wleft N) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hWleft_zero
    have h := (h1.sub hWright_zero).mul hlim_hi
    simpa using h
  have hev_order : ∀ᶠ N in atTop, kHi N + 1 ≤ kLo N ∧ kLo N ≤ N / 2 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 / η) + 2)] with N hN
    have hN_ge : 2 / η ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (2 / η) ≤ N by omega))
    have hNη : 2 ≤ η * (N : ℝ) := by rwa [div_le_iff₀' hη0] at hN_ge
    have h1mhi : 0 ≤ 1 - xhi := by linarith
    have h1mlo : 0 ≤ 1 - xlo := by linarith
    have hfl1 : (1 - xlo) * (N : ℝ) / 2 - 1 < (kLo N : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - xlo) * (N : ℝ) / 2)]
    have hfl2 : (kHi N : ℝ) ≤ (1 - xhi) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have hfl3 : (kLo N : ℝ) ≤ (1 - xlo) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h1 : (kHi N : ℝ) + 1 < (kLo N : ℝ) := by
      dsimp only [xlo, xhi] at hfl1 hfl2; linarith
    have h2 : (2 * kLo N : ℝ) ≤ (N : ℝ) := by nlinarith
    constructor
    · exact_mod_cast (show ((kHi N + 1 : ℕ) : ℝ) ≤ (kLo N : ℝ) by push_cast; linarith)
    · have : 2 * kLo N ≤ N := by exact_mod_cast h2
      omega
  have hev_up := hup_seq.eventually (Iio_mem_nhds (show (r + 1) / (2 * xlo * r) <
    (r + 1) / (2 * r ^ 2) + ε by linarith))
  have hev_lo := hlo_seq.eventually (Ioi_mem_nhds (show (r + 1) / (2 * r ^ 2) - ε <
    (r + 1) / (2 * xhi * r) by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((hev_up.and hev_lo).and (hev_order.and (eventually_ge_atTop 2)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨⟨hup_N, hlo_N⟩, ⟨⟨hk_ord, hk_half⟩, hN2⟩⟩ := hN0 N hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdef : 1 - detFidelityDiscrete N r =
      ∑ j ∈ Finset.range (N / 2 + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
    rw [detFidelityDiscrete]
    have hsum1 : ∑ j ∈ Finset.range (N / 2 + 1), blockProb N r j = 1 :=
      blockProb_sum_eq_one N hr0.ne'
    calc
      1 - (1 / 2) * (1 + ∑ j ∈ Finset.range (N / 2 + 1),
          blockProb N r j * blockDelta (N - 2 * j) (Rparam r))
        = (1 / 2) * ((∑ j ∈ Finset.range (N / 2 + 1), blockProb N r j) -
            ∑ j ∈ Finset.range (N / 2 + 1),
              blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) := by rw [hsum1]; ring
      _ = ∑ j ∈ Finset.range (N / 2 + 1),
            blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
  have hsplit1 : Finset.range (N / 2 + 1) =
      Finset.range (kLo N) ∪ Finset.Ico (kLo N) (N / 2 + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range (kLo N)) (Finset.Ico (kLo N) (N / 2 + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  have hsplit2 : Finset.range (kLo N) =
      Finset.range (kHi N + 1) ∪ Finset.Ico (kHi N + 1) (kLo N) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.range (kHi N + 1)) (Finset.Ico (kHi N + 1) (kLo N)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  have hle_up : (N : ℝ) * (1 - detFidelityDiscrete N r) ≤
      (N : ℝ) * (1 - (1 + blockDelta (N - 2 * kLo N) (Rparam r)) / 2) +
        (1 / 2) * ((N : ℝ) * Wright N) := by
    rw [hdef, hsplit1, Finset.sum_union hdisj1]
    have hpart1 : ∑ j ∈ Finset.range (kLo N),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤
        (1 - blockDelta (N - 2 * kLo N) (Rparam r)) / 2 := by
      have h1 : ∑ j ∈ Finset.range (kLo N),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤
          (∑ j ∈ Finset.range (kLo N), blockProb N r j) *
            ((1 - blockDelta (N - 2 * kLo N) (Rparam r)) / 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro j hj
        have hjlt : j < kLo N := Finset.mem_range.mp hj
        have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
        have hD : blockDelta (N - 2 * kLo N) (Rparam r) ≤ blockDelta (N - 2 * j) (Rparam r) :=
          (blockDelta_strictMono hR).monotone (by omega)
        nlinarith
      have hWle1 : ∑ j ∈ Finset.range (kLo N), blockProb N r j ≤ 1 := by
        have hsum1 := blockProb_sum_eq_one N hr0.ne'
        rw [hsplit1, Finset.sum_union hdisj1] at hsum1
        have hnn : 0 ≤ Wright N := Finset.sum_nonneg (fun j hj => (blockProb_pos N j hr0 hr1 (by
          have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le)
        linarith
      have hDnn : 0 ≤ (1 - blockDelta (N - 2 * kLo N) (Rparam r)) / 2 := by
        linarith [(blockDelta_bounds (N - 2 * kLo N) hR).2.2]
      nlinarith
    have hpart2 : ∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤
        (1 / 2) * Wright N := by
      dsimp only [Wright]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
      have hDnn : 0 ≤ blockDelta (N - 2 * j) (Rparam r) := (blockDelta_bounds _ hR).2.1
      nlinarith
    have heq : 1 - (1 + blockDelta (N - 2 * kLo N) (Rparam r)) / 2 =
        (1 - blockDelta (N - 2 * kLo N) (Rparam r)) / 2 := by ring
    rw [heq]
    have hstep : (∑ j ∈ Finset.range (kLo N), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) +
        (∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) ≤
        (1 - blockDelta (N - 2 * kLo N) (Rparam r)) / 2 + (1 / 2) * Wright N := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hNR.le
    linarith
  have hge_lo : (1 - Wleft N - Wright N) *
      ((N : ℝ) * (1 - (1 + blockDelta (N - 2 * kHi N) (Rparam r)) / 2)) ≤
      (N : ℝ) * (1 - detFidelityDiscrete N r) := by
    rw [hdef, hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hWmid : ∑ j ∈ Finset.Ico (kHi N + 1) (kLo N), blockProb N r j =
        1 - Wleft N - Wright N := by
      have hsum1 := blockProb_sum_eq_one N hr0.ne'
      rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2] at hsum1
      dsimp only [Wleft, Wright]; linarith
    have hnn1 : 0 ≤ ∑ j ∈ Finset.range (kHi N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) :=
      Finset.sum_nonneg (fun j hj => by
        have hjle : j ≤ kHi N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
        nlinarith [(blockDelta_bounds (N - 2 * j) hR).2.2])
    have hnn3 : 0 ≤ ∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) :=
      Finset.sum_nonneg (fun j hj => by
        have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
        nlinarith [(blockDelta_bounds (N - 2 * j) hR).2.2])
    have hmid : (1 - Wleft N - Wright N) *
        ((1 - blockDelta (N - 2 * kHi N) (Rparam r)) / 2) ≤
        ∑ j ∈ Finset.Ico (kHi N + 1) (kLo N),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
      rw [← hWmid, Finset.sum_mul]
      apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
      have hD : blockDelta (N - 2 * j) (Rparam r) ≤ blockDelta (N - 2 * kHi N) (Rparam r) :=
        (blockDelta_strictMono hR).monotone (by omega)
      exact mul_le_mul_of_nonneg_left (by linarith) hpj
    have heq : 1 - (1 + blockDelta (N - 2 * kHi N) (Rparam r)) / 2 =
        (1 - blockDelta (N - 2 * kHi N) (Rparam r)) / 2 := by ring
    rw [heq]
    have hstep : (1 - Wleft N - Wright N) * ((1 - blockDelta (N - 2 * kHi N) (Rparam r)) / 2) ≤
        ((∑ j ∈ Finset.range (kHi N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) +
          ∑ j ∈ Finset.Ico (kHi N + 1) (kLo N), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) +
        ∑ j ∈ Finset.Ico (kLo N) (N / 2 + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
      linarith
    calc
      (1 - Wleft N - Wright N) * ((N : ℝ) * ((1 - blockDelta (N - 2 * kHi N) (Rparam r)) / 2))
        = (N : ℝ) * ((1 - Wleft N - Wright N) * ((1 - blockDelta (N - 2 * kHi N) (Rparam r)) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep hNR.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem det_fidelity_asymptotic_eq19_45 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - detFidelityDiscrete N r))
      atTop (nhds ((r + 1) / (2 * r ^ 2))) ∧
    (∀ xstar : ℝ, 0 < xstar → xstar < r →
      let k : ℕ → ℕ := fun N => Nat.floor ((1 - xstar) * (N : ℝ) / 2)
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (k N + 1), blockProb N r j) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ => (N : ℝ) * (1 - condFidelityThreshold N r (k N)))
        atTop (nhds ((r + 1) / (2 * r ^ 2)))) := by
  have hR : 1 < Rparam r := Rparam_gt_one hr0 hr1
  have hdet := det_fidelity_asymptotic_eq19_aux hr0 hr1
  refine ⟨hdet, fun xstar hx0 hxr => ?_⟩
  intro k
  let Wtail : ℕ → ℝ := fun N => ∑ j ∈ Finset.Ico (k N + 1) (N / 2 + 1), blockProb N r j
  have hN_Wtail_le : ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) * Wtail N ≤ (N : ℝ) * ∑ j ∈ Finset.Ico (k N) (N / 2 + 1), blockProb N r j := by
    filter_upwards [eventually_ge_atTop 2] with N _
    have h1mx : 0 ≤ 1 - xstar := by linarith
    have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
    have hsub : Finset.Ico (k N + 1) (N / 2 + 1) ⊆ Finset.Ico (k N) (N / 2 + 1) := by
      intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
      (blockProb_pos N j hr0 hr1 (by have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le)
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)
  have hN_Wtail_zero : Tendsto (fun N : ℕ => (N : ℝ) * Wtail N) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (right_tail_linear_decay hx0 hxr hr1) ?_ hN_Wtail_le
    filter_upwards [eventually_ge_atTop 2] with N _
    exact mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun j hj =>
      (blockProb_pos N j hr0 hr1 (by have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le)
  have hWtail_zero : Tendsto Wtail atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_Wtail_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N _
      exact Finset.sum_nonneg fun j hj =>
        (blockProb_pos N j hr0 hr1 (by have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hnn : 0 ≤ Wtail N := Finset.sum_nonneg fun j hj =>
        (blockProb_pos N j hr0 hr1 (by have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2; omega)).le
      nlinarith
  have hQbar_eq : ∀ᶠ N in atTop,
      ∑ j ∈ Finset.range (k N + 1), blockProb N r j = 1 - Wtail N := by
    filter_upwards [eventually_ge_atTop 2] with N _
    have h1mx : 0 ≤ 1 - xstar := by linarith
    have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
    have hsplit : Finset.range (N / 2 + 1) =
        Finset.range (k N + 1) ∪ Finset.Ico (k N + 1) (N / 2 + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k N + 1)) (Finset.Ico (k N + 1) (N / 2 + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hsum1 := blockProb_sum_eq_one N hr0.ne'
    rw [hsplit, Finset.sum_union hdisj] at hsum1
    dsimp only [Wtail]; linarith
  have hQbar_one : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (k N + 1), blockProb N r j)
      atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => (1 : ℝ) - Wtail N) atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hWtail_zero
    rw [sub_zero] at h
    exact h.congr' (hQbar_eq.mono fun _ h => h.symm)
  refine ⟨hQbar_one, ?_⟩
  -- Compare `N * (1 - condFidelityThreshold)` directly with `N * (1 - detFidelityDiscrete)`
  have hdiff_lo : Tendsto (fun N : ℕ =>
      ((N : ℝ) * (1 - detFidelityDiscrete N r) - (1 / 2) * ((N : ℝ) * Wtail N)) /
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j))
      atTop (nhds ((r + 1) / (2 * r ^ 2))) := by
    have h := (hdet.sub (hN_Wtail_zero.const_mul (1 / 2))).div hQbar_one one_ne_zero
    rw [mul_zero, sub_zero, div_one] at h
    exact h
  have hdiff_hi : Tendsto (fun N : ℕ =>
      ((N : ℝ) * (1 - detFidelityDiscrete N r)) /
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j))
      atTop (nhds ((r + 1) / (2 * r ^ 2))) := by
    have h := hdet.div hQbar_one one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiff_lo hdiff_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1mx : 0 ≤ 1 - xstar := by linarith
    have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
    have hQpos : 0 < ∑ j ∈ Finset.range (k N + 1), blockProb N r j :=
      Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    have hsplit : Finset.range (N / 2 + 1) =
        Finset.range (k N + 1) ∪ Finset.Ico (k N + 1) (N / 2 + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k N + 1)) (Finset.Ico (k N + 1) (N / 2 + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hdet_eq : 1 - detFidelityDiscrete N r =
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) +
        (∑ j ∈ Finset.Ico (k N + 1) (N / 2 + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) := by
      rw [detFidelityDiscrete]
      have hsum1 := blockProb_sum_eq_one N hr0.ne'
      calc
        1 - (1 / 2) * (1 + ∑ j ∈ Finset.range (N / 2 + 1),
            blockProb N r j * blockDelta (N - 2 * j) (Rparam r))
          = ∑ j ∈ Finset.range (N / 2 + 1),
              blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) := by
            have : 1 - (1 / 2) * (1 + ∑ j ∈ Finset.range (N / 2 + 1),
                blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) =
              (1 / 2) * ((∑ j ∈ Finset.range (N / 2 + 1), blockProb N r j) -
                ∑ j ∈ Finset.range (N / 2 + 1),
                  blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) := by rw [hsum1]; ring
            rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by rw [hsplit, Finset.sum_union hdisj]
    have hcond_eq : 1 - condFidelityThreshold N r (k N) =
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) /
          (∑ j ∈ Finset.range (k N + 1), blockProb N r j) := by
      rw [condFidelityThreshold]
      have h1 : (∑ j ∈ Finset.range (k N + 1), blockProb N r j) -
          ∑ j ∈ Finset.range (k N + 1), blockProb N r j * blockDelta (N - 2 * j) (Rparam r) =
          ∑ j ∈ Finset.range (k N + 1), blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) =
          (∑ j ∈ Finset.range (k N + 1), blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r))) / 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
      rw [h2, ← h1]; field_simp [hQpos.ne']; ring
    have htail_le : ∑ j ∈ Finset.Ico (k N + 1) (N / 2 + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤ (1 / 2) * Wtail N := by
      dsimp only [Wtail]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
      have hDnn : 0 ≤ blockDelta (N - 2 * j) (Rparam r) := (blockDelta_bounds _ hR).2.1
      nlinarith
    rw [hcond_eq, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hQpos.le
    rw [hdet_eq]; nlinarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1mx : 0 ≤ 1 - xstar := by linarith
    have hfl : (k N : ℝ) ≤ (1 - xstar) * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2k : 2 * k N ≤ N := by exact_mod_cast (show (2 * k N : ℝ) ≤ (N : ℝ) by nlinarith)
    have hQpos : 0 < ∑ j ∈ Finset.range (k N + 1), blockProb N r j :=
      Finset.sum_pos (fun j hj => blockProb_pos N j hr0 hr1 (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    have hsplit : Finset.range (N / 2 + 1) =
        Finset.range (k N + 1) ∪ Finset.Ico (k N + 1) (N / 2 + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k N + 1)) (Finset.Ico (k N + 1) (N / 2 + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hdet_ge : ∑ j ∈ Finset.range (k N + 1),
        blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) ≤
        1 - detFidelityDiscrete N r := by
      rw [detFidelityDiscrete]
      have hsum1 := blockProb_sum_eq_one N hr0.ne'
      have heq : 1 - (1 / 2) * (1 + ∑ j ∈ Finset.range (N / 2 + 1),
          blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) =
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) +
        (∑ j ∈ Finset.Ico (k N + 1) (N / 2 + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) := by
        have h1 : 1 - (1 / 2) * (1 + ∑ j ∈ Finset.range (N / 2 + 1),
            blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) =
          (1 / 2) * ((∑ j ∈ Finset.range (N / 2 + 1), blockProb N r j) -
            ∑ j ∈ Finset.range (N / 2 + 1),
              blockProb N r j * blockDelta (N - 2 * j) (Rparam r)) := by rw [hsum1]; ring
        rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum, hsplit, Finset.sum_union hdisj]
        congr 1 <;> (apply Finset.sum_congr rfl; intro j _; ring)
      have hnn : 0 ≤ ∑ j ∈ Finset.Ico (k N + 1) (N / 2 + 1),
          blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) :=
        Finset.sum_nonneg fun j hj => by
          have hjle : j ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          have hpj : 0 ≤ blockProb N r j := (blockProb_pos N j hr0 hr1 (by omega)).le
          nlinarith [(blockDelta_bounds (N - 2 * j) hR).2.2]
      linarith
    have hcond_eq : 1 - condFidelityThreshold N r (k N) =
        (∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2)) /
          (∑ j ∈ Finset.range (k N + 1), blockProb N r j) := by
      rw [condFidelityThreshold]
      have h1 : (∑ j ∈ Finset.range (k N + 1), blockProb N r j) -
          ∑ j ∈ Finset.range (k N + 1), blockProb N r j * blockDelta (N - 2 * j) (Rparam r) =
          ∑ j ∈ Finset.range (k N + 1), blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ j ∈ Finset.range (k N + 1), blockProb N r j * ((1 - blockDelta (N - 2 * j) (Rparam r)) / 2) =
          (∑ j ∈ Finset.range (k N + 1), blockProb N r j * (1 - blockDelta (N - 2 * j) (Rparam r))) / 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
      rw [h2, ← h1]; field_simp [hQpos.ne']; ring
    rw [hcond_eq, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hQpos.le
    exact mul_le_mul_of_nonneg_left hdet_ge hNR.le

/-- Sec. 3.3 (p. 14): effective number of copies `N_eff = (x* / r) N` needed by the no-abstention
protocol to match the asymptotic fidelity of the abstention protocol at threshold `x* ∈ [r, 1]`. -/
noncomputable def effectiveCopies (r xstar N : ℝ) : ℝ :=
  (xstar / r) * N

/-- Sec. 3.3 (p. 14): asymptotic effective purity `r_eff = (r + √(4r + 5r²)) / (2 (1 + r))`
matching `F_no_abstain(r_eff, N) = F_max(r, N)` at leading `1/N` order. -/
noncomputable def effectivePurity (r : ℝ) : ℝ :=
  (r + Real.sqrt (4 * r + 5 * r ^ 2)) / (2 * (1 + r))

/-- Sec. 3.3 (p. 14): **Effective copy gain `N_eff / N = x* / r` and effective purity
`r_eff = (r + √(4r + 5r²)) / (2(1 + r))`**, including:
1. Exact leading-order fidelity matching `(r + 1) / (2 N_eff r²) = (r + 1) / (2 N x* r)`;
2. Strict purity gain `r < r_eff < 1` and exact matching `(r_eff + 1) / (2 r_eff²) = (r + 1) / (2 r)`;
3. Low-noise limit `η → 0⁺`: `r_eff'(1) = 1/3`, so `η_eff / η → 1/3` (factor-of-3 noise reduction);
4. High-noise limit `r → 0⁺`: `r_eff(r) / √r → 1` (`r_eff ∼ √r`). -/
theorem effective_copies_and_purity_p14 :
    (∀ r xstar N : ℝ, 0 < r → 0 < xstar → 0 < N →
      (r + 1) / (2 * effectiveCopies r xstar N * r ^ 2) = (r + 1) / (2 * N * xstar * r)) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      r < effectivePurity r ∧ effectivePurity r < 1 ∧
      (effectivePurity r + 1) / (2 * (effectivePurity r) ^ 2) = (r + 1) / (2 * r)) ∧
    HasDerivAt effectivePurity (1 / 3) 1 ∧
    Tendsto (fun eta : ℝ => ((3 / 4) * (1 - effectivePurity (visibility eta))) / eta)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3)) ∧
    Tendsto (fun r : ℝ => effectivePurity r / Real.sqrt r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hderiv1 : HasDerivAt effectivePurity (1 / 3) 1 := by
    have hpoly : HasDerivAt (fun r : ℝ => 4 * r + 5 * r ^ 2) 14 1 := by
      have h1 : HasDerivAt (fun r : ℝ => 4 * r) 4 1 := by simpa using (hasDerivAt_id (1 : ℝ)).const_mul 4
      have h2 : HasDerivAt (fun r : ℝ => 5 * r ^ 2) 10 1 := by
        have hp := (hasDerivAt_pow 2 (1 : ℝ)).const_mul 5
        convert hp using 1; norm_num
      convert h1.add h2 using 1; norm_num
    have hsqrt : HasDerivAt (fun r : ℝ => Real.sqrt (4 * r + 5 * r ^ 2)) (7 / 3) 1 := by
      have hne : (4 * (1 : ℝ) + 5 * 1 ^ 2) ≠ 0 := by norm_num
      have h := (hasDerivAt_sqrt hne).comp (1 : ℝ) hpoly
      have h9 : Real.sqrt (4 * (1 : ℝ) + 5 * 1 ^ 2) = 3 := by
        rw [show (4 * (1 : ℝ) + 5 * 1 ^ 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      refine h.congr_deriv ?_
      rw [h9]; norm_num
    have hnum : HasDerivAt (fun r : ℝ => r + Real.sqrt (4 * r + 5 * r ^ 2)) (10 / 3) 1 := by
      exact ((hasDerivAt_id (1 : ℝ)).add hsqrt).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun r : ℝ => 2 * (1 + r)) 2 1 := by
      exact (((hasDerivAt_id (1 : ℝ)).const_add (1 : ℝ)).const_mul 2).congr_deriv (by norm_num)
    have hq := hnum.div hden (by norm_num)
    have h9 : Real.sqrt (4 * (1 : ℝ) + 5 * 1 ^ 2) = 3 := by
      rw [show (4 * (1 : ℝ) + 5 * 1 ^ 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (hq.congr_of_eventuallyEq (by filter_upwards with y; simp [effectivePurity])).congr_deriv ?_
    rw [h9]; norm_num
  refine ⟨?_, ?_, hderiv1, ?_, ?_⟩
  · intro r xstar N hr hx hN
    unfold effectiveCopies
    field_simp [hr.ne', hx.ne', hN.ne']
  · intro r hr0 hr1
    set s : ℝ := Real.sqrt (4 * r + 5 * r ^ 2)
    have hs_sq : s ^ 2 = 4 * r + 5 * r ^ 2 := Real.sq_sqrt (by positivity)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hden : 0 < 2 * (1 + r) := by linarith
    have hr_lt : r < effectivePurity r := by
      rw [effectivePurity, lt_div_iff₀ hden]
      have h1 : (r + 2 * r ^ 2) ^ 2 < s ^ 2 := by
        rw [hs_sq]
        have hdiff : 4 * r + 5 * r ^ 2 - (r + 2 * r ^ 2) ^ 2 = 4 * r * (1 - r) * (1 + r) ^ 2 := by ring
        have hpos : 0 < 4 * r * (1 - r) * (1 + r) ^ 2 := by
          have : 0 < 1 - r := by linarith
          have : 0 < 1 + r := by linarith
          positivity
        linarith
      have h2 : r + 2 * r ^ 2 < s := lt_of_pow_lt_pow_left₀ 2 hs_pos.le h1
      linarith
    have hlt1 : effectivePurity r < 1 := by
      rw [effectivePurity, div_lt_one hden]
      have h1 : s ^ 2 < (2 + r) ^ 2 := by rw [hs_sq]; nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
      have h2 : s < 2 + r := lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
      linarith
    have hmatch : (effectivePurity r + 1) / (2 * (effectivePurity r) ^ 2) = (r + 1) / (2 * r) := by
      have heff_pos : 0 < effectivePurity r := lt_trans hr0 hr_lt
      rw [div_eq_div_iff (by positivity) (by positivity)]
      rw [effectivePurity]
      have hquad : (r + 1) * (r + s) ^ 2 - 2 * r * (1 + r) * (r + s) - 4 * r * (1 + r) ^ 2 = 0 := by
        have h1 : (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 := by ring
        rw [h1, hs_sq]; ring
      have hs_eq : ((r + s) / (2 * (1 + r)) + 1) * (2 * r) - (r + 1) * (2 * ((r + s) / (2 * (1 + r))) ^ 2) = 0 := by
        field_simp [hden.ne']
        have h2 : (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 := by ring
        linear_combination -hquad
      linarith
    exact ⟨hr_lt, hlt1, hmatch⟩
  · -- Low-noise limit `η_eff / η → 1/3` as `η → 0⁺`
    have h1_val : effectivePurity 1 = 1 := by
      rw [effectivePurity, show (4 * (1 : ℝ) + 5 * 1 ^ 2) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv1
    have hvis : Tendsto (fun eta : ℝ => visibility eta) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hcont : Continuous (fun eta : ℝ => visibility eta) := by unfold visibility; fun_prop
        have h0 : visibility 0 = 1 := by unfold visibility; ring
        rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with eta heta
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, visibility]
        have : 0 < eta := heta
        linarith
    have hcomp := hslope.comp hvis
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eta heta
    have heta0 : eta ≠ 0 := ne_of_gt heta
    simp only [Function.comp_apply, slope_def_field, h1_val, visibility]
    field_simp [heta0]
    ring
  · -- High-noise limit `r_eff / √r → 1` as `r → 0⁺`
    have hcont : ContinuousAt (fun r : ℝ => (Real.sqrt r + Real.sqrt (4 + 5 * r)) / (2 * (1 + r))) 0 := by
      have hden : 2 * (1 + (0 : ℝ)) ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have hval : (Real.sqrt (0 : ℝ) + Real.sqrt (4 + 5 * 0)) / (2 * (1 + 0)) = 1 := by
      rw [Real.sqrt_zero, show (4 + 5 * (0 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hlim : Tendsto (fun r : ℝ => (Real.sqrt r + Real.sqrt (4 + 5 * r)) / (2 * (1 + r))) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt (0 : ℝ) + Real.sqrt (4 + 5 * 0)) / (2 * (1 + 0)))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hsq : Real.sqrt (4 * r + 5 * r ^ 2) = Real.sqrt r * Real.sqrt (4 + 5 * r) := by
      rw [← Real.sqrt_mul hr0.le]; congr 1; ring
    have hsq_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have h1pr : 1 + r ≠ 0 := by linarith
    rw [effectivePurity, hsq]
    have hnum : r + Real.sqrt r * Real.sqrt (4 + 5 * r) =
        Real.sqrt r * (Real.sqrt r + Real.sqrt (4 + 5 * r)) := by
      have hrr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
      linarith [show Real.sqrt r * (Real.sqrt r + Real.sqrt (4 + 5 * r)) =
        Real.sqrt r * Real.sqrt r + Real.sqrt r * Real.sqrt (4 + 5 * r) by ring]
    rw [hnum]
    field_simp [hsq_ne, h1pr]

end QatlibQuantumMeasurement.Papers.AbstainQST12

end
