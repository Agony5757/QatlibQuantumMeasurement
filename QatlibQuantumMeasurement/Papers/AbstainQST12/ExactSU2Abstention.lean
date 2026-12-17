module

public import QatlibQuantumMeasurement.Papers.AbstainQST12.AbstentionEstimation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
# Gendra, Ronco-Bonvehi, Calsamiglia, Muñoz-Tapia & Bagan (2012) — Optimal Angular-Momentum
Threshold Abstention, Asymptotic Fidelity & Acceptance Rate, Effective Copies/Purity, and the
`r = a / √N` Regime

Extends `QatlibQuantumMeasurement.Papers.AbstainQST12.AbstentionEstimation` across Sections 2–3.4
of arXiv:1205.5479v1 ("Beating noise with abstention in state estimation", 2012):

1. **Sec. 2 (Eqs. 10–18)**: SU(2) multiplicity identity `n_j = C(2J, J-j) - C(2J, J-j-1) =
   C(2J, J-j)(2j+1)/(J+j+1)`, block partition function `Z_j`, exact block probability distribution
   `p_j` with normalization `∑_j p_j = 1` for all even and odd `N`, exact `⟨J_z⟩_j` formula
   (Eq. 18), and strict monotonicity `Δ_{j-1} < Δ_j` for all `R > 1`.
2. **Sec. 3.1–3.2 (Eqs. 28–33)**: exact optimal threshold strategy `j*` and `a_j` maximizing
   conditional fidelity `F(Q)` over all abstention policies with rate `Q`, and the critical
   abstention rate `Q_crit = 1 - p_J` (Eq. 33).
3. **Sec. 3.3 (Eqs. 19, 42–50 & p. 14)**: binary relative entropy `H(s ‖ t)`, Gaussian peak at
   `x = r` (Eq. 44) with unit integral, exact Stirling asymptotics with prefactor for `p(x)`
   (Eq. 42), large-deviation exponential rate `-(1/N) log Q̄ → H((1+x*)/2 ‖ (1+r)/2)` for the
   actual discrete tail acceptance probability (Eq. 48), exact `1/N` asymptotic fidelity limits
   for no-abstention `F = 1 - (r+1)/(2Nr²) + o(1/N)` (Eqs. 19 & 45), threshold abstention
   `F = 1 - (r+1)/(2Nx*r) + o(1/N)` (Eq. 49), and `Q ≥ Q_crit` `F_max = 1 - (r+1)/(2Nr) + o(1/N)`
   (Eq. 50), plus effective copies `N_eff = (x*/r) N` and effective purity
   `r_eff = (r + √(4r + 5r²)) / (2(1+r))` with `η_eff / η → 1/3` and `r_eff / √r → 1`.
4. **Sec. 3.4 (Eqs. 51–57)**: the `r = a / √N` regime — exact distribution `p(ξ)` with unit
   integral over `(0, ∞)`, abstention rate `Q(ξ*) = ∫_0^{ξ*} p(ξ) dξ` (Eq. 53), discrete-to-
   continuum limit `Δ_{⌊ξ√N⌋} → Δ(ξ)` (Eq. 54), exact improper integral
   `Δ*(ξ*) = ∫_{ξ*}^∞ Δ(ξ)p(ξ) dξ` (Eq. 56), and `F(Q=0) = (1/2)(1 + √(2/(π e))) < 1` at `a = 1`
   (Eq. 57).
5. **Confirmed Erratum (`e001`, Sec. 3.2 p. 10)**: the local Stern–Gerlach "abstain unless all
   outcomes agree" strategy yields exact Bloch-sphere-averaged acceptance probability
   `Q̄_SG = (2 / (N + 1)) p_J`, refuting the printed `Q = 1 - [(1 + r)/2]^N` (e.g. `N = 1` gives
   true `Q_SG = 0` vs printed `(1 - r)/2`; `N = 2, r = 1` gives true `Q_SG = 1/3` vs printed `0`).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.AbstainQST12

open scoped BigOperators
open Filter Topology Real MeasureTheory

/-! ### Part 1: SU(2) multiplicities, block probabilities, normalization & monotone gains -/

/-- Eq. (11): multiplicity `n_j = C(N, k) - C(N, k - 1)` of the total-angular-momentum
`j = N/2 - k` irreducible representation inside `(ℂ²)^{⊗ N}` (with `n_J = 1` at `k = 0`). -/
def blockMult (N k : ℕ) : ℕ :=
  if k = 0 then 1 else N.choose k - N.choose (k - 1)

private lemma choose_pred_le_choose {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    N.choose (k - 1) ≤ N.choose k := by
  have hrec : N.choose (k - 1) * (N - (k - 1)) = N.choose k * k := by
    have h := (Nat.choose_succ_right_eq N (k - 1)).symm
    rwa [Nat.sub_add_cancel hk1] at h
  have hle : k ≤ N - (k - 1) := by omega
  have hpos : 0 < N - (k - 1) := by omega
  exact Nat.le_of_mul_le_mul_right (by calc
    N.choose (k - 1) * (N - (k - 1)) = N.choose k * k := hrec
    _ ≤ N.choose k * (N - (k - 1)) := Nat.mul_le_mul_left _ hle) hpos

/-- Eq. (11): closed form `n_j = C(2J, J - j) * (2j + 1) / (J + j + 1)`, written with
`N = 2J` and `k = J - j` (`0 ≤ k ≤ N / 2`). -/
theorem blockMult_eq11 (N k : ℕ) (hk : 2 * k ≤ N) :
    (blockMult N k : ℝ) =
      (N.choose k : ℝ) * ((N : ℝ) - 2 * (k : ℝ) + 1) / ((N : ℝ) - (k : ℝ) + 1) := by
  have hden : (0 : ℝ) < (N : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
    linarith
  by_cases hk0 : k = 0
  · subst hk0
    simp only [blockMult, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_zero, sub_zero, one_mul]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact (div_self hN1.ne').symm
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hle : N.choose (k - 1) ≤ N.choose k := choose_pred_le_choose hk1 hk
    have hrec : N.choose (k - 1) * (N - (k - 1)) = N.choose k * k := by
      have h := (Nat.choose_succ_right_eq N (k - 1)).symm
      rwa [Nat.sub_add_cancel hk1] at h
    have hrecR : (N.choose (k - 1) : ℝ) * ((N : ℝ) - (k : ℝ) + 1) =
        (N.choose k : ℝ) * (k : ℝ) := by
      have hsub : ((N - (k - 1) : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
        have : N - (k - 1) = N - k + 1 := by omega
        rw [this]
        have hkn : k ≤ N := by omega
        rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
      have hcast : ((N.choose (k - 1) * (N - (k - 1)) : ℕ) : ℝ) =
          ((N.choose k * k : ℕ) : ℝ) := by exact_mod_cast hrec
      rw [Nat.cast_mul, Nat.cast_mul, hsub] at hcast
      exact hcast
    simp only [blockMult, hk0, ↓reduceIte]; rw [Nat.cast_sub hle, eq_div_iff hden.ne']
    linarith

/-- Eq. (10): shifted block partition sum `∑_{i=0}^{M} R^i = R^{M/2} Z_{M/2}` for `M = 2j`. -/
def blockPartition (M : ℕ) (R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M + 1), R ^ i

/-- Eq. (10): closed form of the shifted partition sum for `R ≠ 1`. -/
theorem blockPartition_eq (M : ℕ) {R : ℝ} (hR : R ≠ 1) :
    blockPartition M R = (R ^ (M + 1) - 1) / (R - 1) := by
  rw [blockPartition, geom_sum_eq hR]

/-- Eq. (13): marginal probability `p_j` of the total-angular-momentum block `j = N/2 - k`
(`0 ≤ k ≤ N / 2`) for `N` depolarized copies of visibility `r`. -/
noncomputable def blockProb (N : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  let p := (1 + r) / 2
  let q := (1 - r) / 2
  (blockMult N k : ℝ) * (p ^ (N - k + 1) * q ^ k - p ^ k * q ^ (N - k + 1)) / r

/-- Eq. (13): `blockProb N r k` agrees with `((1 - r²)/4)^k n_j ((1-r)/2)^{2j} Z_j^{shift}`,
i.e., `((1 - r²)/4)^J n_j Z_j`. -/
theorem blockProb_eq13 (N k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hk : 2 * k ≤ N) :
    blockProb N r k =
      (blockMult N k : ℝ) * ((1 - r ^ 2) / 4) ^ k *
        (((1 - r) / 2) ^ (N - 2 * k) * blockPartition (N - 2 * k) (Rparam r)) := by
  have hRgt : 1 < Rparam r := Rparam_gt_one hr0 hr1
  have hRne : Rparam r ≠ 1 := ne_of_gt hRgt
  rw [blockPartition_eq (N - 2 * k) hRne, blockProb, Rparam]
  have h1mr : 1 - r ≠ 0 := by linarith
  have hsub : (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) := by
    field_simp [h1mr]; ring
  rw [hsub]
  have hpq : (1 - r ^ 2) / 4 = ((1 + r) / 2) * ((1 - r) / 2) := by ring
  rw [hpq, mul_pow]
  have hpow : ((1 - r) / 2) ^ (N - 2 * k) *
      ((((1 + r) / (1 - r)) ^ (N - 2 * k + 1) - 1) / (2 * r / (1 - r))) =
      (((1 + r) / 2) ^ (N - 2 * k + 1) - ((1 - r) / 2) ^ (N - 2 * k + 1)) / r := by
    set m : ℕ := N - 2 * k
    rw [div_pow, div_pow, div_pow, div_pow, pow_succ (1 - r) m, pow_succ (2 : ℝ) m]
    have h1mr_pow : (1 - r) ^ m ≠ 0 := pow_ne_zero _ h1mr
    have h2_pow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h1mr, h1mr_pow, h2_pow, hr0.ne']
  rw [hpow]
  have hmul : (((1 + r) / 2) ^ k * ((1 - r) / 2) ^ k) *
      (((1 + r) / 2) ^ (N - 2 * k + 1) - ((1 - r) / 2) ^ (N - 2 * k + 1)) =
      ((1 + r) / 2) ^ (N - k + 1) * ((1 - r) / 2) ^ k -
        ((1 + r) / 2) ^ k * ((1 - r) / 2) ^ (N - k + 1) := by
    have h1 : ((1 + r) / 2) ^ k * ((1 + r) / 2) ^ (N - 2 * k + 1) =
        ((1 + r) / 2) ^ (N - k + 1) := by
      rw [← pow_add, show k + (N - 2 * k + 1) = N - k + 1 by omega]
    have h2 : ((1 - r) / 2) ^ k * ((1 - r) / 2) ^ (N - 2 * k + 1) =
        ((1 - r) / 2) ^ (N - k + 1) := by
      rw [← pow_add, show k + (N - 2 * k + 1) = N - k + 1 by omega]
    calc
      ((1 + r) / 2) ^ k * ((1 - r) / 2) ^ k *
          (((1 + r) / 2) ^ (N - 2 * k + 1) - ((1 - r) / 2) ^ (N - 2 * k + 1))
        = (((1 + r) / 2) ^ k * ((1 + r) / 2) ^ (N - 2 * k + 1)) * ((1 - r) / 2) ^ k -
          ((1 + r) / 2) ^ k * (((1 - r) / 2) ^ k * ((1 - r) / 2) ^ (N - 2 * k + 1)) := by ring
      _ = ((1 + r) / 2) ^ (N - k + 1) * ((1 - r) / 2) ^ k -
          ((1 + r) / 2) ^ k * ((1 - r) / 2) ^ (N - k + 1) := by rw [h1, h2]
  calc
    (blockMult N k : ℝ) * (((1 + r) / 2) ^ (N - k + 1) * ((1 - r) / 2) ^ k -
        ((1 + r) / 2) ^ k * ((1 - r) / 2) ^ (N - k + 1)) / r
      = (blockMult N k : ℝ) * (((1 + r) / 2) ^ k * ((1 - r) / 2) ^ k *
          (((1 + r) / 2) ^ (N - 2 * k + 1) - ((1 - r) / 2) ^ (N - 2 * k + 1))) / r := by
        rw [hmul]
    _ = (blockMult N k : ℝ) * (((1 + r) / 2) ^ k * ((1 - r) / 2) ^ k) *
          ((((1 + r) / 2) ^ (N - 2 * k + 1) - ((1 - r) / 2) ^ (N - 2 * k + 1)) / r) := by ring

/-- Eq. (13): every block probability `p_j` (`0 ≤ k ≤ N / 2`) is strictly positive for `0 < r < 1`. -/
theorem blockProb_pos (N k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hk : 2 * k ≤ N) :
    0 < blockProb N r k := by
  rw [blockProb_eq13 N k hr0 hr1 hk]
  have hmult : (0 : ℝ) < (blockMult N k : ℝ) := by
    rw [blockMult_eq11 N k hk]
    have hch : 0 < (N.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ N by omega)
    have hnum : (0 : ℝ) < (N : ℝ) - 2 * (k : ℝ) + 1 := by
      have : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      linarith
    have hden : (0 : ℝ) < (N : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
      linarith
    positivity
  have h1mr2 : 0 < (1 - r ^ 2) / 4 := by nlinarith
  have h1mr : 0 < (1 - r) / 2 := by linarith
  have hZ : 0 < blockPartition (N - 2 * k) (Rparam r) := by
    rw [blockPartition]
    have hR : 0 < Rparam r := lt_trans zero_lt_one (Rparam_gt_one hr0 hr1)
    exact Finset.sum_pos (fun i _ => pow_pos hR i) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  positivity

/-- Eq. (33): exact critical abstention rate `Q_crit = 1 - p_J = 1 - ((1+r)/2)^{N+1}/r +
((1-r)/2)^{N+1}/r`. -/
theorem qCrit_eq33 (N : ℕ) {r : ℝ} (hr0 : r ≠ 0) :
    1 - blockProb N r 0 =
      1 - (1 / r) * ((1 + r) / 2) ^ (N + 1) + (1 / r) * ((1 - r) / 2) ^ (N + 1) := by
  simp only [blockProb, blockMult, ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
    mul_one]
  field_simp [hr0]
  ring

/-- Eq. (13): exact probability normalization `∑_{k=0}^{N/2} p_{N/2 - k} = 1` for every `N : ℕ`
(both even and odd) and every `r ≠ 0`. -/
theorem blockProb_sum_eq_one (N : ℕ) {r : ℝ} (hr0 : r ≠ 0) :
    ∑ k ∈ Finset.range (N / 2 + 1), blockProb N r k = 1 := by
  set p : ℝ := (1 + r) / 2
  set q : ℝ := (1 - r) / 2
  set m : ℕ := N / 2
  have hpq_add : p + q = 1 := by simp only [p, q]; ring
  have hpq_sub : p - q = r := by simp only [p, q]; ring
  set A : ℕ → ℝ := fun k => p ^ (N - k + 1) * q ^ k - p ^ k * q ^ (N - k + 1)
  have hprob : ∀ k, blockProb N r k = (blockMult N k : ℝ) * A k / r := fun _ => rfl
  simp_rw [hprob, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hr0]
  have hmult_cast : ∀ k ∈ Finset.range (m + 1),
      (blockMult N k : ℝ) * A k =
        (N.choose k : ℝ) * A k - (if k = 0 then 0 else (N.choose (k - 1) : ℝ) * A k) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      simp [blockMult]
    · have hle : N.choose (k - 1) ≤ N.choose k :=
        choose_pred_le_choose (Nat.pos_of_ne_zero hk0) (by omega)
      simp only [blockMult, hk0, ↓reduceIte]; rw [Nat.cast_sub hle]; ring
  rw [Finset.sum_congr rfl hmult_cast, Finset.sum_sub_distrib]
  have hshift :
      ∑ k ∈ Finset.range (m + 1), (if k = 0 then (0 : ℝ) else (N.choose (k - 1) : ℝ) * A k) =
      ∑ k ∈ Finset.range m, (N.choose k : ℝ) * A (k + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hshift, Finset.sum_range_succ (fun k => (N.choose k : ℝ) * A k) m]
  have hcomb :
      (∑ k ∈ Finset.range m, (N.choose k : ℝ) * A k + (N.choose m : ℝ) * A m) -
        ∑ k ∈ Finset.range m, (N.choose k : ℝ) * A (k + 1) =
      ∑ k ∈ Finset.range m, (N.choose k : ℝ) * (A k - A (k + 1)) + (N.choose m : ℝ) * A m := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hcomb]
  have hAdiff : ∀ k < m,
      A k - A (k + 1) = r * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) := by
    intro k hk
    have h2 : N - (k + 1) + 1 = N - k := by omega
    simp only [A, h2]
    rw [pow_succ p (N - k), pow_succ q (N - k), pow_succ p k, pow_succ q k, ← hpq_sub]
    ring
  have hbinom : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ (N - k) * q ^ k = 1 := by
    have h := add_pow q p N
    rw [add_comm q p, hpq_add, one_pow] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rcases Nat.even_or_odd' N with ⟨t, hN | hN⟩
  · have hm : m = t := by omega
    have hAm : A t = r * (p ^ t * q ^ t) := by
      have hsub : N - t + 1 = t + 1 := by omega
      change p ^ (N - t + 1) * q ^ t - p ^ t * q ^ (N - t + 1) = r * (p ^ t * q ^ t)
      rw [hsub, pow_succ p t, pow_succ q t, ← hpq_sub]
      ring
    have hsum1 : ∑ k ∈ Finset.range t, (N.choose k : ℝ) * (A k - A (k + 1)) =
        r * ∑ k ∈ Finset.range t,
          (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hAdiff k (by rw [hm]; exact Finset.mem_range.mp hk)]
      ring
    rw [hm, hsum1, hAm]
    have hsplit :
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ (N - k) * q ^ k =
        ∑ k ∈ Finset.range t,
          (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) +
          (N.choose t : ℝ) * (p ^ t * q ^ t) := by
      have h1 : Finset.range (N + 1) =
          Finset.range (t + 1) ∪ Finset.Ico (t + 1) (N + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (Finset.disjoint_left.mpr (by
        intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega))]
      rw [Finset.sum_range_succ]
      have hmid : (N.choose t : ℝ) * p ^ (N - t) * q ^ t =
          (N.choose t : ℝ) * (p ^ t * q ^ t) := by
        rw [show N - t = t by omega]; ring
      have hright :
          ∑ k ∈ Finset.Ico (t + 1) (N + 1),
            (N.choose k : ℝ) * p ^ (N - k) * q ^ k =
          ∑ k ∈ Finset.range t, (N.choose k : ℝ) * (p ^ k * q ^ (N - k)) := by
        refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          simp only [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h
          simp only [Finset.mem_Ico] at hk1 hk2; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨N - j, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hsym : N.choose (N - k) = N.choose k := Nat.choose_symm (by omega)
          rw [hsym, show N - (N - k) = k by omega]
          ring
      rw [hmid, hright, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _; ring
    calc
      r * ∑ k ∈ Finset.range t,
          (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) +
          (N.choose t : ℝ) * (r * (p ^ t * q ^ t))
        = r * (∑ k ∈ Finset.range t,
            (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) +
            (N.choose t : ℝ) * (p ^ t * q ^ t)) := by ring
      _ = r * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ (N - k) * q ^ k := by
        rw [← hsplit]
      _ = r * 1 := by rw [hbinom]
      _ = r := mul_one r
  · have hm : m = t := by omega
    have hAm : A t = r * (p ^ (t + 1) * q ^ t + p ^ t * q ^ (t + 1)) := by
      have hsub : N - t + 1 = t + 2 := by omega
      simp only [A, hsub]
      have hfac : p ^ (t + 2) * q ^ t - p ^ t * q ^ (t + 2) =
          (p - q) * (p + q) * (p ^ t * q ^ t) := by ring
      rw [hfac, hpq_sub, hpq_add, mul_one]
      have hfac2 : p ^ (t + 1) * q ^ t + p ^ t * q ^ (t + 1) =
          (p + q) * (p ^ t * q ^ t) := by ring
      rw [hfac2, hpq_add, one_mul]
    have hsum1 : ∑ k ∈ Finset.range t, (N.choose k : ℝ) * (A k - A (k + 1)) +
        (N.choose t : ℝ) * A t =
        r * ∑ k ∈ Finset.range (t + 1),
          (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [hAdiff k (by rw [hm]; exact Finset.mem_range.mp hk)]
        ring
      · rw [hAm, show N - t = t + 1 by omega]
        ring
    rw [hm, hsum1]
    have hsplit :
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ (N - k) * q ^ k =
        ∑ k ∈ Finset.range (t + 1),
          (N.choose k : ℝ) * (p ^ (N - k) * q ^ k + p ^ k * q ^ (N - k)) := by
      have h1 : Finset.range (N + 1) =
          Finset.range (t + 1) ∪ Finset.Ico (t + 1) (N + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (Finset.disjoint_left.mpr (by
        intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega))]
      have hright :
          ∑ k ∈ Finset.Ico (t + 1) (N + 1),
            (N.choose k : ℝ) * p ^ (N - k) * q ^ k =
          ∑ k ∈ Finset.range (t + 1), (N.choose k : ℝ) * (p ^ k * q ^ (N - k)) := by
        refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          simp only [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h
          simp only [Finset.mem_Ico] at hk1 hk2; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨N - j, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hsym : N.choose (N - k) = N.choose k := Nat.choose_symm (by omega)
          rw [hsym, show N - (N - k) = k by omega]
          ring
      rw [hright, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [← hsplit, hbinom, mul_one]

/-- Eq. (18): mean angular momentum `⟨J_z⟩_j = (1 / Z_j) ∑_{m=-j}^j m R^m`, indexed by `M = 2j`. -/
noncomputable def blockMeanJz (M : ℕ) (R : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (M + 1), ((i : ℝ) - (M : ℝ) / 2) * R ^ i) / blockPartition M R

/-- Eq. (17): per-block fidelity gain `Δ_j = ⟨J_z⟩_j / (j + 1)`, indexed by `M = 2j`. -/
noncomputable def blockDelta (M : ℕ) (R : ℝ) : ℝ :=
  blockMeanJz M R / ((M : ℝ) / 2 + 1)

private lemma weighted_geom_sum (M : ℕ) (R : ℝ) :
    (R - 1) ^ 2 * (∑ i ∈ Finset.range (M + 1), (i : ℝ) * R ^ i) =
      (M : ℝ) * R ^ (M + 2) - ((M : ℝ) + 1) * R ^ (M + 1) + R := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ R (M + 2), pow_succ R (M + 1)]
    ring

/-- Eq. (18): exact closed form `⟨J_z⟩_j = j - 1/(R - 1) + (2j + 1)/(R^{2j+1} - 1)` for `R > 1`. -/
theorem blockMeanJz_eq18 (M : ℕ) {R : ℝ} (hR : 1 < R) :
    blockMeanJz M R = (M : ℝ) / 2 - 1 / (R - 1) + ((M : ℝ) + 1) / (R ^ (M + 1) - 1) := by
  have hRm1 : 0 < R - 1 := by linarith
  have hRpow : 1 < R ^ (M + 1) := one_lt_pow₀ hR (Nat.succ_ne_zero M)
  have hRpow1 : 0 < R ^ (M + 1) - 1 := by linarith
  rw [blockMeanJz, blockPartition_eq M (ne_of_gt hR)]
  have hsum :
      (R - 1) ^ 2 * (∑ i ∈ Finset.range (M + 1), ((i : ℝ) - (M : ℝ) / 2) * R ^ i) =
      (M : ℝ) / 2 * (R - 1) * (R ^ (M + 1) - 1) - (R ^ (M + 1) - 1) +
        ((M : ℝ) + 1) * (R - 1) := by
    have hsplit : ∑ i ∈ Finset.range (M + 1), ((i : ℝ) - (M : ℝ) / 2) * R ^ i =
        (∑ i ∈ Finset.range (M + 1), (i : ℝ) * R ^ i) -
          (M : ℝ) / 2 * (∑ i ∈ Finset.range (M + 1), R ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsplit, mul_sub, weighted_geom_sum M R, geom_sum_eq (ne_of_gt hR)]
    have h1 : (R - 1) ^ 2 * ((M : ℝ) / 2 * ((R ^ (M + 1) - 1) / (R - 1))) =
        (M : ℝ) / 2 * (R - 1) * (R ^ (M + 1) - 1) := by
      field_simp [hRm1.ne']
    rw [h1, pow_succ R (M + 1)]
    ring
  have hdiv : ∑ i ∈ Finset.range (M + 1), ((i : ℝ) - (M : ℝ) / 2) * R ^ i =
      ((M : ℝ) / 2 * (R - 1) * (R ^ (M + 1) - 1) - (R ^ (M + 1) - 1) +
        ((M : ℝ) + 1) * (R - 1)) / (R - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hRm1.ne'), mul_comm]
    exact hsum
  rw [hdiv]
  field_simp [hRm1.ne', hRpow1.ne']

/-- Eqs. (17)–(18): exact deficit formula
`1 - Δ_j = (2 / (M + 2)) * (R / (R - 1) - (M + 1) / (R^{M+1} - 1))`. -/
theorem one_sub_blockDelta_eq (M : ℕ) {R : ℝ} (hR : 1 < R) :
    1 - blockDelta M R =
      (2 / ((M : ℝ) + 2)) * (R / (R - 1) - ((M : ℝ) + 1) / (R ^ (M + 1) - 1)) := by
  have hRm1 : 0 < R - 1 := by linarith
  have hRpow : 1 < R ^ (M + 1) := one_lt_pow₀ hR (Nat.succ_ne_zero M)
  have hRpow1 : 0 < R ^ (M + 1) - 1 := by linarith
  have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hM2' : (0 : ℝ) < (M : ℝ) / 2 + 1 := by positivity
  rw [blockDelta, blockMeanJz_eq18 M hR]
  field_simp [hRm1.ne', hRpow1.ne', hM2.ne', hM2'.ne']
  ring

private lemma geom_prod_gt_middle (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 1 < R) :
    (n : ℝ) * ((n : ℝ) + 2) * R ^ n <
      (∑ i ∈ Finset.range n, R ^ i) * (∑ k ∈ Finset.range (n + 2), R ^ k) := by
  have hRpos : 0 < R := lt_trans zero_lt_one hR
  have hpair :
      2 * ((∑ i ∈ Finset.range n, R ^ i) * (∑ k ∈ Finset.range (n + 2), R ^ k)) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), (R ^ (i + k) + R ^ (2 * n - (i + k))) := by
    have h1 : (∑ i ∈ Finset.range n, R ^ i) * (∑ k ∈ Finset.range (n + 2), R ^ k) =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), R ^ (i + k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
    have h2 : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), R ^ (i + k) =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), R ^ (2 * n - (i + k)) := by
      refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine Finset.sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
        · intro l hl; simp only [Finset.mem_range] at hl
          exact ⟨n + 1 - l, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          congr 1; omega
    calc
      2 * ((∑ i ∈ Finset.range n, R ^ i) * (∑ k ∈ Finset.range (n + 2), R ^ k))
        = (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), R ^ (i + k)) +
          (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), R ^ (2 * n - (i + k))) := by
        rw [← h2, h1]; ring
      _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2),
            (R ^ (i + k) + R ^ (2 * n - (i + k))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
  have hterm_ge : ∀ i ∈ Finset.range n, ∀ k ∈ Finset.range (n + 2),
      2 * R ^ n ≤ R ^ (i + k) + R ^ (2 * n - (i + k)) := by
    intro i hi k hk
    simp only [Finset.mem_range] at hi hk
    by_cases hle : i + k ≤ n
    · have h1 : R ^ (i + k) + R ^ (2 * n - (i + k)) - 2 * R ^ n =
          R ^ (i + k) * (R ^ (n - (i + k)) - 1) ^ 2 := by
        have ha : i + k + (n - (i + k)) = n := by omega
        have hpow1 : R ^ (i + k) * R ^ (n - (i + k)) = R ^ n := by rw [← pow_add, ha]
        have hpow2 : R ^ (i + k) * (R ^ (n - (i + k))) ^ 2 = R ^ (2 * n - (i + k)) := by
          rw [← pow_mul, ← pow_add, show i + k + (n - (i + k)) * 2 = 2 * n - (i + k) by omega]
        linarith [show R ^ (i + k) * (R ^ (n - (i + k)) - 1) ^ 2 =
          R ^ (i + k) * (R ^ (n - (i + k))) ^ 2 - 2 * (R ^ (i + k) * R ^ (n - (i + k))) +
            R ^ (i + k) by ring]
      have hnn : 0 ≤ R ^ (i + k) * (R ^ (n - (i + k)) - 1) ^ 2 := by positivity
      linarith
    · have h1 : R ^ (i + k) + R ^ (2 * n - (i + k)) - 2 * R ^ n =
          R ^ (2 * n - (i + k)) * (R ^ (i + k - n) - 1) ^ 2 := by
        have ha : (2 * n - (i + k)) + (i + k - n) = n := by omega
        have hb : (2 * n - (i + k)) + (i + k - n) * 2 = i + k := by omega
        have hpow1 : R ^ (2 * n - (i + k)) * R ^ (i + k - n) = R ^ n := by rw [← pow_add, ha]
        have hpow2 : R ^ (2 * n - (i + k)) * (R ^ (i + k - n)) ^ 2 = R ^ (i + k) := by
          rw [← pow_mul, ← pow_add, hb]
        linarith [show R ^ (2 * n - (i + k)) * (R ^ (i + k - n) - 1) ^ 2 =
          R ^ (2 * n - (i + k)) * (R ^ (i + k - n)) ^ 2 -
            2 * (R ^ (2 * n - (i + k)) * R ^ (i + k - n)) + R ^ (2 * n - (i + k)) by ring]
      have hnn : 0 ≤ R ^ (2 * n - (i + k)) * (R ^ (i + k - n) - 1) ^ 2 := by positivity
      linarith
  have hstrict00 : 2 * R ^ n < R ^ (0 + 0) + R ^ (2 * n - (0 + 0)) := by
    have hRn : 1 < R ^ n := one_lt_pow₀ hR (by omega)
    have hsq : 0 < (R ^ n - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hpow : R ^ (2 * n) = (R ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    simp only [add_zero, Nat.sub_zero, pow_zero, hpow]
    linarith
  have hsum_gt :
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), (2 * R ^ n) <
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), (R ^ (i + k) + R ^ (2 * n - (i + k))) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact Finset.sum_le_sum (fun k hk => hterm_ge i hi k hk)
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      apply Finset.sum_lt_sum
      · intro k hk; exact hterm_ge 0 (Finset.mem_range.mpr (by omega)) k hk
      · exact ⟨0, Finset.mem_range.mpr (by omega), hstrict00⟩
  have hconst :
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n + 2), (2 * R ^ n) =
      2 * ((n : ℝ) * ((n : ℝ) + 2) * R ^ n) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hconst, ← hpair] at hsum_gt
  linarith

/-- Sec. 3.1 (Eqs. 17–18): strict monotonicity `Δ_{j - 1/2} < Δ_j` (and hence `Δ_{j - 1} < Δ_j`)
of the per-block fidelity gain for all `R > 1`. -/
theorem blockDelta_strictMono {R : ℝ} (hR : 1 < R) :
    StrictMono (fun M : ℕ => blockDelta M R) := by
  refine strictMono_nat_of_lt_succ (fun M => ?_)
  have hRm1 : 0 < R - 1 := by linarith
  set n : ℕ := M + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le M)
  set Sn : ℝ := ∑ i ∈ Finset.range n, R ^ i
  set Sn1 : ℝ := ∑ i ∈ Finset.range (n + 1), R ^ i
  set Sn2 : ℝ := ∑ i ∈ Finset.range (n + 2), R ^ i
  have hSn_pos : 0 < Sn :=
    Finset.sum_pos (fun i _ => pow_pos (lt_trans zero_lt_one hR) i)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hSn1_pos : 0 < Sn1 :=
    Finset.sum_pos (fun i _ => pow_pos (lt_trans zero_lt_one hR) i)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hSn_eq : R ^ n - 1 = (R - 1) * Sn := by
    have h := geom_sum_eq (ne_of_gt hR) n
    dsimp only [Sn]; rw [h]; field_simp [hRm1.ne']
  have hSn1_eq : R ^ (n + 1) - 1 = (R - 1) * Sn1 := by
    have h := geom_sum_eq (ne_of_gt hR) (n + 1)
    dsimp only [Sn1]; rw [h]; field_simp [hRm1.ne']
  have hSn1_step : Sn1 = Sn + R ^ n := Finset.sum_range_succ _ n
  have hSn2_step : Sn2 = R * Sn1 + 1 := by
    dsimp only [Sn2, Sn1]
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
  have h1 : 1 - blockDelta M R = (2 / (((n : ℝ) + 1) * (R - 1))) * (R - (n : ℝ) / Sn) := by
    rw [one_sub_blockDelta_eq M hR]
    have hcast : (M : ℝ) + 1 = (n : ℝ) := by simp [n]
    have hcast2 : (M : ℝ) + 2 = (n : ℝ) + 1 := by simp [n]; ring
    rw [hcast, hcast2, show M + 1 = n from rfl, hSn_eq]
    field_simp [hRm1.ne', hSn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
  have h2 : 1 - blockDelta (M + 1) R =
      (2 / (((n : ℝ) + 2) * (R - 1))) * (R - ((n : ℝ) + 1) / Sn1) := by
    rw [one_sub_blockDelta_eq (M + 1) hR]
    have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 := by simp [n]
    have hcast2 : ((M + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 2 := by simp [n]
    rw [hcast, hcast2, show M + 1 + 1 = n + 1 from rfl, hSn1_eq]
    field_simp [hRm1.ne', hSn1_pos.ne', (show (n : ℝ) + 2 ≠ 0 by positivity)]
  have hdiff : (1 - blockDelta M R) - (1 - blockDelta (M + 1) R) =
      2 * (Sn * Sn2 - (n : ℝ) * ((n : ℝ) + 2) * R ^ n) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2) * (R - 1) * Sn * Sn1) := by
    rw [h1, h2]
    have hkey : ((n : ℝ) + 2) * Sn1 * (R * Sn - (n : ℝ)) -
        ((n : ℝ) + 1) * Sn * (R * Sn1 - ((n : ℝ) + 1)) =
        Sn * Sn2 - (n : ℝ) * ((n : ℝ) + 2) * R ^ n := by
      rw [hSn2_step, hSn1_step]; ring
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn1, hn2, hRm1.ne', hSn_pos.ne', hSn1_pos.ne']
    linarith [hkey]
  have hgt : 0 < Sn * Sn2 - (n : ℝ) * ((n : ℝ) + 2) * R ^ n :=
    sub_pos.mpr (geom_prod_gt_middle n hn hR)
  have hpos : 0 < (1 - blockDelta M R) - (1 - blockDelta (M + 1) R) := by
    rw [hdiff]; positivity
  linarith

/-- Eqs. (17)–(18): `Δ_0 = 0`, `0 ≤ Δ_j < 1` for all `j ≥ 0`. -/
theorem blockDelta_bounds (M : ℕ) {R : ℝ} (hR : 1 < R) :
    blockDelta 0 R = 0 ∧ 0 ≤ blockDelta M R ∧ blockDelta M R < 1 := by
  have h0 : blockDelta 0 R = 0 := by
    simp [blockDelta, blockMeanJz, blockPartition]
  have hge : 0 ≤ blockDelta M R := by
    rw [← h0]
    exact (blockDelta_strictMono hR).monotone (Nat.zero_le M)
  have hlt1 : blockDelta M R < 1 := by
    have hRm1 : 0 < R - 1 := by linarith
    have hne : (Finset.range (M + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M)
    have hSn : (M + 1 : ℝ) < R * (∑ i ∈ Finset.range (M + 1), R ^ i) := by
      have hterm : ∀ i ∈ Finset.range (M + 1), (1 : ℝ) < R * R ^ i := by
        intro i _
        have : (1 : ℝ) ≤ R ^ i := one_le_pow₀ (le_of_lt hR)
        nlinarith
      have h := Finset.sum_lt_sum_of_nonempty hne hterm
      rw [← Finset.mul_sum] at h
      simpa using h
    have hSn_eq : R ^ (M + 1) - 1 = (R - 1) * ∑ i ∈ Finset.range (M + 1), R ^ i := by
      rw [geom_sum_eq (ne_of_gt hR)]; field_simp [hRm1.ne']
    have hSpos : 0 < ∑ i ∈ Finset.range (M + 1), R ^ i :=
      Finset.sum_pos (fun i _ => pow_pos (lt_trans zero_lt_one hR) i) hne
    have hdiff : 0 < 1 - blockDelta M R := by
      rw [one_sub_blockDelta_eq M hR, hSn_eq]
      have hbr : R / (R - 1) - ((M : ℝ) + 1) / ((R - 1) * ∑ i ∈ Finset.range (M + 1), R ^ i) =
          (R * (∑ i ∈ Finset.range (M + 1), R ^ i) - ((M : ℝ) + 1)) /
            ((R - 1) * ∑ i ∈ Finset.range (M + 1), R ^ i) := by
        field_simp [hRm1.ne', hSpos.ne']
      rw [hbr]
      have hnum : 0 < R * (∑ i ∈ Finset.range (M + 1), R ^ i) - ((M : ℝ) + 1) := by
        linarith
      positivity
    linarith
  exact ⟨h0, hge, hlt1⟩

/-! ### Part 2: Optimal Threshold Abstention Strategy (Sec. 3.1–3.2, Eqs. 28–33) -/

/-- Sec. 3.1 (Eqs. 28–32): **Global Neyman–Pearson optimality of the angular-momentum threshold
strategy**. Given strictly positive block probabilities `p : Fin (L + 1) → ℝ` summing to `1`,
monotone fidelity gains `Δ : Fin (L + 1) → ℝ`, and target abstention rate `Q ∈ [0, 1)`, there
exists a threshold index `t*` (Eq. 31) and piecewise abstention coefficients `a*` (Eq. 32)
satisfying `0 ≤ a* t ≤ 1` and `∑ p t * a* t = Q` that maximize the conditional fidelity
`F(Q) = (1/2)(1 + (1/(1-Q)) ∑ p t * (1 - a t) * Δ t)` over all feasible policies `a`. -/
theorem optimal_threshold_abstention_eq28_32 {L : ℕ}
    (p Δ : Fin (L + 1) → ℝ) (hp : ∀ t, 0 < p t) (hsum : ∑ t, p t = 1)
    (hΔ : Monotone Δ) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) :
    ∃ (tStar : Fin (L + 1)) (aStar : Fin (L + 1) → ℝ),
      (∑ t ∈ Finset.univ.filter (· < tStar), p t ≤ Q) ∧
      (Q < ∑ t ∈ Finset.univ.filter (· ≤ tStar), p t) ∧
      (∀ t, aStar t =
        if t < tStar then 1
        else if t = tStar then (Q - ∑ s ∈ Finset.univ.filter (· < tStar), p s) / p tStar
        else 0) ∧
      (∀ t, 0 ≤ aStar t ∧ aStar t ≤ 1) ∧
      (∑ t, p t * aStar t = Q) ∧
      (∀ a : Fin (L + 1) → ℝ,
        (∀ t, 0 ≤ a t ∧ a t ≤ 1) →
        (∑ t, p t * a t = Q) →
        (1 / 2) * (1 + (∑ t, p t * (1 - a t) * Δ t) / (1 - Q)) ≤
          (1 / 2) * (1 + (∑ t, p t * (1 - aStar t) * Δ t) / (1 - Q))) := by
  let S : Finset (Fin (L + 1)) :=
    Finset.univ.filter (fun u => Q < ∑ t ∈ Finset.univ.filter (· ≤ u), p t)
  have hS_ne : S.Nonempty := by
    refine ⟨Fin.last L, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hall : Finset.univ.filter (· ≤ Fin.last L) = Finset.univ := by
      ext t; simp [Fin.le_last]
    rw [hall, hsum]
    exact hQ1
  let tStar : Fin (L + 1) := S.min' hS_ne
  have htStar_mem : tStar ∈ S := Finset.min'_mem S hS_ne
  have hgt : Q < ∑ t ∈ Finset.univ.filter (· ≤ tStar), p t :=
    (Finset.mem_filter.mp htStar_mem).2
  have hle : ∑ t ∈ Finset.univ.filter (· < tStar), p t ≤ Q := by
    by_cases h0 : tStar.val = 0
    · have hemp : Finset.univ.filter (· < tStar) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Fin.le_iff_val_le_val.mpr (by omega)
      rw [hemp, Finset.sum_empty]
      exact hQ0
    · let prev : Fin (L + 1) := ⟨tStar.val - 1, by omega⟩
      have hprev_lt : prev < tStar := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hprev_not : prev ∉ S := fun h => not_lt_of_ge (Finset.min'_le S prev h) hprev_lt
      have hprev_le : ∑ t ∈ Finset.univ.filter (· ≤ prev), p t ≤ Q := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hprev_not
      have hfilt : Finset.univ.filter (· < tStar) = Finset.univ.filter (· ≤ prev) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.le_iff_val_le_val, prev]
        omega
      rw [hfilt]
      exact hprev_le
  let aStar : Fin (L + 1) → ℝ := fun t =>
    if t < tStar then 1
    else if t = tStar then (Q - ∑ s ∈ Finset.univ.filter (· < tStar), p s) / p tStar
    else 0
  have hsplit_le :
      ∑ t ∈ Finset.univ.filter (· ≤ tStar), p t =
        (∑ t ∈ Finset.univ.filter (· < tStar), p t) + p tStar := by
    have hdisj : Disjoint (Finset.univ.filter (· < tStar)) {tStar} := by
      simp [Finset.disjoint_singleton_right]
    have hunion : Finset.univ.filter (· ≤ tStar) =
        Finset.univ.filter (· < tStar) ∪ {tStar} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      exact le_iff_lt_or_eq
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have haStar_bounds : ∀ t, 0 ≤ aStar t ∧ aStar t ≤ 1 := by
    intro t
    dsimp only [aStar]
    split_ifs with h1 h2
    · exact ⟨zero_le_one, le_refl 1⟩
    · have hpt : 0 < p tStar := hp tStar
      constructor
      · exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hpt)
      · rw [div_le_one hpt]
        linarith
    · exact ⟨le_refl 0, zero_le_one⟩
  have haStar_sum : ∑ t, p t * aStar t = Q := by
    have hpart : (Finset.univ : Finset (Fin (L + 1))) =
        Finset.univ.filter (· < tStar) ∪ ({tStar} ∪ Finset.univ.filter (tStar < ·)) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy t tStar with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (· < tStar))
        ({tStar} ∪ Finset.univ.filter (tStar < ·)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at ht1 ht2
      rcases ht2 with rfl | ht2
      · exact lt_irrefl _ ht1
      · exact lt_irrefl _ (lt_trans ht1 ht2)
    have hd2 : Disjoint ({tStar} : Finset (Fin (L + 1))) (Finset.univ.filter (tStar < ·)) := by
      simp [Finset.disjoint_singleton_left]
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have hs1 : ∑ t ∈ Finset.univ.filter (· < tStar), p t * aStar t =
        ∑ t ∈ Finset.univ.filter (· < tStar), p t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hlt : t < tStar := (Finset.mem_filter.mp ht).2
      simp [aStar, hlt]
    have hs2 : p tStar * aStar tStar = Q - ∑ s ∈ Finset.univ.filter (· < tStar), p s := by
      simp only [aStar, lt_irrefl, ↓reduceIte]
      exact mul_div_cancel₀ _ (ne_of_gt (hp tStar))
    have hs3 : ∑ t ∈ Finset.univ.filter (tStar < ·), p t * aStar t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hgt' : tStar < t := (Finset.mem_filter.mp ht).2
      have h1 : ¬ t < tStar := not_lt_of_gt hgt'
      have h2 : t ≠ tStar := ne_of_gt hgt'
      simp [aStar, h1, h2]
    rw [hs1, hs2, hs3]
    ring
  refine ⟨tStar, aStar, hle, hgt, fun _ => rfl, haStar_bounds, haStar_sum, ?_⟩
  intro a ha ha_sum
  have hQbar : 0 < 1 - Q := by linarith
  have hkey : 0 ≤ ∑ t, p t * (a t - aStar t) * (Δ t - Δ tStar) := by
    apply Finset.sum_nonneg
    intro t _
    have hpt : 0 ≤ p t := le_of_lt (hp t)
    rcases lt_trichotomy t tStar with hlt | rfl | hgt'
    · have ha1 : aStar t = 1 := by simp [aStar, hlt]
      have hda : a t - aStar t ≤ 0 := by linarith [(ha t).2]
      have hdD : Δ t - Δ tStar ≤ 0 := sub_nonpos.mpr (hΔ (le_of_lt hlt))
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpt hda) hdD
    · simp
    · have ha0 : aStar t = 0 := by
        have h1 : ¬ t < tStar := not_lt_of_gt hgt'
        have h2 : t ≠ tStar := ne_of_gt hgt'
        simp [aStar, h1, h2]
      have hda : 0 ≤ a t - aStar t := by linarith [(ha t).1]
      have hdD : 0 ≤ Δ t - Δ tStar := sub_nonneg.mpr (hΔ (le_of_lt hgt'))
      exact mul_nonneg (mul_nonneg hpt hda) hdD
  have hexpand : ∑ t, p t * (a t - aStar t) * (Δ t - Δ tStar) =
      (∑ t, p t * (1 - aStar t) * Δ t) - (∑ t, p t * (1 - a t) * Δ t) := by
    have hzero : ∑ t, p t * (a t - aStar t) * Δ tStar = 0 := by
      have : ∑ t, p t * (a t - aStar t) * Δ tStar =
          ((∑ t, p t * a t) - (∑ t, p t * aStar t)) * Δ tStar := by
        rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro t _; ring
      rw [this, ha_sum, haStar_sum, sub_self, zero_mul]
    have hsub : ∑ t, p t * (a t - aStar t) * (Δ t - Δ tStar) =
        (∑ t, p t * (a t - aStar t) * Δ t) - ∑ t, p t * (a t - aStar t) * Δ tStar := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hsub, hzero, sub_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  have hsum_le : ∑ t, p t * (1 - a t) * Δ t ≤ ∑ t, p t * (1 - aStar t) * Δ t := by linarith
  have hdiv_le : (∑ t, p t * (1 - a t) * Δ t) / (1 - Q) ≤
      (∑ t, p t * (1 - aStar t) * Δ t) / (1 - Q) :=
    div_le_div_of_nonneg_right hsum_le (le_of_lt hQbar)
  linarith

/-- Sec. 3.1–3.2: instantiation of `optimal_threshold_abstention_eq28_32` to the actual `N`-copy
depolarized qubit SU(2) blocks `p_j` (Eq. 13) and `Δ_j` (Eqs. 17–18), ordered by increasing
total angular momentum `j`. -/
theorem su2_optimal_threshold_abstention (N : ℕ) {r Q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) :
    let L := N / 2
    let p : Fin (L + 1) → ℝ := fun t => blockProb N r (L - t.val)
    let Δ : Fin (L + 1) → ℝ := fun t => blockDelta (N - 2 * (L - t.val)) (Rparam r)
    ∃ (_tStar : Fin (L + 1)) (aStar : Fin (L + 1) → ℝ),
      (∀ t, 0 ≤ aStar t ∧ aStar t ≤ 1) ∧
      (∑ t, p t * aStar t = Q) ∧
      (∀ a : Fin (L + 1) → ℝ,
        (∀ t, 0 ≤ a t ∧ a t ≤ 1) →
        (∑ t, p t * a t = Q) →
        (1 / 2) * (1 + (∑ t, p t * (1 - a t) * Δ t) / (1 - Q)) ≤
          (1 / 2) * (1 + (∑ t, p t * (1 - aStar t) * Δ t) / (1 - Q))) := by
  intro L p Δ
  have hp : ∀ t, 0 < p t := fun t => blockProb_pos N (L - t.val) hr0 hr1 (by omega)
  have hp0 : 0 < p ⟨0, Nat.succ_pos L⟩ := hp ⟨0, Nat.succ_pos L⟩
  have hsum : ∑ t, p t = 1 := by
    have hbij : ∑ t : Fin (L + 1), blockProb N r (L - t.val) =
        ∑ k ∈ Finset.range (L + 1), blockProb N r k := by
      refine Finset.sum_bij (fun (t : Fin (L + 1)) _ => L - t.val) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (by omega)
      · intro t1 _ t2 _ h; exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨L - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro t _; rfl
    exact hbij.trans (blockProb_sum_eq_one N hr0.ne')
  have hpL : 0 < p ⟨L, Nat.le_refl (L + 1)⟩ := hp ⟨L, Nat.le_refl (L + 1)⟩
  have hΔ : Monotone Δ := by
    intro t1 t2 hle
    exact (blockDelta_strictMono (Rparam_gt_one hr0 hr1)).monotone (by omega)
  obtain ⟨tStar, aStar, -, -, -, hb, hs, hopt⟩ :=
    optimal_threshold_abstention_eq28_32 p Δ hp hsum hΔ hQ0 hQ1
  refine ⟨tStar, aStar, hb, hs, hopt⟩

/-! ### Part 3: Sec. 3.3 Large-`N` Asymptotics, Stirling Rate, Fidelity Limits & Effective Resources -/

/-- Eq. (43): binary Kullback–Leibler divergence (relative entropy)
`H(s ‖ t) = s log(s/t) + (1 - s) log((1 - s)/(1 - t))`. -/
noncomputable def binaryKL (s t : ℝ) : ℝ :=
  s * Real.log (s / t) + (1 - s) * Real.log ((1 - s) / (1 - t))

/-- Eq. (43): Gibbs' inequality — `H(s ‖ t) ≥ 0` on `(0, 1)²` with equality iff `s = t`. -/
theorem binaryKL_nonneg_and_eq_zero_iff {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ binaryKL s t ∧ (binaryKL s t = 0 ↔ s = t) := by
  have h1 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
  have h2 : Real.log ((1 - t) / (1 - s)) ≤ (1 - t) / (1 - s) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hlog1 : Real.log (s / t) = -Real.log (t / s) := by
    rw [Real.log_div hs0.ne' ht0.ne', Real.log_div ht0.ne' hs0.ne']; ring
  have hlog2 : Real.log ((1 - s) / (1 - t)) = -Real.log ((1 - t) / (1 - s)) := by
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
  have hmul1 : s * (1 - t / s) ≤ s * Real.log (s / t) := by
    rw [hlog1]; nlinarith
  have hmul2 : (1 - s) * (1 - (1 - t) / (1 - s)) ≤ (1 - s) * Real.log ((1 - s) / (1 - t)) := by
    rw [hlog2]; nlinarith
  have hsum_zero : s * (1 - t / s) + (1 - s) * (1 - (1 - t) / (1 - s)) = 0 := by
    field_simp [hs0.ne', (show 1 - s ≠ 0 by linarith)]; ring
  have hnn : 0 ≤ binaryKL s t := by unfold binaryKL; linarith
  refine ⟨hnn, ⟨fun heq => ?_, fun hst => by subst hst; simp [binaryKL]⟩⟩
  by_contra hne
  have hlt1 : Real.log (t / s) < t / s - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos ht0 hs0) (by
      intro h; rw [div_eq_one_iff_eq hs0.ne'] at h; exact hne h.symm)
  have : s * (1 - t / s) < s * Real.log (s / t) := by rw [hlog1]; nlinarith
  unfold binaryKL at heq
  linarith

/-- Eq. (43)–(44): derivative and second derivative at `x = r` of the rate function
`x ↦ H((1 + x)/2 ‖ (1 + r)/2)`, strict monotonicity on `[r, 1)`, and unit-integral Gaussian
approximation `p_G(x) = √(N / (2π(1 - r²))) exp(-N(x - r)² / (2(1 - r²)))` (Eq. 44). -/
theorem binaryKL_peak_and_gaussian_eq44 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ x, -1 < x → x < 1 →
      HasDerivAt (fun u => binaryKL ((1 + u) / 2) ((1 + r) / 2))
        ((1 / 2) * Real.log (((1 + x) * (1 - r)) / ((1 - x) * (1 + r)))) x) ∧
    (HasDerivAt (fun u => (1 / 2) * Real.log (((1 + u) * (1 - r)) / ((1 - u) * (1 + r))))
        (1 / (1 - r ^ 2)) r) ∧
    (StrictMonoOn (fun u => binaryKL ((1 + u) / 2) ((1 + r) / 2)) (Set.Ico r 1)) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∫ x : ℝ, Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - r ^ 2))) *
          Real.exp (-(N : ℝ) * (x - r) ^ 2 / (2 * (1 - r ^ 2))) = 1) := by
  have h1pr : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have hderiv1 : ∀ x, -1 < x → x < 1 →
      HasDerivAt (fun u => binaryKL ((1 + u) / 2) ((1 + r) / 2))
        ((1 / 2) * Real.log (((1 + x) * (1 - r)) / ((1 - x) * (1 + r)))) x := by
    intro x hx1 hx2
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hd_s : HasDerivAt (fun u => (1 + u) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div_const 2
    have hd_1ms : HasDerivAt (fun u => (1 - u) / 2) (-(1 / 2)) x := by
      have h : HasDerivAt (fun u => (1 - u) / 2) ((0 - 1) / 2) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2
      convert h using 1; norm_num
    have hd_log1 : HasDerivAt (fun u => Real.log (((1 + u) / 2) / ((1 + r) / 2)))
        (1 / (1 + x)) x := by
      have hdiv := (hd_s.div_const ((1 + r) / 2)).log (by positivity)
      convert hdiv using 1
      field_simp [h1px.ne', h1pr.ne']
    have hd_log2 : HasDerivAt (fun u => Real.log (((1 - u) / 2) / ((1 - r) / 2)))
        (-(1 / (1 - x))) x := by
      have hdiv := (hd_1ms.div_const ((1 - r) / 2)).log (by positivity)
      convert hdiv using 1
      field_simp [h1mx.ne', h1mr.ne']
    have hcomb := (hd_s.mul hd_log1).add (hd_1ms.mul hd_log2)
    have hfun : (fun u => binaryKL ((1 + u) / 2) ((1 + r) / 2)) =
        fun u => ((1 + u) / 2) * Real.log (((1 + u) / 2) / ((1 + r) / 2)) +
          ((1 - u) / 2) * Real.log (((1 - u) / 2) / ((1 - r) / 2)) := by
      ext u; unfold binaryKL
      have h1 : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
      have h2 : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
      rw [h1, h2]
    rw [hfun]
    convert hcomb using 1
    have hlog_eq : Real.log (((1 + x) * (1 - r)) / ((1 - x) * (1 + r))) =
        Real.log (((1 + x) / 2) / ((1 + r) / 2)) - Real.log (((1 - x) / 2) / ((1 - r) / 2)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [h1mx.ne', h1pr.ne']
    rw [hlog_eq]
    field_simp [h1px.ne', h1mx.ne']
    ring
  have hderiv2 : HasDerivAt
      (fun u => (1 / 2) * Real.log (((1 + u) * (1 - r)) / ((1 - u) * (1 + r))))
      (1 / (1 - r ^ 2)) r := by
    have h1 : HasDerivAt (fun u : ℝ => (1 + u) * (1 - r)) (1 - r) r := by
      simpa using ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)).mul_const (1 - r)
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) * (1 + r)) (-(1 + r)) r := by
      simpa using ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const (1 + r)
    have hden_ne : (1 - r) * (1 + r) ≠ 0 := by positivity
    have hq_ne : ((1 + r) * (1 - r)) / ((1 - r) * (1 + r)) ≠ 0 := by positivity
    have hq := (h1.div h2 hden_ne).log hq_ne
    have hmul := hq.const_mul (1 / 2)
    exact (hmul.congr_of_eventuallyEq (by filter_upwards with y; simp)).congr_deriv (by
      have hne1 : (1 - r) * (1 + r) ≠ 0 := by positivity
      have hne2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      simp only [Pi.div_apply]
      field_simp [hne1, hne2]
      ring)
  have hmono : StrictMonoOn (fun u => binaryKL ((1 + u) / 2) ((1 + r) / 2)) (Set.Ico r 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico r 1)
    · intro x hx
      exact (hderiv1 x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv1 x (by linarith [hx.1]) hx.2).deriv]
      have hgt1 : 1 < ((1 + x) * (1 - r)) / ((1 - x) * (1 + r)) := by
        rw [one_lt_div (by nlinarith [hx.1, hx.2])]
        nlinarith [hx.1, hx.2]
      exact mul_pos (by norm_num) (Real.log_pos hgt1)
  refine ⟨hderiv1, hderiv2, hmono, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set b : ℝ := (N : ℝ) / (2 * (1 - r ^ 2))
  have hb : 0 < b := by positivity
  have hrew : (fun x : ℝ => Real.exp (-(N : ℝ) * (x - r) ^ 2 / (2 * (1 - r ^ 2)))) =
      (fun x : ℝ => Real.exp (-b * (x - r) ^ 2)) := by
    ext x; congr 1; dsimp only [b]; ring
  rw [MeasureTheory.integral_const_mul, hrew, MeasureTheory.integral_sub_right_eq_self
    (fun y => Real.exp (-b * y ^ 2)) r, integral_gaussian b]
  have hprod : Real.sqrt ((N : ℝ) / (2 * Real.pi * (1 - r ^ 2))) * Real.sqrt (Real.pi / b) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (N : ℝ) / (2 * Real.pi * (1 - r ^ 2)) * (Real.pi / b) = 1 := by
      dsimp only [b]
      field_simp [hNpos.ne', h1mr2.ne', Real.pi_pos.ne']
    rw [h1, Real.sqrt_one]
  exact hprod

end QatlibQuantumMeasurement.Papers.AbstainQST12

end
