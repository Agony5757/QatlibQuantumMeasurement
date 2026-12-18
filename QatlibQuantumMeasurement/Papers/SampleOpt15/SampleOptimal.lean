module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SampleOpt15

/-!
# Sample-optimal tomography: algebraic core

This file records the real-valued copy-complexity arithmetic and the
fidelity/trace-distance, Holevo and Fano inequalities that underlie
Haah--Harrow--Ji--Wu--Yu, *Sample-optimal tomography of quantum states*
(arXiv:1508.01797v2). The quantum-mechanical objects (density matrices,
POVMs and channels) are abstracted away: the declarations below are the
scalar inequalities used in Table I, Eq. (1) and Section II A.
-/

/-- Copy complexity `d r / ε²` for trace-distance accuracy `ε`
(Table I, sufficient bound for a state of rank at most `r`). -/
public noncomputable def traceCopies (d r : ℕ) (eps : ℝ) : ℝ :=
  (d : ℝ) * (r : ℝ) / eps ^ 2

/-- Copy complexity `d r / δ` for infidelity accuracy `δ`
(Table I, sufficient bound for a state of rank at most `r`). -/
public noncomputable def infidelityCopies (d r : ℕ) (delta : ℝ) : ℝ :=
  (d : ℝ) * (r : ℝ) / delta

/-- Log-enhanced infidelity bound `(d r / δ) ln(d/δ)` (Table I). -/
public noncomputable def loggedInfidelityCopies (d r : ℕ) (delta : ℝ) : ℝ :=
  infidelityCopies d r delta * Real.log ((d : ℝ) / delta)

/-- Log-enhanced trace-distance bound `(d r / ε²) ln(d/ε)` (Table I). -/
public noncomputable def loggedTraceCopies (d r : ℕ) (eps : ℝ) : ℝ :=
  traceCopies d r eps * Real.log ((d : ℝ) / eps)

/-- Independent-measurement lower bound `(d r² / δ²) / ln(1/δ)` (Table I). -/
public noncomputable def independentCopies (d r : ℕ) (delta : ℝ) : ℝ :=
  (d : ℝ) * (r : ℝ) ^ 2 / delta ^ 2 / Real.log (1 / delta)

/-- Binary entropy `h₂(p) = -p ln p - (1-p) ln(1-p)`, the entropy term in
Fano's inequality. -/
public noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

/-- Eq. (1): the fidelity `F` and trace distance `T` of two states satisfy
`1 - F ≤ T ≤ sqrt (1 - F²)`. -/
public noncomputable def FidelityTraceAdmissible (F T : ℝ) : Prop :=
  1 - F ≤ T ∧ T ≤ Real.sqrt (1 - F ^ 2)

/-- Table I: for positive `d`, `r` and `ε`, the rank-`r` copy complexity
`d r / ε²` is positive. -/
public theorem traceCopies_pos (d r : ℕ) (eps : ℝ)
    (hd : 0 < d) (hr : 0 < r) (heps : 0 < eps) :
    0 < traceCopies d r eps := by
  unfold traceCopies
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact div_pos (mul_pos hd' hr') (pow_pos heps 2)

/-- Table I: for positive `d`, `r` and `δ`, the infidelity copy complexity
`d r / δ` is positive. -/
public theorem infidelityCopies_pos (d r : ℕ) (delta : ℝ)
    (hd : 0 < d) (hr : 0 < r) (hdelta : 0 < delta) :
    0 < infidelityCopies d r delta := by
  unfold infidelityCopies
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact div_pos (mul_pos hd' hr') hdelta

/-- Table I: the copy complexity `d r / ε²` is monotone in the rank bound
`r`. -/
public theorem traceCopies_mono_rank (d r1 r2 : ℕ) (eps : ℝ)
    (hr : r1 ≤ r2) :
    traceCopies d r1 eps ≤ traceCopies d r2 eps := by
  unfold traceCopies
  have h : (r1 : ℝ) ≤ (r2 : ℝ) := Nat.cast_le.mpr hr
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hd) (sq_nonneg eps)

/-- Table I: if `r ≤ d`, the rank-`r` bound `d r / ε²` is at most the
general bound `d² / ε²`. -/
public theorem traceCopies_le_quadratic (d r : ℕ) (eps : ℝ)
    (hrd : r ≤ d) :
    traceCopies d r eps ≤ traceCopies d d eps := by
  unfold traceCopies
  have h : (r : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hrd
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hd) (sq_nonneg eps)

/-- Table I: an infidelity guarantee `δ ≤ ε² / 2` with `n ≥ d r / δ` copies
implies the trace-distance guarantee `n ≥ 2 d r / ε²`. -/
public theorem copies_trace_from_infidelity
    (d r : ℕ) (eps delta n : ℝ)
    (hd : 0 < d) (hr : 0 < r)
    (heps : 0 < eps) (hdelta : 0 < delta)
    (hdelta' : delta ≤ eps ^ 2 / 2)
    (hn : infidelityCopies d r delta ≤ n) :
    2 * traceCopies d r eps ≤ n := by
  have hdr_pos : (0 : ℝ) < (d : ℝ) * (r : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hr)
  have hdr : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) := le_of_lt hdr_pos
  have hkey : 2 * traceCopies d r eps ≤ infidelityCopies d r delta := by
    unfold traceCopies infidelityCopies
    rw [show 2 * ((d : ℝ) * (r : ℝ) / eps ^ 2) =
        (2 * ((d : ℝ) * (r : ℝ))) / eps ^ 2 by ring]
    rw [div_le_div_iff₀ (pow_pos heps 2) hdelta]
    have h1 : (d : ℝ) * (r : ℝ) * delta ≤
        (d : ℝ) * (r : ℝ) * (eps ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hdelta' hdr
    nlinarith [h1]
  linarith

/-- Table I: a trace-distance lower bound `n ≥ d r / ε²` with `ε² ≤ δ`
implies the infidelity lower bound `n ≥ d r / δ`. -/
public theorem copies_infidelity_from_trace
    (d r : ℕ) (eps delta n : ℝ)
    (heps : 0 < eps)
    (heps2 : eps ^ 2 ≤ delta)
    (hn : traceCopies d r eps ≤ n) :
    infidelityCopies d r delta ≤ n := by
  have hdelta : 0 < delta := lt_of_lt_of_le (pow_pos heps 2) heps2
  have hdr : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) :=
    mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg r)
  have hle : infidelityCopies d r delta ≤ traceCopies d r eps := by
    unfold infidelityCopies traceCopies
    rw [div_le_div_iff₀ hdelta (pow_pos heps 2)]
    exact mul_le_mul_of_nonneg_left heps2 hdr
  linarith

/-- Eq. (1): if `T² ≤ 1 - F²` and `0 ≤ T`, then `T ≤ sqrt (1 - F²)`. -/
public theorem traceDistance_le_sqrt_one_sub_fidelity_sq
    (F T : ℝ) (_hF0 : 0 ≤ F) (_hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT : T ^ 2 ≤ 1 - F ^ 2) :
    T ≤ Real.sqrt (1 - F ^ 2) := by
  have hnn : 0 ≤ 1 - F ^ 2 := by
    nlinarith [sq_nonneg T]
  exact (Real.le_sqrt hT0 hnn).mpr hT

/-- Eq. (1): if the infidelity is `δ = 1 - F` and `T² ≤ 1 - (1 - δ)²`,
then `T ≤ sqrt (2 δ)`. -/
public theorem traceDistance_le_sqrt_two_infidelity
    (delta T : ℝ) (hdelta0 : 0 ≤ delta)
    (hT0 : 0 ≤ T) (hT : T ^ 2 ≤ 1 - (1 - delta) ^ 2) :
    T ≤ Real.sqrt (2 * delta) := by
  have h2 : T ^ 2 ≤ 2 * delta := by
    nlinarith [sq_nonneg delta]
  exact (Real.le_sqrt hT0 (by linarith)).mpr h2

/-- Eq. (1): `F ∈ [0,1]` and `1 - F ≤ T ≤ sqrt (1 - F²)` imply
`T ≤ sqrt (2 (1 - F))`. -/
public theorem fidelityTraceAdmissible_trace_le_sqrt_two_infidelity
    (F T : ℝ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (h : FidelityTraceAdmissible F T) :
    T ≤ Real.sqrt (2 * (1 - F)) := by
  have hT0 : 0 ≤ T := by linarith [h.1, hF1]
  have hnn : 0 ≤ 1 - F ^ 2 := by
    nlinarith [mul_self_le_mul_self hF0 hF1]
  have hsq : T ^ 2 ≤ 1 - F ^ 2 := (Real.le_sqrt hT0 hnn).mp h.2
  have hsq' : T ^ 2 ≤ 2 * (1 - F) := by
    nlinarith [hsq, sq_nonneg (1 - F)]
  exact (Real.le_sqrt hT0 (by linarith)).mpr hsq'

/-- Section II A: the rank-`r` conversion `‖ρ - σ‖₁ ≤ sqrt r · ‖ρ - σ‖₂`
combined with `‖ρ - σ‖₂ ≤ sqrt (d r / n)` gives
`‖ρ - σ‖₁ ≤ sqrt (d r² / n)`. -/
public theorem traceDistance_from_frobenius
    (d r n : ℕ) (frob T : ℝ)
    (hT : T ≤ Real.sqrt (r : ℝ) * frob)
    (hfrob : frob ≤ Real.sqrt ((d : ℝ) * (r : ℝ) / n)) :
    T ≤ Real.sqrt ((r : ℝ) * ((d : ℝ) * (r : ℝ) / n)) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1 : T ≤ Real.sqrt (r : ℝ) *
      Real.sqrt ((d : ℝ) * (r : ℝ) / n) :=
    le_trans hT (mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg _))
  have h2 : Real.sqrt (r : ℝ) * Real.sqrt ((d : ℝ) * (r : ℝ) / n) =
      Real.sqrt ((r : ℝ) * ((d : ℝ) * (r : ℝ) / n)) := by
    rw [Real.sqrt_mul hr0]
  rw [h2] at h1
  exact h1

/-- Fano's inequality (used in the lower-bound step of Theorem 4):
if `I ≥ log M - (h₂(p) + p log (M - 1))`, then
`I ≥ (1 - p) log M - h₂(p)`. -/
public theorem fano_mutualInfo_lower_bound
    (M : ℕ) (hM : 2 ≤ M) (pe I : ℝ)
    (hpe0 : 0 ≤ pe)
    (hFano : I ≥ Real.log (M : ℝ) -
      (binaryEntropy pe + pe * Real.log ((M : ℝ) - 1))) :
    I ≥ (1 - pe) * Real.log (M : ℝ) - binaryEntropy pe := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlog : Real.log ((M : ℝ) - 1) ≤ Real.log (M : ℝ) := by
    apply Real.log_le_log hM1
    linarith
  have hmul : pe * Real.log ((M : ℝ) - 1) ≤ pe * Real.log (M : ℝ) :=
    mul_le_mul_of_nonneg_left hlog hpe0
  linarith

/-- Holevo's bound (used in Theorem 4): `I(X;Y) ≤ H(X) ≤ log M`. -/
public theorem holevo_mutualInfo_le_log_card
    (M : ℕ) (I Hx : ℝ)
    (hHolevo : I ≤ Hx) (hHx : Hx ≤ Real.log (M : ℝ)) :
    I ≤ Real.log (M : ℝ) :=
  le_trans hHolevo hHx

/-- Binary entropy is nonnegative on `[0,1]`, the entropy term in Fano's
inequality (Theorem 4 lower bound). -/
public theorem binaryEntropy_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  have hp : Real.log p ≤ 0 := Real.log_nonpos h0 h1
  have hq : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h1' : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hp
  have h2' : (1 - p) * Real.log (1 - p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hq
  linarith

/-- Binary entropy is symmetric: `h₂(p) = h₂(1 - p)` (Fano's inequality,
Theorem 4 lower bound). -/
public theorem binaryEntropy_symm (p : ℝ) :
    binaryEntropy p = binaryEntropy (1 - p) := by
  unfold binaryEntropy
  have h : 1 - (1 - p) = p := by ring
  rw [h]
  ring

/-- Table I: for `r ≤ d` and `log (d/δ) ≥ 0`, the rank-`r` log-enhanced
bound is at most the general `d²` log-enhanced bound. -/
public theorem logged_rank_copies_le_general
    (d r : ℕ) (delta : ℝ)
    (hrd : r ≤ d) (hdelta : 0 < delta)
    (hlog : 0 ≤ Real.log ((d : ℝ) / delta)) :
    loggedInfidelityCopies d r delta ≤ loggedInfidelityCopies d d delta := by
  unfold loggedInfidelityCopies infidelityCopies
  have hrd' : (r : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hrd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hnum : (d : ℝ) * (r : ℝ) ≤ (d : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_left hrd' hd0
  have hdiv : (d : ℝ) * (r : ℝ) / delta ≤ (d : ℝ) * (d : ℝ) / delta :=
    div_le_div_of_nonneg_right hnum (le_of_lt hdelta)
  exact mul_le_mul_of_nonneg_right hdiv hlog

/-- Table I: the independent-measurement lower bound `d r² / δ²` dominates
the collective infidelity bound `d r / δ` when `δ ≤ 1 ≤ r`. -/
public theorem collective_le_independent_lower
    (d r : ℕ) (delta : ℝ)
    (hr : 1 ≤ r) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    infidelityCopies d r delta ≤ (d : ℝ) * (r : ℝ) ^ 2 / delta ^ 2 := by
  unfold infidelityCopies
  rw [div_le_div_iff₀ hdelta (pow_pos hdelta 2)]
  have hdr : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) * delta :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg r)) (le_of_lt hdelta)
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hle : delta - (r : ℝ) ≤ 0 := by linarith
  have hkey : (d : ℝ) * (r : ℝ) * delta * (delta - (r : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdr hle
  nlinarith [hkey]

/-- Table I: the independent-measurement copy complexity is nonnegative
when the logarithmic factor is nonnegative. -/
public theorem independentCopies_nonneg
    (d r : ℕ) (delta : ℝ)
    (hdelta : 0 < delta)
    (hlog : 0 ≤ Real.log (1 / delta)) :
    0 ≤ independentCopies d r delta := by
  unfold independentCopies
  have hnum : 0 ≤ (d : ℝ) * (r : ℝ) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg d) (sq_nonneg (r : ℝ))
  have hden : 0 ≤ delta ^ 2 := le_of_lt (pow_pos hdelta 2)
  exact div_nonneg (div_nonneg hnum hden) hlog

/-- Table I: the log-enhanced trace bound `(d r / ε²) ln(d/ε)` is
nonnegative for positive parameters and a nonnegative logarithm. -/
public theorem loggedTraceCopies_nonneg
    (d r : ℕ) (eps : ℝ)
    (hd : 0 < d) (hr : 0 < r) (heps : 0 < eps)
    (hlog : 0 ≤ Real.log ((d : ℝ) / eps)) :
    0 ≤ loggedTraceCopies d r eps := by
  unfold loggedTraceCopies
  exact mul_nonneg (le_of_lt (traceCopies_pos d r eps hd hr heps)) hlog

/-- Table I / Section II A: when `ln(d/ε) ≤ r`, the sample-optimal bound
`(d r / ε²) ln(d/ε)` is at most the previous bound `d r² / ε²`. -/
public theorem sampleOptimal_beats_previous
    (d r : ℕ) (eps : ℝ)
    (hd : 0 < d) (hr : 0 < r) (heps : 0 < eps)
    (hrlog : Real.log ((d : ℝ) / eps) ≤ (r : ℝ)) :
    loggedTraceCopies d r eps ≤ traceCopies d (r * r) eps := by
  have hbase : 0 ≤ traceCopies d r eps :=
    le_of_lt (traceCopies_pos d r eps hd hr heps)
  calc
    loggedTraceCopies d r eps
        = traceCopies d r eps * Real.log ((d : ℝ) / eps) := rfl
    _ ≤ traceCopies d r eps * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hrlog hbase
    _ = traceCopies d (r * r) eps := by
      unfold traceCopies
      rw [Nat.cast_mul]
      ring

/-! ## Section IV: Schur-Polynomial Majorization, Entropy/KL Identity, and Multinomial Bound (Lemma 2, Eqs. (6)–(13)) -/

/-- Shannon entropy `H(p) = -∑_i p_i ln p_i` of a finite probability vector `p : Fin d → ℝ`
(Sec. IV Eq. (6) of `1508.01797v2`). -/
public noncomputable def shannonEntropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, p i * Real.log (p i)

/-- Relative entropy (KL divergence) `D(p ‖ q) = ∑_i p_i ln(p_i / q_i)` of two finite vectors
(Sec. IV Eq. (8) of `1508.01797v2`). -/
public noncomputable def klDiv {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, p i * Real.log (p i / q i)

/-- Gibbs' inequality (Sec. IV Eq. (8) of `1508.01797v2`): the KL divergence `D(p ‖ q)` of
nonnegative probability distributions `p, q` (`∑ p_i = ∑ q_i`, with `q_i > 0` whenever `p_i > 0`)
is nonnegative. -/
public theorem klDiv_nonneg {d : ℕ} {p q : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hsum : ∑ i : Fin d, p i = ∑ i : Fin d, q i) :
    0 ≤ klDiv p q := by
  have hterm : ∀ i : Fin d, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · rw [← h0]; simp; exact hq i
    · have hqpos : 0 < q i := hsupp i hpos
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hmul : p i * Real.log (q i / p i) ≤ q i - p i := by
        have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp [ne_of_gt hpos]
        linarith
      have hinv : Real.log (p i / q i) = -Real.log (q i / p i) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hqpos),
          Real.log_div (ne_of_gt hqpos) (ne_of_gt hpos)]
        ring
      rw [hinv]
      linarith
  have hle : ∑ i : Fin d, (p i - q i) ≤ ∑ i : Fin d, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hle
  exact hle

/-- Sec. IV, Proof of Lemma 2 (majorization of monomials): for sorted positive weights
`x₀ ≥ x₁ ≥ ⋯ ≥ x_{d-1} > 0` and real exponent vectors `λ, ν` with equal total sum and
`∀ m, ∑_{i < m} ν_i ≤ ∑_{i < m} λ_i` (`λ ≻ ν`), we have `∏_i x_i^{ν_i} ≤ ∏_i x_i^{λ_i}`. -/
public theorem monomial_le_of_majorizes {d : ℕ} {x lam nu : Fin d → ℝ}
    (hx_pos : ∀ i, 0 < x i)
    (hx_desc : ∀ i j : Fin d, i ≤ j → x j ≤ x i)
    (hsum : ∑ i : Fin d, lam i = ∑ i : Fin d, nu i)
    (hmaj : ∀ m : ℕ, (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m), nu i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m), lam i) :
    ∏ i : Fin d, (x i) ^ (nu i) ≤ ∏ i : Fin d, (x i) ^ (lam i) := by
  have hlog_step : ∀ (n : ℕ) (a b : Fin n → ℝ),
      (∀ i j : Fin n, i ≤ j → a j ≤ a i) →
      (∑ i : Fin n, b i = 0) →
      (∀ m : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), b i) →
      0 ≤ ∑ i : Fin n, b i * a i := by
    intro n
    induction n with
    | zero => intro a b _ _ _; simp
    | succ n ih =>
      intro a b ha h0 hpref
      cases n with
      | zero =>
        have h0' : b 0 = 0 := by simpa [Fin.sum_univ_succ] using h0
        simp [h0']
      | succ m =>
        let a' : Fin (m + 1) → ℝ := fun i => a i.castSucc
        let b' : Fin (m + 1) → ℝ := fun i =>
          if i = Fin.last m then b i.castSucc + b (Fin.last (m + 1)) else b i.castSucc
        have ha' : ∀ i j : Fin (m + 1), i ≤ j → a' j ≤ a' i := fun i j hij =>
          ha i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
        have h0' : ∑ i : Fin (m + 1), b' i = 0 := by
          rw [Fin.sum_univ_castSucc] at h0
          rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin m, b' i.castSucc = ∑ i : Fin m, b i.castSucc.castSucc := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
            simp [b', hne]
          have h2 : b' (Fin.last m) = b (Fin.last m).castSucc + b (Fin.last (m + 1)) := by
            simp [b']
          rw [h1, h2]
          rw [Fin.sum_univ_castSucc] at h0
          linarith
        have hpref' : ∀ k : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k), b' i := by
          intro k
          by_cases hk : k ≤ m
          · have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k), b' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => i.val < k), b i := by
              have hmap : Finset.univ.filter (fun i : Fin (m + 2) => i.val < k) =
                  (Finset.univ.filter (fun i : Fin (m + 1) => i.val < k)).map
                    ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · intro hj
                  exact ⟨⟨j.val, by omega⟩, by simpa using hj, by ext; rfl⟩
                · rintro ⟨i, hi, rfl⟩; exact hi
              rw [hmap, Finset.sum_map]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hiv : i.val < k := (Finset.mem_filter.mp hi).2
              have hne : i ≠ Fin.last m := by
                intro heq; rw [heq, Fin.val_last] at hiv; omega
              simp [b', hne]
            rw [hsub]
            exact hpref k
          · have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.val < k) = Finset.univ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have := i.isLt; omega
            rw [hall, h0']
        have hih := ih a' b' ha' h0' hpref'
        have hlast_nonneg : 0 ≤ -b (Fin.last (m + 1)) := by
          have hpm := hpref (m + 1)
          have hsplit : ∑ i : Fin (m + 2), b i =
              (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => i.val < m + 1), b i) +
                b (Fin.last (m + 1)) := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            have hmap : Finset.univ.filter (fun i : Fin (m + 2) => i.val < m + 1) =
                Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [hmap, Finset.sum_map]
            rfl
          linarith
        have hdiff_a : 0 ≤ a (Fin.last m).castSucc - a (Fin.last (m + 1)) := by
          have := ha (Fin.last m).castSucc (Fin.last (m + 1)) (by simp [Fin.le_def])
          linarith
        have hdecomp : ∑ i : Fin (m + 2), b i * a i =
            (∑ i : Fin (m + 1), b' i * a' i) +
              (-b (Fin.last (m + 1))) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin m, b' i.castSucc * a' i.castSucc =
              ∑ i : Fin m, b i.castSucc.castSucc * a i.castSucc.castSucc := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
            simp [b', a', hne]
          have h2 : b' (Fin.last m) * a' (Fin.last m) =
              (b (Fin.last m).castSucc + b (Fin.last (m + 1))) * a (Fin.last m).castSucc := by
            simp [b', a']
          rw [h1, h2]
          ring
        rw [hdecomp]
        exact add_nonneg hih (mul_nonneg hlast_nonneg hdiff_a)
  have hlog_le : ∑ i : Fin d, nu i * Real.log (x i) ≤ ∑ i : Fin d, lam i * Real.log (x i) := by
    have hnonneg := hlog_step d (fun i => Real.log (x i)) (fun i => lam i - nu i)
      (fun i j hij => Real.log_le_log (hx_pos j) (hx_desc i j hij))
      (by rw [Finset.sum_sub_distrib, hsum, sub_self])
      (fun m => by rw [Finset.sum_sub_distrib]; linarith [hmaj m])
    have hsub : ∑ i : Fin d, (lam i - nu i) * Real.log (x i) =
        (∑ i : Fin d, lam i * Real.log (x i)) - ∑ i : Fin d, nu i * Real.log (x i) := by
      simp_rw [sub_mul]; exact Finset.sum_sub_distrib _ _
    linarith
  have hlhs : ∏ i : Fin d, (x i) ^ (nu i) = Real.exp (∑ i : Fin d, nu i * Real.log (x i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hx_pos i), mul_comm]
  have hrhs : ∏ i : Fin d, (x i) ^ (lam i) = Real.exp (∑ i : Fin d, lam i * Real.log (x i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hx_pos i), mul_comm]
  rw [hlhs, hrhs]
  exact Real.exp_le_exp.mpr hlog_le

/-- Sec. IV, Eq. (8) of `1508.01797v2`: exact decomposition of the leading Schur-polynomial
monomial `∏_i x_i^{k λ_i}` into Shannon entropy, KL divergence, and trace power:
`∏_i x_i^{k λ_i} = exp(-n k H(λ̄)) · exp(-n k D(λ̄ ‖ x̄)) · (∑_i x_i)^{k n}`,
and consequently (by Gibbs' inequality `D(λ̄ ‖ x̄) ≥ 0`) the Lemma 2 Eq. (6) upper bound
`∏_i x_i^{k λ_i} ≤ exp(-n k H(λ̄)) · (∑_i x_i)^{k n}`. -/
public theorem monomial_eq_entropy_kl_and_bound_eq8 {d : ℕ} {x lam : Fin d → ℝ} {n k : ℝ}
    (hn : 0 < n) (hk : 0 ≤ k)
    (hx_pos : ∀ i, 0 < x i) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hsum_lam : ∑ i : Fin d, lam i = n)
    (hS_pos : 0 < ∑ i : Fin d, x i) :
    let S := ∑ i : Fin d, x i
    let lamBar := fun i : Fin d => lam i / n
    let xBar := fun i : Fin d => x i / S
    (∏ i : Fin d, (x i) ^ (k * lam i)) =
      Real.exp (-(n * k * shannonEntropy lamBar)) *
        Real.exp (-(n * k * klDiv lamBar xBar)) * S ^ (k * n) ∧
    (∏ i : Fin d, (x i) ^ (k * lam i)) ≤
      Real.exp (-(n * k * shannonEntropy lamBar)) * S ^ (k * n) := by
  intro S lamBar xBar
  have hkl_id : -(n * k * shannonEntropy lamBar) + -(n * k * klDiv lamBar xBar) +
      k * n * Real.log S = ∑ i : Fin d, (k * lam i) * Real.log (x i) := by
    have hterm : ∀ i : Fin d,
        -(n * k * (-(lamBar i * Real.log (lamBar i)))) +
          -(n * k * (lamBar i * Real.log (lamBar i / xBar i))) +
          k * lam i * Real.log S = (k * lam i) * Real.log (x i) := by
      intro i
      rcases eq_or_lt_of_le (hlam_nn i) with h0 | hpos
      · simp [lamBar, ← h0]
      · have hlb : 0 < lamBar i := div_pos hpos hn
        have hxb : 0 < xBar i := div_pos (hx_pos i) hS_pos
        rw [Real.log_div (ne_of_gt hlb) (ne_of_gt hxb),
          Real.log_div (ne_of_gt (hx_pos i)) (ne_of_gt hS_pos)]
        have hn_mul : n * lamBar i = lam i := mul_div_cancel₀ _ (ne_of_gt hn)
        have h1 : n * k * (lamBar i * Real.log (lamBar i)) =
            k * lam i * Real.log (lamBar i) := by
          calc
            n * k * (lamBar i * Real.log (lamBar i))
              = k * (n * lamBar i) * Real.log (lamBar i) := by ring
            _ = k * lam i * Real.log (lamBar i) := by rw [hn_mul]
        have h2 : n * k * (lamBar i * (Real.log (lamBar i) - (Real.log (x i) - Real.log S))) =
            k * lam i * (Real.log (lamBar i) - (Real.log (x i) - Real.log S)) := by
          calc
            n * k * (lamBar i * (Real.log (lamBar i) - (Real.log (x i) - Real.log S)))
              = k * (n * lamBar i) * (Real.log (lamBar i) - (Real.log (x i) - Real.log S)) := by ring
            _ = k * lam i * (Real.log (lamBar i) - (Real.log (x i) - Real.log S)) := by rw [hn_mul]
        linarith
    simp only [shannonEntropy, klDiv, mul_neg, neg_neg, Finset.mul_sum]
    have hSsum : k * n * Real.log S = ∑ i : Fin d, k * lam i * Real.log S := by
      rw [← hsum_lam, Finset.mul_sum, Finset.sum_mul]
    rw [hSsum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hterm i
    linarith
  have heq : ∏ i : Fin d, (x i) ^ (k * lam i) =
      Real.exp (-(n * k * shannonEntropy lamBar)) *
        Real.exp (-(n * k * klDiv lamBar xBar)) * S ^ (k * n) := by
    have hlhs : ∏ i : Fin d, (x i) ^ (k * lam i) =
        Real.exp (∑ i : Fin d, (k * lam i) * Real.log (x i)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_def_of_pos (hx_pos i), mul_comm]
    rw [hlhs, Real.rpow_def_of_pos hS_pos, ← Real.exp_add, ← Real.exp_add,
      show Real.log S * (k * n) = k * n * Real.log S by ring, hkl_id]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsum_lb : ∑ i : Fin d, lamBar i = 1 := by
    simp only [lamBar, ← Finset.sum_div, hsum_lam, div_self (ne_of_gt hn)]
  have hsum_xb : ∑ i : Fin d, xBar i = 1 := by
    dsimp only [xBar]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS_pos)
  have hkl_nn : 0 ≤ klDiv lamBar xBar := klDiv_nonneg
    (fun i => div_nonneg (hlam_nn i) (le_of_lt hn))
    (fun i => div_nonneg (le_of_lt (hx_pos i)) (le_of_lt hS_pos))
    (fun i _ => div_pos (hx_pos i) hS_pos)
    (by rw [hsum_lb, hsum_xb])
  have hexp_le : Real.exp (-(n * k * klDiv lamBar xBar)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg (le_of_lt hn) hk]
  have hfac1 : 0 ≤ Real.exp (-(n * k * shannonEntropy lamBar)) := le_of_lt (Real.exp_pos _)
  have hfac2 : 0 ≤ S ^ (k * n) := le_of_lt (Real.rpow_pos_of_pos hS_pos _)
  calc
    Real.exp (-(n * k * shannonEntropy lamBar)) * Real.exp (-(n * k * klDiv lamBar xBar)) * S ^ (k * n)
      ≤ Real.exp (-(n * k * shannonEntropy lamBar)) * 1 * S ^ (k * n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hfac1) hfac2
    _ = Real.exp (-(n * k * shannonEntropy lamBar)) * S ^ (k * n) := by ring

/-- Sec. IV, Eq. (13) of `1508.01797v2`: for any nonnegative probability distribution `p` on
`Fin d` (`∑ p_i = 1`) and any count vector `lam : Fin d → ℕ` with `∑ lam_i = n`, the
multinomial term satisfies `(n! / ∏_i lam_i!) ∏_i p_i^{lam_i} ≤ 1`; specializing to
`p_i = lam_i / n` yields `(n! / ∏_i lam_i!) ∏_i (lam_i / n)^{lam_i} ≤ 1` (Eq. (13)). -/
public theorem multinomial_term_le_one_eq13 :
    ∀ (d n : ℕ) (p : Fin d → ℝ) (lam : Fin d → ℕ),
      (∀ i, 0 ≤ p i) → (∑ i : Fin d, p i) = 1 → (∑ i : Fin d, lam i) = n →
      ((n.factorial : ℝ) / (∏ i : Fin d, ((lam i).factorial : ℝ))) *
        (∏ i : Fin d, (p i) ^ (lam i)) ≤ 1
  | 0, n, p, lam, _, hsum_p, hsum_l => by
      simp at hsum_p
  | 1, n, p, lam, _, hsum_p, hsum_l => by
      simp only [Fin.sum_univ_one] at hsum_p hsum_l
      simp only [Fin.prod_univ_one, hsum_p, one_pow, mul_one, hsum_l]
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [div_self (ne_of_gt hpos)]
  | d + 2, n, p, lam, hp, hsum_p, hsum_l => by
      set m := lam (Fin.last (d + 1))
      set n' := ∑ i : Fin (d + 1), lam i.castSucc
      have hn_eq : n' + m = n := by
        simpa [n', m, Fin.sum_univ_castSucc] using hsum_l
      set q := ∑ i : Fin (d + 1), p i.castSucc
      have hq_eq : q + p (Fin.last (d + 1)) = 1 := by
        simpa [q, Fin.sum_univ_castSucc] using hsum_p
      have hq_nn : 0 ≤ q := Finset.sum_nonneg fun i _ => hp i.castSucc
      have hfac_prod : (∏ i : Fin (d + 2), ((lam i).factorial : ℝ)) =
          (∏ i : Fin (d + 1), ((lam i.castSucc).factorial : ℝ)) * (m.factorial : ℝ) := by
        rw [Fin.prod_univ_castSucc]
      have hp_prod : (∏ i : Fin (d + 2), (p i) ^ (lam i)) =
          (∏ i : Fin (d + 1), (p i.castSucc) ^ (lam i.castSucc)) *
            (p (Fin.last (d + 1))) ^ m := by
        rw [Fin.prod_univ_castSucc]
      have hchoose_le : ((n.choose m : ℝ) * (p (Fin.last (d + 1))) ^ m * q ^ n') ≤ 1 := by
        have hbin := add_pow (p (Fin.last (d + 1))) q n
        have h1 : (p (Fin.last (d + 1)) + q) ^ n = 1 := by rw [add_comm, hq_eq, one_pow]
        rw [h1] at hbin
        have hm_le : m ≤ n := by omega
        have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum (f := fun k =>
            (p (Fin.last (d + 1))) ^ k * q ^ (n - k) * (n.choose k : ℝ))
          (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg (hp _) k) (pow_nonneg hq_nn _))
            (Nat.cast_nonneg _)) hmem
        rw [show n - m = n' by omega] at hsingle
        linarith
      have hchoose_eq : (n.factorial : ℝ) / ((n'.factorial : ℝ) * (m.factorial : ℝ)) =
          (n.choose m : ℝ) := by
        have hm_le : m ≤ n := by omega
        have hnat := Nat.choose_mul_factorial_mul_factorial hm_le
        rw [show n - m = n' by omega] at hnat
        have hcast : ((n.choose m : ℝ) * (m.factorial : ℝ) * (n'.factorial : ℝ)) = (n.factorial : ℝ) := by
          exact_mod_cast hnat
        have hden_pos : (0 : ℝ) < (n'.factorial : ℝ) * (m.factorial : ℝ) :=
          mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n')) (Nat.cast_pos.mpr (Nat.factorial_pos m))
        rw [div_eq_iff (ne_of_gt hden_pos)]
        linarith
      rcases eq_or_lt_of_le hq_nn with hq0 | hqpos
      · have hp_zero : ∀ i : Fin (d + 1), p i.castSucc = 0 := by
          intro i
          have hle : p i.castSucc ≤ ∑ j : Fin (d + 1), p j.castSucc :=
            Finset.single_le_sum (fun j _ => hp j.castSucc) (Finset.mem_univ i)
          linarith [hp i.castSucc]
        by_cases hn'0 : n' = 0
        · have hl_zero : ∀ i : Fin (d + 1), lam i.castSucc = 0 := by
            intro i
            have hle : lam i.castSucc ≤ ∑ j : Fin (d + 1), lam j.castSucc :=
              Finset.single_le_sum (f := fun j : Fin (d + 1) => lam j.castSucc)
                (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hmn : m = n := by omega
          rw [hfac_prod, hp_prod]
          simp only [hl_zero, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul,
            pow_zero, hmn]
          have hlast1 : p (Fin.last (d + 1)) = 1 := by linarith
          rw [hlast1, one_pow, mul_one, div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
        · have hex : ∃ i : Fin (d + 1), lam i.castSucc ≠ 0 := by
            by_contra hall; push Not at hall
            have : n' = 0 := by simp [n', hall]
            exact hn'0 this
          obtain ⟨i₀, hi₀⟩ := hex
          have hprod0 : ∏ i : Fin (d + 1), (p i.castSucc) ^ (lam i.castSucc) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hp_zero i₀, zero_pow hi₀])
          rw [hp_prod, hprod0, zero_mul, mul_zero]
          norm_num
      · let p' : Fin (d + 1) → ℝ := fun i => p i.castSucc / q
        have hp'_nn : ∀ i, 0 ≤ p' i := fun i => div_nonneg (hp i.castSucc) (le_of_lt hqpos)
        have hp'_sum : ∑ i : Fin (d + 1), p' i = 1 := by
          dsimp only [p']
          rw [← Finset.sum_div]
          exact div_self (ne_of_gt hqpos)
        have hih := multinomial_term_le_one_eq13 (d + 1) n' p' (fun i => lam i.castSucc)
          hp'_nn hp'_sum rfl
        have hprod_scale : ∏ i : Fin (d + 1), (p i.castSucc) ^ (lam i.castSucc) =
            q ^ n' * ∏ i : Fin (d + 1), (p' i) ^ (lam i.castSucc) := by
          have hpow : q ^ n' = ∏ i : Fin (d + 1), q ^ (lam i.castSucc) := by
            rw [← Finset.prod_pow_eq_pow_sum]
          rw [hpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hqpos)]
        have hfac_n'_pos : (0 : ℝ) < (n'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n')
        have hfac_m_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hfac_prod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), ((lam i.castSucc).factorial : ℝ) :=
          Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hsplit : ((n.factorial : ℝ) / (∏ i : Fin (d + 2), ((lam i).factorial : ℝ))) *
              (∏ i : Fin (d + 2), (p i) ^ (lam i)) =
            ((n.choose m : ℝ) * (p (Fin.last (d + 1))) ^ m * q ^ n') *
              (((n'.factorial : ℝ) / (∏ i : Fin (d + 1), ((lam i.castSucc).factorial : ℝ))) *
                (∏ i : Fin (d + 1), (p' i) ^ (lam i.castSucc))) := by
          rw [hfac_prod, hp_prod, hprod_scale, ← hchoose_eq]
          field_simp [ne_of_gt hfac_n'_pos, ne_of_gt hfac_m_pos, ne_of_gt hfac_prod_pos]
        rw [hsplit]
        have hleft_nn : 0 ≤ (n.choose m : ℝ) * (p (Fin.last (d + 1))) ^ m * q ^ n' :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp _) _)) (pow_nonneg hq_nn _)
        calc
          ((n.choose m : ℝ) * (p (Fin.last (d + 1))) ^ m * q ^ n') *
              (((n'.factorial : ℝ) / (∏ i : Fin (d + 1), ((lam i.castSucc).factorial : ℝ))) *
                (∏ i : Fin (d + 1), (p' i) ^ (lam i.castSucc)))
            ≤ ((n.choose m : ℝ) * (p (Fin.last (d + 1))) ^ m * q ^ n') * 1 :=
              mul_le_mul_of_nonneg_left hih hleft_nn
          _ ≤ 1 := by linarith

/-! ## Section VI: Lemma 6 Rate Function, Repaired Packing-Net Derivations, and Lemmas 7–11 -/

/-- The rate function `f(z) = z - ln(1 + z)` of Lemma 6 (p. 9 of `1508.01797v2`). -/
public noncomputable def rateFn (z : ℝ) : ℝ := z - Real.log (1 + z)

/-- Lemma 6 (first branch, p. 9 of `1508.01797v2`): for all `z ≥ 5`,
`f(z) = z - ln(1 + z) ≥ (1 + z) / 2`. -/
public theorem lemma6_rateFn_ge_half {z : ℝ} (hz : 5 ≤ z) :
    (1 + z) / 2 ≤ rateFn z := by
  unfold rateFn
  have hu : 6 ≤ 1 + z := by linarith
  have hu_pos : 0 < 1 + z := by linarith
  have hlog_div : Real.log ((1 + z) / 6) ≤ (1 + z) / 6 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_split : Real.log (1 + z) = Real.log 6 + Real.log ((1 + z) / 6) := by
    rw [Real.log_div (ne_of_gt hu_pos) (by norm_num)]
    ring
  have hlog6 : Real.log 6 ≤ 2 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith
    have := Real.log_le_log (by norm_num) h6
    rwa [Real.log_exp] at this
  linarith

/-- Lemma 6 (third branch, p. 9 of `1508.01797v2`): for all `z ∈ (-1, 0]`,
`f(z) = z - ln(1 + z) ≥ z² / 2`. -/
public theorem lemma6_rateFn_ge_sq_div_two {z : ℝ} (hz1 : -1 < z) (hz2 : z ≤ 0) :
    z ^ 2 / 2 ≤ rateFn z := by
  let g : ℝ → ℝ := fun t => t - Real.log (1 + t) - t ^ 2 / 2
  have hg_deriv : ∀ t ∈ Set.Ioc (-1 : ℝ) 0, HasDerivAt g (-(t ^ 2) / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using hadd.log h1
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    have htot := ((hasDerivAt_id t).sub hlog).sub hsq
    have hfun : ((id - fun s : ℝ => Real.log (1 + s)) - fun s : ℝ => s ^ 2 / 2) = g := by
      ext s; rfl
    rw [hfun] at htot
    convert htot using 1
    field_simp [h1]
    ring
  have hanti : AntitoneOn g (Set.Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1 : ℝ) 0) ?_ ?_ ?_
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (-1 : ℝ) 0 := Set.Ioo_subset_Ioc_self (by simpa [interior_Ioc] using ht)
      exact (hg_deriv t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (-1 : ℝ) 0 := Set.Ioo_subset_Ioc_self (by simpa [interior_Ioc] using ht)
      rw [(hg_deriv t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by linarith [ht'.1])
  have hg0 : g 0 ≤ g z := hanti ⟨hz1, hz2⟩ ⟨by norm_num, le_rfl⟩ hz2
  have hzero : g 0 = 0 := by simp [g]
  unfold rateFn
  dsimp only [g] at hg0 hzero
  linarith

/-- Lemma 6 (second branch, p. 9 & Appendix A p. 14 of `1508.01797v2`): for all `z ∈ (-1, 1]`,
`f(z) = z - ln(1 + z) ≥ (1 - ln 2) z²`. -/
public theorem lemma6_rateFn_ge_one_sub_log2_sq {z : ℝ} (hz1 : -1 < z) (hz2 : z ≤ 1) :
    (1 - Real.log 2) * z ^ 2 ≤ rateFn z := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlt := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h16 : (16 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]
      nlinarith
    have hlt := Real.log_lt_log (by norm_num) h16
    rw [Real.log_exp, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  by_cases hz0 : z ≤ 0
  · have h3 := lemma6_rateFn_ge_sq_div_two hz1 hz0
    nlinarith [sq_nonneg z]
  · push Not at hz0
    set c : ℝ := 1 - Real.log 2
    have hc_pos : 0 < c := by linarith
    have hc_lt : c < 1 / 2 := by linarith
    have hc_gt : 1 / 4 < c := by linarith
    set z0 : ℝ := 1 / (2 * c) - 1
    have hz0_pos : 0 < z0 := by
      have : 1 < 1 / (2 * c) := by rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
    have hz0_lt1 : z0 < 1 := by
      have : 1 / (2 * c) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    let g : ℝ → ℝ := fun t => t - Real.log (1 + t) - c * t ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (t * (1 / (1 + t) - 2 * c)) t := by
      intro t ht
      have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
      have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
        simpa using hadd.log h1
      have hsq : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul c
      have htot := ((hasDerivAt_id t).sub hlog).sub hsq
      have hfun : ((id - fun s : ℝ => Real.log (1 + s)) - fun s : ℝ => c * s ^ 2) = g := by
        ext s; rfl
      rw [hfun] at htot
      convert htot using 1
      field_simp [h1]
      ring
    by_cases hzz0 : z ≤ z0
    · have hmono : MonotoneOn g (Set.Icc 0 z0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z0) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t ⟨ht.1, le_trans ht.2 (le_of_lt hz0_lt1)⟩).continuousAt.continuousWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            have := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
            exact ⟨this.1, le_trans this.2 (le_of_lt hz0_lt1)⟩
          exact (hg_deriv t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc 0 z0 := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          rw [(hg_deriv t ⟨ht'.1, le_trans ht'.2 (le_of_lt hz0_lt1)⟩).deriv]
          have h1t : 0 < 1 + t := by linarith [ht'.1]
          have hfac : 0 ≤ 1 / (1 + t) - 2 * c := by
            have hle : 1 + t ≤ 1 / (2 * c) := by linarith [ht'.2]
            have h2c : 2 * c * (1 + t) ≤ 1 := by rwa [le_div_iff₀ (by linarith), mul_comm] at hle
            rw [sub_nonneg, le_div_iff₀ h1t]
            linarith
          exact mul_nonneg ht'.1 hfac
      have hge := hmono ⟨le_rfl, le_of_lt hz0_pos⟩ ⟨le_of_lt hz0, hzz0⟩ (le_of_lt hz0)
      have hg0 : g 0 = 0 := by simp [g]
      unfold rateFn
      dsimp only [g, c] at hge hg0
      linarith
    · push Not at hzz0
      have hanti : AntitoneOn g (Set.Icc z0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc z0 1) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t ⟨le_trans (le_of_lt hz0_pos) ht.1, ht.2⟩).continuousAt.continuousWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            have := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
            exact ⟨le_trans (le_of_lt hz0_pos) this.1, this.2⟩
          exact (hg_deriv t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc z0 1 := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          have ht0 : 0 ≤ t := le_trans (le_of_lt hz0_pos) ht'.1
          rw [(hg_deriv t ⟨ht0, ht'.2⟩).deriv]
          have h1t : 0 < 1 + t := by linarith
          have hfac : 1 / (1 + t) - 2 * c ≤ 0 := by
            have hge : 1 / (2 * c) ≤ 1 + t := by linarith [ht'.1]
            have h2c : 1 ≤ 2 * c * (1 + t) := by rwa [div_le_iff₀ (by linarith), mul_comm] at hge
            rw [sub_nonpos, div_le_iff₀ h1t]
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos ht0 hfac
      have hge := hanti ⟨le_of_lt hzz0, hz2⟩ ⟨le_of_lt hz0_lt1, le_rfl⟩ hz2
      have hg1 : g 1 = 0 := by simp [g, c]; norm_num
      unfold rateFn
      dsimp only [g, c] at hge hg1
      linarith

/-- Repaired p. 10 Eq. (31) of `1508.01797v2` (Packing Nets II & III): from Eq. (30)
(`trAA + trCC = r`, `trBB + trDD = d - r`, `trCC + trDD = d - r`) and
`α = (1 + t)/(2 r)`, `β = (1 - t)/(2(d - r))`, the trace inner product with `diag(-I_r, I_{d-r})`
with corrected signs `+ r α - (d - r) β` equals
`2 (α - β) trCC = ((1 + t)/r - (1 - t)/(d - r)) trCC`. -/
public theorem repaired_eq31_trace_distance_lower
    {d r t trAA trBB trCC trDD : ℝ} (hr : r ≠ 0) (hdr : d - r ≠ 0)
    (h1 : trAA + trCC = r) (h2 : trBB + trDD = d - r) (h3 : trCC + trDD = d - r) :
    let α := (1 + t) / (2 * r)
    let β := (1 - t) / (2 * (d - r))
    α * (trCC - trAA) + β * (trDD - trBB) + r * α - (d - r) * β =
      2 * (α - β) * trCC ∧
    2 * (α - β) * trCC = ((1 + t) / r - (1 - t) / (d - r)) * trCC := by
  intro α β
  constructor
  · have hAA : trAA = r - trCC := by linarith
    have hDD : trDD = d - r - trCC := by linarith
    have hBB : trBB = trCC := by linarith
    rw [hAA, hDD, hBB]
    ring
  · dsimp only [α, β]
    field_simp [hr, hdr]

/-- Lemma 7 (p. 10 of `1508.01797v2`): binary entropy satisfies `H(z) ≤ z ln(e / z)` for
`z ∈ (0, 1)`, yielding the Packing Net I Holevo upper bound
`χ₀ ≤ H(t²) + t² ln((d - r) / r) ≤ t² ln(e d / (t² r))` for `0 < t < 1` and `0 < r < d`. -/
public theorem lemma7_holevo_bound {t d r : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (hrd : r < d) :
    binaryEntropy (t ^ 2) ≤ t ^ 2 * Real.log (Real.exp 1 / t ^ 2) ∧
    binaryEntropy (t ^ 2) + t ^ 2 * Real.log ((d - r) / r) ≤
      t ^ 2 * Real.log (Real.exp 1 * d / (t ^ 2 * r)) := by
  have hz0 : 0 < t ^ 2 := sq_pos_of_pos ht0
  have hz1 : t ^ 2 < 1 := by nlinarith
  have h1mz : 0 < 1 - t ^ 2 := by linarith
  have hpart : binaryEntropy (t ^ 2) ≤ t ^ 2 * Real.log (Real.exp 1 / t ^ 2) := by
    unfold binaryEntropy
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1mz)
    rw [Real.log_div one_ne_zero (ne_of_gt h1mz), Real.log_one, zero_sub] at hlog
    have hmul : (1 - t ^ 2) * (-Real.log (1 - t ^ 2)) ≤ t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt h1mz)
      have h2 : (1 - t ^ 2) * (1 / (1 - t ^ 2) - 1) = t ^ 2 := by field_simp [ne_of_gt h1mz]; ring
      linarith
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hz0), Real.log_exp]
    linarith
  refine ⟨hpart, ?_⟩
  have hdr_pos : 0 < d - r := by linarith
  have hd_pos : 0 < d := by linarith
  have hlog_mono : Real.log ((d - r) / r) ≤ Real.log (d / r) :=
    Real.log_le_log (div_pos hdr_pos hr) (div_le_div_of_nonneg_right (by linarith) (le_of_lt hr))
  have hcombine : Real.log (Real.exp 1 / t ^ 2) + Real.log (d / r) =
      Real.log (Real.exp 1 * d / (t ^ 2 * r)) := by
    rw [← Real.log_mul (ne_of_gt (div_pos (Real.exp_pos 1) hz0)) (ne_of_gt (div_pos hd_pos hr)),
      div_mul_div_comm]
  calc
    binaryEntropy (t ^ 2) + t ^ 2 * Real.log ((d - r) / r)
      ≤ t ^ 2 * Real.log (Real.exp 1 / t ^ 2) + t ^ 2 * Real.log (d / r) :=
        add_le_add hpart (mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hz0))
    _ = t ^ 2 * (Real.log (Real.exp 1 / t ^ 2) + Real.log (d / r)) := by ring
    _ = t ^ 2 * Real.log (Real.exp 1 * d / (t ^ 2 * r)) := by rw [hcombine]

/-- Lemma 8 (p. 10 of `1508.01797v2`): for every `t ∈ [0, 1)`, the Packing Net II Holevo
information per copy satisfies `ln 2 - H((1 + t) / 2) ≤ t²`. -/
public theorem lemma8_holevo_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log 2 - binaryEntropy ((1 + t) / 2) ≤ t ^ 2 := by
  unfold binaryEntropy
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hsub : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  rw [hsub, Real.log_div (ne_of_gt h1p) (by norm_num), Real.log_div (ne_of_gt h1m) (by norm_num)]
  have hlog_p : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos h1p; linarith
  have hlog_m : Real.log (1 - t) ≤ -t := by
    have := Real.log_le_sub_one_of_pos h1m; linarith
  have h1 : (1 + t) * Real.log (1 + t) ≤ (1 + t) * t :=
    mul_le_mul_of_nonneg_left hlog_p (le_of_lt h1p)
  have h2 : (1 - t) * Real.log (1 - t) ≤ (1 - t) * (-t) :=
    mul_le_mul_of_nonneg_left hlog_m (le_of_lt h1m)
  linarith

/-- Lemma 11 (p. 12 of `1508.01797v2`): key algebraic and logarithmic inequalities for the
independent-measurement Holevo upper bound `4 (n t² / r) ln(2 / t)` when `0 < t < 1 / 3` and
`d ≥ 3`:
(1) for `1 ≤ r ≤ d - 1` and `0 ≤ v ≤ d`,
    `((d - r - 1)/(r d (d - 1))) · (d - v)² / (t d + (d - t d - 1) v) ≤ (1 / r) / (t + v / 3)`;
(2) `3 ln(1 + 1 / t) + 1 < 4 ln(2 / t)`. -/
public theorem lemma11_holevo_inequalities {t d r v : ℝ}
    (ht0 : 0 < t) (ht3 : t < 1 / 3) (hd : 3 ≤ d) (hr1 : 1 ≤ r) (hrd : r ≤ d - 1)
    (hv0 : 0 ≤ v) (hvd : v ≤ d) :
    ((d - r - 1) / (r * d * (d - 1))) * ((d - v) ^ 2 / (t * d + (d - t * d - 1) * v)) ≤
      (1 / r) * (1 / (t + v / 3)) ∧
    3 * Real.log (1 + 1 / t) + 1 < 4 * Real.log (2 / t) := by
  constructor
  · have hr_pos : 0 < r := by linarith
    have hd_pos : 0 < d := by linarith
    have hd1_pos : 0 < d - 1 := by linarith
    have hcoeff : d - r - 1 ≤ d - 1 := by linarith
    have hcoeff_nn : 0 ≤ d - r - 1 := by linarith
    have hden1 : 0 < t + v / 3 := by linarith
    have hden2 : d * (t + v / 3) ≤ t * d + (d - t * d - 1) * v := by
      have hcoef_v : d / 3 ≤ d - t * d - 1 := by nlinarith
      nlinarith
    have hden2_pos : 0 < t * d + (d - t * d - 1) * v := lt_of_lt_of_le (mul_pos hd_pos hden1) hden2
    have hnum_le : (d - v) ^ 2 ≤ d ^ 2 := by nlinarith
    have hstep1 : (d - r - 1) / (r * d * (d - 1)) ≤ 1 / (r * d) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos hr_pos hd_pos) hd1_pos) (mul_pos hr_pos hd_pos)]
      nlinarith [mul_pos hr_pos hd_pos]
    have hstep2 : (d - v) ^ 2 / (t * d + (d - t * d - 1) * v) ≤ d / (t + v / 3) := by
      rw [div_le_div_iff₀ hden2_pos hden1]
      calc
        (d - v) ^ 2 * (t + v / 3) ≤ d ^ 2 * (t + v / 3) :=
          mul_le_mul_of_nonneg_right hnum_le (le_of_lt hden1)
        _ = d * (d * (t + v / 3)) := by ring
        _ ≤ d * (t * d + (d - t * d - 1) * v) :=
          mul_le_mul_of_nonneg_left hden2 (le_of_lt hd_pos)
    have hleft_nn : 0 ≤ (d - v) ^ 2 / (t * d + (d - t * d - 1) * v) :=
      div_nonneg (sq_nonneg _) (le_of_lt hden2_pos)
    calc
      ((d - r - 1) / (r * d * (d - 1))) * ((d - v) ^ 2 / (t * d + (d - t * d - 1) * v))
        ≤ (1 / (r * d)) * ((d - v) ^ 2 / (t * d + (d - t * d - 1) * v)) :=
          mul_le_mul_of_nonneg_right hstep1 hleft_nn
      _ ≤ (1 / (r * d)) * (d / (t + v / 3)) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (1 / r) * (1 / (t + v / 3)) := by field_simp [ne_of_gt hr_pos, ne_of_gt hd_pos, ne_of_gt hden1]
  · have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1t : 0 < 1 + 1 / t := by positivity
    have h2t : 0 < 2 / t := by positivity
    have hprod_pos : 0 < t * (1 + t) ^ 3 := by positivity
    have hprod_lt : t * (1 + t) ^ 3 < 1 := by
      have h1 : 1 + t < 4 / 3 := by linarith
      have h2 : (1 + t) ^ 3 < (4 / 3) ^ 3 := by nlinarith [sq_nonneg (1 + t)]
      nlinarith
    have hratio : Real.exp 1 < (2 / t) ^ 4 / (1 + 1 / t) ^ 3 := by
      have hsimp : (2 / t) ^ 4 / (1 + 1 / t) ^ 3 = 16 / (t * (1 + t) ^ 3) := by
        have ht_ne : t ≠ 0 := ne_of_gt ht0
        have h1t_ne : 1 + t ≠ 0 := ne_of_gt (by linarith)
        field_simp [ht_ne, h1t_ne]
        ring
      rw [hsimp, lt_div_iff₀ hprod_pos]
      nlinarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hratio
    rw [Real.log_exp, Real.log_div (ne_of_gt (pow_pos h2t 4)) (ne_of_gt (pow_pos h1t 3)),
      Real.log_pow, Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    linarith

/-- Assembly of Theorems 2 & 4 (Fano + Holevo copy-complexity lower bounds of `1508.01797v2`):
for a packing net of size `N` (`ln N ≥ L`) and `n`-copy Holevo capacity bounded by `n * χ₀`,
if Fano's inequality gives `n * χ₀ ≥ c * L`, then `n ≥ c * L / χ₀`. Specializing to Packing
Nets I, II, and independent-measurement Lemma 11 yields `Ω(d r / (ε² ln(d/(r ε))))`,
`Ω(d² / ε²)`, and `Ω(d r² / (ε² ln(1 / ε)))`. -/
public theorem fano_holevo_copy_lower_bound {n χ₀ L c : ℝ}
    (hχ : 0 < χ₀) (hFano : c * L ≤ n * χ₀) :
    c * L / χ₀ ≤ n := by
  rwa [div_le_iff₀ hχ]

/-! ## Source Errata Witnesses (`e001` pp. 9–10 Eqs. (27), (31); `e002` pp. 12, 14 Jacobian & Lemma 6/13 domain) -/

/-- Witness for confirmed source erratum `e001` on pp. 9–10 of `1508.01797v2`:
(1) p. 9 Eq. (27) derivation prints `(2,2)` block `(γ A A† - I) E` instead of `γ(A A† - I) E`;
at `A = 1, t = 1/2, r = 1` (`γ = 1/4`), the true factor is `0` while the printed factor is `-3/4 ≠ 0`;
(2) p. 10 Eq. (31) derivation prints reversed signs `+(d - r) β - r α` instead of `+ r α - (d - r) β`,
which at `U = I` (`trCC = 0, trAA = r, trDD = d - r, trBB = 0`) equals `-2 t < 0` instead of `0`
for every `t > 0`. -/
public theorem erratum_e001_p9_eq27_and_p10_eq31_matrix_derivations :
    (let γ : ℝ := (1 / 2 : ℝ) ^ 2 / 1
     γ * (1 - 1) = 0 ∧ γ * 1 - 1 = -3 / 4 ∧ γ * 1 - 1 ≠ γ * (1 - 1)) ∧
    (∀ (d r t : ℝ), r ≠ 0 → d - r ≠ 0 → 0 < t →
      let α := (1 + t) / (2 * r)
      let β := (1 - t) / (2 * (d - r))
      α * (0 - r) + β * ((d - r) - 0) + (d - r) * β - r * α = -2 * t ∧
      α * (0 - r) + β * ((d - r) - 0) + (d - r) * β - r * α < 0) := by
  constructor
  · norm_num
  · intro d r t hr hdr ht α β
    have hval : α * (0 - r) + β * ((d - r) - 0) + (d - r) * β - r * α = -2 * t := by
      dsimp only [α, β]
      field_simp [hr, hdr]
      ring
    exact ⟨hval, by linarith⟩

/-- Witness for confirmed source erratum `e002` on pp. 12 and 14 of `1508.01797v2`:
(1) p. 12 below Eq. (40) writes `dθ = u^{-1/2}(1 - u)^{-1/2} du` for `u = cos² θ`, omitting
the factor `1/2`: at `u = 1/2`, the true Jacobian `1 / (2 √(u(1 - u)))` equals `1` whereas the
printed `1 / √(u(1 - u))` equals `2 ≠ 1`;
(2) p. 14 Proof of Lemma 6 asserts `Pr[Z ≥ 1 + z] ≤ e^{-ξ(1 + z)} (1 - ξ/(pq))^{-pq}` "For any
`ξ > 0` and `z > 0`", which for `p = q = 1, ξ = 2 > 0, z = 1 > 0` evaluates to `-e^{-4} < 0`
(strictly negative, impossible as a probability upper bound), and Lemma 13 asserts the Gaussian
MGF inequality "For any real number `ξ`" even though `1 - ξ ≤ 0` for all `ξ ≥ 1`. -/
public theorem erratum_e002_p12_jacobian_and_p14_lemma6_lemma13_domain :
    (let u : ℝ := 1 / 2
     1 / (2 * Real.sqrt (u * (1 - u))) = 1 ∧
     1 / Real.sqrt (u * (1 - u)) = 2 ∧
     1 / (2 * Real.sqrt (u * (1 - u))) ≠ 1 / Real.sqrt (u * (1 - u))) ∧
    (let ξ : ℝ := 2; let p : ℝ := 1; let q : ℝ := 1; let z : ℝ := 1
     0 < ξ ∧ 0 < z ∧
     Real.exp (-ξ * (1 + z)) * (1 - ξ / (p * q))⁻¹ < 0) ∧
    (∀ ξ : ℝ, 1 ≤ ξ → 1 - ξ ≤ 0) := by
  refine ⟨?_, ?_, fun ξ hξ => by linarith⟩
  · dsimp only
    have hrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt]
    norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hpos : 0 < Real.exp (-(2 : ℝ) * (1 + 1)) := Real.exp_pos _
    have hneg : (1 - (2 : ℝ) / (1 * 1))⁻¹ = -1 := by norm_num
    rw [hneg]
    linarith

end QatlibQuantumMeasurement.Papers.SampleOpt15
