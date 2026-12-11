module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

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

end QatlibQuantumMeasurement.Papers.SampleOpt15
