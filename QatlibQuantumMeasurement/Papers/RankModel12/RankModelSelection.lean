module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Rank-based model selection for multiple ions quantum tomography

Algebraic identities from Guta, Kypraios and Dryden, *Rank-based model selection for multiple
ions quantum tomography*, arXiv:1206.4032v1 (fixed edition).

The file formalises the algebraic core of the rank-based AIC/BIC model selection of §4:

* `rankParamCount` — the parameter count `r (2 d - r) - 1` of a rank-`r` density matrix on
  `ℂ^dim` (§4.2), with its expanded form `2 d r - r^2 - 1`, its deficit `(d - r)^2` from the
  full-rank count `d^2 - 1`, its rank-one value `2 d - 2`, and its increment `2 (d - r) - 1`
  per added rank, which yields strict monotonicity in the rank;
* `aic`, `bic` — the Akaike and Bayesian information criteria `-2 log L + 2 k` and
  `-2 log L + k log n` (§4.1.1, §4.1.2), with same-likelihood comparisons, the
  gain-versus-penalty reformulation of a comparison, and the dominance of the BIC penalty
  over the AIC penalty when `log n ≥ 2`;
* `nested_logLikelihood_mono` — monotonicity of the maximised log-likelihood under nesting of
  the model family, the basis of the rank selection of §4.3;
* `RankModel` — a data-only record for a fixed-rank model, together with the `Prop`-valued
  AIC preference predicate `aicPreferred`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.RankModel12

/-- Number of free real parameters of a rank-`rank` density matrix on `ℂ^dim`:
`rank * (2 * dim - rank) - 1` (arXiv:1206.4032v1 §4.2): `2 * dim * rank` real entries of a
Cholesky factor, minus the `rank ^ 2` unitary gauge parameters, minus the trace normalisation.
-/
public noncomputable def rankParamCount (dim rank : ℕ) : ℝ :=
  (rank : ℝ) * (2 * (dim : ℝ) - (rank : ℝ)) - 1

/-- Expanded parameter count of arXiv:1206.4032v1 §4.2:
`r (2 d - r) - 1 = 2 d r - r ^ 2 - 1`. -/
public theorem rankParamCount_expand (dim rank : ℕ) :
    rankParamCount dim rank = 2 * (dim : ℝ) * (rank : ℝ) - (rank : ℝ) ^ 2 - 1 := by
  simp only [rankParamCount]
  ring

/-- Full rank `rank = dim`: `dim ^ 2 - 1` free parameters, the dimension of the space of
`dim × dim` density matrices minus the trace constraint (arXiv:1206.4032v1 §2, §4.2). -/
public theorem rankParamCount_self (dim : ℕ) :
    rankParamCount dim dim = (dim : ℝ) ^ 2 - 1 := by
  simp only [rankParamCount]
  ring

/-- Rank one (pure states): `2 dim - 2` free parameters, the real dimension of the pure-state
manifold of `ℂ^dim` (arXiv:1206.4032v1 §3, §4.2). -/
public theorem rankParamCount_one (dim : ℕ) :
    rankParamCount dim 1 = 2 * (dim : ℝ) - 2 := by
  simp only [rankParamCount, Nat.cast_one]
  ring

/-- Deficit from full rank: `r (2 d - r) - 1 = d ^ 2 - 1 - (d - r) ^ 2`
(arXiv:1206.4032v1 §4.2). -/
public theorem rankParamCount_deficit (dim rank : ℕ) :
    rankParamCount dim rank = (dim : ℝ) ^ 2 - 1 - ((dim : ℝ) - (rank : ℝ)) ^ 2 := by
  simp only [rankParamCount]
  ring

/-- Raising the rank from `rank` to `rank + 1` adds `2 (dim - rank) - 1` parameters
(arXiv:1206.4032v1 §4.2). -/
public theorem rankParamCount_succ_sub (dim rank : ℕ) :
    rankParamCount dim (rank + 1) - rankParamCount dim rank
      = 2 * ((dim : ℝ) - (rank : ℝ)) - 1 := by
  simp only [rankParamCount, Nat.cast_add, Nat.cast_one]
  ring

/-- The parameter count is strictly increasing in the rank up to the full rank `dim`
(arXiv:1206.4032v1 §4.2): each added rank contributes `2 (dim - rank) - 1 ≥ 1` parameters. -/
public theorem rankParamCount_strictMono {dim rank : ℕ} (h : rank + 1 ≤ dim) :
    rankParamCount dim rank < rankParamCount dim (rank + 1) := by
  have hle : (rank : ℝ) + 1 ≤ (dim : ℝ) := by
    have h' : ((rank + 1 : ℕ) : ℝ) ≤ (dim : ℝ) := Nat.cast_le.mpr h
    simpa using h'
  have hdiff := rankParamCount_succ_sub dim rank
  have hpos : (0 : ℝ) < 2 * ((dim : ℝ) - (rank : ℝ)) - 1 := by linarith
  linarith

/-- The Akaike information criterion `AIC = -2 log L + 2 k` for a model with `k` free
parameters and maximised log-likelihood `logL` (arXiv:1206.4032v1 §4.1.1). -/
public noncomputable def aic (logL k : ℝ) : ℝ :=
  -2 * logL + 2 * k

/-- The Bayesian information criterion `BIC = -2 log L + k log n` for a model with `k` free
parameters, maximised log-likelihood `logL` and `n` measurement repetitions
(arXiv:1206.4032v1 §4.1.2). -/
public noncomputable def bic (logL k n : ℝ) : ℝ :=
  -2 * logL + k * Real.log n

/-- `AIC = 2 (k - log L)` (arXiv:1206.4032v1 §4.1.1). -/
public theorem aic_eq (logL k : ℝ) : aic logL k = 2 * (k - logL) := by
  simp only [aic]
  ring

/-- `BIC = k log n - 2 log L` (arXiv:1206.4032v1 §4.1.2). -/
public theorem bic_eq (logL k n : ℝ) : bic logL k n = k * Real.log n - 2 * logL := by
  simp only [bic]
  ring

/-- At equal maximised log-likelihood, AIC prefers the model with fewer parameters:
`AIC(L, k₁) < AIC(L, k₂) ↔ k₁ < k₂` (arXiv:1206.4032v1 §4.1.1). -/
public theorem aic_lt_iff_lt {logL k1 k2 : ℝ} :
    aic logL k1 < aic logL k2 ↔ k1 < k2 := by
  simp only [aic]
  constructor <;> intro h <;> linarith

/-- At equal maximised log-likelihood and `log n > 0` (i.e. `n > 1`), BIC prefers the model
with fewer parameters: `BIC(L, k₁, n) < BIC(L, k₂, n) ↔ k₁ < k₂`
(arXiv:1206.4032v1 §4.1.2). -/
public theorem bic_lt_iff_lt {logL k1 k2 n : ℝ} (hn : 0 < Real.log n) :
    bic logL k1 n < bic logL k2 n ↔ k1 < k2 := by
  have hiff : bic logL k1 n < bic logL k2 n ↔ k1 * Real.log n < k2 * Real.log n := by
    simp only [bic]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h
    by_contra hge
    have hle : k2 ≤ k1 := le_of_not_gt hge
    have : k2 * Real.log n ≤ k1 * Real.log n := mul_le_mul_of_nonneg_right hle (le_of_lt hn)
    linarith
  · intro h
    exact mul_lt_mul_of_pos_right h hn

/-- At equal parameter count, AIC decreases with the maximised log-likelihood:
`AIC(L₁, k) < AIC(L₂, k) ↔ L₂ < L₁` (arXiv:1206.4032v1 §4.1.1). -/
public theorem aic_lt_iff_logL_gt {L1 L2 k : ℝ} :
    aic L1 k < aic L2 k ↔ L2 < L1 := by
  simp only [aic]
  constructor <;> intro h <;> linarith

/-- At equal parameter count, BIC decreases with the maximised log-likelihood:
`BIC(L₁, k, n) < BIC(L₂, k, n) ↔ L₂ < L₁` (arXiv:1206.4032v1 §4.1.2). -/
public theorem bic_lt_iff_logL_gt {L1 L2 k n : ℝ} :
    bic L1 k n < bic L2 k n ↔ L2 < L1 := by
  simp only [bic]
  constructor <;> intro h <;> linarith

/-- AIC comparison as likelihood gain versus penalty: `AIC(L₁, k₁) ≤ AIC(L₂, k₂)` exactly when
`2 (L₂ - L₁) ≤ 2 (k₂ - k₁)` (arXiv:1206.4032v1 §4.1.1, §4.3). -/
public theorem aic_le_iff_gain {L1 L2 k1 k2 : ℝ} :
    aic L1 k1 ≤ aic L2 k2 ↔ 2 * (L2 - L1) ≤ 2 * (k2 - k1) := by
  simp only [aic]
  constructor <;> intro h <;> linarith

/-- BIC comparison as likelihood gain versus penalty: `BIC(L₁, k₁, n) ≤ BIC(L₂, k₂, n)` exactly
when `2 (L₂ - L₁) ≤ k₂ log n - k₁ log n` (arXiv:1206.4032v1 §4.1.2, §4.3). -/
public theorem bic_le_iff_gain {L1 L2 k1 k2 n : ℝ} :
    bic L1 k1 n ≤ bic L2 k2 n ↔ 2 * (L2 - L1) ≤ k2 * Real.log n - k1 * Real.log n := by
  simp only [bic]
  constructor <;> intro h <;> linarith

/-- For `log n ≥ 2` and `k ≥ 0` the BIC penalty dominates the AIC penalty, `2 k ≤ k log n`
(arXiv:1206.4032v1 §4.1.1, §4.1.2), so BIC penalises extra parameters at least as strongly
as AIC. -/
public theorem aic_penalty_le_bic_penalty {k n : ℝ} (hk : 0 ≤ k) (hn : 2 ≤ Real.log n) :
    2 * k ≤ k * Real.log n := by
  have h : 2 * k ≤ Real.log n * k := mul_le_mul_of_nonneg_right hn hk
  rwa [mul_comm (Real.log n) k] at h

/-- The AIC penalty increment when the rank is raised from `rank` to `rank + 1` is
`4 (dim - rank) - 2` (arXiv:1206.4032v1 §4.1.1, §4.2). -/
public theorem aic_penalty_rank_succ (dim rank : ℕ) :
    2 * rankParamCount dim (rank + 1) - 2 * rankParamCount dim rank
      = 4 * ((dim : ℝ) - (rank : ℝ)) - 2 := by
  have h := rankParamCount_succ_sub dim rank
  linarith

/-- The BIC penalty increment when the rank is raised from `rank` to `rank + 1` is
`(2 (dim - rank) - 1) log n` (arXiv:1206.4032v1 §4.1.2, §4.2). -/
public theorem bic_penalty_rank_succ (dim rank : ℕ) (n : ℝ) :
    rankParamCount dim (rank + 1) * Real.log n - rankParamCount dim rank * Real.log n
      = (2 * ((dim : ℝ) - (rank : ℝ)) - 1) * Real.log n := by
  have h := rankParamCount_succ_sub dim rank
  calc
    rankParamCount dim (rank + 1) * Real.log n - rankParamCount dim rank * Real.log n
        = (rankParamCount dim (rank + 1) - rankParamCount dim rank) * Real.log n := by
          ring
    _ = (2 * ((dim : ℝ) - (rank : ℝ)) - 1) * Real.log n := by rw [h]

/-- With equal maximised log-likelihoods, AIC prefers the lower-rank model whenever the rank is
not yet maximal, since the parameter count is strictly increasing in the rank
(arXiv:1206.4032v1 §4.1.1, §4.2). -/
public theorem aic_prefers_lower_rank {dim rank : ℕ} (h : rank + 1 ≤ dim) {logL : ℝ} :
    aic logL (rankParamCount dim rank) < aic logL (rankParamCount dim (rank + 1)) := by
  rw [aic_lt_iff_lt]
  exact rankParamCount_strictMono h

/-- With equal maximised log-likelihoods and `log n > 0`, BIC prefers the lower-rank model
(arXiv:1206.4032v1 §4.1.2, §4.2). -/
public theorem bic_prefers_lower_rank {dim rank : ℕ} (h : rank + 1 ≤ dim) {logL n : ℝ}
    (hn : 0 < Real.log n) :
    bic logL (rankParamCount dim rank) n < bic logL (rankParamCount dim (rank + 1)) n := by
  rw [bic_lt_iff_lt hn]
  exact rankParamCount_strictMono h

/-- Nested-model monotonicity of the maximised log-likelihood (arXiv:1206.4032v1 §4, eq. (6)):
if `S1` is contained in `S2` and `rho2` maximises the log-likelihood over `S2`, then the
log-likelihood at any point of `S1` is at most the maximum over `S2`; hence the maximised
log-likelihood cannot decrease when the rank, and with it the model family, grows. -/
public theorem nested_logLikelihood_mono {α : Type*} (logL : α → ℝ) (S1 S2 : Set α)
    (hsub : S1 ⊆ S2) (rho1 rho2 : α) (h1 : rho1 ∈ S1)
    (hmax : ∀ x, x ∈ S2 → logL x ≤ logL rho2) :
    logL rho1 ≤ logL rho2 :=
  hmax rho1 (hsub h1)

/-- A fixed-rank model for multiple-ions tomography data: Hilbert-space dimension `dim`,
density-matrix rank `rank` and number of measurement repetitions `samples`
(arXiv:1206.4032v1 §4.2, §4.3). Data-only; the model-selection predicates are separate
`Prop`-valued definitions. -/
public structure RankModel where
  /-- Hilbert-space dimension `d = 2 ^ k` for `k` ions. -/
  dim : ℕ
  /-- Rank `r` of the fitted density matrix. -/
  rank : ℕ
  /-- Number of measurement repetitions per setting. -/
  samples : ℕ

/-- Number of free real parameters of a fixed-rank model, `r (2 d - r) - 1`
(arXiv:1206.4032v1 §4.2). -/
public noncomputable def modelParamCount (M : RankModel) : ℝ :=
  rankParamCount M.dim M.rank

/-- AIC of a fixed-rank model at maximised log-likelihood `logL`
(arXiv:1206.4032v1 §4.1.1, §4.3). -/
public noncomputable def modelAIC (M : RankModel) (logL : ℝ) : ℝ :=
  aic logL (modelParamCount M)

/-- BIC of a fixed-rank model at maximised log-likelihood `logL`, with `samples` repetitions
(arXiv:1206.4032v1 §4.1.2, §4.3). -/
public noncomputable def modelBIC (M : RankModel) (logL : ℝ) : ℝ :=
  bic logL (modelParamCount M) (M.samples : ℝ)

/-- The AIC preference predicate: model `M1` has AIC no larger than model `M2` at the given
maximised log-likelihoods (arXiv:1206.4032v1 §4.1.1). A `Prop`-valued definition kept
separate from the data-only `RankModel` structure. -/
public def aicPreferred (M1 M2 : RankModel) (logL1 logL2 : ℝ) : Prop :=
  modelAIC M1 logL1 ≤ modelAIC M2 logL2

/-- AIC preference among fixed-rank models is the likelihood gain versus penalty comparison of
arXiv:1206.4032v1 §4.1.1 and §4.3. -/
public theorem aicPreferred_iff_gain (M1 M2 : RankModel) (logL1 logL2 : ℝ) :
    aicPreferred M1 M2 logL1 logL2 ↔
      2 * (logL2 - logL1) ≤ 2 * (modelParamCount M2 - modelParamCount M1) := by
  simp only [aicPreferred, modelAIC]
  exact aic_le_iff_gain

end QatlibQuantumMeasurement.Papers.RankModel12

end
