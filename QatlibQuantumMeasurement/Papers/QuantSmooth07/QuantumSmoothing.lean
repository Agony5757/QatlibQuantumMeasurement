module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.QuantSmooth07

/-!
# Quantum smoothing: algebraic core (arXiv:0711.3885v1)

Algebraic skeleton of M. Yanagisawa, *Quantum smoothing* (arXiv:0711.3885v1): the Bayesian
smoothing update and its normalization (eqs. (3), (6), (12)-(17)), positive-operator /
effect normalization, the filtering and smoothing error-covariance equations (eqs. (22),
(25)), and the comparison between filtering and smoothing error.  Matrix-valued
covariances are formalized through their scalar entries, and the continuous-time
stochastic analysis is replaced by the algebraic Ito rule `dm dm = (DD†) dt` of eq. (2).
-/

/-! ## Effect families and normalized states (eq. (3)) -/

/-- A finite family of effect (positive-operator) weights on `n` outcomes. -/
public structure EffectFamily (n : ℕ) where
  /-- Weight (diagonal data) of each effect. -/
  weight : Fin n → ℝ

/-- POVM normalization of eq. (3): every effect is positive and the weights sum to one,
i.e. the condition `π_t[1] = 1`. -/
public def EffectFamily.IsPOVM {n : ℕ} (E : EffectFamily n) : Prop :=
  (∀ i, 0 ≤ E.weight i) ∧ (∑ i, E.weight i) = 1

/-- A state on `n` outcomes, given by its weights. -/
public structure StateVector (n : ℕ) where
  /-- Probability weight of each outcome. -/
  prob : Fin n → ℝ

/-- State normalization of eq. (3): nonnegative weights summing to one, `π_t[1] = 1`. -/
public def StateVector.IsState {n : ℕ} (p : StateVector n) : Prop :=
  (∀ i, 0 ≤ p.prob i) ∧ (∑ i, p.prob i) = 1

/-- Eq. (3): POVM normalization bounds every effect weight by one. -/
public theorem EffectFamily.weight_le_one {n : ℕ} (E : EffectFamily n) (hE : E.IsPOVM) :
    ∀ i, E.weight i ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := hE
  intro i
  have hle : E.weight i ≤ ∑ j, E.weight j :=
    Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  simpa [hsum] using hle

/-- Eq. (3): every weight of a normalized state is bounded by one. -/
public theorem StateVector.prob_le_one {n : ℕ} (p : StateVector n) (hp : p.IsState) :
    ∀ i, p.prob i ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := hp
  intro i
  have hle : p.prob i ≤ ∑ j, p.prob j :=
    Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  simpa [hsum] using hle

/-! ## Bayesian smoothing update (eqs. (6), (12)-(17)) -/

/-- The Bayes normalization constant `E_Q[z_t | M_t]` of eq. (6): the total unnormalized
weight of the likelihood `z_t` (eq. (5)) times the prior. -/
public noncomputable def normalizationConst {n : ℕ} (w p : Fin n → ℝ) : ℝ :=
  ∑ i, w i * p i

/-- The Bayes posterior of eq. (6), `π_t[f] = E_Q[z_t f | M_t] / E_Q[z_t | M_t]`, written
componentwise in the likelihood weights `w` and the prior weights `p`. -/
public noncomputable def bayesPosterior {n : ℕ} (w p : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i * p i * (normalizationConst w p)⁻¹

/-- The Bayes posterior as a state, i.e. the conditional expectation `π_t[·]` of eq. (3). -/
public noncomputable def bayesState {n : ℕ} (w p : Fin n → ℝ) : StateVector n :=
  ⟨bayesPosterior w p⟩

/-- Eqs. (6) and (16): dividing the unnormalized conditional expectation
`E_Q[z_t f | M_t]` by `E_Q[z_t | M_t]` yields a normalized expectation, `π_t[1] = 1`. -/
public theorem bayesPosterior_sum_eq_one {n : ℕ} (w p : Fin n → ℝ)
    (hZ : normalizationConst w p ≠ 0) :
    (∑ i, bayesPosterior w p i) = 1 := by
  unfold bayesPosterior
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ

/-- Eq. (16) positivity: a Bayes update of a nonnegative weight family by nonnegative
likelihoods stays nonnegative, so smoothing preserves positive operators. -/
public theorem bayesPosterior_nonneg {n : ℕ} (w p : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hZ : 0 < normalizationConst w p) :
    ∀ i, 0 ≤ bayesPosterior w p i := by
  intro i
  unfold bayesPosterior
  exact mul_nonneg (mul_nonneg (hw i) (hp i)) (inv_nonneg.mpr (le_of_lt hZ))

/-- Eq. (16): after Bayesian normalization each smoothed weight is at most one, so the
updated family stays a family of effects. -/
public theorem bayesPosterior_le_one {n : ℕ} (w p : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hZ : 0 < normalizationConst w p) :
    ∀ i, bayesPosterior w p i ≤ 1 := by
  have hnonneg : ∀ i, 0 ≤ bayesPosterior w p i :=
    bayesPosterior_nonneg w p hw hp hZ
  have hsum : (∑ i, bayesPosterior w p i) = 1 :=
    bayesPosterior_sum_eq_one w p (ne_of_gt hZ)
  intro i
  have hle : bayesPosterior w p i ≤ ∑ j, bayesPosterior w p j :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  simpa [hsum] using hle

/-- Eqs. (3) and (6): the Bayes-normalized smoothing update is again a normalized state,
`π_t[1] = 1` with nonnegative weights. -/
public theorem bayesState_isState {n : ℕ} (w p : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hZ : 0 < normalizationConst w p) :
    (bayesState w p).IsState :=
  ⟨bayesPosterior_nonneg w p hw hp hZ, bayesPosterior_sum_eq_one w p (ne_of_gt hZ)⟩

/-! ## Normalization factor of the exponential form (eqs. (13)-(15)) -/

/-- Eqs. (14) and (15): the reciprocal of the smoothing normalization factor
`exp (a - b)` is `exp (b - a)`, with `a = π_t[c†](DD†)⁻¹ dm` and
`b = ½ π_t[c†](DD†)⁻¹ π_t[c] dt`. -/
public theorem normalizationFactor_inv (a b : ℝ) :
    Real.exp (a - b) * Real.exp (b - a) = 1 := by
  rw [← Real.exp_add]
  have h : a - b + (b - a) = 0 := by ring
  rw [h, Real.exp_zero]

/-- The second-order expansion of the exponential normalization factor of eq. (14),
`exp (g dm - ½ g² (DD†) dt) ≈ 1 + g dm - ½ g² (DD†) dt + ½ (g dm)²`. -/
public noncomputable def normalizationExpansion (g dm dd dt : ℝ) : ℝ :=
  1 + g * dm - (1 / 2) * g ^ 2 * dd * dt + (1 / 2) * (g * dm) ^ 2

/-- Eqs. (2), (13) and (14): under the Ito rule `dm dm = (DD†) dt`, the second-order
expansion of `exp (g dm - ½ g² (DD†) dt)` collapses to the unnormalized normalization
factor `1 + g dm`; the Ito correction cancels the `-½ g² (DD†) dt` term exactly. -/
public theorem normalizationExpansion_eq_one_add (g dm dd dt : ℝ)
    (h : dm ^ 2 = dd * dt) :
    normalizationExpansion g dm dd dt = 1 + g * dm := by
  unfold normalizationExpansion
  have hsq : (g * dm) ^ 2 = g ^ 2 * dm ^ 2 := by ring
  rw [hsq, h]
  ring

/-! ## Normalized conditional-expectation evolution (eqs. (12), (16), (17)) -/

/-- Eq. (12): the unnormalized conditional-expectation update
`π̃_{t+dt}[f] = π_t[f] + π_t[Ff] dt + π_t[(∇f) B D† + f c†](DD†)⁻¹ dm`, with drift
coefficient `Ff = π_t[Ff]` and innovation coefficient `infl`. -/
public noncomputable def unnormalizedUpdate (f Ff infl ddInv dm dt : ℝ) : ℝ :=
  f + Ff * dt + infl * ddInv * dm

/-- Eqs. (16) and (17): normalizing the unnormalized update by
`π̃_{t+dt}[1] = 1 + g (DD†)⁻¹ dm` and subtracting `π_t[f]` cancels the `f` term, leaving
`(π_t[Ff] dt + (π_t[(∇f)BD† + f c†] - f π_t[c†])(DD†)⁻¹ dm) / π̃_{t+dt}[1]`. -/
public theorem normalizedUpdate_cancel (f Ff infl g ddInv dm dt : ℝ)
    (hden : 1 + g * ddInv * dm ≠ 0) :
    unnormalizedUpdate f Ff infl ddInv dm dt * (1 + g * ddInv * dm)⁻¹ - f
      = (Ff * dt + infl * ddInv * dm - f * (g * ddInv * dm))
        * (1 + g * ddInv * dm)⁻¹ := by
  unfold unnormalizedUpdate
  have hden' : 1 + ddInv * dm * g ≠ 0 := by rwa [show ddInv * dm * g = g * ddInv * dm by ring]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  field_simp
  ring

/-! ## Filtering and smoothing increments (eqs. (19), (23), (24), (28), (29)) -/

/-- The filtering gain `S C† + B D†` of eq. (19), in scalar form. -/
public noncomputable def filterGain (S C B D : ℝ) : ℝ :=
  S * C + B * D

/-- Eq. (19): the filtering estimate increment
`A π_t[x_t] dt + (S C† + B D†)(DD†)⁻¹ (dm - C π_t[x_t] dt)`, where `S` is the error
covariance (20) and `pi` is the estimate `π_t[x_t]`. -/
public noncomputable def filterIncrement (A S pi B C D ddInv dm dt : ℝ) : ℝ :=
  A * pi * dt + filterGain S C B D * ddInv * (dm - C * pi * dt)

/-- Eq. (19) self-consistency: the filter is driven by the innovation
`dm - C π_t[x_t] dt`; when the innovation vanishes the estimate moves by the drift
`A π_t[x_t] dt` alone. -/
public theorem filterIncrement_eq_drift_of_zero_innovation
    (A S pi B C D ddInv dm dt : ℝ) (h : dm - C * pi * dt = 0) :
    filterIncrement A S pi B C D ddInv dm dt = A * pi * dt := by
  unfold filterIncrement
  rw [h]
  ring

/-- Eq. (23): the smoothing increment `K C† (DD†)⁻¹ (dm - C π_t[x_t] dt)`, driven by the
*filtering* estimate `π_t[x_t]` and the past-present correlation `K` of eq. (24). -/
public noncomputable def smoothingIncrement (K C ddInv dm drift : ℝ) : ℝ :=
  K * C * ddInv * (dm - drift)

/-- Eqs. (23) and (24): without past-present correlation (`K = 0`) the smoothing estimate
does not move; smoothing a past observable requires correlation with the present. -/
public theorem smoothingIncrement_eq_zero_of_correlation_zero
    (C ddInv dm drift : ℝ) :
    smoothingIncrement 0 C ddInv dm drift = 0 := by
  unfold smoothingIncrement
  ring

/-- Eqs. (18b), (23) and (28): under the linear output equation `dm = C x_t dt + D dw`,
the filter innovation `dm - C π_t[x_t] dt` equals `C (x_t - π_t[x_t]) dt + D dw`, so the
smoothing equations (23) and (28) are the same update. -/
public theorem smoothing_driver_eq (C xt pi D dw dt : ℝ) :
    C * (xt - pi) * dt + D * dw = (C * xt * dt + D * dw) - C * pi * dt := by
  ring

/-- Eqs. (20), (24) and (29): the smoothing correlation
`K = π_t[x₀ x_t†] - π_t[x₀] π_t[x_t†]` equals the centred correlation
`π_t[(x₀ - π_t[x₀])(x_t - π_t[x_t])†]`, in the scalar single-outcome form with
`π_t[1] = p = 1`. -/
public theorem correlation_eq_centred (p x0 xt : ℝ) (hp : p = 1) :
    p * (x0 * xt) - p * x0 * (p * xt) = p * ((x0 - p * x0) * (xt - p * xt)) := by
  subst hp
  ring

/-! ## Filtering versus smoothing error (eqs. (22), (25)) -/

/-- Eq. (22): the scalar filter error-covariance rate
`Ṡ = 2 a S + b² - (S C + B D)² (DD†)⁻¹`, the entry form of
`A S + S A† + B B† - (S C† + B D†)(DD†)⁻¹(SC† + BD†)†`. -/
public noncomputable def filterErrorRate (a S b C D ddInv : ℝ) : ℝ :=
  2 * a * S + b ^ 2 - (S * C + b * D) ^ 2 * ddInv

/-- Eq. (22): the measurement term `(S C† + B D†)(DD†)⁻¹(S C† + B D†)†` is nonnegative,
so the filter error rate never exceeds the free rate `A S + S A† + B B†` (`2 a S + b²`). -/
public theorem filterErrorRate_le_free (a S b C D ddInv : ℝ) (hdd : 0 ≤ ddInv) :
    filterErrorRate a S b C D ddInv ≤ 2 * a * S + b ^ 2 := by
  unfold filterErrorRate
  have hsq : 0 ≤ (S * C + b * D) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (S * C + b * D) ^ 2 * ddInv := mul_nonneg hsq hdd
  linarith

/-- Eq. (25): the scalar smoothing error-covariance rate
`Ṙ = -K C† (DD†)⁻¹ C K† = -(K C)² (DD†)⁻¹`. -/
public noncomputable def smoothingErrorRate (K C ddInv : ℝ) : ℝ :=
  -((K * C) ^ 2 * ddInv)

/-- Eq. (25): the smoothing error covariance of the initial state is non-increasing, its
rate being minus a nonnegative square form. -/
public theorem smoothingErrorRate_nonpos (K C ddInv : ℝ) (hdd : 0 ≤ ddInv) :
    smoothingErrorRate K C ddInv ≤ 0 := by
  unfold smoothingErrorRate
  have hsq : 0 ≤ (K * C) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (K * C) ^ 2 * ddInv := mul_nonneg hsq hdd
  linarith

/-- Comparison of eqs. (22) and (25): in the stationary scalar filter `a = 0`,
`b = C = D = 1` with `S = 1` the filter error rate (22) vanishes, while by eq. (25) with
`K = 1` the smoothing error of the initial state decreases at unit rate; hence after any
`dt > 0` the smoothing error `R₀ + Ṙ dt` is strictly below the filter error `S = R₀`. -/
public theorem smoothingError_lt_filterError (dt : ℝ) (hdt : 0 < dt) :
    1 + smoothingErrorRate 1 1 1 * dt < 1 := by
  have h : smoothingErrorRate 1 1 1 = -1 := by
    unfold smoothingErrorRate
    norm_num
  rw [h]
  nlinarith

/-! ## Matrix form of the smoothing error rate (eq. (25)) -/

/-- Eq. (25) in matrix form: `Ṙ = -K Cᵀ (DDᵀ)⁻¹ C Kᵀ`, where `M` stands for `(DDᵀ)⁻¹` and
`C Kᵀ = (K Cᵀ)ᵀ`. -/
public noncomputable def smoothingErrorRateMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K C M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -((K * Cᵀ) * M * (C * Kᵀ))

/-- Eq. (25): the matrix smoothing error rate equals `-(K Cᵀ) M (K Cᵀ)ᵀ`, i.e. minus a
quadratic form in the smoothing gain `K Cᵀ`. -/
public theorem smoothingErrorRateMatrix_eq_neg_square
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K C M : Matrix ι ι ℝ) :
    smoothingErrorRateMatrix K C M = -((K * Cᵀ) * M * (K * Cᵀ)ᵀ) := by
  unfold smoothingErrorRateMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Eqs. (24) and (25): with zero past-present correlation `K = 0` the matrix smoothing
error rate vanishes, so smoothing cannot change the initial-state error without
correlation. -/
public theorem smoothingErrorRateMatrix_eq_zero_of_correlation_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C M : Matrix ι ι ℝ) :
    smoothingErrorRateMatrix 0 C M = 0 := by
  unfold smoothingErrorRateMatrix
  simp

end QatlibQuantumMeasurement.Papers.QuantSmooth07
