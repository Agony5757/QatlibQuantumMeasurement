module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SmoothMeas19

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n]
variable {ι : Type*} [Fintype ι]

/-- Average purity recovery of quantum state smoothing over quantum state
filtering at one estimation time, defined as the smoothed purity minus the
filtered purity (Abstract of 1904.03795v1). -/
public def purityRecovery (pF pS : ℝ) : ℝ :=
  pS - pF

/-- Maximum purity recovery available to smoothing at one estimation time,
namely unity minus the filtered purity (Abstract of 1904.03795v1). -/
public def maxPurityRecovery (pF : ℝ) : ℝ :=
  1 - pF

/-- Relative average purity recovery, the ratio of the average purity recovery
to the maximum recovery, used as the smoothing power in the Abstract of
1904.03795v1. -/
public noncomputable def relativePurityRecovery (pF pS : ℝ) : ℝ :=
  purityRecovery pF pS / maxPurityRecovery pF

/-- Finite-record average of the purity recovery, matching the trajectory
average underlying the average purity recovery of the Abstract of
1904.03795v1. -/
public noncomputable def averagePurityRecovery (pF pS : ι → ℝ) : ℝ :=
  (∑ i, purityRecovery (pF i) (pS i)) / (Fintype.card ι : ℝ)

/-- Lindblad dissipator `D[c]ρ = c ρ c† - (1/2)(c† c ρ + ρ c† c)` of Eq. (1)
of 1904.03795v1. -/
public noncomputable def lindbladDissipator (c ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  c * ρ * cᴴ - (1 / 2 : ℂ) • (cᴴ * c * ρ + ρ * (cᴴ * c))

/-- Hamiltonian part `-i [H, ρ]` of the Lindblad master equation, Eq. (1) of
1904.03795v1. -/
public noncomputable def hamiltonianTerm (H ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (H * ρ - ρ * H)

/-- Unnormalised Kraus-updated state `M_r ρ` of the quantum filtering update
used between Eqs. (2) and (3) of 1904.03795v1. -/
public noncomputable def krausState (M ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  M * ρ

/-- Normalised filtered state obtained by dividing the unnormalised trajectory
state of Eq. (2) by its trace, as described after Eq. (3) of 1904.03795v1. -/
public noncomputable def normalizedKrausState (M ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((M * ρ).trace)⁻¹ • (M * ρ)

/-- Probability of a past record in the filtering formalism of Eq. (3) of
1904.03795v1: the trace of the unnormalised trajectory state multiplied by the
ostensible weight of the record. -/
public noncomputable def recordProbability (ρtil : Matrix n n ℂ) (w : ℂ) : ℂ :=
  ρtil.trace * w

/-- Convex combination of possibly-true states with classical weights, the
smoothed state of Eq. (7) and the Fig. 1 caption of 1904.03795v1. -/
public noncomputable def convexState (w : ι → ℂ) (ρ : ι → Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ u, w u • ρ u

/-- Discrete conditioned weight `p r / ∑ i, p i` for record conditioning, the
finite form of the Kraus/POVM completeness relation of Sec. 2 of
1904.03795v1. -/
public noncomputable def conditionedWeight (p : ι → ℝ) (r : ι) : ℝ :=
  p r / ∑ i, p i

/-- Complex-valued conditioned weight used to weight the convex mixture of
Eq. (7) of 1904.03795v1. -/
public noncomputable def conditionedWeightC (p : ι → ℂ) (r : ι) : ℂ :=
  p r / ∑ i, p i

/-- Purity of a qubit state with Bloch coordinate `r`, namely `(1 + r^2)/2`
(Sec. 3 qubit model of 1904.03795v1). -/
public noncomputable def blochPurity (r : ℝ) : ℝ :=
  (1 + r ^ 2) / 2

/-- Hilbert-Schmidt mean-squared error between two qubit states with Bloch
coordinates `r` and `s`, namely `(r - s)^2/2` (Sec. 3 qubit model of
1904.03795v1). -/
public noncomputable def blochMSE (r s : ℝ) : ℝ :=
  (r - s) ^ 2 / 2

/-- Trace distance between two qubit states with Bloch coordinates `r` and
`s`, namely `|r - s|/2` (Sec. 3 qubit model of 1904.03795v1). -/
public noncomputable def blochTraceDistance (r s : ℝ) : ℝ :=
  |r - s| / 2

/-- The average purity recovery vanishes when filtering and smoothing have
equal purity (Abstract of 1904.03795v1). -/
public theorem purityRecovery_self (p : ℝ) : purityRecovery p p = 0 := by
  simp [purityRecovery]

/-- The average purity recovery vanishes exactly when the smoothed and
filtered purities coincide (Abstract of 1904.03795v1). -/
public theorem purityRecovery_eq_zero_iff (pF pS : ℝ) :
    purityRecovery pF pS = 0 ↔ pF = pS := by
  simp [purityRecovery, sub_eq_zero, eq_comm]

/-- Smoothing improves on filtering exactly when the average purity recovery
is nonnegative (Abstract of 1904.03795v1). -/
public theorem purityRecovery_nonneg_iff (pF pS : ℝ) :
    0 ≤ purityRecovery pF pS ↔ pF ≤ pS := by
  simp [purityRecovery, sub_nonneg]

/-- The maximum purity recovery `1 - pF` is nonnegative for every physical
filtered purity `pF ≤ 1` (Abstract of 1904.03795v1). -/
public theorem maxPurityRecovery_nonneg (pF : ℝ) (h : pF ≤ 1) :
    0 ≤ maxPurityRecovery pF := by
  simp only [maxPurityRecovery]
  linarith

/-- Multiplying the relative average purity recovery by the maximum recovery
returns the average purity recovery (Abstract of 1904.03795v1). -/
public theorem maxPurityRecovery_mul_relative (pF pS : ℝ) (h : pF ≠ 1) :
    maxPurityRecovery pF * relativePurityRecovery pF pS = purityRecovery pF pS := by
  have h' : (1 - pF) ≠ 0 := by
    intro hzero
    exact h (by linarith)
  unfold relativePurityRecovery maxPurityRecovery purityRecovery
  rw [div_eq_mul_inv]
  rw [mul_comm (1 - pF) ((pS - pF) * (1 - pF)⁻¹), mul_assoc, inv_mul_cancel₀ h',
    mul_one]

/-- The relative average purity recovery is at most one for physical purities
`pF < 1` and `pS ≤ 1`, so smoothing power never exceeds the maximum recovery
(Abstract of 1904.03795v1). -/
public theorem relativePurityRecovery_le_one (pF pS : ℝ) (hpF : pF < 1)
    (hpS : pS ≤ 1) : relativePurityRecovery pF pS ≤ 1 := by
  have hpos : 0 < maxPurityRecovery pF := by
    simp only [maxPurityRecovery]
    linarith
  unfold relativePurityRecovery
  rw [div_le_iff₀ hpos]
  simp [purityRecovery, maxPurityRecovery]
  linarith

/-- The relative average purity recovery is nonnegative whenever smoothing
does not degrade purity (Abstract of 1904.03795v1). -/
public theorem relativePurityRecovery_nonneg (pF pS : ℝ) (hpF : pF < 1)
    (hpS : pF ≤ pS) : 0 ≤ relativePurityRecovery pF pS := by
  unfold relativePurityRecovery
  apply div_nonneg
  · simp [purityRecovery]
    linarith
  · simp [maxPurityRecovery]
    linarith

/-- A finite trajectory average of nonnegative purity recoveries is
nonnegative, so smoothing improves average purity whenever every record-wise
recovery is nonnegative (Abstract of 1904.03795v1). -/
public theorem averagePurityRecovery_nonneg (pF pS : ι → ℝ)
    (h : ∀ i, 0 ≤ purityRecovery (pF i) (pS i)) :
    0 ≤ averagePurityRecovery pF pS := by
  unfold averagePurityRecovery
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => h i)
  · positivity

/-- Discrete Kraus/POVM completeness law underlying Eqs. (2) and (3) of
1904.03795v1: the conditioned record weights sum to one. -/
public theorem sum_conditionedWeight (p : ι → ℝ) (h : (∑ i, p i) ≠ 0) :
    (∑ r, conditionedWeight p r) = 1 := by
  unfold conditionedWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ h

/-- Positivity of the conditioned record weight when all record probabilities
are nonnegative, the discrete form of the positivity of
`℘ost(r) Tr[M_r ρ]` in Sec. 2 of 1904.03795v1. -/
public theorem conditionedWeight_nonneg (p : ι → ℝ) (r : ι)
    (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) :
    0 ≤ conditionedWeight p r := by
  unfold conditionedWeight
  exact div_nonneg (hp r) (le_of_lt h)

/-- Eq. (1) of 1904.03795v1: the commutator `[H, ρ]` is traceless, so the
Hamiltonian term of the master equation preserves the trace of the state. -/
public theorem trace_commutator (H ρ : Matrix n n ℂ) :
    (H * ρ - ρ * H).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self]

/-- Eq. (1) of 1904.03795v1: the Lindblad dissipator
`D[c]ρ = c ρ c† - (1/2)(c† c ρ + ρ c† c)` is traceless. -/
public theorem trace_lindbladDissipator (c ρ : Matrix n n ℂ) :
    (lindbladDissipator c ρ).trace = 0 := by
  unfold lindbladDissipator
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (c * ρ) cᴴ, ← mul_assoc]
  rw [Matrix.trace_mul_comm ρ (cᴴ * c)]
  ring

/-- Eq. (1) of 1904.03795v1: the Hamiltonian part `-i[H, ρ]` of the master
equation is traceless. -/
public theorem trace_hamiltonianTerm (H ρ : Matrix n n ℂ) :
    (hamiltonianTerm H ρ).trace = 0 := by
  unfold hamiltonianTerm
  rw [Matrix.trace_smul, trace_commutator, smul_zero]

/-- Eq. (1) of 1904.03795v1: the right-hand side of the Lindblad master
equation, `-i[H, ρ] + ∑ k, D[c_k]ρ`, is traceless, so the master equation
preserves `Tr ρ = 1`. -/
public theorem trace_masterRHS (H ρ : Matrix n n ℂ) (c : ι → Matrix n n ℂ) :
    (hamiltonianTerm H ρ + ∑ k, lindbladDissipator (c k) ρ).trace = 0 := by
  rw [Matrix.trace_add, Matrix.trace_sum, trace_hamiltonianTerm,
    Finset.sum_eq_zero (fun k _ => trace_lindbladDissipator (c k) ρ), add_zero]

/-- Eqs. (2) and (3) of 1904.03795v1: the normalised filtered state obtained
by dividing the unnormalised Kraus-updated state by its trace has unit trace
whenever that trace is nonzero. -/
public theorem trace_normalizedKrausState (M ρ : Matrix n n ℂ)
    (h : (M * ρ).trace ≠ 0) : (normalizedKrausState M ρ).trace = 1 := by
  unfold normalizedKrausState
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h]

/-- Eq. (7) and the Fig. 1 caption of 1904.03795v1: a convex combination of
possibly-true states with weights summing to one is a valid state, i.e. its
trace is one whenever every component state has unit trace. -/
public theorem trace_convexState (w : ι → ℂ) (ρ : ι → Matrix n n ℂ)
    (hw : (∑ u, w u) = 1) (hρ : ∀ u, (ρ u).trace = 1) :
    (convexState w ρ).trace = 1 := by
  simp only [convexState, Matrix.trace_sum, Matrix.trace_smul]
  simp [hρ, hw]

/-- Eq. (7) of 1904.03795v1 with the classical smoothed PDF: convexly mixing
normalised possibly-true states with conditioned record weights yields a
normalised smoothed state. -/
public theorem trace_smoothedState (joint : ι → ℂ) (ρ : ι → Matrix n n ℂ)
    (hj : (∑ u, joint u) ≠ 0) (hρ : ∀ u, (ρ u).trace = 1) :
    (convexState (conditionedWeightC joint) ρ).trace = 1 := by
  apply trace_convexState
  · unfold conditionedWeightC
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hj
  · exact hρ

/-- Eq. (3) of 1904.03795v1: dividing the record probability by a nonzero
ostensible weight recovers the trace of the unnormalised filtered state. -/
public theorem recordProbability_div (ρtil : Matrix n n ℂ) (w : ℂ) (hw : w ≠ 0) :
    recordProbability ρtil w / w = ρtil.trace := by
  unfold recordProbability
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hw, mul_one]

/-- Qubit purity `(1 + r^2)/2` is nonnegative (Sec. 3 qubit model of
1904.03795v1). -/
public theorem blochPurity_nonneg (r : ℝ) : 0 ≤ blochPurity r := by
  simp only [blochPurity]
  positivity

/-- Qubit purity is at most one when the Bloch coordinate satisfies
`r^2 ≤ 1` (Sec. 3 qubit model of 1904.03795v1). -/
public theorem blochPurity_le_one (r : ℝ) (h : r ^ 2 ≤ 1) : blochPurity r ≤ 1 := by
  simp only [blochPurity]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The Hilbert-Schmidt mean-squared error between qubit states is nonnegative
(Sec. 3 qubit model of 1904.03795v1). -/
public theorem blochMSE_nonneg (r s : ℝ) : 0 ≤ blochMSE r s := by
  simp only [blochMSE]
  positivity

/-- The mean-squared error of a qubit state against itself vanishes (Sec. 3
qubit model of 1904.03795v1). -/
public theorem blochMSE_self (r : ℝ) : blochMSE r r = 0 := by
  simp [blochMSE]

/-- Trace distance between qubit states is nonnegative (Sec. 3 qubit model of
1904.03795v1). -/
public theorem blochTraceDistance_nonneg (r s : ℝ) : 0 ≤ blochTraceDistance r s := by
  simp only [blochTraceDistance]
  positivity

/-- Trace distance between qubit states is symmetric (Sec. 3 qubit model of
1904.03795v1). -/
public theorem blochTraceDistance_comm (r s : ℝ) :
    blochTraceDistance r s = blochTraceDistance s r := by
  simp only [blochTraceDistance]
  rw [abs_sub_comm]

/-- The trace distance of a qubit state from itself vanishes (Sec. 3 qubit
model of 1904.03795v1). -/
public theorem blochTraceDistance_self (r : ℝ) : blochTraceDistance r r = 0 := by
  simp [blochTraceDistance]

/-- Purity difference of two qubit states in terms of their Bloch coordinates,
`P(r) - P(s) = (r - s)(r + s)/2` (Sec. 3 qubit model of 1904.03795v1). -/
public theorem blochPurity_sub (r s : ℝ) :
    blochPurity r - blochPurity s = (r - s) * (r + s) / 2 := by
  simp only [blochPurity]
  ring

/-- In the one-dimensional qubit Bloch model the mean-squared error and the
trace distance are related by `MSE = 2 * (trace distance)^2` (Sec. 3 qubit
model of 1904.03795v1). -/
public theorem blochMSE_eq_two_mul_traceDistance_sq (r s : ℝ) :
    blochMSE r s = 2 * (blochTraceDistance r s) ^ 2 := by
  simp only [blochMSE, blochTraceDistance]
  rw [div_pow, sq_abs]
  ring

/-- Mean-squared-error improvement identity for the qubit Bloch model:
replacing the filtered coordinate `rF` by the smoothed coordinate `rS` changes
the error against the true coordinate `rT` by
`MSE(rT, rF) - MSE(rT, rS) = P(rS) - P(rF) + (rS - rF)(rT - rS - rF)`, which
separates the purity gain from a cross term (Abstract and Sec. 3 of
1904.03795v1). -/
public theorem blochMSE_sub_blochMSE (rT rF rS : ℝ) :
    blochMSE rT rF - blochMSE rT rS =
      blochPurity rS - blochPurity rF + (rS - rF) * (rT - rS - rF) := by
  simp only [blochMSE, blochPurity]
  ring

end QatlibQuantumMeasurement.Papers.SmoothMeas19
