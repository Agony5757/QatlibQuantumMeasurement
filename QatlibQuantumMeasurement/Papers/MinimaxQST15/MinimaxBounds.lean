module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Minimax quantum tomography: the algebraic core of the accuracy bounds

Algebraic and analytic core of Ferrie and Blume-Kohout,
*Minimax quantum tomography: the ultimate bounds on accuracy*
(arXiv:1503.03100v1, fixed edition).

The file records:

* the quantum relative entropy of Eq. (1) and the pointwise risk of Eq. (2);
* the diagonal states `ρ = p|0><0| + (1 − p)|1><1|` of Eq. (4);
* the noisy-coin outcome probability `q = p(1 − 2 α_k) + α_k` of Eq. (5);
* the per-sample resolution `β_k` and its average `β̄` of Eq. (7);
* the lower bounds of Eqs. (3) and (6), their dimension and copy scaling,
  and the `O(1/√N)` versus `O(1/N)` contrast of the abstract;
* the Bloch-disk trace, Frobenius and Bures comparison identities behind the
  rebit pictures of Fig. 1.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MinimaxQST15

open scoped Matrix

/-- Equation (1) of the fixed edition: the quantum relative entropy
`D(ρ‖ρ̂) = Tr [ρ (log ρ − log ρ̂)]`, evaluated in a common eigenbasis and
written in terms of the eigenvalues `p` and `q`. -/
public noncomputable def relEntropy {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (q i))

/-- The two-outcome spectrum `(p, 1 − p)` of the diagonal state of Eq. (4). -/
public def diagProb (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

/-- Equation (1) on the diagonal states of Eq. (4): the quantum relative
entropy of two diagonal density operators is the classical relative entropy
of their spectra. -/
public theorem relEntropy_diagProb (p q : ℝ) :
    relEntropy (diagProb p) (diagProb q) =
      p * (Real.log p - Real.log q) +
        (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  simp [relEntropy, diagProb, Fin.sum_univ_two]

/-- Equation (1) vanishes on equal states, `D(ρ‖ρ) = 0`. -/
public theorem relEntropy_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    relEntropy p p = 0 := by
  simp [relEntropy]

/-- Equation (2) of the fixed edition: the pointwise risk of an estimator,
`d(ρ) = ∑_D Pr(D|ρ) d(ρ : ρ̂(D))`. -/
public noncomputable def pointwiseRisk {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (pr : Ω → ℝ) (est : Ω → ι → ℝ) (rho : ι → ℝ) : ℝ :=
  ∑ D, pr D * relEntropy rho (est D)

/-- Equation (2): the risk is a nonnegative combination of relative entropies
whenever the data distribution and the loss are nonnegative. -/
public theorem pointwiseRisk_nonneg {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (pr : Ω → ℝ) (est : Ω → ι → ℝ) (rho : ι → ℝ)
    (hpr : ∀ D, 0 ≤ pr D) (hloss : ∀ D, 0 ≤ relEntropy rho (est D)) :
    0 ≤ pointwiseRisk pr est rho := by
  unfold pointwiseRisk
  exact Finset.sum_nonneg (fun D _ => mul_nonneg (hpr D) (hloss D))

/-- Equation (2) for an estimator that reports the true state on every data
set: the pointwise risk vanishes identically. -/
public theorem pointwiseRisk_exact {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (pr : Ω → ℝ) (rho : ι → ℝ) :
    pointwiseRisk pr (fun _ => rho) rho = 0 := by
  unfold pointwiseRisk
  simp [relEntropy_self]

/-- Equation (3) of the fixed edition: the asymptotic lower bound on the
minimax relative entropy risk, `d_max ≥ e^{-1/2} √(D − 1) / (4 √N)`, with `D`
the dimension of the system and `N` the number of copies. -/
public noncomputable def eq3Bound (D N : ℝ) : ℝ :=
  Real.exp (-(1/2)) * Real.sqrt (D - 1) / (4 * Real.sqrt N)

/-- The minimax paradigm of the fixed edition: `dmax` is a worst-case risk for
the estimator, i.e. it dominates every pointwise risk `d(ρ)` of Eq. (2). -/
public noncomputable def IsWorstCaseRisk {Ω ι S : Type*} [Fintype Ω] [Fintype ι]
    (pr : Ω → ℝ) (est : Ω → ι → ℝ) (rho : S → ι → ℝ) (dmax : ℝ) : Prop :=
  ∀ s, pointwiseRisk pr est (rho s) ≤ dmax

/-- Equation (3) transfers to every worst-case risk: it suffices that the
least favorable state `s` saturates the lower bound of Eq. (6). -/
public theorem eq3Bound_le_worstCaseRisk {Ω ι S : Type*} [Fintype Ω] [Fintype ι]
    (pr : Ω → ℝ) (est : Ω → ι → ℝ) (rho : S → ι → ℝ) {dmax D N : ℝ} (s : S)
    (hd : IsWorstCaseRisk pr est rho dmax)
    (hlf : eq3Bound D N ≤ pointwiseRisk pr est (rho s)) :
    eq3Bound D N ≤ dmax :=
  le_trans hlf (hd s)

/-- Equation (4) of the fixed edition: the qubit density operator
`ρ = p|0><0| + (1 − p)|1><1|` in the computational basis. -/
public def diagState (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, 0; 0, 1 - p]

/-- Equation (4): the diagonal state is normalized, `Tr ρ = 1`. -/
public theorem trace_diagState (p : ℝ) : Matrix.trace (diagState p) = 1 := by
  have h : Matrix.trace (diagState p) = p + (1 - p) := by
    simp [diagState, Matrix.trace, Fin.sum_univ_two]
  rw [h]
  ring

/-- Equation (4): the purity of the diagonal state, `Tr ρ² = p² + (1 − p)²`. -/
public theorem trace_sq_diagState (p : ℝ) :
    Matrix.trace (diagState p * diagState p) = p ^ 2 + (1 - p) ^ 2 := by
  have h : Matrix.trace (diagState p * diagState p) = p * p + (1 - p) * (1 - p) := by
    simp [diagState, Matrix.trace, Fin.sum_univ_two]
  rw [h]
  ring

/-- The two-outcome POVM element `Π_k` of the fixed edition, written in the
eigenbasis `{|0>, |1>}` of `ρ`; its `(1,1)` entry is the effective noise
`α_k = <1|Π_k|1>` of Eq. (5). -/
public def projMat (alpha gamma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - alpha, gamma; gamma, alpha]

/-- Equation (5): the effective noise is the `(1,1)` matrix element,
`α_k = <1|Π_k|1>`. -/
public theorem projMat_one_one (alpha gamma : ℝ) : projMat alpha gamma 1 1 = alpha := by
  simp [projMat]

/-- Equation (5) of the fixed edition: the outcome probability is
`q = p(1 − 2 α_k) + α_k`; the coherence `γ` of `Π_k` drops out because `ρ` is
diagonal. -/
public def noisyProb (p alpha : ℝ) : ℝ := p * (1 - 2 * alpha) + alpha

/-- Equation (5): the outcome probability `q` is the matrix trace
`q = Tr Π_k ρ`. -/
public theorem trace_diagState_mul_projMat (p alpha gamma : ℝ) :
    Matrix.trace (diagState p * projMat alpha gamma) = noisyProb p alpha := by
  have h : Matrix.trace (diagState p * projMat alpha gamma) =
      p * (1 - alpha) + (1 - p) * alpha := by
    simp [diagState, projMat, Matrix.trace, Fin.sum_univ_two]
  rw [h, noisyProb]
  ring

/-- Equation (5) at `α_k = 0`: the measurement is diagonal in the eigenbasis of
`ρ`, the data are noiseless, and `q = p`. -/
public theorem noisyProb_zero_noise (p : ℝ) : noisyProb p 0 = p := by
  unfold noisyProb
  ring

/-- Equation (5) at `p = 0`, i.e. for the pure state `|1>`: the observed
frequency equals the effective noise `α_k`. -/
public theorem noisyProb_zero_p (alpha : ℝ) : noisyProb 0 alpha = alpha := by
  unfold noisyProb
  ring

/-- Equation (5) at `p = 1`, i.e. for the pure state `|0>`: `q = 1 − α_k`. -/
public theorem noisyProb_one_p (alpha : ℝ) : noisyProb 1 alpha = 1 - alpha := by
  unfold noisyProb
  ring

/-- Equation (5) rearranged: the observed probability differs from the noise
level by the attenuated signal `p (1 − 2 α_k)`. -/
public theorem noisyProb_sub_alpha (p alpha : ℝ) :
    noisyProb p alpha - alpha = p * (1 - 2 * alpha) := by
  unfold noisyProb
  ring

/-- Equation (5): for `p, α_k ∈ [0,1]` the noisy-coin probability is a genuine
probability, `0 ≤ q ≤ 1`. -/
public theorem noisyProb_mem_unit {p alpha : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 ≤ noisyProb p alpha ∧ noisyProb p alpha ≤ 1 := by
  have hq : noisyProb p alpha = (1 - p) * alpha + p * (1 - alpha) := by
    unfold noisyProb
    ring
  constructor
  · rw [hq]
    exact add_nonneg (mul_nonneg (by linarith) ha0) (mul_nonneg hp0 (by linarith))
  · rw [hq]
    have h1 : (1 - p) * alpha ≤ (1 - p) * 1 :=
      mul_le_mul_of_nonneg_left ha1 (by linarith)
    have h2 : p * (1 - alpha) ≤ p * 1 :=
      mul_le_mul_of_nonneg_left (by linarith : 1 - alpha ≤ 1) hp0
    linarith

/-- Equation (7) of the fixed edition: the resolution of a single noisy sample,
`β_k = (1 − 2 α_k)² / (α_k (1 − α_k))`. -/
public noncomputable def beta (alpha : ℝ) : ℝ :=
  (1 - 2 * alpha) ^ 2 / (alpha * (1 - alpha))

/-- Equation (7): `β_k = 1/(α_k (1 − α_k)) − 4`, so the resolution diverges in
the noiseless (`α_k → 0`) and fully random (`α_k → 1`) limits. -/
public theorem beta_eq_inv_sub_four {alpha : ℝ} (h0 : alpha ≠ 0) (h1 : alpha ≠ 1) :
    beta alpha = 1 / (alpha * (1 - alpha)) - 4 := by
  have h1' : 1 - alpha ≠ 0 := by
    intro h
    exact h1 (by linarith)
  have hne : alpha * (1 - alpha) ≠ 0 := mul_ne_zero h0 h1'
  unfold beta
  field_simp
  ring

/-- Equation (7): the resolution is nonnegative for every noise level in
`(0,1)`. -/
public theorem beta_nonneg {alpha : ℝ} (h0 : 0 < alpha) (h1 : alpha < 1) :
    0 ≤ beta alpha := by
  unfold beta
  exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos h0 (by linarith)))

/-- Equation (7) in terms of the resolution `c = 1 − 2 α_k`, namely
`α_k = (1 − c)/2`. -/
public noncomputable def alphaOfResolution (c : ℝ) : ℝ := (1 - c) / 2

/-- Equation (7): `1 − 2 α = c` for `α = (1 − c)/2`. -/
public theorem one_sub_two_alphaOfResolution (c : ℝ) :
    1 - 2 * alphaOfResolution c = c := by
  unfold alphaOfResolution
  ring

/-- Equation (7): `α (1 − α) = (1 − c²)/4` for `α = (1 − c)/2`. -/
public theorem alphaOfResolution_mul_one_sub (c : ℝ) :
    alphaOfResolution c * (1 - alphaOfResolution c) = (1 - c ^ 2) / 4 := by
  unfold alphaOfResolution
  ring

/-- Equation (7) in terms of the resolution `c = 1 − 2 α_k`: the sample
resolution is `β_k = 4 c²/(1 − c²)`. -/
public theorem beta_alphaOfResolution {c : ℝ} (hc : c ^ 2 ≠ 1) :
    beta (alphaOfResolution c) = 4 * c ^ 2 / (1 - c ^ 2) := by
  have hne : 1 - c ^ 2 ≠ 0 := by
    intro h
    exact hc (by linarith)
  unfold beta
  rw [one_sub_two_alphaOfResolution, alphaOfResolution_mul_one_sub]
  field_simp

/-- The paragraph after Eq. (7): for a rebit the least favorable basis lies
halfway between the measured `X` and `Z` bases, so
`α_k = (1 − 1/√2)/2`. -/
public noncomputable def alphaRebit : ℝ := alphaOfResolution (1 / Real.sqrt 2)

/-- The paragraph after Eq. (7): for a qubit the least favorable basis is the
geometric mean of the `X`, `Y` and `Z` bases, so
`α_k = (1 − 1/√3)/2`. -/
public noncomputable def alphaQubit : ℝ := alphaOfResolution (1 / Real.sqrt 3)

/-- Eq. (7) and the paragraph after it: the rebit least favorable basis has
resolution `β_k = 4`. -/
public theorem beta_alphaRebit : beta alphaRebit = 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hs]
  have hne : (1 / Real.sqrt 2) ^ 2 ≠ 1 := by
    rw [h2]
    norm_num
  unfold alphaRebit
  rw [beta_alphaOfResolution hne, h2]
  norm_num

/-- Eq. (7) and the paragraph after it: the qubit least favorable basis has
resolution `β_k = 2`. -/
public theorem beta_alphaQubit : beta alphaQubit = 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hs]
  have hne : (1 / Real.sqrt 3) ^ 2 ≠ 1 := by
    rw [h3]
    norm_num
  unfold alphaQubit
  rw [beta_alphaOfResolution hne, h3]
  norm_num

/-- Equation (7) of the fixed edition: the average resolution of `N = card n`
samples, `β̄ = (1/N) ∑_k β_k`. -/
public noncomputable def betaBar {n : Type*} [Fintype n] (alpha : n → ℝ) : ℝ :=
  (∑ k, beta (alpha k)) / (Fintype.card n : ℝ)

/-- Eq. (7): when all samples share the same noise `α`, the average resolution
reduces to the single-sample resolution `β(α)`. -/
public theorem betaBar_const {n : Type*} [Fintype n] [Nonempty n] (alpha : ℝ) :
    betaBar (fun _ : n => alpha) = beta alpha := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by
    have h : 0 < Fintype.card n := Fintype.card_pos_iff.mpr inferInstance
    exact_mod_cast h
  have hne : (Fintype.card n : ℝ) ≠ 0 := ne_of_gt hcard
  have hsum : (∑ k : n, beta ((fun _ : n => alpha) k)) =
      (Fintype.card n : ℝ) * beta alpha := by
    simp [Finset.sum_const, nsmul_eq_mul]
  unfold betaBar
  rw [hsum]
  field_simp

/-- Eq. (7): the average resolution is nonnegative when every sample has noise
level in `(0,1)`. -/
public theorem betaBar_nonneg {n : Type*} [Fintype n] [Nonempty n] {alpha : n → ℝ}
    (h0 : ∀ k, 0 < alpha k) (h1 : ∀ k, alpha k < 1) : 0 ≤ betaBar alpha := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by
    have h : 0 < Fintype.card n := Fintype.card_pos_iff.mpr inferInstance
    exact_mod_cast h
  unfold betaBar
  exact div_nonneg (Finset.sum_nonneg (fun k _ => beta_nonneg (h0 k) (h1 k)))
    (le_of_lt hcard)

/-- Equation (6) of the fixed edition: the noisy-coin lower bound
`d_max ≥ e^{-1/2}/(2 √(β̄ N))`, with `β̄` the average resolution of Eq. (7). -/
public noncomputable def eq6Bound (betabar N : ℝ) : ℝ :=
  Real.exp (-(1/2)) / (2 * Real.sqrt (betabar * N))

/-- Equation (6): the noisy-coin bound is nonnegative. -/
public theorem eq6Bound_nonneg (betabar N : ℝ) : 0 ≤ eq6Bound betabar N := by
  unfold eq6Bound
  apply div_nonneg
  · exact le_of_lt (Real.exp_pos _)
  · positivity

/-- Equation (6) with the rebit resolution `β̄ = 4` is exactly Eq. (3) at
`D = 2`: `e^{-1/2}/(2 √(4N)) = e^{-1/2} √(2 − 1)/(4 √N)`. -/
public theorem eq6Bound_rebit (N : ℝ) : eq6Bound 4 N = eq3Bound 2 N := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul : Real.sqrt (4 * N) = 2 * Real.sqrt N := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  unfold eq6Bound eq3Bound
  rw [hmul, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
  ring

/-- Equation (6) with the qubit resolution `β̄ = 2` is exactly Eq. (3) at
`D = 3`: `e^{-1/2}/(2 √(2N)) = e^{-1/2} √2/(4 √N)`. -/
public theorem eq6Bound_qubit {N : ℝ} (hN : 0 < N) : eq6Bound 2 N = eq3Bound 3 N := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hN' : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  unfold eq6Bound eq3Bound
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (3 : ℝ) - 1 = 2 by norm_num]
  field_simp
  nlinarith [h2]

/-- Equation (3): the minimax lower bound is nonnegative for every `D` and
`N`. -/
public theorem eq3Bound_nonneg (D N : ℝ) : 0 ≤ eq3Bound D N := by
  unfold eq3Bound
  apply div_nonneg
  · exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _)
  · positivity

/-- Equation (3) at `D = 2` (rebits):
`d_max ≥ e^{-1/2}/(4 √N)`. -/
public theorem eq3Bound_rebit (N : ℝ) :
    eq3Bound 2 N = Real.exp (-(1/2)) / (4 * Real.sqrt N) := by
  unfold eq3Bound
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
  ring

/-- Equation (3) at `D = 3` (qubits):
`d_max ≥ e^{-1/2} √2/(4 √N)`. -/
public theorem eq3Bound_qubit (N : ℝ) :
    eq3Bound 3 N = Real.exp (-(1/2)) * Real.sqrt 2 / (4 * Real.sqrt N) := by
  unfold eq3Bound
  rw [show (3 : ℝ) - 1 = 2 by norm_num]

/-- Equation (3) as the scaling law of the abstract: the bound is a constant,
depending only on the dimension `D`, times `N^{-1/2}`. -/
public theorem eq3Bound_eq_const_div_sqrt (D N : ℝ) :
    eq3Bound D N = (Real.exp (-(1/2)) * Real.sqrt (D - 1) / 4) / Real.sqrt N := by
  unfold eq3Bound
  rw [div_div]

/-- Equation (3): at fixed `N` the bound increases with the dimension `D`. -/
public theorem eq3Bound_mono_dim {D₁ D₂ N : ℝ} (h12 : D₁ ≤ D₂) (hN : 0 < N) :
    eq3Bound D₁ N ≤ eq3Bound D₂ N := by
  have hs : Real.sqrt (D₁ - 1) ≤ Real.sqrt (D₂ - 1) := Real.sqrt_le_sqrt (by linarith)
  have he : 0 ≤ Real.exp (-(1/2)) := le_of_lt (Real.exp_pos _)
  have hnum : Real.exp (-(1/2)) * Real.sqrt (D₁ - 1) ≤
      Real.exp (-(1/2)) * Real.sqrt (D₂ - 1) := mul_le_mul_of_nonneg_left hs he
  have hden : (0 : ℝ) < 4 * Real.sqrt N := by
    have h : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    linarith
  unfold eq3Bound
  rw [div_le_div_iff₀ hden hden]
  exact mul_le_mul_of_nonneg_right hnum (le_of_lt hden)

/-- Equation (3): at fixed `D` the bound decreases as the number of copies `N`
grows, the `N^{-1/2}` scaling of the abstract. -/
public theorem eq3Bound_antitone_copies {D N₁ N₂ : ℝ} (h1 : 0 < N₁) (h12 : N₁ ≤ N₂) :
    eq3Bound D N₂ ≤ eq3Bound D N₁ := by
  have hs1 : 0 < Real.sqrt N₁ := Real.sqrt_pos.mpr h1
  have hs12 : Real.sqrt N₁ ≤ Real.sqrt N₂ := Real.sqrt_le_sqrt h12
  have hs2 : 0 < Real.sqrt N₂ := lt_of_lt_of_le hs1 hs12
  have hnum : 0 ≤ Real.exp (-(1/2)) * Real.sqrt (D - 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _)
  have hden : 4 * Real.sqrt N₁ ≤ 4 * Real.sqrt N₂ := by linarith
  unfold eq3Bound
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 4 * Real.sqrt N₂)
    (by linarith : (0 : ℝ) < 4 * Real.sqrt N₁)]
  exact mul_le_mul_of_nonneg_left hden hnum

/-- The abstract's contrast between quantum and classical tomography: for
`N ≥ 1` the quantum `N^{-1/2}` rate dominates the classical `1/N` rate. -/
public theorem inv_le_inv_sqrt {N : ℝ} (hN : 1 ≤ N) : 1 / N ≤ 1 / Real.sqrt N := by
  have h0 : (0 : ℝ) < N := by linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr h0
  have hsq : Real.sqrt N ≤ N := by
    have h1 : N ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt h1
      _ = N := Real.sqrt_sq (by linarith)
  rw [div_le_div_iff₀ h0 hs]
  simpa using hsq

/-- The equatorial (rebit) density operator of Fig. 1,
`ρ = (1 + x σx + z σz)/2`, i.e. Eq. (4) with `p = (1 + z)/2` and coherence
`x/2`. -/
public noncomputable def rebitState (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + z) / 2, x / 2; x / 2, (1 - z) / 2]

/-- Equation (4) on the rebit equator of Fig. 1: `Tr ρ = 1`. -/
public theorem trace_rebitState (x z : ℝ) : Matrix.trace (rebitState x z) = 1 := by
  have h : Matrix.trace (rebitState x z) = (1 + z) / 2 + (1 - z) / 2 := by
    simp [rebitState, Matrix.trace, Fin.sum_univ_two]
  rw [h]
  ring

/-- Equation (4) and Fig. 1: the purity of the rebit state,
`Tr ρ² = (1 + x² + z²)/2`. -/
public theorem trace_sq_rebitState (x z : ℝ) :
    Matrix.trace (rebitState x z * rebitState x z) = (1 + x ^ 2 + z ^ 2) / 2 := by
  simp [rebitState, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Fig. 1: the rebit state is pure (rank one, `Tr ρ² = 1`) exactly when its
Bloch vector has unit length, `x² + z² = 1`. -/
public theorem trace_sq_rebitState_eq_one_iff {x z : ℝ} :
    Matrix.trace (rebitState x z * rebitState x z) = 1 ↔ x ^ 2 + z ^ 2 = 1 := by
  rw [trace_sq_rebitState]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- The Hilbert–Schmidt (Frobenius) distance squared `Tr (ρ − ρ̂)²` between two
2×2 real matrices. -/
public def frobDistSq (M N : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Matrix.trace ((M - N) * (M - N))

/-- Companion of Eq. (4) in the Bloch disk of Fig. 1: for rebits the Frobenius
distance is `1/√2` times the Euclidean Bloch separation,
`Tr (Δρ)² = ((Δx)² + (Δz)²)/2`. -/
public theorem frobDistSq_rebitState (x z x' z' : ℝ) :
    frobDistSq (rebitState x z) (rebitState x' z') =
      ((x - x') ^ 2 + (z - z') ^ 2) / 2 := by
  simp [frobDistSq, rebitState, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The squared trace distance of two rebits in the Bloch disk of Fig. 1: the
difference `Δρ = ((Δx) σx + (Δz) σz)/2` is traceless with eigenvalues
`±|Δr|/2`, so the trace norm is `|Δr|` and the trace distance is `|Δr|/2`. -/
public noncomputable def blochTraceDistSq (x z x' z' : ℝ) : ℝ :=
  ((x - x') ^ 2 + (z - z') ^ 2) / 4

/-- Trace/Frobenius comparison for rebits: the squared Frobenius distance is
twice the squared trace distance, the Bloch-disk form of the metrics compared
in Fig. 1 and Fig. 2. -/
public theorem frobDistSq_eq_two_mul_blochTraceDistSq (x z x' z' : ℝ) :
    frobDistSq (rebitState x z) (rebitState x' z') = 2 * blochTraceDistSq x z x' z' := by
  rw [frobDistSq_rebitState]
  unfold blochTraceDistSq
  ring

/-- Euclidean inner product of Bloch vectors in the rebit plane of Fig. 1. -/
public def blochDot (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Squared Euclidean distance between Bloch vectors in the rebit plane. -/
public def blochDistSq (u v : Fin 2 → ℝ) : ℝ := (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2

/-- Fidelity of two pure rebit states in the Bloch disk, `F = (1 + u·v)/2`. -/
public noncomputable def pureFid (u v : Fin 2 → ℝ) : ℝ := (1 + blochDot u v) / 2

/-- Trace/Bures comparison for pure rebits of Fig. 1: for unit Bloch vectors
`1 − F = T²`, where `T = |u − v|/2` is the trace distance; equivalently
`F = 1 − |u − v|²/4`. -/
public theorem pureFid_eq_one_sub_blochDistSq {u v : Fin 2 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    pureFid u v = 1 - blochDistSq u v / 4 := by
  unfold pureFid blochDot blochDistSq
  field_simp
  nlinarith [hu, hv]

/-- Bures distance squared of two pure rebits, `d_B² = 2(1 − √F)`. -/
public noncomputable def buresSq (u v : Fin 2 → ℝ) : ℝ :=
  2 - 2 * Real.sqrt (pureFid u v)

/-- The Bures distance of pure rebits written through the squared trace
distance `T² = |u − v|²/4`, `d_B² = 2(1 − √(1 − T²))`. -/
public theorem buresSq_eq_two_sub_two_sqrt {u v : Fin 2 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    buresSq u v = 2 - 2 * Real.sqrt (1 - blochDistSq u v / 4) := by
  unfold buresSq
  rw [pureFid_eq_one_sub_blochDistSq hu hv]

end QatlibQuantumMeasurement.Papers.MinimaxQST15
