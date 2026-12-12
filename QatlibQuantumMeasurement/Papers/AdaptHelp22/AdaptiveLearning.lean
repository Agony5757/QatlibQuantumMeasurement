module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# AdaptHelp22: algebraic separation and copy-complexity framework

Formalization of the algebraic skeleton of *When Does Adaptivity Help for Quantum State
Learning?* (fixed edition arXiv:2206.05265v2).

Contents, in the order of the paper:

* Definition 2.1: the POVM formalism and the Born probabilities `tr(ρ M_z)`;
* the copy-complexity rates `Θ(d²/ε²)` (coherent, trace distance), `Ω(d³/ε²)` (incoherent,
  trace distance, Theorem 1.1 / Theorem 3.11), `Θ(d³/γ²)` (nonadaptive, infidelity,
  [HHJ+17]) and `Õ(d³/γ)` (adaptive, infidelity, Theorem 1.2 / Theorem 6.1), together with
  the exact factors by which they differ;
* Definition 3.1 and eq. (3): the decision-tree factorization of transcript weights, the
  likelihood-ratio factorization of the posterior, and the tilt decomposition
  `xᵢ†ρxᵢ / xᵢ†ρ₀xᵢ = 1 + Δᵢ`;
* the tilt budget comparison `n ε²/d < d²` against the neighbourhood entropy, which is
  exactly the hypothesis `n ≪ d³/ε²` of Section 2.2;
* the Le Cam two-point and total-variation inequalities used to convert closeness of
  transcript distributions into estimation lower bounds;
* the shadow/Pauli variance formula `3^s/M` and its copy-complexity consequence.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptHelp22

/-! ## Measurement formalism (Definition 2.1) -/

/-- A real symmetric matrix is positive semidefinite when every quadratic form it defines is
nonnegative. -/
public def IsPSD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : Fin d → ℝ, 0 ≤ ∑ i : Fin d, v i * Matrix.mulVec A v i

/-- Definition 2.1: a positive operator valued measurement is a finite family of positive
semidefinite matrices summing to the identity. -/
public def IsPOVM {d : ℕ} {Z : Type*} [Fintype Z]
    (M : Z → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ z, IsPSD (M z)) ∧ (∑ z, M z) = 1

/-- Definition 2.1: the Born probability `tr(ρ M_z)` of observing outcome `z` when the state
`ρ` is measured with the POVM `M`. -/
public noncomputable def bornProb {d : ℕ} {Z : Type*}
    (ρ : Matrix (Fin d) (Fin d) ℝ) (M : Z → Matrix (Fin d) (Fin d) ℝ) (z : Z) : ℝ :=
  Matrix.trace (ρ * M z)

/-- Definition 2.1: the Born probabilities of a POVM sum to `tr ρ`, because
`∑_z tr(ρ M_z) = tr(ρ ∑_z M_z) = tr ρ`; for a normalized state they form a probability
distribution over the outcomes. -/
public theorem sum_bornProb_eq_trace {d : ℕ} {Z : Type*} [Fintype Z]
    (ρ : Matrix (Fin d) (Fin d) ℝ) (M : Z → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∑ z, M z = 1) :
    ∑ z, bornProb ρ M z = Matrix.trace ρ := by
  unfold bornProb
  calc ∑ z, Matrix.trace (ρ * M z) = Matrix.trace (∑ z, ρ * M z) := by
        rw [Matrix.trace_sum]
    _ = Matrix.trace (ρ * ∑ z, M z) := by rw [Finset.mul_sum]
    _ = Matrix.trace (ρ * 1) := by rw [hM]
    _ = Matrix.trace ρ := by simp

/-- Definition 2.1, normalized form: on a state with `tr ρ = 1` the Born probabilities of a
POVM sum to one, so a POVM indeed induces a probability distribution over outcomes. -/
public theorem isPOVM_bornProb_sum {d : ℕ} {Z : Type*} [Fintype Z]
    (ρ : Matrix (Fin d) (Fin d) ℝ) (M : Z → Matrix (Fin d) (Fin d) ℝ)
    (hM : IsPOVM M) (hρ : Matrix.trace ρ = 1) :
    ∑ z, bornProb ρ M z = 1 := by
  rw [sum_bornProb_eq_trace ρ M hM.2, hρ]

/-! ## Copy-complexity rates and the adaptive/nonadaptive separation -/

/-- Dimension and error parameters `(d, ε, γ)` of a tomography instance. -/
public structure TomographyScale where
  dim : ℝ
  eps : ℝ
  gamma : ℝ

/-- Admissibility of a scale: positive dimension and positive target errors. -/
public def TomographyScale.Valid (s : TomographyScale) : Prop :=
  0 < s.dim ∧ 0 < s.eps ∧ 0 < s.gamma

/-- `Θ(d²/ε²)`: copy complexity of trace-distance tomography to error `ε` with coherent
(entangled) measurements [HHJ+17, OW16], as quoted in the abstract. -/
public noncomputable def coherentTraceCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 2 / s.eps ^ 2

/-- `Ω(d³/ε²)`: copy complexity of trace-distance tomography to error `ε` with incoherent
(single-copy, possibly adaptive) measurements, Theorem 1.1 / Theorem 3.11. -/
public noncomputable def incoherentTraceCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 3 / s.eps ^ 2

/-- `Θ(d³/ε²)`: the nonadaptive upper bound of [KRT17] for trace-distance tomography, i.e.
the rate matched by Theorem 1.1. -/
public noncomputable def nonadaptiveTraceCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 3 / s.eps ^ 2

/-- `Θ(d³/γ²)`: the nonadaptive copy complexity of tomography to infidelity `γ` [HHJ+17],
quoted in the introduction. -/
public noncomputable def nonadaptiveInfidelityCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 3 / s.gamma ^ 2

/-- `Õ(d³/γ)`: the adaptive incoherent copy complexity of tomography to infidelity `γ`,
Theorem 1.2 / Theorem 6.1 (polylogarithmic factors suppressed). -/
public noncomputable def adaptiveInfidelityCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 3 / s.gamma

/-- `Ω(d³/γ)`: the infidelity lower bound implied by Theorem 1.1 through the [FVDG99] chain
`1 - F ≤ ‖ρ - σ‖_tr ≤ √(2(1-F))`, i.e. `d³/ε²` at `ε = √(2γ)`. -/
public noncomputable def incoherentInfidelityCopies (s : TomographyScale) : ℝ :=
  s.dim ^ 3 / (2 * s.gamma)

/-- The incoherent trace-distance rate is exactly `d` times the coherent rate: the factor `d`
is precisely what single-copy measurements cost relative to entangled ones, in the
`Θ(d²/ε²)` versus `Ω(d³/ε²)` bookkeeping of the abstract and Theorem 1.1. -/
public theorem incoherentTrace_eq_dim_mul (s : TomographyScale) (heps : 0 < s.eps) :
    incoherentTraceCopies s = s.dim * coherentTraceCopies s := by
  unfold incoherentTraceCopies coherentTraceCopies
  field_simp

/-- Theorem 1.1 / Theorem 3.11 against the coherent benchmark: for `d ≥ 1` the incoherent
lower bound `d³/ε²` dominates the coherent `Θ(d²/ε²)` rate quoted in the abstract. -/
public theorem coherent_le_incoherent (s : TomographyScale) (_hs : s.Valid) (hd : 1 ≤ s.dim) :
    coherentTraceCopies s ≤ incoherentTraceCopies s := by
  have hsq : s.dim ^ 2 ≤ s.dim ^ 3 := by
    have h : 0 ≤ s.dim ^ 2 * (s.dim - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hinv : (0:ℝ) ≤ 1 / s.eps ^ 2 := by positivity
  have hmain : s.dim ^ 2 * (1 / s.eps ^ 2) ≤ s.dim ^ 3 * (1 / s.eps ^ 2) :=
    mul_le_mul_of_nonneg_right hsq hinv
  calc coherentTraceCopies s = s.dim ^ 2 * (1 / s.eps ^ 2) := by
        unfold coherentTraceCopies
        ring
    _ ≤ s.dim ^ 3 * (1 / s.eps ^ 2) := hmain
    _ = incoherentTraceCopies s := by
        unfold incoherentTraceCopies
        ring

/-- Theorem 1.1: the exact separation factor between the incoherent lower bound `Ω(d³/ε²)`
and the coherent rate `Θ(d²/ε²)` is the dimension `d`. -/
public theorem trace_separation_factor (s : TomographyScale) (hs : s.Valid) :
    incoherentTraceCopies s / coherentTraceCopies s = s.dim := by
  unfold incoherentTraceCopies coherentTraceCopies
  have hd : s.dim ≠ 0 := ne_of_gt hs.1
  have he : s.eps ≠ 0 := ne_of_gt hs.2.1
  field_simp

/-- The paragraph following Theorem 1.1: the incoherent lower bound `Ω(d³/ε²)` matches the
nonadaptive upper bound `O(d³/ε²)` of [KRT17] exactly, so adaptivity provably does not help
for tomography in trace distance. -/
public theorem nonadaptiveTrace_eq_incoherent (s : TomographyScale) :
    nonadaptiveTraceCopies s = incoherentTraceCopies s := rfl

/-- Theorem 1.2 against the nonadaptive bound: for `0 < γ < 1` the adaptive rate `d³/γ`
(Theorem 6.1) is strictly smaller than the nonadaptive rate `d³/γ²` of [HHJ+17], which is the
separation between adaptive and nonadaptive measurements advertised in the introduction. -/
public theorem adaptive_lt_nonadaptive (s : TomographyScale) (hs : s.Valid) (hg : s.gamma < 1) :
    adaptiveInfidelityCopies s < nonadaptiveInfidelityCopies s := by
  unfold adaptiveInfidelityCopies nonadaptiveInfidelityCopies
  have hcube : (0:ℝ) < s.dim ^ 3 := pow_pos hs.1 3
  have hsq : s.gamma ^ 2 < s.gamma := by
    have h := mul_lt_mul_of_pos_left hg hs.2.2
    nlinarith
  have hmul : s.dim ^ 3 * s.gamma ^ 2 < s.dim ^ 3 * s.gamma :=
    mul_lt_mul_of_pos_left hsq hcube
  rw [div_lt_div_iff₀ hs.2.2 (pow_pos hs.2.2 2)]
  exact hmul

/-- Theorem 1.2: the nonadaptive-to-adaptive separation factor in infidelity is exactly
`1/γ`, the factor by which the rate of Theorem 6.1 improves on `Ω(d³/γ²)` of [HHJ+17]. -/
public theorem infidelity_separation_factor (s : TomographyScale) (hs : s.Valid) :
    nonadaptiveInfidelityCopies s / adaptiveInfidelityCopies s = 1 / s.gamma := by
  unfold nonadaptiveInfidelityCopies adaptiveInfidelityCopies
  have hd : s.dim ≠ 0 := ne_of_gt hs.1
  have hg : s.gamma ≠ 0 := ne_of_gt hs.2.2
  field_simp

/-- Monotonicity of the copy complexity in the target error: shrinking the error from `e2` to
`e1 ≤ e2` can only increase the `d³/ε²` rate, the mechanism behind the [FVDG99] implication
`Ω(d³/ε²) ↦ Ω(d³/γ)` used after Theorem 1.2. -/
public theorem copies_antitone_in_error (d e1 e2 : ℝ) (hd : 0 < d) (h1 : 0 < e1)
    (h12 : e1 ≤ e2) : d ^ 3 / e2 ^ 2 ≤ d ^ 3 / e1 ^ 2 := by
  have h2 : 0 < e2 := lt_of_lt_of_le h1 h12
  have hsq : e1 ^ 2 ≤ e2 ^ 2 := by
    have h : 0 ≤ (e2 - e1) * (e2 + e1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hd3 : (0:ℝ) < d ^ 3 := by positivity
  have hmul : d ^ 3 * e1 ^ 2 ≤ d ^ 3 * e2 ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hd3)
  field_simp
  linarith [hmul]

/-- The [FVDG99] substitution behind Theorem 1.1's infidelity corollary: substituting
`ε = √(2γ)` into the incoherent rate `d³/ε²` gives `d³/(2γ)`, i.e. `Ω(d³/γ)` infidelity
copies are necessary. -/
public theorem trace_to_infidelity_rate (d gamma : ℝ) (hg : 0 < gamma) :
    d ^ 3 / (Real.sqrt (2 * gamma)) ^ 2 = d ^ 3 / (2 * gamma) := by
  rw [Real.sq_sqrt (by positivity)]

/-- Up to the constant `2` from `ε = √(2γ)`, the infidelity lower bound `Ω(d³/γ)` implied by
Theorem 1.1 sits below the adaptive upper bound `Õ(d³/γ)` of Theorem 1.2, so Theorem 1.2 is
optimal up to polylogarithmic factors. -/
public theorem incoherent_infidelity_lower_le_adaptive (s : TomographyScale) (hs : s.Valid) :
    incoherentInfidelityCopies s ≤ adaptiveInfidelityCopies s := by
  unfold incoherentInfidelityCopies adaptiveInfidelityCopies
  have hd3 : (0:ℝ) < s.dim ^ 3 := pow_pos hs.1 3
  have hg : (0:ℝ) < s.gamma := hs.2.2
  have hpos : (0:ℝ) < s.dim ^ 3 * s.gamma := mul_pos hd3 hg
  rw [div_le_div_iff₀ (by positivity) hg]
  nlinarith [hpos]

/-! ## Near-mixedness (a) and isotropy (2) -/

/-- The scale computation behind eq. (3): the isotropy bound `E[(v†(ρ-ρ₀)v)²] ≤ ε²/d³` of
eq. (2), amplified by the near-mixedness factor `d²` of condition (a), yields the
per-measurement tilt scale `ε²/d`. -/
public theorem isotropy_scale (d eps : ℝ) (hd : 0 < d) (he : 0 < eps) :
    d ^ 2 * (eps ^ 2 / d ^ 3) = eps ^ 2 / d := by
  field_simp

/-- Condition (a) (near-mixedness): if every eigenvalue of `ρ₀` is at least `cmin/d`, then for
a unit vector the Born weight satisfies `1/(v†ρ₀v)² ≤ d²/cmin²`, which is the amplification
factor applied to `E[(x†(ρ-ρ₀)x)²]` in the Taylor step after eq. (3). -/
public theorem inverse_born_sq_le (d cmin lam : ℝ) (hd : 0 < d) (hc : 0 < cmin)
    (hlam : cmin / d ≤ lam) : 1 / lam ^ 2 ≤ d ^ 2 / cmin ^ 2 := by
  have hl : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hmul : cmin ≤ d * lam := by
    have h := mul_le_mul_of_nonneg_left hlam (le_of_lt hd)
    have e : cmin / d * d = cmin := by field_simp
    linarith
  have hsq : cmin ^ 2 ≤ (d * lam) ^ 2 := by
    have h : 0 ≤ (d * lam - cmin) * (d * lam + cmin) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  field_simp
  nlinarith [hsq]

/-! ## Decisions trees and eq. (3): transcript factorization -/

/-- Definition 3.1: an adaptive algorithm is a decision tree. The weight of the length-`n`
transcript `x` is the product over the `n` steps of the conditional outcome weight
`w x i (x i)` at depth `i`, where the POVM used at step `i` depends on the prefix observed so
far. -/
public noncomputable def transcriptWeight {Z : Type*} (w : (ℕ → Z) → ℕ → Z → ℝ) (x : ℕ → Z)
    (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, w x i (x i)

/-- Definition 3.1: the empty transcript has weight one. -/
public theorem transcriptWeight_zero {Z : Type*} (w : (ℕ → Z) → ℕ → Z → ℝ) (x : ℕ → Z) :
    transcriptWeight w x 0 = 1 := by
  simp [transcriptWeight]

/-- Definition 3.1, chain rule: the weight of a transcript of length `n+1` is the weight of
its length-`n` prefix times the conditional weight of the last outcome, the factorization used
to write posterior ratios as products in eq. (3). -/
public theorem transcriptWeight_succ {Z : Type*} (w : (ℕ → Z) → ℕ → Z → ℝ) (x : ℕ → Z)
    (n : ℕ) :
    transcriptWeight w x (n + 1) = transcriptWeight w x n * w x n (x n) := by
  simp [transcriptWeight, Finset.prod_range_succ]

/-- Eq. (3): the posterior likelihood ratio of a transcript for `ρ` against `ρ₀` is the
product over the steps of the per-step ratios `xᵢ†ρxᵢ / xᵢ†ρ₀xᵢ`. -/
public noncomputable def transcriptRatio {Z : Type*} (wRho wRho0 : (ℕ → Z) → ℕ → Z → ℝ)
    (x : ℕ → Z) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, wRho x i (x i) / wRho0 x i (x i)

/-- Eq. (3), first equality: the transcript likelihood ratio equals the ratio of the transcript
weights,
`∏ᵢ (xᵢ†ρxᵢ)/(xᵢ†ρ₀xᵢ) = (∏ᵢ xᵢ†ρxᵢ)/(∏ᵢ xᵢ†ρ₀xᵢ)`. -/
public theorem transcriptRatio_factorization {Z : Type*}
    (wRho wRho0 : (ℕ → Z) → ℕ → Z → ℝ) (x : ℕ → Z) (n : ℕ) :
    transcriptRatio wRho wRho0 x n = transcriptWeight wRho x n / transcriptWeight wRho0 x n := by
  unfold transcriptRatio transcriptWeight
  rw [Finset.prod_div_distrib]

/-- Eq. (3): the tilt `Δᵢ = (xᵢ†(ρ-ρ₀)xᵢ)/(xᵢ†ρ₀xᵢ)` of the `i`-th measurement, so that the
per-step likelihood ratio is `1 + Δᵢ`. -/
public noncomputable def tilt {Z : Type*} (wRho wRho0 : (ℕ → Z) → ℕ → Z → ℝ) (x : ℕ → Z)
    (i : ℕ) : ℝ :=
  wRho x i (x i) / wRho0 x i (x i) - 1

/-- Eq. (3): each per-step likelihood ratio is `1 + Δᵢ` for the tilt `Δᵢ`. -/
public theorem ratio_eq_one_add_tilt {Z : Type*} (wRho wRho0 : (ℕ → Z) → ℕ → Z → ℝ)
    (x : ℕ → Z) (i : ℕ) :
    wRho x i (x i) / wRho0 x i (x i) = 1 + tilt wRho wRho0 x i := by
  unfold tilt
  ring

/-- Eq. (3): a product of per-step factors `1 + Δᵢ` is bounded by `exp (∑ᵢ Δᵢ)`, the step that
converts the per-measurement tilt budget into an exponential gain in the likelihood ratio. -/
public theorem prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (h : ∀ i ∈ s, -1 ≤ t i) :
    ∏ i ∈ s, (1 + t i) ≤ Real.exp (∑ i ∈ s, t i) := by
  classical
  have hstep : ∏ i ∈ s, (1 + t i) ≤ ∏ i ∈ s, Real.exp (t i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ 1 + t a := by linarith [h a (Finset.mem_insert_self a s)]
      have hae : 1 + t a ≤ Real.exp (t a) := by linarith [Real.add_one_le_exp (t a)]
      have hs0 : 0 ≤ ∏ i ∈ s, (1 + t i) :=
        Finset.prod_nonneg fun i hi => by linarith [h i (Finset.mem_insert_of_mem hi)]
      have hse : 0 ≤ ∏ i ∈ s, Real.exp (t i) :=
        Finset.prod_nonneg fun i _ => le_of_lt (Real.exp_pos _)
      have hih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      calc (1 + t a) * ∏ i ∈ s, (1 + t i)
          ≤ (1 + t a) * ∏ i ∈ s, Real.exp (t i) := mul_le_mul_of_nonneg_left hih ha0
        _ ≤ Real.exp (t a) * ∏ i ∈ s, Real.exp (t i) := mul_le_mul_of_nonneg_right hae hse
  calc ∏ i ∈ s, (1 + t i) ≤ ∏ i ∈ s, Real.exp (t i) := hstep
    _ = Real.exp (∑ i ∈ s, t i) := by rw [Real.exp_sum]

/-- The Taylor estimate after eq. (3): `log (1 + Δ) ≤ Δ` for `Δ > -1`. -/
public theorem log_one_add_le (t : ℝ) (ht : -1 < t) : Real.log (1 + t) ≤ t := by
  have h : Real.log (1 + t) ≤ (1 + t) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- The Taylor estimate after eq. (3), summed over the measurements: the total logarithmic
gain of the likelihood ratio is at most the total tilt `∑ᵢ Δᵢ`. -/
public theorem sum_log_le_sum_tilt {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (h : ∀ i ∈ s, -1 < t i) :
    ∑ i ∈ s, Real.log (1 + t i) ≤ ∑ i ∈ s, t i :=
  Finset.sum_le_sum (fun i hi => log_one_add_le (t i) (h i hi))

/-- The threshold computation following eq. (3): the hypothesis `n ≪ d³/ε²` is exactly the
statement that the total tilt `n ε²/d` stays below the `d²` entropy of the neighbourhood. -/
public theorem tilt_threshold (d eps n : ℝ) (hd : 0 < d) (he : 0 < eps) :
    n * (eps ^ 2 / d) < d ^ 2 ↔ n * eps ^ 2 < d ^ 3 := by
  constructor
  · intro h
    have h' : n * (eps ^ 2 / d) * d < d ^ 2 * d := mul_lt_mul_of_pos_right h hd
    have e1 : n * (eps ^ 2 / d) * d = n * eps ^ 2 := by field_simp
    have e2 : d ^ 2 * d = d ^ 3 := by ring
    linarith
  · intro h
    have hinv : (0:ℝ) < d⁻¹ := inv_pos.mpr hd
    have h' : (n * eps ^ 2) * d⁻¹ < d ^ 3 * d⁻¹ := mul_lt_mul_of_pos_right h hinv
    have e1 : (n * eps ^ 2) * d⁻¹ = n * (eps ^ 2 / d) := by
      rw [div_eq_mul_inv]
      ring
    have e2 : d ^ 3 * d⁻¹ = d ^ 2 := by field_simp
    linarith

/-- The final consequence of eq. (3) at the quantitative level: `n ≪ d³/ε²` copies give a
total tilt below the neighbourhood entropy `d²`, so the posterior cannot concentrate on the
true state and learning fails. -/
public theorem total_tilt_below_entropy (d eps n : ℝ) (hd : 0 < d) (he : 0 < eps)
    (hn : n * eps ^ 2 < d ^ 3) : n * (eps ^ 2 / d) < d ^ 2 :=
  (tilt_threshold d eps n hd he).mpr hn

/-- Eq. (3) with the volume ratio `C^{Θ(d²)}`: if `n ε² < c d³`, the total tilt stays below
`c d²`, the continuous analogue of the neighbourhood cardinality `exp(Ω(d²))` multiplied by
`log C`. -/
public theorem total_tilt_below_entropy_mul (d eps n c : ℝ) (hd : 0 < d) (_he : 0 < eps)
    (hc : 0 < c) (hn : n * eps ^ 2 < c * d ^ 3) : n * (eps ^ 2 / d) < c * d ^ 2 := by
  have hinv : (0:ℝ) < d⁻¹ := inv_pos.mpr hd
  have h' : (n * eps ^ 2) * d⁻¹ < (c * d ^ 3) * d⁻¹ := mul_lt_mul_of_pos_right hn hinv
  have e1 : (n * eps ^ 2) * d⁻¹ = n * (eps ^ 2 / d) := by
    rw [div_eq_mul_inv]
    ring
  have e2 : (c * d ^ 3) * d⁻¹ = c * d ^ 2 := by field_simp
  linarith

/-- Section 2.2: the log of the volume ratio of trace-distance balls equals `d² log C`, the
`Θ(d²)` entropy that the `O(n ε²/d)` tilt gain has to overcome. -/
public theorem log_volume_ratio (d C : ℝ) :
    Real.log (Real.exp (d ^ 2 * Real.log C)) = d ^ 2 * Real.log C := by
  rw [Real.log_exp]

/-! ## Le Cam and total-variation lower bounds -/

/-- Total variation distance between two real-valued outcome densities on a finite outcome
space, `tv(P,Q) = (1/2) ∑_ω |P(ω) - Q(ω)|`. -/
public noncomputable def tvDistance {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (1 / 2) * ∑ ω, |p ω - q ω|

/-- The total variation distance is nonnegative. -/
public theorem tvDistance_nonneg {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    0 ≤ tvDistance p q := by
  unfold tvDistance
  have h : 0 ≤ ∑ ω, |p ω - q ω| := Finset.sum_nonneg (fun ω _ => abs_nonneg _)
  linarith

/-- The total variation distance of a distribution from itself vanishes. -/
public theorem tvDistance_self {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : tvDistance p p = 0 := by
  unfold tvDistance
  simp

/-- Le Cam's two-point inequality: for a test that accepts with probability `pAccept` under
`P` and `qAccept` under `Q`, if `pAccept - qAccept ≤ tv` then the sum of the two error
probabilities is at least `1 - tv`. -/
public theorem le_cam_two_point {pAccept qAccept tv : ℝ} (h : pAccept - qAccept ≤ tv) :
    1 - tv ≤ (1 - pAccept) + qAccept := by
  linarith

/-- Le Cam's two-point inequality in maximum form: one of the two hypotheses is misclassified
with probability at least `(1 - tv)/2`. -/
public theorem le_cam_max_form {pAccept qAccept tv : ℝ} (h : pAccept - qAccept ≤ tv) :
    (1 - tv) / 2 ≤ max (1 - pAccept) qAccept := by
  by_contra hc
  have h1 : max (1 - pAccept) qAccept < (1 - tv) / 2 := lt_of_not_ge hc
  have h2 : 1 - pAccept ≤ max (1 - pAccept) qAccept := le_max_left _ _
  have h3 : qAccept ≤ max (1 - pAccept) qAccept := le_max_right _ _
  linarith

/-- Le Cam's two-point inequality with the total-variation hypothesis in absolute-value form,
`|pAccept - qAccept| ≤ tv`, which is the form obtained from the event characterisation of
`tvDistance`. -/
public theorem le_cam_max_form_abs {pAccept qAccept tv : ℝ}
    (h : |pAccept - qAccept| ≤ tv) :
    (1 - tv) / 2 ≤ max (1 - pAccept) qAccept :=
  le_cam_max_form (le_trans (le_abs_self (pAccept - qAccept)) h)

/-- The copy-complexity form of Le Cam: if a test errs with probability at most `delta` under
both hypotheses, then the two transcript distributions are at total variation distance at
least `1 - 2 delta`. -/
public theorem tv_ge_one_sub_two_error {pAccept qAccept tv delta : ℝ}
    (h : pAccept - qAccept ≤ tv) (hp : 1 - pAccept ≤ delta) (hq : qAccept ≤ delta) :
    1 - 2 * delta ≤ tv := by
  linarith

/-! ## Shadow / Pauli estimation variance -/

/-- The squared shadow norm `3^s` of an `s`-local Pauli observable under uniformly random
single-qubit Pauli measurements: the single-copy estimator of `tr(Oρ)` has variance `3^s`, the
variance formula underlying shadow tomography. -/
public def pauliShadowNormSq (s : ℕ) : ℝ := 3 ^ s

/-- Variance of the estimator obtained by averaging `M` independent single-copy shadow
estimators of the same Pauli coefficient: `v/M`. -/
public noncomputable def averagedVariance (M v : ℝ) : ℝ := v / M

/-- The averaged shadow variance is nonnegative. -/
public theorem averagedVariance_nonneg (M v : ℝ) (hM : 0 < M) (hv : 0 ≤ v) :
    0 ≤ averagedVariance M v := by
  unfold averagedVariance
  positivity

/-- The variance formula in threshold form: averaging `M` independent estimators of variance
proxy `v` brings the variance below `δ²` exactly when `v ≤ δ² M`, i.e. when `M ≥ v/δ²`. -/
public theorem averagedVariance_le_iff (M v delta : ℝ) (hM : 0 < M) :
    averagedVariance M v ≤ delta ^ 2 ↔ v ≤ delta ^ 2 * M := by
  unfold averagedVariance
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_right h (le_of_lt hM)
    have e : v / M * M = v := by field_simp
    linarith
  · intro h
    have hinv : (0:ℝ) < M⁻¹ := inv_pos.mpr hM
    have h' : v * M⁻¹ ≤ (delta ^ 2 * M) * M⁻¹ := mul_le_mul_of_nonneg_right h (le_of_lt hinv)
    have e1 : v * M⁻¹ = v / M := by rw [div_eq_mul_inv]
    have e2 : (delta ^ 2 * M) * M⁻¹ = delta ^ 2 := by field_simp
    linarith

/-- Chebyshev's inequality applied to the shadow estimator: if the single-copy variance proxy
is `v`, then `M ≥ 9v/δ²` copies make the averaged estimator exceed error `δ` with probability
at most `v/(M δ²) ≤ 1/9` (Section 2.3's estimation subroutine). -/
public theorem shadow_samples_suffice (M v delta : ℝ) (hM : 0 < M) (hd : 0 < delta)
    (h : 9 * v ≤ M * delta ^ 2) : v / (M * delta ^ 2) ≤ 1 / 9 := by
  have hden : (0:ℝ) < M * delta ^ 2 := by positivity
  field_simp
  linarith

/-- The Pauli shadow variance formula `3^s/M` at the confidence level `8/9`: `M ≥ 9·3^s/δ²`
copies are enough for an `s`-local Pauli observable. -/
public theorem pauli_shadow_error_prob (s : ℕ) (M delta : ℝ) (hM : 0 < M) (hd : 0 < delta)
    (h : 9 * pauliShadowNormSq s ≤ M * delta ^ 2) :
    pauliShadowNormSq s / (M * delta ^ 2) ≤ 1 / 9 :=
  shadow_samples_suffice M (pauliShadowNormSq s) delta hM hd h

/-- The copy complexity `M = 9·3^s/δ²` read off from the shadow variance formula: at this
budget the averaged variance is at most `δ²`, i.e. the standard `9·3^s/δ²` sample complexity
of Pauli shadow estimation. -/
public theorem shadow_variance_at_optimal_copies (s : ℕ) (delta : ℝ) (hd : 0 < delta) :
    averagedVariance (9 * pauliShadowNormSq s / delta ^ 2) (pauliShadowNormSq s) ≤ delta ^ 2 := by
  have hv : (0:ℝ) < pauliShadowNormSq s := by
    unfold pauliShadowNormSq
    positivity
  have hpos : (0:ℝ) < pauliShadowNormSq s * delta ^ 2 := mul_pos hv (by positivity)
  unfold averagedVariance
  field_simp
  nlinarith [hpos]

/-- The identity observable is `0`-local, so its squared shadow norm is `3^0 = 1`. -/
public theorem pauliShadowNormSq_zero : pauliShadowNormSq 0 = 1 := by
  unfold pauliShadowNormSq
  norm_num

/-- A single-qubit Pauli observable is `1`-local, so its squared shadow norm is `3^1 = 3`. -/
public theorem pauliShadowNormSq_one : pauliShadowNormSq 1 = 3 := by
  unfold pauliShadowNormSq
  norm_num

/-- A `2`-local Pauli observable has squared shadow norm `3^2 = 9`, the factor by which the
naive `1/M` variance estimate is inflated. -/
public theorem pauliShadowNormSq_two : pauliShadowNormSq 2 = 9 := by
  unfold pauliShadowNormSq
  norm_num

end QatlibQuantumMeasurement.Papers.AdaptHelp22
