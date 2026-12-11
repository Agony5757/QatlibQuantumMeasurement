module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Purity defect and one-step supermartingale bound for Kraus quantum trajectories

Formal companion to *The rate of purification of quantum trajectories*
(arXiv:2601.14023v1), Sections 2–3, Eqs. (2), (3), (6), and (26).

In addition to the exact algebraic normalization and conditional-expectation
identities, this module proves the one-step Lyapunov supermartingale
inequality `E[V(ρ₁)] ≤ V(ρ)` (equivalently `E[tr(ρ₁²)] ≥ tr(ρ²)`) for every
positive semidefinite state `ρ` with `tr ρ = 1` and every finite Kraus
instrument satisfying `∑ i, (V i)† * V i = 1`.
-/

namespace QatlibQuantumMeasurement.Papers.PurifyRate26

open scoped ComplexOrder

@[expose] public section

/-- Purity `tr(ρ²)` of a state, Eq. (6) of 2601.14023v1. -/
public noncomputable def purity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℂ :=
  (ρ * ρ).trace

/-- Probability `p = tr(V ρ V†)` of the outcome with Kraus operator `V`,
Eq. (3) of 2601.14023v1. -/
public noncomputable def outcomeProb {ι : Type*} [Fintype ι] (V ρ : Matrix ι ι ℂ) : ℂ :=
  (V * ρ * Matrix.conjTranspose V).trace

/-- Entrywise scalar multiple of a matrix, used to write the normalized
post-measurement state of Eq. (3) of 2601.14023v1. -/
public noncomputable def scale {ι : Type*} (c : ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => c * M i j

/-- Normalized post-measurement state `ρ_V = p⁻¹ V ρ V†` of Eq. (3) of
2601.14023v1. -/
public noncomputable def postState {ι : Type*} [Fintype ι] (V ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  scale (outcomeProb V ρ)⁻¹ (V * ρ * Matrix.conjTranspose V)

/-- Lyapunov purity defect `V(ρ) = 1 - tr(ρ²)`, Eq. (26) of 2601.14023v1. -/
public noncomputable def purityDefect {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  1 - ((ρ * ρ).trace).re

/-- Entrywise formula for `scale`, Eq. (3) of 2601.14023v1. -/
public theorem scale_apply {ι : Type*} (c : ℂ) (M : Matrix ι ι ℂ) (i j : ι) :
    scale c M i j = c * M i j := by
  unfold scale
  rfl

/-- Trace of an entrywise scalar multiple. -/
public theorem trace_scale {ι : Type*} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    (scale c M).trace = c * M.trace := by
  change (∑ i, (scale c M) i i) = c * ∑ i, M i i
  simp only [scale_apply, Finset.mul_sum]

/-- The trace is additive over finite sums of matrices. -/
public theorem trace_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → Matrix ι ι ℂ) :
    (∑ i, A i).trace = ∑ i, (A i).trace := by
  simp [Matrix.trace_sum]

/-- Square of an entrywise scalar multiple. -/
public theorem scale_mul_scale {ι : Type*} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    scale c M * scale c M = scale (c * c) (M * M) := by
  ext i j
  simp only [Matrix.mul_apply, scale_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Purity of a scalar multiple, Eq. (6) of 2601.14023v1. -/
public theorem purity_scale {ι : Type*} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    purity (scale c M) = c ^ 2 * purity M := by
  unfold purity
  rw [scale_mul_scale, trace_scale]
  ring

/-- Eqs. (2) and (3) of 2601.14023v1: under the Kraus completeness relation
`∑ i, (Vᵢ)† * Vᵢ = 1`, the outcome probabilities `pᵢ = tr(Vᵢ ρ Vᵢ†)` sum to
`tr ρ`. -/
public theorem sum_outcomeProb_eq_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hV : ∑ i, Matrix.conjTranspose (V i) * V i = 1) :
    ∑ i, outcomeProb (V i) ρ = ρ.trace := by
  have h1 : ∀ i, outcomeProb (V i) ρ
      = (Matrix.conjTranspose (V i) * V i * ρ).trace := by
    intro i
    unfold outcomeProb
    exact Matrix.trace_mul_cycle (V i) ρ (Matrix.conjTranspose (V i))
  calc ∑ i, outcomeProb (V i) ρ
      = ∑ i, (Matrix.conjTranspose (V i) * V i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => h1 i
    _ = (∑ i, Matrix.conjTranspose (V i) * V i * ρ).trace :=
        (trace_sum_eq fun i => Matrix.conjTranspose (V i) * V i * ρ).symm
    _ = ((∑ i, Matrix.conjTranspose (V i) * V i) * ρ).trace := by
        rw [← Finset.sum_mul]
    _ = (1 * ρ).trace := by rw [hV]
    _ = ρ.trace := by rw [one_mul]

/-- Eqs. (2) and (3) of 2601.14023v1 for a normalized state: the outcome
probabilities of one measurement step sum to one. -/
public theorem sum_outcomeProb_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hV : ∑ i, Matrix.conjTranspose (V i) * V i = 1) (hρ : ρ.trace = 1) :
    ∑ i, outcomeProb (V i) ρ = 1 := by
  rw [sum_outcomeProb_eq_trace V ρ hV, hρ]

/-- Eq. (3) of 2601.14023v1: the normalized post-measurement state has unit
trace whenever its outcome probability is nonzero. -/
public theorem trace_postState {ι : Type*} [Fintype ι] (V ρ : Matrix ι ι ℂ)
    (h : outcomeProb V ρ ≠ 0) : (postState V ρ).trace = 1 := by
  unfold postState
  rw [trace_scale]
  exact inv_mul_cancel₀ h

/-- Eqs. (3) and (6) of 2601.14023v1: with `p = tr(V ρ V†)`, the purity of the
normalized post-measurement state is `p⁻² tr((V ρ V†)²)`. -/
public theorem purity_postState {ι : Type*} [Fintype ι] (V ρ : Matrix ι ι ℂ) :
    purity (postState V ρ)
      = (outcomeProb V ρ)⁻¹ ^ 2 * purity (V * ρ * Matrix.conjTranspose V) := by
  unfold postState
  exact purity_scale (outcomeProb V ρ)⁻¹ (V * ρ * Matrix.conjTranspose V)

/-- Exact conditional-expectation identity behind the variance-dissipation step
of Section 3 of 2601.14023v1:
`∑ i, pᵢ tr(ρᵢ²) = ∑ i, pᵢ⁻¹ tr((Vᵢ ρ Vᵢ†)²)`. -/
public theorem sum_outcomeProb_mul_purity_postState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (h : ∀ i, outcomeProb (V i) ρ ≠ 0) :
    ∑ i, outcomeProb (V i) ρ * purity (postState (V i) ρ)
      = ∑ i, (outcomeProb (V i) ρ)⁻¹ *
          purity (V i * ρ * Matrix.conjTranspose (V i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [purity_postState]
  have hi : outcomeProb (V i) ρ * (outcomeProb (V i) ρ)⁻¹ = 1 :=
    mul_inv_cancel₀ (h i)
  calc outcomeProb (V i) ρ *
        ((outcomeProb (V i) ρ)⁻¹ ^ 2 *
          purity (V i * ρ * Matrix.conjTranspose (V i)))
      = (outcomeProb (V i) ρ * (outcomeProb (V i) ρ)⁻¹) *
          ((outcomeProb (V i) ρ)⁻¹ *
            purity (V i * ρ * Matrix.conjTranspose (V i))) := by ring
    _ = (outcomeProb (V i) ρ)⁻¹ *
          purity (V i * ρ * Matrix.conjTranspose (V i)) := by
        rw [hi, one_mul]

/-- Exact conditional-expectation identity for the purity defect
`V(ρ) = 1 - tr(ρ²)` of Eq. (26) of 2601.14023v1. -/
public theorem expected_purity_defect_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (h : ∀ i, outcomeProb (V i) ρ ≠ 0) :
    (∑ i, outcomeProb (V i) ρ * purity (postState (V i) ρ)) - purity ρ
      = (∑ i, (outcomeProb (V i) ρ)⁻¹ *
          purity (V i * ρ * Matrix.conjTranspose (V i))) - purity ρ := by
  rw [sum_outcomeProb_mul_purity_postState V ρ h]

/-- Eq. (6) of 2601.14023v1, equality case: conjugation by a single isometric
Kraus operator (`U† U = 1`) preserves the purity. -/
public theorem purity_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) (hU : Matrix.conjTranspose U * U = 1) :
    purity (U * ρ * Matrix.conjTranspose U) = purity ρ := by
  unfold purity
  have hsq : (U * ρ * Matrix.conjTranspose U) * (U * ρ * Matrix.conjTranspose U)
      = U * (ρ * ρ) * Matrix.conjTranspose U := by
    have h1 : (U * ρ * Matrix.conjTranspose U) * (U * ρ * Matrix.conjTranspose U)
        = U * ρ * (Matrix.conjTranspose U * U) * ρ * Matrix.conjTranspose U := by
      simp only [mul_assoc]
    rw [h1, hU]
    simp only [mul_assoc, mul_one]
  rw [hsq, Matrix.trace_mul_cycle, hU]
  simp

/-- Eq. (26) of 2601.14023v1: the Lyapunov purity defect is `1` minus the real
part of the purity. -/
public theorem purityDefect_eq {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purityDefect ρ = 1 - (purity ρ).re := by
  simp [purityDefect, purity]

/-- Eq. (26) of 2601.14023v1, equality case: conjugation by a single isometric
Kraus operator (`U† U = 1`) preserves the purity defect. -/
public theorem purityDefect_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) (hU : Matrix.conjTranspose U * U = 1) :
    purityDefect (U * ρ * Matrix.conjTranspose U) = purityDefect ρ := by
  rw [purityDefect_eq, purityDefect_eq, purity_mul_unitary U ρ hU]

private theorem re_trace_sq_of_hermitian {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((A * A).trace).re = ∑ j : ι, ∑ k : ι, ‖A j k‖ ^ 2 := by
  have h1 : (A * A).trace = ∑ j : ι, ∑ k : ι, A j k * A k j := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkj : A k j = starRingEnd ℂ (A j k) := by
    have := congr_fun (congr_fun hA k) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hkj]
  have hmul : A j k * starRingEnd ℂ (A j k) = ((‖A j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

private theorem complex_weighted_cauchy_schwarz {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (z : κ → ℂ) (hp : ∀ i, 0 < p i) :
    ‖∑ i, z i‖ ^ 2 ≤ (∑ i, p i) * (∑ i, (p i)⁻¹ * ‖z i‖ ^ 2) := by
  have htri : ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ := norm_sum_le Finset.univ z
  have hsq : ‖∑ i, z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ i, ‖z i‖) ^ 2 ≤ (∑ i, p i) * (∑ i, (p i)⁻¹ * ‖z i‖ ^ 2) := by
    have hrewrite : (∑ i, ‖z i‖) = ∑ i, Real.sqrt (p i) * (‖z i‖ / Real.sqrt (p i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsp : Real.sqrt (p i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hp i))
      field_simp [hsp]
    rw [hrewrite]
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (p i)) (fun i => ‖z i‖ / Real.sqrt (p i))
    refine le_trans h0 (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hp i))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (hp i)), div_eq_inv_mul]
  exact le_trans hsq hcs

private theorem exists_hermitian_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ∃ R : Matrix ι ι ℂ, R.IsHermitian ∧ R * R = ρ := by
  let hH := hρ.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let v : ι → ℝ := hH.eigenvalues
  have hU_mul : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.sqrt (v i) : ℂ))
  refine ⟨U * D * U.conjTranspose, ?_, ?_⟩
  · change Matrix.conjTranspose (U * D * U.conjTranspose) = U * D * U.conjTranspose
    have hD : D.conjTranspose = D := by
      ext i j
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, mul_assoc]
  · have hDsq : D * D = Matrix.diagonal (fun i => (v i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      have hv : 0 ≤ v i := hρ.eigenvalues_nonneg i
      norm_cast
      exact Real.mul_self_sqrt hv
    calc (U * D * U.conjTranspose) * (U * D * U.conjTranspose)
        = U * D * (U.conjTranspose * U) * D * U.conjTranspose := by simp only [mul_assoc]
      _ = U * (D * D) * U.conjTranspose := by rw [hU_mul']; simp only [mul_one, mul_assoc]
      _ = U * Matrix.diagonal (fun i => (v i : ℂ)) * U.conjTranspose := by rw [hDsq]
      _ = ρ := by
          conv_rhs => rw [hH.spectral_theorem]
          simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          rfl

/-- One-step expected purity increase (variance dissipation) for a positive
semidefinite state `ρ` with `tr ρ = 1` under any finite Kraus instrument
satisfying `∑ i, (V i)† * V i = 1`: `tr(ρ²) ≤ ∑ i, pᵢ tr(ρᵢ²)`. -/
public theorem purity_le_expected_postState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hV : ∑ i, Matrix.conjTranspose (V i) * V i = 1)
    (hp : ∀ i, 0 < (outcomeProb (V i) ρ).re) :
    (purity ρ).re ≤ ∑ i, (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re := by
  obtain ⟨R, hR_herm, hR_sq⟩ := exists_hermitian_sq_eq hρ
  let A : κ → Matrix ι ι ℂ := fun i => R * (Matrix.conjTranspose (V i) * V i) * R
  have hA_herm : ∀ i, (A i).IsHermitian := by
    intro i
    change Matrix.conjTranspose (R * (Matrix.conjTranspose (V i) * V i) * R) =
      R * (Matrix.conjTranspose (V i) * V i) * R
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_herm.eq, mul_assoc]
  have hA_sum : ∑ i, A i = ρ := by
    calc ∑ i, R * (Matrix.conjTranspose (V i) * V i) * R
        = R * (∑ i, Matrix.conjTranspose (V i) * V i) * R := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = R * 1 * R := by rw [hV]
      _ = R * R := by rw [mul_one]
      _ = ρ := hR_sq
  have hA_purity : ∀ i, purity (V i * ρ * Matrix.conjTranspose (V i)) = ((A i) * (A i)).trace := by
    intro i
    unfold purity
    have h1 : (V i * ρ * Matrix.conjTranspose (V i)) * (V i * ρ * Matrix.conjTranspose (V i)) =
        V i * (ρ * Matrix.conjTranspose (V i) * V i * ρ) * Matrix.conjTranspose (V i) := by
      simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_cycle]
    have h2 : Matrix.conjTranspose (V i) * V i * (ρ * Matrix.conjTranspose (V i) * V i * ρ) =
        (Matrix.conjTranspose (V i) * V i) * (R * R) * (Matrix.conjTranspose (V i) * V i) * (R * R) := by
      rw [hR_sq]
      simp only [mul_assoc]
    rw [h2]
    have h3 : (Matrix.conjTranspose (V i) * V i) * (R * R) * (Matrix.conjTranspose (V i) * V i) * (R * R) =
        ((Matrix.conjTranspose (V i) * V i) * R * (R * (Matrix.conjTranspose (V i) * V i) * R)) * R := by
      simp only [mul_assoc]
    rw [h3, Matrix.trace_mul_comm]
    congr 1
    simp only [A, mul_assoc]
  have hp_real : ∀ i, outcomeProb (V i) ρ = ((outcomeProb (V i) ρ).re : ℂ) := by
    intro i
    have hM_herm : (V i * ρ * Matrix.conjTranspose (V i)).IsHermitian := by
      change Matrix.conjTranspose (V i * ρ * Matrix.conjTranspose (V i)) =
        V i * ρ * Matrix.conjTranspose (V i)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq,
        mul_assoc]
    have htr_conj : star (outcomeProb (V i) ρ) = outcomeProb (V i) ρ := by
      unfold outcomeProb
      rw [← Matrix.trace_conjTranspose, hM_herm.eq]
    have him : (outcomeProb (V i) ρ).im = 0 := by
      have := congr_arg Complex.im htr_conj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by simp [him])
  have hp_sum : ∑ i, (outcomeProb (V i) ρ).re = 1 := by
    have hsum := sum_outcomeProb_eq_one V ρ hV htr
    have hre := congr_arg Complex.re hsum
    simpa [Complex.re_sum] using hre
  have hrhs : ∑ i, (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re =
      ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ((A i) * (A i)).trace.re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi_ne : (outcomeProb (V i) ρ).re ≠ 0 := ne_of_gt (hp i)
    rw [purity_postState, hA_purity i, hp_real i]
    have hinv : (((outcomeProb (V i) ρ).re : ℂ)⁻¹ ^ 2) = (((outcomeProb (V i) ρ).re⁻¹ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hinv, Complex.re_ofReal_mul]
    simp only [Complex.ofReal_re]
    field_simp [hpi_ne]
  rw [hrhs]
  have hLHS : (purity ρ).re = ∑ j : ι, ∑ k : ι, ‖∑ i, A i j k‖ ^ 2 := by
    have hre := re_trace_sq_of_hermitian hρ.isHermitian
    unfold purity
    rw [hre]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hA_sum, Matrix.sum_apply]
  have hRHS : ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ((A i) * (A i)).trace.re =
      ∑ j : ι, ∑ k : ι, ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ‖A i j k‖ ^ 2 := by
    calc ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ((A i) * (A i)).trace.re
        = ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ∑ j : ι, ∑ k : ι, ‖A i j k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [re_trace_sq_of_hermitian (hA_herm i)]
      _ = ∑ i, ∑ j : ι, ∑ k : ι, (outcomeProb (V i) ρ).re⁻¹ * ‖A i j k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ j : ι, ∑ i, ∑ k : ι, (outcomeProb (V i) ρ).re⁻¹ * ‖A i j k‖ ^ 2 := Finset.sum_comm
      _ = ∑ j : ι, ∑ k : ι, ∑ i, (outcomeProb (V i) ρ).re⁻¹ * ‖A i j k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have hcs := complex_weighted_cauchy_schwarz (fun i => (outcomeProb (V i) ρ).re) (fun i => A i j k) hp
  rw [hp_sum, one_mul] at hcs
  exact hcs

/-- Eq. (26) supermartingale property of the Lyapunov purity defect:
`E[V(ρ₁)] ≤ V(ρ)` for every positive semidefinite state `ρ` with `tr ρ = 1`
and every finite Kraus instrument `∑ i, (V i)† * V i = 1` with positive outcome
probabilities. -/
public theorem expected_purityDefect_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hV : ∑ i, Matrix.conjTranspose (V i) * V i = 1)
    (hp : ∀ i, 0 < (outcomeProb (V i) ρ).re) :
    ∑ i, (outcomeProb (V i) ρ).re * purityDefect (postState (V i) ρ) ≤ purityDefect ρ := by
  have hp_sum : ∑ i, (outcomeProb (V i) ρ).re = 1 := by
    have hsum := sum_outcomeProb_eq_one V ρ hV htr
    have hre := congr_arg Complex.re hsum
    simpa [Complex.re_sum] using hre
  have hpur := purity_le_expected_postState V ρ hρ htr hV hp
  have hexp : ∑ i, (outcomeProb (V i) ρ).re * purityDefect (postState (V i) ρ) =
      1 - ∑ i, (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re := by
    calc ∑ i, (outcomeProb (V i) ρ).re * purityDefect (postState (V i) ρ)
        = ∑ i, ((outcomeProb (V i) ρ).re -
            (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [purityDefect_eq]
          ring
      _ = (∑ i, (outcomeProb (V i) ρ).re) -
            ∑ i, (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re := by
          rw [Finset.sum_sub_distrib]
      _ = 1 - ∑ i, (outcomeProb (V i) ρ).re * (purity (postState (V i) ρ)).re := by
          rw [hp_sum]
  rw [hexp, purityDefect_eq]
  linarith

end

end QatlibQuantumMeasurement.Papers.PurifyRate26
