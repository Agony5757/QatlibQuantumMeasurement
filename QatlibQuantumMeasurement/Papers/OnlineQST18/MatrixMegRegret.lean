module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import QatlibQuantumMeasurement.Papers.OnlineQST18.MatrixExponentiatedGrad

@[expose] public section

/-!
# Youssry, Ferrie & Tomamichel (2018), arXiv:1807.01852v2:
# Golden–Thompson, MEG normalization, and the per-step loss theorem

This module proves the non-commutative ingredients of Eqs. (11)–(16) and Appendix A–B:
the Hermitian Golden–Thompson inequality, the exponential-chord estimate, the normalization
constant bound, validity of the normalized matrix update, and the exact per-step loss bound
against an arbitrary comparison state. The convergence theorems and numerical streaming
experiments are outside this module.
-/

namespace QatlibQuantumMeasurement.Papers.OnlineQST18

open scoped BigOperators ComplexOrder MatrixOrder
open Qatlib.Concepts.MatrixWeights.WeightsCore

public theorem golden_thompson_trace {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (NormedSpace.exp (A + B))).re ≤
      (Matrix.trace (NormedSpace.exp A * NormedSpace.exp B)).re :=
  Qatlib.Concepts.MatrixWeights.WeightsCore.matrix_mw_golden_thompson_trace_potential D A B hA hB

private theorem scalar_exp_chord (p x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (p * x) ≤ 1 + (Real.exp p - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p)
    (show 0 ≤ 1 - x by linarith) hx0 (show (1 - x) + x = 1 by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_zero, zero_add, mul_one] at h
  calc
    Real.exp (p * x) = Real.exp (x * p) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp p := h
    _ = 1 + (Real.exp p - 1) * x := by ring

/-- Scalar exponential convexity on a Hermitian contraction, in the Loewner order. -/
public theorem contraction_exp_chord {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (p : ℝ) (hA : A.IsHermitian) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    NormedSpace.exp (p • A) ≤ 1 + (Real.exp p - 1) • A := by
  let H : HermitianMat (Fin D) ℂ := ⟨A, hA⟩
  have hH0 : 0 ≤ H := HermitianMat.zero_le_iff.mpr (Matrix.nonneg_iff_posSemidef.mp hA0)
  have hH1 : H ≤ (1 : ℝ) • (1 : HermitianMat (Fin D) ℂ) := by
    rw [HermitianMat.le_iff, one_smul]
    exact Matrix.le_iff.mp hA1
  have hc : H.cfc (fun x => Real.exp (p * x)) ≤
      H.cfc (fun x => 1 + (Real.exp p - 1) * x) := by
    rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    have h0 : 0 ≤ H.H.eigenvalues i := HermitianMat.eigenvalues_nonneg hH0 i
    have h1 : H.H.eigenvalues i ≤ 1 := H.le_smul_one_imp_eigenvalues_le 1 hH1 i
    exact sub_nonneg.mpr (scalar_exp_chord p (H.H.eigenvalues i) h0 h1)
  have he : H.cfc (fun x => Real.exp (p * x)) = (p • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := p),
      ← HermitianMat.cfc_comp_apply]
  have hr : H.cfc (fun x => 1 + (Real.exp p - 1) * x) =
      (1 : HermitianMat (Fin D) ℂ) + (Real.exp p - 1) • H := by
    rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const, HermitianMat.cfc_const_mul_id,
      one_smul]
  have hmat : (p • H).exp.mat = NormedSpace.exp (p • A) := by
    rw [mmw_hermitian_exp_mat (p • H)]
    have h2 : (p • H).mat = p • A := HermitianMat.mat_smul p H
    rw [h2]
  have hc' : ((H.cfc (fun x => 1 + (Real.exp p - 1) * x)).mat -
      (H.cfc (fun x => Real.exp (p * x))).mat).PosSemidef := HermitianMat.le_iff.mp hc
  rw [he, hr, hmat] at hc'
  rw [Matrix.le_iff]
  exact hc'

private theorem log_bernoulli_mgf_le (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log (1 - p + p * Real.exp x) ≤ p * x + x ^ 2 / 8 := by
  have hden : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := by
    intro t
    by_cases hp : p = 0
    · rw [hp]; norm_num
    · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hexp : 0 < p * Real.exp t := mul_pos hppos (Real.exp_pos t)
      linarith
  let g : ℝ → ℝ := fun t => p + t / 4 - p * Real.exp t / (1 - p + p * Real.exp t)
  let f : ℝ → ℝ := fun t => p * t + t ^ 2 / 8 - Real.log (1 - p + p * Real.exp t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt (fun u => p * u) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    have h2 : HasDerivAt (fun u => u ^ 2 / 8) (t / 4) t := by
      have hsq : HasDerivAt (fun u => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.div_const 8 using 1
      ring_nf
    have h3_in : HasDerivAt (fun u => 1 - p + p * Real.exp u) (p * Real.exp t) t := by
      have he : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul p
      simpa using he.const_add (1 - p)
    have h3 : HasDerivAt (fun u => Real.log (1 - p + p * Real.exp u))
        ((p * Real.exp t) / (1 - p + p * Real.exp t)) t :=
      h3_in.log (ne_of_gt (hden t))
    exact (h1.add h2).sub h3
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (1 / 4 - p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun u => p + u / 4) (1 / 4) t := by
      have hd : HasDerivAt (fun u => u / 4) (1 / 4) t := by
        simpa using (hasDerivAt_id t).div_const 4
      simpa using hd.const_add p
    have hnum : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hden' : HasDerivAt (fun u => 1 - p + p * Real.exp u) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hquot : HasDerivAt (fun u => (p * Real.exp u) / (1 - p + p * Real.exp u))
        (((p * Real.exp t) * (1 - p + p * Real.exp t) - (p * Real.exp t) * (p * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2) t :=
      hnum.div hden' (ne_of_gt (hden t))
    convert h1.sub hquot using 1
    ring_nf
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t => (hg_deriv t).differentiableAt) fun t => ?_
    rw [(hg_deriv t).deriv]
    have hdp : 0 < (1 - p + p * Real.exp t) ^ 2 := sq_pos_of_pos (hden t)
    have hamgm : 4 * (p * (1 - p) * Real.exp t) ≤ (1 - p + p * Real.exp t) ^ 2 := by
      have hsq : 0 ≤ ((1 - p) - p * Real.exp t) ^ 2 := sq_nonneg _
      linarith
    have hdiv : p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hdp (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [Real.exp_zero, mul_one, show (1 - p + p : ℝ) = 1 by ring]
    ring
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Real.exp_zero, mul_one, show (1 - p + p : ℝ) = 1 by ring, Real.log_one]
    ring
  have hf_nn : 0 ≤ f x := by
    rcases le_total 0 x with hx | hx
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hf_deriv t).deriv]
        have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [hg_mono h0t, hg0]
      have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      linarith [hf0]
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [(hf_deriv t).deriv]
        have ht0 : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
        linarith [hg_mono ht0, hg0]
      have hle := hanti (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr le_rfl) hx
      linarith [hf0]
  dsimp only [f] at hf_nn
  linarith

/-- The real trace of the unnormalized MEG exponential. -/
public noncomputable def normalizationTrace {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ)
    (δ : ℝ) : ℝ :=
  (Matrix.trace (NormedSpace.exp (G + δ • X))).re

/-- Unfolding lemma for `normalizationTrace` (the definition is opaque outside its module). -/
public theorem normalizationTrace_eq {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    normalizationTrace G X δ = (Matrix.trace (NormedSpace.exp (G + δ • X))).re := rfl

/-- **Lemma 1, Eq. (15)**: for a Hermitian logarithm `G` with `ρ = exp G` a density
operator and a Hermitian measurement operator `-I ≤ X ≤ I`, the normalization constant
satisfies `log Z ≤ δ² / 2 + δ tr(ρ X)`. -/
public theorem meg_normalization_log_bound {D : ℕ} (hD : 0 < D)
    (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hXm : -1 ≤ X) (hX1 : X ≤ 1)
    (htrace : Matrix.trace (NormedSpace.exp G) = 1) :
    Real.log (normalizationTrace G X δ) ≤ δ ^ 2 / 2 +
      δ * (Matrix.trace (NormedSpace.exp G * X)).re := by
  let ρ : Matrix (Fin D) (Fin D) ℂ := NormedSpace.exp G
  let A : Matrix (Fin D) (Fin D) ℂ := (1 / (2 : ℝ)) • (X + 1)
  have hρPSD : ρ.PosSemidef := (mmw_exp_positive_trace D G hD hG).1
  have hA : A.IsHermitian := (hX.add Matrix.isHermitian_one).smul_real (1 / 2 : ℝ)
  have hXp : 0 ≤ X + 1 := by
    have h := Matrix.le_iff.mp hXm
    rw [sub_neg_eq_add] at h
    exact Matrix.nonneg_iff_posSemidef.mpr h
  have hA0 : 0 ≤ A := by
    rw [Matrix.le_iff, sub_zero]
    show ((1 / (2 : ℝ)) • (X + 1)).PosSemidef
    exact Matrix.PosSemidef.smul (α := ℝ) (Matrix.nonneg_iff_posSemidef.mp hXp) (by norm_num)
  have hA1 : A ≤ 1 := by
    rw [Matrix.le_iff, show A = (1 / (2 : ℝ)) • (X + 1) from rfl]
    rw [show (1 : Matrix (Fin D) (Fin D) ℂ) - (1 / (2 : ℝ)) • (X + 1) =
      (1 / (2 : ℝ)) • ((1 : Matrix (Fin D) (Fin D) ℂ) - X) by module]
    exact Matrix.PosSemidef.smul (α := ℝ) (Matrix.le_iff.mp hX1) (by norm_num)
  have hGX : (G + δ • X).IsHermitian := hG.add (hX.smul (by simp [IsSelfAdjoint]))
  have hZ := mmw_exp_positive_trace D (G + δ • X) hD hGX
  have hgt := golden_thompson_trace G (δ • X) hG (hX.smul (by simp [IsSelfAdjoint]))
  have hTpos : 0 < (Matrix.trace (ρ * NormedSpace.exp (δ • X))).re :=
    lt_of_lt_of_le hZ.2.1 hgt
  have hlogGT : Real.log (normalizationTrace G X δ) ≤
      Real.log ((Matrix.trace (ρ * NormedSpace.exp (δ • X))).re) :=
    Real.log_le_log hZ.2.1 hgt
  have hshift : NormedSpace.exp (δ • X) = Real.exp (-δ) • NormedSpace.exp ((2 * δ) • A) := by
    rw [show δ • X = ((2 * δ) • A) + (-δ) • (1 : Matrix (Fin D) (Fin D) ℂ) by
      dsimp only [A]; module]
    exact mmw_exp_scalar_shift D ((2 * δ) • A) (-δ)
  have htrFormula : (Matrix.trace (ρ * NormedSpace.exp (δ • X))).re =
      Real.exp (-δ) * (Matrix.trace (ρ * NormedSpace.exp ((2 * δ) • A))).re := by
    rw [hshift, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hchord := contraction_exp_chord A (2 * δ) hA hA0 hA1
  have htrUpper : (Matrix.trace (ρ * NormedSpace.exp ((2 * δ) • A))).re ≤
      1 + (Real.exp (2 * δ) - 1) * (Matrix.trace (ρ * A)).re := by
    calc
      (Matrix.trace (ρ * NormedSpace.exp ((2 * δ) • A))).re ≤
          (Matrix.trace (ρ * (1 + (Real.exp (2 * δ) - 1) • A))).re :=
        mmw_trace_mul_mono D ρ _ _ hρPSD hchord
      _ = 1 + (Real.exp (2 * δ) - 1) * (Matrix.trace (ρ * A)).re := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul,
          show ρ = NormedSpace.exp G from rfl, htrace, Complex.one_re]
  have hq0 : 0 ≤ (Matrix.trace (ρ * A)).re := by
    have h := mmw_trace_mul_mono D ρ 0 A hρPSD hA0
    simpa only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] using h
  have hq1 : (Matrix.trace (ρ * A)).re ≤ 1 := by
    have h := mmw_trace_mul_mono D ρ A 1 hρPSD hA1
    rw [Matrix.mul_one, show ρ = NormedSpace.exp G from rfl, htrace, Complex.one_re] at h
    exact h
  have hqa : (Matrix.trace (ρ * A)).re =
      ((Matrix.trace (ρ * X)).re + 1) / 2 := by
    show (Matrix.trace (NormedSpace.exp G * ((1 / (2 : ℝ)) • (X + 1)))).re =
      ((Matrix.trace (NormedSpace.exp G * X)).re + 1) / 2
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_add, smul_add, htrace, Complex.add_re]
    simp only [Complex.smul_re, smul_eq_mul, Complex.one_re]
    ring
  have hT2pos : 0 < (Matrix.trace (ρ * NormedSpace.exp ((2 * δ) • A))).re := by
    have hG2 : (G + (2 * δ) • A).IsHermitian := hG.add (hA.smul (by simp [IsSelfAdjoint]))
    have hZ2 := mmw_exp_positive_trace D (G + (2 * δ) • A) hD hG2
    have hgt2 := golden_thompson_trace G ((2 * δ) • A) hG (hA.smul (by simp [IsSelfAdjoint]))
    exact lt_of_lt_of_le hZ2.2.1 hgt2
  have hlogT2 := Real.log_le_log hT2pos htrUpper
  have hlogT : Real.log ((Matrix.trace (ρ * NormedSpace.exp (δ • X))).re) ≤
      -δ + Real.log (1 + (Real.exp (2 * δ) - 1) * (Matrix.trace (ρ * A)).re) := by
    rw [htrFormula, Real.log_mul (Real.exp_ne_zero (-δ)) (ne_of_gt hT2pos), Real.log_exp]
    linarith
  have hscalar := log_bernoulli_mgf_le (Matrix.trace (ρ * A)).re (2 * δ) hq0 hq1
  rw [show 1 - (Matrix.trace (ρ * A)).re +
      (Matrix.trace (ρ * A)).re * Real.exp (2 * δ) =
      1 + (Real.exp (2 * δ) - 1) * (Matrix.trace (ρ * A)).re by ring] at hscalar
  calc
    Real.log (normalizationTrace G X δ) ≤
        Real.log ((Matrix.trace (ρ * NormedSpace.exp (δ • X))).re) := hlogGT
    _ ≤ -δ + Real.log (1 + (Real.exp (2 * δ) - 1) * (Matrix.trace (ρ * A)).re) := hlogT
    _ ≤ -δ + (2 * δ * (Matrix.trace (ρ * A)).re + (2 * δ) ^ 2 / 8) := by linarith
    _ = δ ^ 2 / 2 + δ * (Matrix.trace (ρ * X)).re := by rw [hqa]; ring

/-- The normalized matrix-exponentiated-gradient logarithm. -/
public noncomputable def megLogUpdate {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ)
    (δ : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  G + δ • X - Real.log (normalizationTrace G X δ) • (1 : Matrix (Fin D) (Fin D) ℂ)

/-- Unfolding lemma for `megLogUpdate`. -/
public theorem megLogUpdate_eq {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    megLogUpdate G X δ = G + δ • X -
      Real.log (normalizationTrace G X δ) • (1 : Matrix (Fin D) (Fin D) ℂ) := rfl

/-- The normalized MEG state `exp (megLogUpdate G X δ)`. -/
public noncomputable def megState {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ)
    (δ : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  NormedSpace.exp (megLogUpdate G X δ)

/-- Unfolding lemma for `megState`. -/
public theorem megState_eq_exp {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    megState G X δ = NormedSpace.exp (megLogUpdate G X δ) := rfl

/-- The normalized MEG update produces a positive-semidefinite, unit-trace state. -/
public theorem megState_density {D : ℕ} (hD : 0 < D)
    (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (hG : G.IsHermitian) (hX : X.IsHermitian) :
    (megState G X δ).PosSemidef ∧ Matrix.trace (megState G X δ) = 1 := by
  have hGX : (G + δ • X).IsHermitian := hG.add (hX.smul (by simp [IsSelfAdjoint]))
  have hZ := mmw_exp_positive_trace D (G + δ • X) hD hGX
  have hnew : (megLogUpdate G X δ).IsHermitian := by
    dsimp only [megLogUpdate]
    exact hGX.sub ((Matrix.isHermitian_one (n := Fin D)).smul (by simp [IsSelfAdjoint]))
  have hpsd : (megState G X δ).PosSemidef :=
    (mmw_exp_positive_trace D (megLogUpdate G X δ) hD hnew).1
  refine ⟨hpsd, ?_⟩
  dsimp only [megState]
  rw [show megLogUpdate G X δ = (G + δ • X) +
      (-Real.log (normalizationTrace G X δ)) • (1 : Matrix (Fin D) (Fin D) ℂ) by
        dsimp only [megLogUpdate]; module]
  have hZpos : 0 < normalizationTrace G X δ := hZ.2.1
  rw [mmw_exp_scalar_shift, Matrix.trace_smul, hZ.2.2,
    show (Matrix.trace (NormedSpace.exp (G + δ • X))).re = normalizationTrace G X δ from rfl]
  rw [RCLike.real_smul_eq_coe_mul, Real.exp_neg, Real.exp_log hZpos]
  show (((normalizationTrace G X δ)⁻¹ : ℝ) : ℂ) * (normalizationTrace G X δ : ℂ) = 1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hZpos), Complex.ofReal_one]

/-- Umegaki relative entropy written through a Hermitian logarithm `G` of the reference
operator. For `G = log ρ` this is `D(σ ‖ ρ)`. -/
public noncomputable def umegakiPotential {D : ℕ} (σ G : Matrix (Fin D) (Fin D) ℂ)
    (hσ : σ.IsHermitian) : ℝ :=
  (Matrix.trace (σ * (HermitianMat.log ⟨σ, hσ⟩).mat)).re - (Matrix.trace (σ * G)).re

/-- Unfolding lemma for `umegakiPotential`. -/
public theorem umegakiPotential_eq {D : ℕ} (σ G : Matrix (Fin D) (Fin D) ℂ)
    (hσ : σ.IsHermitian) :
    umegakiPotential σ G hσ = (Matrix.trace (σ * (HermitianMat.log ⟨σ, hσ⟩).mat)).re -
      (Matrix.trace (σ * G)).re := rfl

/-- Exact relative-entropy potential drop along a normalized MEG logarithm update. -/
public theorem umegakiPotential_drop {D : ℕ} (σ G X : Matrix (Fin D) (Fin D) ℂ)
    (δ : ℝ) (hσ : σ.IsHermitian) (htrace : Matrix.trace σ = 1) :
    umegakiPotential σ G hσ - umegakiPotential σ (megLogUpdate G X δ) hσ =
      δ * (Matrix.trace (σ * X)).re - Real.log (normalizationTrace G X δ) := by
  simp only [umegakiPotential, megLogUpdate, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re,
    Complex.smul_re, Complex.one_re, smul_eq_mul, Matrix.mul_one, htrace]
  ring

private theorem meg_step_loss_algebra (a u y eta δ z : ℝ)
    (heta0 : 0 < eta) (heta1 : eta < 1 / 2)
    (hdelta : δ = -2 * eta * (a - y))
    (hlog : Real.log z ≤ δ ^ 2 / 2 + δ * a) :
    eta * (a - y) ^ 2 - eta / (1 - 2 * eta) * (u - y) ^ 2 ≤
      δ * u - Real.log z := by
  have hd : 1 - 2 * eta ≠ 0 := by linarith
  have hidentity :
      (δ * u - (δ ^ 2 / 2 + δ * a)) -
        (eta * (a - y) ^ 2 - eta / (1 - 2 * eta) * (u - y) ^ 2) =
        eta / (1 - 2 * eta) * ((1 - 2 * eta) * (a - y) - (u - y)) ^ 2 := by
    rw [hdelta]
    field_simp [hd]
    ring
  have hsq : 0 ≤ eta / (1 - 2 * eta) * ((1 - 2 * eta) * (a - y) - (u - y)) ^ 2 := by
    exact mul_nonneg (div_nonneg heta0.le (by linarith)) (sq_nonneg _)
  have hmain : δ * u - (δ ^ 2 / 2 + δ * a) ≥
      eta * (a - y) ^ 2 - eta / (1 - 2 * eta) * (u - y) ^ 2 := by
    linarith
  linarith

/-- **Lemma 2, Eq. (16)**: with `δ = -2η (tr(ρX) - y)`, `0 < η < 1/2`, a Hermitian
measurement operator `-I ≤ X ≤ I`, and any comparison state `σ`, the MEG step satisfies
`η L(ρ) - η / (1 - 2η) L(σ) ≤ D(σ‖ρ) - D(σ‖ρ_new)`. -/
public theorem meg_step_loss_bound {D : ℕ} (hD : 0 < D)
    (G X σ : Matrix (Fin D) (Fin D) ℂ) (y eta δ : ℝ)
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hXm : -1 ≤ X) (hX1 : X ≤ 1)
    (hσ : σ.IsHermitian) (htraceσ : Matrix.trace σ = 1)
    (htraceρ : Matrix.trace (NormedSpace.exp G) = 1)
    (heta0 : 0 < eta) (heta1 : eta < 1 / 2)
    (hdelta : δ = -2 * eta * ((Matrix.trace (NormedSpace.exp G * X)).re - y)) :
    eta * ((Matrix.trace (NormedSpace.exp G * X)).re - y) ^ 2 -
        eta / (1 - 2 * eta) * ((Matrix.trace (σ * X)).re - y) ^ 2 ≤
      umegakiPotential σ G hσ - umegakiPotential σ (megLogUpdate G X δ) hσ := by
  have hnorm := meg_normalization_log_bound hD G X δ hG hX hXm hX1 htraceρ
  have hscalar := meg_step_loss_algebra
    (Matrix.trace (NormedSpace.exp G * X)).re (Matrix.trace (σ * X)).re y eta δ
      (normalizationTrace G X δ) heta0 heta1 hdelta hnorm
  rw [umegakiPotential_drop σ G X δ hσ htraceσ]
  exact hscalar

end QatlibQuantumMeasurement.Papers.OnlineQST18
