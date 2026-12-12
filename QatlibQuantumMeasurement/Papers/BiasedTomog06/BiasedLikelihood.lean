module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Finite biased tomography

The raw traces in arXiv:quant-ph/0606042v1 are divided by their sum before
forming the likelihood. In an eigenbasis of the total effect, the reciprocal
square roots act only on its nonzero eigenvalues. -/

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.BiasedTomog06

/-- Finite operator in the working basis. -/
public abbrev Operator (ι : Type*) := Matrix ι ι ℂ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The real trace pairing of an effect and a matrix, as in Eq. (1). -/
public def bornPair (A ρ : Operator ι) : ℝ := (A * ρ).trace.re

/-- The total effect of the registered outcomes, as in Eq. (2). -/
public def totalEffect (A : κ → Operator ι) : Operator ι := ∑ j, A j

/-- The sum of the registered Born weights. -/
public noncomputable def totalWeight (A : κ → Operator ι) (ρ : Operator ι) : ℝ :=
  ∑ j, bornPair (A j) ρ

/-- The total detection weight is the trace pairing with the total effect. -/
public theorem totalWeight_eq (A : κ → Operator ι) (ρ : Operator ι) :
    totalWeight A ρ = bornPair (totalEffect A) ρ := by
  simp [totalWeight, bornPair, totalEffect, Finset.sum_mul, Matrix.trace_sum]

/-- The normalized probabilities appearing in Eq. (3). -/
public noncomputable def conditionalWeight (A : κ → Operator ι) (ρ : Operator ι) (j : κ) : ℝ :=
  bornPair (A j) ρ / totalWeight A ρ

/-- The Poisson-profile log likelihood of the biased measurements in Eq. (3). -/
public noncomputable def logLikelihood (A : κ → Operator ι) (N : κ → ℝ) (ρ : Operator ι) : ℝ :=
  ∑ j, N j * Real.log (conditionalWeight A ρ j)

private theorem pair_add_right (A ρ η : Operator ι) :
    bornPair A (ρ + η) = bornPair A ρ + bornPair A η := by
  simp [bornPair, Matrix.mul_add, Matrix.trace_add]

private theorem pair_smul_right (A ρ : Operator ι) (t : ℝ) :
    bornPair A ((t : ℂ) • ρ) = t * bornPair A ρ := by
  simp [bornPair, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]

private theorem raw_affine_hasDerivAt (A ρ H : Operator ι) :
    HasDerivAt (fun t : ℝ => bornPair A (ρ + (t : ℂ) • H)) (bornPair A H) 0 := by
  simpa only [pair_add_right, pair_smul_right, one_mul, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (bornPair A H)).const_add (bornPair A ρ))

private theorem conditional_derivative_along (A : κ → Operator ι) (ρ H : Operator ι)
    (F : ℝ → Operator ι) (hF : F 0 = ρ)
    (hraw : ∀ j, HasDerivAt (fun t => bornPair (A j) (F t)) (bornPair (A j) H) 0)
    (hP : totalWeight A ρ ≠ 0) (j : κ) :
    HasDerivAt (fun t => conditionalWeight A (F t) j)
      ((bornPair (A j) H * totalWeight A ρ - bornPair (A j) ρ * totalWeight A H) /
        totalWeight A ρ ^ 2) 0 := by
  have htotal : HasDerivAt (fun t => totalWeight A (F t)) (totalWeight A H) 0 := by
    exact HasDerivAt.fun_sum (fun j _ => hraw j)
  simpa only [conditionalWeight, hF, mul_comm (bornPair (A j) ρ) (totalWeight A H)] using
    (hraw j).fun_div htotal (by simpa only [hF] using hP)

/-- The normalized Born derivative along a finite Hermitian-state direction,
including the derivative of the total detection weight in Eq. (9). -/
public theorem conditional_weight_derivative (A : κ → Operator ι) (ρ H : Operator ι)
    (hP : totalWeight A ρ ≠ 0) (j : κ) :
    HasDerivAt (fun t : ℝ => conditionalWeight A (ρ + (t : ℂ) • H) j)
      ((bornPair (A j) H * totalWeight A ρ - bornPair (A j) ρ * totalWeight A H) /
        totalWeight A ρ ^ 2) 0 := by
  exact conditional_derivative_along A ρ H _ (by simp)
    (fun j => raw_affine_hasDerivAt (A j) ρ H) hP j

/-- The per-registered-event Fisher information in Eq. (9) along a matrix direction. -/
public noncomputable def conditionalFisher (A : κ → Operator ι) (ρ H : Operator ι) : ℝ :=
  ∑ j, (deriv (fun t : ℝ => conditionalWeight A (ρ + (t : ℂ) • H) j) 0) ^ 2 /
    conditionalWeight A ρ j

/-- The exact Fisher information for the conditional Born probabilities, with
the squared response along the common normalization direction removed. -/
public theorem conditional_fisher_eq (A : κ → Operator ι) (ρ H : Operator ι)
    (hP : totalWeight A ρ ≠ 0) (hp : ∀ j, bornPair (A j) ρ ≠ 0) :
    conditionalFisher A ρ H =
      (∑ j, (bornPair (A j) H) ^ 2 / bornPair (A j) ρ) / totalWeight A ρ -
        (totalWeight A H / totalWeight A ρ) ^ 2 := by
  let P := totalWeight A ρ
  let D := totalWeight A H
  have hterm (j : κ) :
      (deriv (fun t : ℝ => conditionalWeight A (ρ + (t : ℂ) • H) j) 0) ^ 2 /
          conditionalWeight A ρ j =
        bornPair (A j) H ^ 2 / bornPair (A j) ρ / P -
          (2 * D / P ^ 2) * bornPair (A j) H +
          (D ^ 2 / P ^ 3) * bornPair (A j) ρ := by
    rw [(conditional_weight_derivative A ρ H hP j).deriv, conditionalWeight]
    have hP' : P ≠ 0 := hP
    change ((bornPair (A j) H * P - bornPair (A j) ρ * D) / P ^ 2) ^ 2 /
      (bornPair (A j) ρ / P) = _
    field_simp [hp j, hP']
    ring
  unfold conditionalFisher
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ j, bornPair (A j) H) = D by rfl, show (∑ j, bornPair (A j) ρ) = P by rfl]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change (∑ j, bornPair (A j) H ^ 2 * (bornPair (A j) ρ)⁻¹) * P⁻¹ -
    (2 * D * (P ^ 2)⁻¹) * D + (D ^ 2 * (P ^ 3)⁻¹) * P = _
  have hP' : P ≠ 0 := hP
  change _ = (∑ j, bornPair (A j) H ^ 2 * (bornPair (A j) ρ)⁻¹) * P⁻¹ - (D * P⁻¹) ^ 2
  field_simp [hP']
  ring

/-- The matrix `R` in Eq. (4), with each count divided by its own Born weight. -/
public noncomputable def scoreOperator (A : κ → Operator ι) (N : κ → ℝ) (ρ : Operator ι) :
    Operator ι :=
  ∑ j, (((totalWeight A ρ / (∑ i, N i)) * (N j / bornPair (A j) ρ) : ℝ) : ℂ) • A j

private theorem pair_sub_left (A B H : Operator ι) :
    bornPair (A - B) H = bornPair A H - bornPair B H := by
  simp [bornPair, Matrix.sub_mul, Matrix.trace_sub]

private theorem pair_smul_left (A H : Operator ι) (a : ℝ) :
    bornPair ((a : ℂ) • A) H = a * bornPair A H := by
  simp [bornPair, Matrix.smul_mul, Matrix.trace_smul, Complex.mul_re]

private theorem pair_sum_left (A : κ → Operator ι) (H : Operator ι) :
    bornPair (∑ j, A j) H = ∑ j, bornPair (A j) H := by
  simp [bornPair, Finset.sum_mul, Matrix.trace_sum]

private theorem likelihood_derivative_along (A : κ → Operator ι) (N : κ → ℝ) (ρ H : Operator ι)
    (F : ℝ → Operator ι) (hF : F 0 = ρ)
    (hraw : ∀ j, HasDerivAt (fun t => bornPair (A j) (F t)) (bornPair (A j) H) 0)
    (hP : totalWeight A ρ ≠ 0) (hN : (∑ j, N j) ≠ 0) (hp : ∀ j, bornPair (A j) ρ ≠ 0) :
    HasDerivAt (fun t => logLikelihood A N (F t))
      ((∑ j, N j) / totalWeight A ρ * bornPair (scoreOperator A N ρ - totalEffect A) H) 0 := by
  have hf (j : κ) : HasDerivAt (fun t => N j * Real.log (conditionalWeight A (F t) j))
      (N j * (bornPair (A j) H / bornPair (A j) ρ - totalWeight A H / totalWeight A ρ)) 0 := by
    have hq : conditionalWeight A (F 0) j ≠ 0 := by
      rw [hF, conditionalWeight]
      exact div_ne_zero (hp j) hP
    convert ((conditional_derivative_along A ρ H F hF hraw hP j).log hq).const_mul (N j)
      using 1
    rw [hF, conditionalWeight]
    field_simp [hp j, hP]
  have hsum : HasDerivAt (fun t => logLikelihood A N (F t))
      (∑ j, N j * (bornPair (A j) H / bornPair (A j) ρ - totalWeight A H / totalWeight A ρ)) 0 := by
    exact HasDerivAt.fun_sum (fun j _ => hf j)
  have hweighted : ((∑ j, N j) / totalWeight A ρ) * bornPair (scoreOperator A N ρ) H =
      ∑ j, N j * (bornPair (A j) H / bornPair (A j) ρ) := by
    rw [scoreOperator, pair_sum_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pair_smul_left]
    field_simp [hp j, hP, hN]
  convert hsum using 1
  simp only [pair_sub_left, mul_sub, hweighted, ← totalWeight_eq, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

/-- The matrix score represents the derivative of Eq. (3) along an affine path. -/
public theorem logLikelihood_derivative (A : κ → Operator ι) (N : κ → ℝ) (ρ H : Operator ι)
    (hP : totalWeight A ρ ≠ 0) (hN : (∑ j, N j) ≠ 0) (hp : ∀ j, bornPair (A j) ρ ≠ 0) :
    HasDerivAt (fun t : ℝ => logLikelihood A N (ρ + (t : ℂ) • H))
      ((∑ j, N j) / totalWeight A ρ * bornPair (scoreOperator A N ρ - totalEffect A) H) 0 := by
  exact likelihood_derivative_along A N ρ H _ (by simp)
    (fun j => raw_affine_hasDerivAt (A j) ρ H) hP hN hp

/-- The positive-semidefinite factor path used in the variation of Eq. (4). -/
public def factorPath (σ V : Operator ι) (t : ℝ) : Operator ι :=
  (σ + (t : ℂ) • V)ᴴ * (σ + (t : ℂ) • V)

private theorem raw_factor_hasDerivAt (A σ V : Operator ι) :
    HasDerivAt (fun t : ℝ => bornPair A (factorPath σ V t)) (bornPair A (Vᴴ * σ + σᴴ * V)) 0 := by
  have hpath (t : ℝ) :
      factorPath σ V t = σᴴ * σ + (t : ℂ) • (Vᴴ * σ + σᴴ * V) +
        ((t ^ 2 : ℝ) : ℂ) • (Vᴴ * V) := by
    simp only [factorPath, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, pow_two, Complex.ofReal_mul]
    abel
  have hId : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hlin := (hId.mul_const (bornPair A (Vᴴ * σ + σᴴ * V))).const_add (bornPair A (σᴴ * σ))
  have hquad := (hId.pow 2).mul_const (bornPair A (Vᴴ * V))
  have hpoly : HasDerivAt (fun t : ℝ => bornPair A (σᴴ * σ) +
      t * bornPair A (Vᴴ * σ + σᴴ * V) + t ^ 2 * bornPair A (Vᴴ * V))
      (bornPair A (Vᴴ * σ + σᴴ * V)) 0 := by
    simpa using hlin.fun_add hquad
  simpa only [hpath, pair_add_right, pair_smul_right] using hpoly

/-- Eq. (4) at a local maximum along the positive factor paths, with nonzero
total counts, total detection weight and each registered Born weight. -/
public theorem likelihood_extremal (A : κ → Operator ι) (N : κ → ℝ) (σ : Operator ι)
    (hA : ∀ j, (A j).IsHermitian)
    (hP : totalWeight A (σᴴ * σ) ≠ 0) (hN : (∑ j, N j) ≠ 0)
    (hp : ∀ j, bornPair (A j) (σᴴ * σ) ≠ 0)
    (hmax : ∀ V, IsLocalMax (fun t => logLikelihood A N (factorPath σ V t)) 0) :
    scoreOperator A N (σᴴ * σ) * (σᴴ * σ) = totalEffect A * (σᴴ * σ) := by
  let B := scoreOperator A N (σᴴ * σ) - totalEffect A
  let V := σ * B
  have hB : Bᴴ = B := by
    simp [B, scoreOperator, totalEffect, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, fun j => (hA j).eq]
  have hv : Vᴴ = B * σᴴ := by
    change (σ * B)ᴴ = _
    rw [Matrix.conjTranspose_mul, hB]
  have hder := likelihood_derivative_along A N (σᴴ * σ) (Vᴴ * σ + σᴴ * V)
    (factorPath σ V) (by simp [factorPath]) (fun j => raw_factor_hasDerivAt (A j) σ V) hP hN hp
  have hstat := hder.deriv.symm.trans (hmax V).deriv_eq_zero
  change ((∑ j, N j) / totalWeight A (σᴴ * σ)) * bornPair B (Vᴴ * σ + σᴴ * V) = 0 at hstat
  have hpair := (mul_eq_zero.mp hstat).resolve_left (div_ne_zero hN hP)
  have hfirst : (B * (Vᴴ * σ)).trace = (Vᴴ * V).trace := by
    rw [Matrix.trace_mul_comm B, Matrix.mul_assoc]
  have hsecond : (B * (σᴴ * V)).trace = (Vᴴ * V).trace := by
    rw [← Matrix.mul_assoc, ← hv]
  rw [bornPair, Matrix.mul_add, Matrix.trace_add, hfirst, hsecond, Complex.add_re] at hpair
  have hr : (Vᴴ * V).trace.re = 0 := by linarith
  have hi : (Vᴴ * V).trace.im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self V).trace_nonneg).2.symm
  have hz : V = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hr hi)
  have hzero : B * σᴴ = 0 := hv.symm.trans (by rw [hz, Matrix.conjTranspose_zero])
  have hm : B * (σᴴ * σ) = 0 := by rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul]
  exact sub_eq_zero.mp (by simpa only [B, Matrix.sub_mul] using hm)

section SpectralSupport

variable [DecidableEq ι]

/-- The positive square root of the total effect in its eigenbasis. -/
public noncomputable def effectRoot (g : ι → ℝ) : Operator ι :=
  Matrix.diagonal (fun i => (Real.sqrt (g i) : ℂ))

/-- The reciprocal square root on the positive part of the total effect. -/
public noncomputable def effectInvRoot (g : ι → ℝ) : Operator ι :=
  Matrix.diagonal (fun i => ((Real.sqrt (g i) : ℂ)⁻¹))

/-- The coordinate projection onto the range of the total effect. -/
public noncomputable def effectSupport (g : ι → ℝ) : Operator ι :=
  Matrix.diagonal (fun i => if 0 < g i then 1 else 0)

private theorem invRoot_mul_root (g : ι → ℝ) :
    effectInvRoot g * effectRoot g = effectSupport g := by
  rw [effectInvRoot, effectRoot, effectSupport, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : 0 < g i
  · have hr : (Real.sqrt (g i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hi).ne'
    rw [ite_eq_left hi, inv_mul_cancel₀ hr]
  · rw [ite_eq_right hi, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hi), Complex.ofReal_zero, mul_zero]

private theorem root_mul_invRoot (g : ι → ℝ) :
    effectRoot g * effectInvRoot g = effectSupport g := by
  rw [← invRoot_mul_root g, effectInvRoot, effectRoot, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem root_mul_root (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    effectRoot g * effectRoot g = Matrix.diagonal (fun i => (g i : ℂ)) := by
  rw [effectRoot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact_mod_cast Real.mul_self_sqrt (hg i)

private theorem support_mul_root (g : ι → ℝ) :
    effectSupport g * effectRoot g = effectRoot g := by
  rw [effectSupport, effectRoot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : 0 < g i
  · rw [ite_eq_left hi, one_mul]
  · rw [ite_eq_right hi, zero_mul, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hi),
      Complex.ofReal_zero]

/-- The normalized effects in the eigenbasis of the total effect. -/
public noncomputable def normalizedEffect (A : κ → Operator ι) (g : ι → ℝ) (j : κ) : Operator ι :=
  effectInvRoot g * A j * effectInvRoot g

/-- The normalized effects sum to the identity on the positive spectral support. -/
public theorem normalized_effect_sum (A : κ → Operator ι) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hG : totalEffect A = Matrix.diagonal (fun i => (g i : ℂ))) :
    (∑ j, normalizedEffect A g j) = effectSupport g := by
  simp only [normalizedEffect, ← Finset.sum_mul, ← Finset.mul_sum]
  change effectInvRoot g * totalEffect A * effectInvRoot g = _
  rw [hG, ← root_mul_root g hg, ← Matrix.mul_assoc, invRoot_mul_root, Matrix.mul_assoc,
    root_mul_invRoot]
  rw [effectSupport, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

omit [Fintype κ] in
/-- Congruence by the self-adjoint inverse root gives positive normalized effects. -/
public theorem normalized_effect_posSemidef (A : κ → Operator ι) (g : ι → ℝ) (j : κ)
    (hA : (A j).PosSemidef) : (normalizedEffect A g j).PosSemidef := by
  have hB : (effectInvRoot g)ᴴ = effectInvRoot g := by
    simp [effectInvRoot, Matrix.diagonal_conjTranspose]
  simpa only [normalizedEffect, hB] using hA.conjTranspose_mul_mul_same (effectInvRoot g)

/-- The transformed state before normalization of its trace. -/
public noncomputable def transportedState (g : ι → ℝ) (ρ : Operator ι) : Operator ι :=
  effectRoot g * ρ * effectRoot g

/-- Eq. (6): recovering a state supported on the nonzero eigenvalues of the total effect. -/
public theorem recover_supported_state (g : ι → ℝ) (ρ : Operator ι)
    (hρ : effectSupport g * ρ * effectSupport g = ρ) :
    effectInvRoot g * transportedState g ρ * effectInvRoot g = ρ := by
  calc
    _ = (effectInvRoot g * effectRoot g) * ρ * (effectRoot g * effectInvRoot g) := by
      simp [transportedState, Matrix.mul_assoc]
    _ = ρ := by rw [invRoot_mul_root, root_mul_invRoot, hρ]

/-- The trace of the transformed state is precisely the total detection weight. -/
public theorem transported_trace (A : κ → Operator ι) (g : ι → ℝ) (ρ : Operator ι)
    (hg : ∀ i, 0 ≤ g i) (hG : totalEffect A = Matrix.diagonal (fun i => (g i : ℂ))) :
    (transportedState g ρ).trace.re = totalWeight A ρ := by
  rw [transportedState, Matrix.trace_mul_cycle, root_mul_root g hg, ← hG, totalWeight_eq]
  rfl

/-- Born probabilities for the normalized effects on the transformed state
divided by its trace equal the conditional probabilities in Eq. (3). -/
public theorem normalized_born_eq (A : κ → Operator ι) (g : ι → ℝ) (ρ : Operator ι) (j : κ)
    (hρ : effectSupport g * ρ * effectSupport g = ρ) :
    bornPair (normalizedEffect A g j) (((totalWeight A ρ : ℂ)⁻¹) • transportedState g ρ) =
      conditionalWeight A ρ j := by
  have htrace : (normalizedEffect A g j * transportedState g ρ).trace = (A j * ρ).trace := by
    calc
      _ = ((effectInvRoot g * A j) * (effectInvRoot g * transportedState g ρ)).trace := by
        simp only [normalizedEffect, Matrix.mul_assoc]
      _ = (((effectInvRoot g * transportedState g ρ) * effectInvRoot g) * A j).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [recover_supported_state g ρ hρ, Matrix.trace_mul_comm]
  rw [bornPair, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htrace]
  simp [conditionalWeight, bornPair, ← Complex.ofReal_inv, Complex.mul_re, div_eq_inv_mul]

/-- The transformed `R_G` in Eq. (5). -/
public noncomputable def normalizedScore (g : ι → ℝ) (R : Operator ι) : Operator ι :=
  effectInvRoot g * R * effectInvRoot g

/-- The biased extremal equation implies Eq. (5) for a state supported in the
nonzero eigenspaces of the total effect. -/
public theorem normalized_extremal (A : κ → Operator ι) (g : ι → ℝ) (ρ R : Operator ι)
    (hg : ∀ i, 0 ≤ g i) (hG : totalEffect A = Matrix.diagonal (fun i => (g i : ℂ)))
    (hρ : effectSupport g * ρ = ρ) (hR : R * ρ = totalEffect A * ρ) :
    normalizedScore g R * transportedState g ρ = transportedState g ρ := by
  have hroot : effectInvRoot g * totalEffect A = effectRoot g := by
    rw [hG, ← root_mul_root g hg, ← Matrix.mul_assoc, invRoot_mul_root, support_mul_root]
  calc
    _ = effectInvRoot g * R * ((effectInvRoot g * effectRoot g) * ρ) * effectRoot g := by
      simp only [normalizedScore, transportedState, Matrix.mul_assoc]
    _ = effectInvRoot g * (totalEffect A * ρ) * effectRoot g := by
      rw [invRoot_mul_root, hρ, Matrix.mul_assoc (effectInvRoot g) R ρ, hR]
    _ = _ := by rw [← Matrix.mul_assoc, hroot, transportedState]

omit [Fintype κ] [DecidableEq ι] in
/-- The sandwich update associated with Eq. (5) preserves positive semidefiniteness
for a Hermitian score and a positive semidefinite current iterate. -/
public theorem em_step_posSemidef (R ρ : Operator ι) (hR : R.IsHermitian) (hρ : ρ.PosSemidef) :
    (R * ρ * R).PosSemidef := by
  simpa only [hR.eq] using hρ.conjTranspose_mul_mul_same R

end SpectralSupport

end QatlibQuantumMeasurement.Papers.BiasedTomog06
