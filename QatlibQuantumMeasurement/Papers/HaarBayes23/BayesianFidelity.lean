module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

@[expose] public section

/-!
# Finite Bayesian fidelity and pretty good measurement

We formalize finite-record pure-state infidelity from Section III of
arXiv:2310.20565v1 and the posterior swap of Lemma 3 for an invertible
ensemble mean.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.HaarBayes23

open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

variable {d : ℕ}

/-- Real Born trace pairing of an effect and a state. -/
def born (M ρ : Operator d) : ℝ := (M * ρ).trace.re

private theorem born_nonneg {M ρ : Operator d} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ born M ρ := by
  let S := CFC.sqrt M
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have ht : (Sᴴ * ρ * S).trace = (M * ρ).trace := by
    rw [hS, Matrix.trace_mul_cycle, hSS]
  have h := (hρ.conjTranspose_mul_mul_same S).trace_nonneg
  rw [ht] at h
  exact (Complex.nonneg_iff.mp h).1

private theorem born_smul_right (M ρ : Operator d) (w : ℝ) :
    born M (w • ρ) = w * born M ρ := by
  simp [born, Matrix.trace_smul, Complex.real_smul]

private theorem born_sum_right {α : Type*} [Fintype α] (M : Operator d) (ρ : α → Operator d) :
    born M (∑ a, ρ a) = ∑ a, born M (ρ a) := by
  simp [born, Matrix.mul_sum, Matrix.trace_sum]

private theorem born_sum_left {α : Type*} [Fintype α] (M : α → Operator d) (ρ : Operator d) :
    born (∑ a, M a) ρ = ∑ a, born (M a) ρ := by
  simp [born, Matrix.sum_mul, Matrix.trace_sum]

/-- A finite prior ensemble of density matrices, as in Eqs. (1)–(2). -/
structure Ensemble (d : ℕ) (α : Type*) [Fintype α] where
  state : α → Operator d
  density : ∀ a, IsDensityOperator (state a)
  prior : α → ℝ
  prior_nonneg : ∀ a, 0 ≤ prior a
  prior_sum : ∑ a, prior a = 1

variable {α : Type*} [Fintype α]

/-- Prior-weighted evidence of a record, given its likelihood for each state. -/
def evidence (data : Ensemble d α) (L : α → ℝ) : ℝ :=
  ∑ a, data.prior a * L a

/-- The Bayesian posterior weight from Eq. (6), or Eq. (14) for a record likelihood. -/
noncomputable def posterior (data : Ensemble d α) (L : α → ℝ) (a : α) : ℝ :=
  data.prior a * L a / evidence data L

/-- The posterior mean of Eq. (8). -/
noncomputable def bayesMean (data : Ensemble d α) (L : α → ℝ) : Operator d :=
  ∑ a, posterior data L a • data.state a

/-- Positive evidence normalizes the finite posterior to one. -/
theorem posterior_sum_one (data : Ensemble d α) (L : α → ℝ) (he : 0 < evidence data L) :
    ∑ a, posterior data L a = 1 := by
  simp only [posterior, ← Finset.sum_div]
  change evidence data L / evidence data L = 1
  exact div_self he.ne'

private theorem posterior_nonneg (data : Ensemble d α) (L : α → ℝ)
    (hL : ∀ a, 0 ≤ L a) (he : 0 < evidence data L) (a : α) : 0 ≤ posterior data L a :=
  div_nonneg (mul_nonneg (data.prior_nonneg a) (hL a)) he.le

/-- At positive evidence the mean of a nonnegative-likelihood posterior is a density matrix. -/
theorem bayesMean_density (data : Ensemble d α) (L : α → ℝ)
    (hL : ∀ a, 0 ≤ L a) (he : 0 < evidence data L) : IsDensityOperator (bayesMean data L) := by
  constructor
  · exact Matrix.posSemidef_sum _ fun a _ =>
      (data.density a).1.smul (posterior_nonneg data L hL he a)
  · unfold bayesMean
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, fun a => (data.density a).2, Complex.real_smul, mul_one]
    rw [← Complex.ofReal_sum, posterior_sum_one data L he, Complex.ofReal_one]

omit [Fintype α] in
/-- The rank-one operator associated with a pure vector. -/
def pureProjector (v : Fin d → ℂ) : Operator d := Matrix.vecMulVec v (star v)

omit [Fintype α] in
/-- The squared matrix fidelity used for pure-state infidelity in Section III. -/
noncomputable def fidelity (ρ σ : Operator d) : ℝ :=
  ((CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re) ^ 2

omit [Fintype α] in
private theorem pureProjector_trace (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (pureProjector v).trace = 1 := by
  rw [pureProjector, Matrix.trace_vecMulVec, dotProduct_comm, hv]

omit [Fintype α] in
/-- With a pure first argument, the squared matrix fidelity is the
Born probability of the pure projector. -/
theorem fidelity_pure_eq_born (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1)
    (σ : Operator d) (hσ : σ.PosSemidef) :
    fidelity (pureProjector v) σ = born (pureProjector v) σ := by
  let P := pureProjector v
  let p := (star v ⬝ᵥ σ.mulVec v).re
  have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hPP : P * P = P := by
    dsimp only [P, pureProjector]
    rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
  have hp : 0 ≤ p := (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg v)).1
  have hpCast : (↑p : ℂ) = star v ⬝ᵥ σ.mulVec v :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg v)).2
  have hcompress : P * σ * P = p • P := by
    change pureProjector v * σ * pureProjector v = p • pureProjector v
    rw [pureProjector, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, hpCast]
    ring
  have hs : CFC.sqrt (p • P) = Real.sqrt p • P := by
    apply CFC.sqrt_unique _ (hP.smul (Real.sqrt_nonneg p)).nonneg
    rw [smul_mul_smul_comm, hPP, ← pow_two, Real.sq_sqrt hp]
  have hb : born P σ = p := by
    unfold p born P pureProjector
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have ht : P.trace = 1 := pureProjector_trace v hv
  change ((CFC.sqrt (CFC.sqrt P * σ * CFC.sqrt P)).trace.re) ^ 2 = born P σ
  rw [CFC.sqrt_unique hPP hP.nonneg, hcompress, hs, Matrix.trace_smul, ht, hb]
  simpa [Complex.real_smul] using Real.sq_sqrt hp

/-- The posterior fidelity term of Eq. (20) is an exact posterior average
for a pure true state. -/
theorem posteriorFidelity_eq_average (data : Ensemble d α) (L : α → ℝ)
    (hL : ∀ a, 0 ≤ L a) (he : 0 < evidence data L) (v : Fin d → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    fidelity (pureProjector v) (bayesMean data L) =
      ∑ a, posterior data L a * fidelity (pureProjector v) (data.state a) := by
  rw [fidelity_pure_eq_born v hv _ (bayesMean_density data L hL he).1, bayesMean, born_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [born_smul_right, fidelity_pure_eq_born v hv _ (data.density a).1]

variable {ν ι : Type*} [Fintype ν] [Fintype ι]

omit [Fintype α] [Fintype ι] in
/-- Product Born likelihood for a fixed sequence of single-copy measurements. -/
def recordLikelihood (M : ν → ι → Operator d) (x : ν → ι) (ρ : Operator d) : ℝ :=
  ∏ j, born (M j (x j)) ρ

omit [Fintype α] [Fintype ι] in
private theorem recordLikelihood_nonneg (M : ν → ι → Operator d)
    (hP : ∀ j i, (M j i).PosSemidef) (x : ν → ι) (ρ : Operator d) (hρ : ρ.PosSemidef) :
    0 ≤ recordLikelihood M x ρ :=
  Finset.prod_nonneg fun j _ => born_nonneg (hP j (x j)) hρ

omit [Fintype α] in
/-- The product likelihoods sum to one over all records when each measurement is complete. -/
theorem recordLikelihood_sum_one [DecidableEq ν] (M : ν → ι → Operator d) (hM : ∀ j, ∑ i, M j i = 1)
    (ρ : Operator d) (ht : ρ.trace = 1) : ∑ x : ν → ι, recordLikelihood M x ρ = 1 := by
  classical
  unfold recordLikelihood
  have hprod := Finset.sum_prod_piFinset (Finset.univ : Finset ι) (fun j i => born (M j i) ρ)
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  simp_rw [← born_sum_left, hM]
  simp [born, ht]

/-- Finite-record pure-state infidelity identity corresponding to Eq. (20)
before Haar averaging. Evidence is only required on records with positive
probability under the true state. -/
theorem finiteRecordRisk_eq [DecidableEq ν] (data : Ensemble d α) (M : ν → ι → Operator d)
    (hP : ∀ j i, (M j i).PosSemidef) (hM : ∀ j, ∑ i, M j i = 1)
    (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1)
    (he : ∀ x : ν → ι, 0 < recordLikelihood M x (pureProjector v) →
      0 < evidence data (fun a => recordLikelihood M x (data.state a))) :
    (∑ x : ν → ι, recordLikelihood M x (pureProjector v) *
      (1 - fidelity (pureProjector v)
        (bayesMean data (fun a => recordLikelihood M x (data.state a))))) =
      1 - ∑ x : ν → ι, recordLikelihood M x (pureProjector v) *
        ∑ a, posterior data (fun b => recordLikelihood M x (data.state b)) a *
          fidelity (pureProjector v) (data.state a) := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [recordLikelihood_sum_one M hM _ (pureProjector_trace v hv)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < recordLikelihood M x (pureProjector v)
  · rw [posteriorFidelity_eq_average data _
        (fun a => recordLikelihood_nonneg M hP x _ (data.density a).1) (he x hx) v hv]
  · have h0 : recordLikelihood M x (pureProjector v) = 0 :=
      le_antisymm (le_of_not_gt hx) (recordLikelihood_nonneg M hP x _
        (Matrix.posSemidef_vecMulVec_self_star v))
    simp [h0]

/-- Prior-weighted state of Eq. (2). -/
noncomputable def weightedState (data : Ensemble d α) (a : α) : Operator d :=
  data.prior a • data.state a

/-- The mean output operator of Eq. (31). -/
noncomputable def ensembleMean (data : Ensemble d α) : Operator d := ∑ a, weightedState data a

private theorem weightedState_psd (data : Ensemble d α) (a : α) :
    (weightedState data a).PosSemidef :=
  (data.density a).1.smul (data.prior_nonneg a)

private theorem ensembleMean_psd (data : Ensemble d α) : (ensembleMean data).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => weightedState_psd data a

/-- The denominator bound in Eq. (23), given its moment input.
If the ensemble mean on the measured space is a contraction divided by
`D > 0`, the evidence of a trace-one PSD effect is at most `1/D`. -/
theorem evidence_le_inv_of_moment (data : Ensemble d α) (M P : Operator d) {D : ℝ}
    (hM : M.PosSemidef) (ht : M.trace = 1) (hP : (1 - P).PosSemidef) (hD : 0 < D)
    (hmoment : ensembleMean data = D⁻¹ • P) :
    evidence data (fun a => born M (data.state a)) ≤ D⁻¹ := by
  have he : evidence data (fun a => born M (data.state a)) = born M (ensembleMean data) := by
    simp only [ensembleMean, weightedState, born_sum_right, born_smul_right, evidence]
  have h := born_nonneg hM hP
  have hsub : born M (1 - P) = 1 - born M P := by
    simp [born, mul_sub, Matrix.trace_sub, ht]
  rw [hsub] at h
  rw [he, hmoment, born_smul_right]
  exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (inv_nonneg.mpr hD.le)).trans_eq (mul_one _)

/-- The pretty-good effect of Eq. (32), using the inverse of the positive square root. -/
noncomputable def pgmEffect (data : Ensemble d α) (x : α) : Operator d :=
  (CFC.sqrt (ensembleMean data))⁻¹ * weightedState data x * (CFC.sqrt (ensembleMean data))⁻¹

/-- Each pretty-good effect is positive semidefinite. -/
theorem pgmEffect_psd (data : Ensemble d α) (x : α) : (pgmEffect data x).PosSemidef := by
  let S := CFC.sqrt (ensembleMean data)
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ensembleMean data))).isHermitian
  change (S⁻¹ * weightedState data x * S⁻¹).PosSemidef
  simpa only [hS.inv.eq] using (weightedState_psd data x).conjTranspose_mul_mul_same S⁻¹

/-- With an invertible ensemble mean, the pretty-good effects form a complete measurement. -/
theorem pgmEffect_sum_one (data : Ensemble d α) (hU : IsUnit (ensembleMean data)) :
    ∑ x, pgmEffect data x = 1 := by
  let R := ensembleMean data
  let S := CFC.sqrt R
  have hR : 0 ≤ R := (ensembleMean_psd data).nonneg
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hR
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff R hR).mpr hU)
  unfold pgmEffect
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  change S⁻¹ * R * S⁻¹ = 1
  rw [← hSS, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hdet, one_mul,
    Matrix.mul_nonsing_inv _ hdet]

private theorem pgm_swap_weight (data : Ensemble d α) (a x : α) :
    data.prior a * born (pgmEffect data x) (data.state a) =
      data.prior x * born (pgmEffect data a) (data.state x) := by
  calc
    _ = born (pgmEffect data x) (weightedState data a) := (born_smul_right _ _ _).symm
    _ = born (pgmEffect data a) (weightedState data x) := by
      unfold pgmEffect born
      rw [Matrix.mul_assoc (_ * weightedState data x), Matrix.mul_assoc (_ * weightedState data a),
        Matrix.trace_mul_comm]
    _ = _ := born_smul_right _ _ _

/-- In the complete pretty-good measurement the probability of each outcome equals its prior weight. -/
theorem pgmEvidence_eq_prior (data : Ensemble d α) (hU : IsUnit (ensembleMean data)) (x : α) :
    evidence data (fun a => born (pgmEffect data x) (data.state a)) = data.prior x := by
  unfold evidence
  simp_rw [pgm_swap_weight data _ x]
  rw [← Finset.mul_sum, ← born_sum_left, pgmEffect_sum_one data hU]
  simp [born, (data.density x).2]

/-- Lemma 3, Eqs. (33)–(36), on the invertible-mean domain. For a positive-prior
outcome of a pretty-good measurement, the posterior equals the Born probability
with the state label and the outcome label interchanged. -/
theorem pgmPosterior_eq_swapped (data : Ensemble d α) (hU : IsUnit (ensembleMean data))
    (x a : α) (hx : 0 < data.prior x) :
    posterior data (fun b => born (pgmEffect data x) (data.state b)) a =
      born (pgmEffect data a) (data.state x) := by
  rw [posterior, pgmEvidence_eq_prior data hU, pgm_swap_weight data a x, mul_comm,
    mul_div_cancel_right₀ _ hx.ne']

/-- The Bayesian mean in Eq. (34) is the operator mixture with the swapped Born weights. -/
theorem pgmBayesMean_eq_swapped (data : Ensemble d α) (hU : IsUnit (ensembleMean data))
    (x : α) (hx : 0 < data.prior x) :
    bayesMean data (fun b => born (pgmEffect data x) (data.state b)) =
      ∑ a, born (pgmEffect data a) (data.state x) • data.state a := by
  unfold bayesMean
  simp_rw [pgmPosterior_eq_swapped data hU x _ hx]

end QatlibQuantumMeasurement.Papers.HaarBayes23
