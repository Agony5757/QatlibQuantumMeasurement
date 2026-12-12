module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix

/-! # The finite complementary root estimator

In arXiv:quant-ph/0310011v1 a coefficient vector is used in both registers.
The second register has amplitudes `U c`. The exact finite count likelihood
gives the root eigen-equation through the normalized variational problem. -/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace QatlibQuantumMeasurement.Papers.RootEst03

variable {ι : Type*} [Fintype ι]

/-- The total Born mass of the coefficient vector. -/
public noncomputable def amplitudeMass (c : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (c i)

private theorem dot_self_ofReal (c : ι → ℂ) :
    star c ⬝ᵥ c = (amplitudeMass c : ℂ) := by
  rw [dotProduct, amplitudeMass, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.normSq_eq_conj_mul_self.symm

/-- Eqs. (18)–(19): a unitary change of representation preserves the total Born mass. -/
public theorem unitary_preserves_mass (U : Matrix ι ι ℂ) [DecidableEq ι]
    (hU : Uᴴ * U = 1) (c : ι → ℂ) : amplitudeMass (U *ᵥ c) = amplitudeMass c := by
  have h : star (U *ᵥ c) ⬝ᵥ (U *ᵥ c) = star c ⬝ᵥ c := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hU, Matrix.one_mulVec]
  rw [dot_self_ofReal, dot_self_ofReal] at h
  exact_mod_cast h

/-- Eq. (20), the finite product likelihood of the two complementary count tables. -/
public noncomputable def likelihoodProduct (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ) : ℝ :=
  (∏ i, Complex.normSq (c i) ^ n i) * ∏ j, Complex.normSq ((U *ᵥ c) j) ^ m j

/-- The logarithmic likelihood for one of the representations. -/
public noncomputable def armLogLikelihood (n : ι → ℕ) (c : ι → ℂ) : ℝ :=
  ∑ i, (n i : ℝ) * Real.log (Complex.normSq (c i))

/-- Eqs. (13), (15) and (20), with the second count table evaluated at `U c`. -/
public noncomputable def logLikelihood (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ) : ℝ :=
  armLogLikelihood n c + armLogLikelihood m (U *ᵥ c)

/-- A nonzero count has a nonzero Born amplitude in its measurement basis. -/
public def ActiveWeights (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ) : Prop :=
  (∀ i, n i ≠ 0 → c i ≠ 0) ∧ ∀ j, m j ≠ 0 → (U *ᵥ c) j ≠ 0

private theorem log_arm_product (n : ι → ℕ) (c : ι → ℂ)
    (hn : ∀ i, n i ≠ 0 → c i ≠ 0) :
    Real.log (∏ i, Complex.normSq (c i) ^ n i) = armLogLikelihood n c := by
  have h (i : ι) : Complex.normSq (c i) ^ n i ≠ 0 := by
    by_cases hi : n i = 0
    · simp [hi]
    · exact pow_ne_zero _ (fun hz => hn i hi (Complex.normSq_eq_zero.mp hz))
  rw [Real.log_prod (fun i _ => h i)]
  simp [armLogLikelihood, Real.log_pow]

private theorem arm_prod_pos (k : ι → ℕ) (v : ι → ℂ) (hk : ∀ i, k i ≠ 0 → v i ≠ 0) :
    0 < ∏ i, Complex.normSq (v i) ^ k i := by
  apply Finset.prod_pos
  intro i _
  by_cases hi : k i = 0
  · simp [hi]
  · exact pow_pos (Complex.normSq_pos.mpr (hk i hi)) _

/-- The additive log criterion is the logarithm of the actual count product. -/
public theorem log_likelihood_product (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ)
    (h : ActiveWeights U n m c) :
    Real.log (likelihoodProduct U n m c) = logLikelihood U n m c := by
  rw [likelihoodProduct, Real.log_mul (arm_prod_pos n c h.1).ne' (arm_prod_pos m _ h.2).ne',
    log_arm_product n c h.1, log_arm_product m _ h.2, logLikelihood]

/-- The score components `nᵢ/conj(cᵢ)` of one measurement representation. -/
public noncomputable def armScore (n : ι → ℕ) (c : ι → ℂ) (i : ι) : ℂ :=
  (n i : ℂ) / star (c i)

/-- The bracketed score in Eq. (21), including the adjoint change of basis. -/
public noncomputable def rootScore (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ) :
    ι → ℂ :=
  armScore n c + Uᴴ *ᵥ armScore m (U *ᵥ c)

/-- The count-weighted likelihood matrix in the finite register bases. -/
public noncomputable def rootOperator [DecidableEq ι] (U : Matrix ι ι ℂ) (n m : ι → ℕ)
    (c : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (((n i : ℝ) / Complex.normSq (c i) : ℝ) : ℂ)) +
    Uᴴ * Matrix.diagonal (fun j => (((m j : ℝ) / Complex.normSq ((U *ᵥ c) j) : ℝ) : ℂ)) * U

/-- Eqs. (16)–(17) and (21) agree in the finite complementary registers. -/
public theorem rootOperator_mulVec [DecidableEq ι] (U : Matrix ι ι ℂ) (n m : ι → ℕ)
    (c : ι → ℂ) : rootOperator U n m c *ᵥ c = rootScore U n m c := by
  have ha (k : ι → ℕ) (v : ι → ℂ) :
      Matrix.diagonal (fun i => (((k i : ℝ) / Complex.normSq (v i) : ℝ) : ℂ)) *ᵥ v = armScore k v := by
    funext i
    rw [Matrix.mulVec_diagonal, armScore]
    by_cases hz : v i = 0
    · simp [hz]
    · rw [Complex.ofReal_div, Complex.ofReal_natCast]
      have hn : (Complex.normSq (v i) : ℂ) ≠ 0 := by
        exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
      have hconj : star (v i) ≠ 0 := star_ne_zero.mpr hz
      field_simp [hn, hconj]
      change (k i : ℂ) * v i * star (v i) = _
      rw [mul_assoc]
      exact congrArg ((k i : ℂ) * ·) (Complex.mul_conj (v i))
  rw [rootOperator, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ha, ha, rootScore]

private theorem arm_score_mass (n : ι → ℕ) (c : ι → ℂ)
    (hn : ∀ i, n i ≠ 0 → c i ≠ 0) :
    star c ⬝ᵥ armScore n c = (∑ i, (n i : ℂ)) := by
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change star (c i) * ((n i : ℂ) / star (c i)) = _
  by_cases hi : n i = 0
  · simp [hi]
  · rw [mul_comm, div_mul_cancel₀ _ (star_ne_zero.mpr (hn i hi))]

/-- The root score paired with the state gives exactly the total number of observations. -/
public theorem rootScore_total (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ)
    (h : ActiveWeights U n m c) :
    star c ⬝ᵥ rootScore U n m c = (∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ) := by
  rw [rootScore, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    arm_score_mass n c h.1, arm_score_mass m _ h.2]

private theorem raw_amplitude_derivative (z v : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq (z + (t : ℂ) * v))
      (2 * (star z * v).re) 0 := by
  have hpoly (t : ℝ) : Complex.normSq (z + (t : ℂ) * v) =
      Complex.normSq z + t * (2 * (star z * v).re) + t ^ 2 * Complex.normSq v := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hId : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hl := (hId.mul_const (2 * (star z * v).re)).const_add (Complex.normSq z)
  have hq := (hId.pow 2).mul_const (Complex.normSq v)
  simpa [hpoly] using hl.fun_add hq

private theorem real_arm_score (n : ℕ) (z v : ℂ) :
    (star ((n : ℂ) / star z) * v).re =
      (n : ℝ) * ((star z * v).re / Complex.normSq z) := by
  rw [star_div₀, star_natCast, star_star, div_eq_mul_inv, Complex.inv_def]
  change ((n : ℂ) * (star z * ((Complex.normSq z)⁻¹ : ℝ)) * v).re = _
  have h : (n : ℂ) * (star z * ((Complex.normSq z)⁻¹ : ℝ)) * v =
      ((n : ℂ) * ((Complex.normSq z)⁻¹ : ℝ)) * (star z * v) := by ring
  rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv]
  ring

private theorem arm_log_hasDerivAt (n : ι → ℕ) (c V : ι → ℂ)
    (hn : ∀ i, n i ≠ 0 → c i ≠ 0) :
    HasDerivAt (fun t : ℝ => armLogLikelihood n (c + (t : ℂ) • V))
      (2 * (star (armScore n c) ⬝ᵥ V).re) 0 := by
  have hi (i : ι) : HasDerivAt (fun t : ℝ =>
      (n i : ℝ) * Real.log (Complex.normSq (c i + (t : ℂ) * V i)))
      (2 * (star (armScore n c i) * V i).re) 0 := by
    by_cases hzero : n i = 0
    · simpa [hzero, armScore] using (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · have hp : Complex.normSq (c i + ((0 : ℝ) : ℂ) * V i) ≠ 0 := by
        simpa using (Complex.normSq_pos.mpr (hn i hzero)).ne'
      convert ((raw_amplitude_derivative (c i) (V i)).log hp).const_mul (n i : ℝ) using 1
      rw [armScore, real_arm_score]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  simpa only [armLogLikelihood, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply, Complex.re_sum, Finset.mul_sum] using hsum

/-- The exact log-likelihood slope through an affine coefficient direction. -/
public theorem logLikelihood_derivative (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c V : ι → ℂ)
    (h : ActiveWeights U n m c) :
    HasDerivAt (fun t : ℝ => logLikelihood U n m (c + (t : ℂ) • V))
      (2 * (star (rootScore U n m c) ⬝ᵥ V).re) 0 := by
  have hsum := (arm_log_hasDerivAt n c V h.1).fun_add
    (arm_log_hasDerivAt m (U *ᵥ c) (U *ᵥ V) h.2)
  have hb : star (Uᴴ *ᵥ armScore m (U *ᵥ c)) ⬝ᵥ V =
      star (armScore m (U *ᵥ c)) ⬝ᵥ (U *ᵥ V) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  simpa only [logLikelihood, Matrix.mulVec_add, Matrix.mulVec_smul, rootScore, star_add,
    add_dotProduct, hb, Complex.add_re, mul_add] using hsum

private theorem amplitudeMass_derivative (c V : ι → ℂ) :
    HasDerivAt (fun t : ℝ => amplitudeMass (c + (t : ℂ) • V))
      (2 * (star c ⬝ᵥ V).re) 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => raw_amplitude_derivative (c i) (V i))
  simpa only [amplitudeMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Complex.re_sum, Finset.mul_sum] using hsum

/-- The Lagrange criterion of Eq. (14) for the unit norm constraint. -/
public noncomputable def rootLagrangian (U : Matrix ι ι ℂ) (n m : ι → ℕ) (lam : ℝ) (c : ι → ℂ) : ℝ :=
  logLikelihood U n m c - lam * (amplitudeMass c - 1)

/-- The directional derivative of the finite unit-norm Lagrangian in Eq. (14). -/
public theorem rootLagrangian_derivative (U : Matrix ι ι ℂ) (n m : ι → ℕ) (lam : ℝ)
    (c V : ι → ℂ) (h : ActiveWeights U n m c) :
    HasDerivAt (fun t : ℝ => rootLagrangian U n m lam (c + (t : ℂ) • V))
      (2 * (star (rootScore U n m c - (lam : ℂ) • c) ⬝ᵥ V).re) 0 := by
  have hf := (logLikelihood_derivative U n m c V h).fun_sub
    (((amplitudeMass_derivative c V).sub_const 1).const_mul lam)
  have hstar : star ((lam : ℂ) • c) = (lam : ℂ) • star c := by
    rw [star_smul]
    simp
  change HasDerivAt (fun t : ℝ =>
    logLikelihood U n m (c + (t : ℂ) • V) - lam * (amplitudeMass (c + (t : ℂ) • V) - 1)) _ 0
  convert hf using 1
  rw [star_sub, hstar, sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private noncomputable def normalized (c : ι → ℂ) : ι → ℂ :=
  ((Real.sqrt (amplitudeMass c) : ℂ)⁻¹) • c

private theorem mass_smul (a : ℂ) (c : ι → ℂ) :
    amplitudeMass (a • c) = Complex.normSq a * amplitudeMass c := by
  simp only [amplitudeMass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

private theorem normalizing_factor_mass {c : ι → ℂ} (hc : 0 < amplitudeMass c) :
    Complex.normSq ((Real.sqrt (amplitudeMass c) : ℂ)⁻¹) = (amplitudeMass c)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hc.le]

private theorem normalized_mass {c : ι → ℂ} (hc : 0 < amplitudeMass c) :
    amplitudeMass (normalized c) = 1 := by
  rw [normalized, mass_smul, normalizing_factor_mass hc, inv_mul_cancel₀ hc.ne']

private theorem armLog_scale (n : ι → ℕ) (c : ι → ℂ) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ i, n i ≠ 0 → c i ≠ 0) :
    armLogLikelihood n (a • c) =
      armLogLikelihood n c + (∑ i, (n i : ℝ)) * Real.log (Complex.normSq a) := by
  rw [armLogLikelihood, armLogLikelihood, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : n i = 0
  · simp [hi]
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    rw [Real.log_mul (Complex.normSq_pos.mpr ha).ne' (Complex.normSq_pos.mpr (h i hi)).ne']
    ring

private theorem log_normalized (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ)
    (hc : 0 < amplitudeMass c) (h : ActiveWeights U n m c) :
    logLikelihood U n m (normalized c) = logLikelihood U n m c -
      ((∑ i, (n i : ℝ)) + ∑ j, (m j : ℝ)) * Real.log (amplitudeMass c) := by
  have ha : (Real.sqrt (amplitudeMass c) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  rw [normalized, logLikelihood, Matrix.mulVec_smul, armLog_scale n c ha h.1,
    armLog_scale m (U *ᵥ c) ha h.2, normalizing_factor_mass hc, Real.log_inv, logLikelihood]
  ring

private theorem active_near (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c V : ι → ℂ)
    (h : ActiveWeights U n m c) :
    ∀ᶠ t : ℝ in 𝓝 0, ActiveWeights U n m (c + (t : ℂ) • V) := by
  have hav (k : ι → ℕ) (a d : ι → ℂ) (hk : ∀ i, k i ≠ 0 → a i ≠ 0) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i, k i ≠ 0 → a i + (t : ℂ) * d i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : k i = 0
    · simp [hi]
    · have hcont : ContinuousAt (fun t : ℝ => a i + (t : ℂ) * d i) 0 :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (hcont.eventually_ne (by simpa using hk i hi)).mono fun _ ht _ => ht
  filter_upwards [hav n c V h.1, hav m (U *ᵥ c) (U *ᵥ V) h.2] with t hn hm
  simpa only [ActiveWeights, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] using And.intro hn hm

/-- Eq. (21) at a local maximum of the finite log likelihood constrained to unit Born mass.
Multiplication by the total count gives this form of the equation, including the no-count case. -/
public theorem stationary_root_score (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ)
    (hc : amplitudeMass c = 1) (h : ActiveWeights U n m c)
    (hmax : IsLocalMaxOn (logLikelihood U n m) {v | amplitudeMass v = 1} c) :
    rootScore U n m c = ((∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ)) • c := by
  let total : ℝ := (∑ i, (n i : ℝ)) + ∑ j, (m j : ℝ)
  let V := rootScore U n m c - (total : ℂ) • c
  let path (t : ℝ) := c + (t : ℂ) • V
  have h0 : path 0 = c := by simp [path]
  have hmass := amplitudeMass_derivative c V
  have hmass0 : amplitudeMass (path 0) = 1 := by rw [h0, hc]
  have hdpos : ∀ᶠ t in 𝓝 0, 0 < amplitudeMass (path t) :=
    continuousAt_const.eventually_lt hmass.continuousAt (by
      change 0 < amplitudeMass (path 0)
      rw [hmass0]
      exact zero_lt_one)
  have hnorm0 : normalized (path 0) = c := by simp [normalized, h0, hc]
  have hpath : ContinuousAt path 0 :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.smul continuousAt_const)
  have hscale : ContinuousAt (fun t => (Real.sqrt (amplitudeMass (path t)) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp hmass.continuousAt)
  have hnorm : ContinuousAt (fun t => normalized (path t)) 0 :=
    (hscale.inv₀ (by simp [hmass0])).smul hpath
  have htend : Tendsto (fun t => normalized (path t)) (𝓝 0) (𝓝[{v | amplitudeMass v = 1}] c) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hnorm0] using hnorm.tendsto,
      hdpos.mono fun _ ht => normalized_mass ht⟩
  have hloc : IsLocalMax (fun t => logLikelihood U n m (normalized (path t))) 0 := by
    change IsMaxFilter (logLikelihood U n m) (𝓝[{v | amplitudeMass v = 1}] c) c at hmax
    have hmax' : IsMaxFilter (logLikelihood U n m) (𝓝[{v | amplitudeMass v = 1}] c)
        ((fun t : ℝ => normalized (path t)) 0) := by simpa only [hnorm0] using hmax
    exact hmax'.comp_of_tendsto (g := fun t : ℝ => normalized (path t))
      (b := (0 : ℝ)) htend
  have hmass_ne : amplitudeMass (c + ((0 : ℝ) : ℂ) • V) ≠ 0 := by
    change amplitudeMass (path 0) ≠ 0
    rw [hmass0]
    exact one_ne_zero
  have hlog := (hmass.log hmass_ne).const_mul total
  have hder := (logLikelihood_derivative U n m c V h).fun_sub hlog
  have heq : (fun t => logLikelihood U n m (normalized (path t))) =ᶠ[𝓝 0]
      (fun t => logLikelihood U n m (path t) - total * Real.log (amplitudeMass (path t))) := by
    filter_upwards [hdpos, active_near U n m c V h] with t hpos hact
    exact log_normalized U n m (path t) hpos hact
  have hnormder := heq.hasDerivAt_iff.mpr hder
  have hz := hnormder.deriv.symm.trans hloc.deriv_eq_zero
  have hpair := rootLagrangian_derivative U n m total c V h
  have hv : 2 * (star V ⬝ᵥ V).re = 0 := hpair.deriv.symm.trans <| by
    have hlag := (logLikelihood_derivative U n m c V h).fun_sub ((hmass.sub_const 1).const_mul total)
    change deriv (fun t : ℝ => logLikelihood U n m (path t) -
      total * (amplitudeMass (path t) - 1)) 0 = 0
    rw [hlag.deriv]
    simpa only [show amplitudeMass (c + ((0 : ℝ) : ℂ) • V) = 1 from hmass0, div_one] using hz
  rw [dot_self_ofReal, Complex.ofReal_re, amplitudeMass] at hv
  have hmassV : (∑ i, Complex.normSq (V i)) = 0 := by linarith
  have hV : V = 0 := by
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (V j))).mp
        hmassV i (Finset.mem_univ _))
  have htotal : (total : ℂ) = (∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ) := by
    simp [total, Complex.ofReal_sum]
  simpa only [htotal] using sub_eq_zero.mp hV

/-- The finite constrained likelihood maximizer solves Eq. (16) with the total sample
size as eigenvalue for the measurement operator from Eq. (17). -/
public theorem stationary_root_equation [DecidableEq ι] (U : Matrix ι ι ℂ) (n m : ι → ℕ)
    (c : ι → ℂ) (hc : amplitudeMass c = 1) (h : ActiveWeights U n m c)
    (hmax : IsLocalMaxOn (logLikelihood U n m) {v | amplitudeMass v = 1} c) :
    rootOperator U n m c *ᵥ c = ((∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ)) • c := by
  rw [rootOperator_mulVec]
  exact stationary_root_score U n m c hc h hmax

/-- The normalized root score in the printed Eq. (21) at a local maximum of the product
likelihood of Eq. (20), when at least one observation is recorded. -/
public theorem likelihood_maximizer_root (U : Matrix ι ι ℂ) (n m : ι → ℕ) (c : ι → ℂ)
    (hc : amplitudeMass c = 1) (h : ActiveWeights U n m c)
    (hmax : IsLocalMaxOn (likelihoodProduct U n m) {v | amplitudeMass v = 1} c)
    (htotal : (∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ) ≠ 0) :
    (((∑ i, (n i : ℂ)) + ∑ j, (m j : ℂ))⁻¹) • rootScore U n m c = c := by
  have ha (k : ι → ℕ) (f : (ι → ℂ) → ι → ℂ) (hf : Continuous f)
      (hk : ∀ i, k i ≠ 0 → f c i ≠ 0) :
      ∀ᶠ v in 𝓝 c, ∀ i, k i ≠ 0 → f v i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : k i = 0
    · simp [hi]
    · exact (((continuous_apply i).comp hf).continuousAt.eventually_ne (hk i hi)).mono fun _ hx _ => hx
  have hU : Continuous (fun v : ι → ℂ => U *ᵥ v) := continuous_const.matrix_mulVec continuous_id
  have han : ∀ᶠ v in 𝓝 c, ActiveWeights U n m v :=
    (ha n id continuous_id h.1).and (ha m _ hU h.2)
  have hlog : IsLocalMaxOn (logLikelihood U n m) {v | amplitudeMass v = 1} c := by
    change ∀ᶠ v in 𝓝[{v | amplitudeMass v = 1}] c,
      logLikelihood U n m v ≤ logLikelihood U n m c
    change ∀ᶠ v in 𝓝[{v | amplitudeMass v = 1}] c,
      likelihoodProduct U n m v ≤ likelihoodProduct U n m c at hmax
    filter_upwards [hmax, han.filter_mono nhdsWithin_le_nhds] with v hv hvActive
    rw [← log_likelihood_product U n m v hvActive, ← log_likelihood_product U n m c h]
    exact Real.log_le_log (mul_pos (arm_prod_pos n v hvActive.1) (arm_prod_pos m _ hvActive.2)) hv
  rw [stationary_root_score U n m c hc h hlog, smul_smul, inv_mul_cancel₀ htotal, one_smul]

end QatlibQuantumMeasurement.Papers.RootEst03
