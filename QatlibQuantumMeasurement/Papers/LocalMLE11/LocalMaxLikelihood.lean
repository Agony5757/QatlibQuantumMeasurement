module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped ComplexOrder Matrix

/-!
# Local solutions of maximum likelihood estimation in quantum state tomography

This file formalizes the algebraic and convex-optimization structure of maximum
likelihood estimation (MLE) in quantum state tomography, following arXiv:1103.3682v2:
the parameterized density matrix `rho(t) = T†T / tr(T†T)` of Eq. (11), the linear
inversion system of Eqs. (1)-(5), concavity of the log-likelihood and convexity of
the negative log-likelihood (Section II), the KKT and `R rho R = rho` optimality
conditions (Section IV), and the one-dimensional convexity argument implying that
local minima of a convex negative log-likelihood are global (Section V).
-/

namespace QatlibQuantumMeasurement.Papers.LocalMLE11

@[expose] public section

variable {d : ℕ}

/-! ## The feasible set of problem (7) -/

/-- `S`: the set of density matrices, i.e. Hermitian, positive semidefinite matrices
of unit trace. This is the feasible set of the MLE problem (7). -/
public def IsDensity (rho : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  rho.IsHermitian ∧ rho.PosSemidef ∧ rho.trace = 1

/-- Convexity of the feasible set `S` (Section II, paragraph after Eq. (7)): if `rho`
and `sigma` are density matrices and `lam` lies in `[0,1]`, then
`lam rho + (1-lam) sigma` is again a density matrix. -/
public theorem isDensity_convex_combo {rho sigma : Matrix (Fin d) (Fin d) ℂ}
    (hrho : IsDensity rho) (hsigma : IsDensity sigma) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsDensity ((lam : ℂ) • rho + ((1 - lam : ℝ) : ℂ) • sigma) := by
  obtain ⟨hrh, hrp, hrt⟩ := hrho
  obtain ⟨hsh, hsp, hst⟩ := hsigma
  refine ⟨?_, ?_, ?_⟩
  · exact (hrh.smul (Complex.conj_ofReal lam)).add (hsh.smul (Complex.conj_ofReal (1 - lam)))
  · exact (hrp.smul (by simp [Complex.le_def, h0])).add
      (hsp.smul (by simp [Complex.le_def]; exact h1))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hrt, hst]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring

/-! ## The parameterized density matrix (Eqs. (8)-(11)) -/

/-- Eq. (8): for every matrix `T`, the product `T†T` is positive semidefinite, since
`<psi|T†T|psi> = <T psi|T psi> >= 0` for every vector `|psi>`. -/
public theorem gram_posSemidef (T : Matrix (Fin d) (Fin d) ℂ) :
    (Tᴴ * T).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self T

/-- Eq. (8): `T†T` is Hermitian, hence the normalization in Eq. (9) is a legitimate
candidate density matrix. -/
public theorem gram_isHermitian (T : Matrix (Fin d) (Fin d) ℂ) :
    (Tᴴ * T).IsHermitian :=
  (gram_posSemidef T).isHermitian

/-- Eq. (9) and Eq. (11): the parameterized density matrix
`rho(t) = T(t)†T(t) / tr(T(t)†T(t))`, i.e. the normalization of `T†T` by its trace. -/
public noncomputable def rhoParam (T : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((Tᴴ * T).trace)⁻¹ • (Tᴴ * T)

/-- Eq. (9): the normalized matrix `T†T / tr(T†T)` has unit trace whenever
`tr(T†T) != 0`, so `rho(t)` satisfies the trace constraint in (11). -/
public theorem rhoParam_trace (T : Matrix (Fin d) (Fin d) ℂ)
    (h : (Tᴴ * T).trace ≠ 0) : (rhoParam T).trace = 1 := by
  simp only [rhoParam, Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ h

/-- Eq. (11) and the discussion after it: multiplying `T` by a scalar `c` multiplies
`T†T` by `c†c`, so the normalized matrix depends only on the ray of `T`; hence
`rho(c t) = rho(t)` for every `c` with `c†c != 0` (in particular every `c != 0`,
the paper's `alpha t` with `alpha != 0`). -/
public theorem rhoParam_smul (T : Matrix (Fin d) (Fin d) ℂ) {c : ℂ}
    (hc : star c * c ≠ 0) : rhoParam (c • T) = rhoParam T := by
  have hgram : (c • T)ᴴ * (c • T) = (star c * c) • (Tᴴ * T) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp only [rhoParam, hgram, Matrix.trace_smul, smul_eq_mul, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Eq. (11): the sign flip `t -> -t` leaves `rho(t)` invariant; this is the
simplest instance of the non-injectivity of the parameterization (the paper's four
solutions `(±1/sqrt 2, ±1/sqrt 2, 0, 0)` for `rho = I/2`). -/
public theorem rhoParam_neg (T : Matrix (Fin d) (Fin d) ℂ) :
    rhoParam (-T) = rhoParam T := by
  have h : (-T)ᴴ * (-T) = Tᴴ * T := by
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
  simp only [rhoParam, h]

/-- Rank-deficiency boundary condition: if `T` has a kernel vector `x`, then
`rho(t) = T†T / tr(T†T)` annihilates `x` as well. Hence singular `T` produces a
rank-deficient density matrix on the boundary of `S`. -/
public theorem rhoParam_mulVec_eq_zero (T : Matrix (Fin d) (Fin d) ℂ) {x : Fin d → ℂ}
    (hx : T *ᵥ x = 0) : rhoParam T *ᵥ x = 0 := by
  simp only [rhoParam]
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hx]
  simp

/-! ## Linear inversion (Eqs. (1)-(5)) -/

/-- Eq. (4): expanding `rho = sum_nu S_nu Gamma_nu` in the Hermitian basis converts
the Born probability `tr(O_mu rho)` into the linear combination
`sum_nu S_nu tr(O_mu Gamma_nu)`. -/
public theorem bornProb_expansion {κ : Type*} [Fintype κ]
    (O : Matrix (Fin d) (Fin d) ℂ) (Gamma : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : κ → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ)
    (hrho : rho = ∑ nu, S nu • Gamma nu) :
    (O * rho).trace = ∑ nu, S nu * (O * Gamma nu).trace := by
  rw [hrho, Finset.mul_sum]
  simp only [Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- Eq. (5): the matrix `B` of the linear-inversion system, with entries
`B_(mu,nu) = tr(O_mu Gamma_nu)`. -/
public def linearSystemMatrix {ι κ : Type*}
    (O : ι → Matrix (Fin d) (Fin d) ℂ) (Gamma : κ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix ι κ ℂ :=
  fun mu nu => (O mu * Gamma nu).trace

/-- Eq. (5): with `f_mu = tr(O_mu rho)` and `S` the Stokes vector, the
linear-inversion system reads `f = B s`, i.e. `f_mu = sum_nu B_(mu,nu) S_nu`. -/
public theorem linear_inversion_system {ι κ : Type*} [Fintype κ]
    (O : ι → Matrix (Fin d) (Fin d) ℂ) (Gamma : κ → Matrix (Fin d) (Fin d) ℂ)
    (S : κ → ℂ) (rho : Matrix (Fin d) (Fin d) ℂ)
    (hrho : rho = ∑ nu, S nu • Gamma nu) (mu : ι) :
    (O mu * rho).trace = ∑ nu, linearSystemMatrix O Gamma mu nu * S nu := by
  rw [bornProb_expansion (O mu) Gamma S rho hrho]
  refine Finset.sum_congr rfl (fun nu _ => ?_)
  simp only [linearSystemMatrix]
  ring

/-- Eq. (2) with the orthonormality (1): if `tr(Gamma_nu Gamma_mu) = delta_(nu,mu)`
and `rho = sum_mu S_mu Gamma_mu`, the Stokes parameters are recovered as
`S_nu = tr(Gamma_nu rho)`. -/
public theorem stokes_recovery {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Gamma : κ → Matrix (Fin d) (Fin d) ℂ) (S : κ → ℂ)
    (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : rho = ∑ mu, S mu • Gamma mu)
    (horth : ∀ nu mu, (Gamma nu * Gamma mu).trace = if nu = mu then 1 else 0)
    (nu : κ) : (Gamma nu * rho).trace = S nu := by
  rw [bornProb_expansion (Gamma nu) Gamma S rho hrho]
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## Concavity of the log-likelihood and convexity of the negative log-likelihood -/

/-- Concavity of the logarithm on the positive axis (Section II): for `a, b > 0` and
`t` in `[0,1]`, `(1-t) log a + t log b <= log((1-t) a + t b)`. This is the scalar
inequality behind concavity of the log-likelihood. -/
public theorem log_segment_concave {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log a + t * Real.log b ≤ Real.log ((1 - t) * a + t * b) := by
  set m : ℝ := (1 - t) * a + t * b with hm
  have h1t : 0 ≤ 1 - t := by linarith
  have hm_pos : 0 < m := by
    rcases lt_or_eq_of_le ht0 with hpos | hzero
    · have h1 : 0 ≤ (1 - t) * a := mul_nonneg h1t ha.le
      have h2 : 0 < t * b := mul_pos hpos hb
      rw [hm]
      linarith
    · rw [hm, ← hzero]
      simp only [zero_mul, add_zero, sub_zero, one_mul]
      exact ha
  have hlog_a : Real.log (a / m) = Real.log a - Real.log m :=
    Real.log_div ha.ne' hm_pos.ne'
  have hlog_b : Real.log (b / m) = Real.log b - Real.log m :=
    Real.log_div hb.ne' hm_pos.ne'
  have hle_a : (1 - t) * Real.log (a / m) ≤ (1 - t) * (a / m - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hm_pos)) h1t
  have hle_b : t * Real.log (b / m) ≤ t * (b / m - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hm_pos)) ht0
  have hsum : (1 - t) * (a / m - 1) + t * (b / m - 1) = 0 := by
    have hdiv : (1 - t) * (a / m) + t * (b / m) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hm, div_self hm_pos.ne']
    have hsub : (1 - t) * (a / m - 1) + t * (b / m - 1)
        = (1 - t) * (a / m) + t * (b / m) - ((1 - t) + t) := by ring
    rw [hsub, hdiv]
    ring
  have hkey : (1 - t) * Real.log (a / m) + t * Real.log (b / m) ≤ 0 := by
    linarith
  rw [hlog_a, hlog_b] at hkey
  linarith

/-- Log-likelihood concavity (Section II, after Eq. (6)): for counts `n_mu >= 0` and
positive probabilities `(1-t) p_mu + t q_mu` along the segment from `p` to `q`, the
weighted log-likelihood `sum_mu n_mu log((1-t) p_mu + t q_mu)` is concave in `t`. -/
public theorem logLikelihood_concave_segment {ι : Type*} [Fintype ι]
    (n p q : ι → ℝ) (hn : ∀ mu, 0 ≤ n mu) (hp : ∀ mu, 0 < p mu) (hq : ∀ mu, 0 < q mu)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (∑ mu, n mu * Real.log (p mu)) + t * (∑ mu, n mu * Real.log (q mu))
      ≤ ∑ mu, n mu * Real.log ((1 - t) * p mu + t * q mu) := by
  have hterm : ∀ mu, (1 - t) * (n mu * Real.log (p mu)) + t * (n mu * Real.log (q mu))
      ≤ n mu * Real.log ((1 - t) * p mu + t * q mu) := by
    intro mu
    have h := log_segment_concave (hp mu) (hq mu) ht0 ht1
    have hmul := mul_le_mul_of_nonneg_left h (hn mu)
    calc (1 - t) * (n mu * Real.log (p mu)) + t * (n mu * Real.log (q mu))
        = n mu * ((1 - t) * Real.log (p mu) + t * Real.log (q mu)) := by ring
      _ ≤ n mu * Real.log ((1 - t) * p mu + t * q mu) := hmul
  calc (1 - t) * (∑ mu, n mu * Real.log (p mu)) + t * (∑ mu, n mu * Real.log (q mu))
      = ∑ mu, ((1 - t) * (n mu * Real.log (p mu)) + t * (n mu * Real.log (q mu))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ mu, n mu * Real.log ((1 - t) * p mu + t * q mu) :=
        Finset.sum_le_sum (fun mu _ => hterm mu)

/-- Eq. (7): the negative log-likelihood `F = -log L` is convex along segments,
`F((1-t) p + t q) <= (1-t) F(p) + t F(q)`, the property invoked after Eq. (7) to
conclude that every local minimum is global. -/
public theorem negLogLikelihood_convex_segment {ι : Type*} [Fintype ι]
    (n p q : ι → ℝ) (hn : ∀ mu, 0 ≤ n mu) (hp : ∀ mu, 0 < p mu) (hq : ∀ mu, 0 < q mu)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(∑ mu, n mu * Real.log ((1 - t) * p mu + t * q mu))
      ≤ (1 - t) * (-(∑ mu, n mu * Real.log (p mu)))
        + t * (-(∑ mu, n mu * Real.log (q mu))) := by
  have h := logLikelihood_concave_segment n p q hn hp hq ht0 ht1
  linarith

/-- Eq. (15): for Gaussian noise the negative log-likelihood is
`F(rho) = sum_mu (p_mu - f_mu)^2 / (2 p_mu)` with `p_mu = tr(O_mu rho)`, and it is
nonnegative. -/
public theorem gaussian_negLogLikelihood_nonneg {ι : Type*} [Fintype ι]
    (p f : ι → ℝ) (hp : ∀ mu, 0 < p mu) :
    0 ≤ ∑ mu, (p mu - f mu) ^ 2 / (2 * p mu) := by
  exact Finset.sum_nonneg (fun mu _ =>
    div_nonneg (sq_nonneg _) (mul_pos two_pos (hp mu)).le)

/-- Eq. (15): the Gaussian negative log-likelihood vanishes exactly when every Born
probability equals the observed normalized frequency, i.e. when the linear-inversion
prediction `p = f` is feasible and therefore also maximizes the likelihood. -/
public theorem gaussian_negLogLikelihood_eq_zero_iff {ι : Type*} [Fintype ι]
    (p f : ι → ℝ) (hp : ∀ mu, 0 < p mu) :
    (∑ mu, (p mu - f mu) ^ 2 / (2 * p mu)) = 0 ↔ ∀ mu, p mu = f mu := by
  constructor
  · intro h mu
    have hnonneg : ∀ nu ∈ (Finset.univ : Finset ι), 0 ≤ (p nu - f nu) ^ 2 / (2 * p nu) :=
      fun nu _ => div_nonneg (sq_nonneg _) (mul_pos two_pos (hp nu)).le
    have hzero : (p mu - f mu) ^ 2 / (2 * p mu) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h mu (Finset.mem_univ mu)
    have hden : (2 * p mu) ≠ 0 := (mul_pos two_pos (hp mu)).ne'
    have hsq : (p mu - f mu) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hzero with h' | h'
      · exact h'
      · exact absurd h' hden
    have hdiff : p mu - f mu = 0 := by
      have : (p mu - f mu) * (p mu - f mu) = 0 := by simpa [sq] using hsq
      exact mul_self_eq_zero.mp this
    linarith
  · intro h
    exact Finset.sum_eq_zero (fun mu _ => by simp [h mu])

/-! ## KKT conditions and the extremal equation `R rho R = rho` -/

/-- The KKT conditions of problem (7): the gradient of the negative log-likelihood
satisfies `grad = mu I - Lambda` for a real multiplier `mu`, with `Lambda` positive
semidefinite and complementary slackness `Lambda rho = 0`. -/
public def KKTStationary (grad rho lam : Matrix (Fin d) (Fin d) ℂ) (mu : ℝ) : Prop :=
  grad = (mu : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - lam ∧ lam.PosSemidef ∧ lam * rho = 0

/-- KKT stationarity `grad = mu I - Lambda` together with `Lambda rho = 0` gives the
optimality relation `grad * rho = mu rho` of the MLE problem (the `R* rho = rho`
condition). -/
public theorem kkt_stationary_mul (grad rho lam : Matrix (Fin d) (Fin d) ℂ) {mu : ℝ}
    (h : KKTStationary grad rho lam mu) : grad * rho = (mu : ℂ) • rho := by
  obtain ⟨hgrad, -, hlam⟩ := h
  rw [hgrad, sub_mul, Matrix.smul_mul, Matrix.one_mul, hlam, sub_zero]

/-- The extremal equation of the `R rho R` iteration (Section IV): if `R rho = mu rho`,
`rho R = mu rho` and `mu^2 = 1`, then `R rho R = rho`. -/
public theorem extremal_equation (R rho : Matrix (Fin d) (Fin d) ℂ) {mu : ℂ}
    (h1 : R * rho = mu • rho) (h2 : rho * R = mu • rho) (hmu : mu * mu = 1) :
    R * rho * R = rho := by
  rw [h1, Matrix.smul_mul, h2, smul_smul, hmu, one_smul]

/-! ## Local versus global minima (Section V) -/

/-- Convexity of a real function on an interval, in the segment form used in the
paper: `f((1-t) x + t y) <= (1-t) f(x) + t f(y)` for `x, y` in `[a,b]` and
`t` in `[0,1]`. -/
public def ConvexOnInterval (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y

/-- Convexity lemma underlying Section V and the paper's main theorem: a local
minimum of a convex function on an interval is a global minimum on that interval.
Hence, for a convex negative log-likelihood, every local minimizer of the
parameterized problem yields the global MLE density matrix. -/
public theorem local_min_is_global_of_convex {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOnInterval f a b) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hloc : ∃ eps > 0, ∀ y ∈ Set.Icc a b, |y - x| < eps → f x ≤ f y) :
    ∀ y ∈ Set.Icc a b, f x ≤ f y := by
  obtain ⟨eps, heps, hmin⟩ := hloc
  intro y hy
  by_cases hxy : y = x
  · subst y
    exact le_rfl
  · have hd : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    set lam : ℝ := min (eps / (2 * |y - x|)) (1 / 2) with hlam
    have hlam_pos : 0 < lam := by
      rw [hlam]
      exact lt_min (div_pos heps (mul_pos two_pos hd)) (by norm_num)
    have hlam_le : lam ≤ eps / (2 * |y - x|) := by
      rw [hlam]
      exact min_le_left _ _
    have hlam_lt : lam < 1 := by
      have : lam ≤ 1 / 2 := by
        rw [hlam]
        exact min_le_right _ _
      linarith
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    set z : ℝ := (1 - lam) * x + lam * y with hz
    have hz_mem : z ∈ Set.Icc a b := by
      rw [hz]
      constructor
      · have h1 : (1 - lam) * a ≤ (1 - lam) * x :=
          mul_le_mul_of_nonneg_left hx.1 (by linarith)
        have h2 : lam * a ≤ lam * y := mul_le_mul_of_nonneg_left hy.1 hlam_nonneg
        linarith
      · have h1 : (1 - lam) * x ≤ (1 - lam) * b :=
          mul_le_mul_of_nonneg_left hx.2 (by linarith)
        have h2 : lam * y ≤ lam * b := mul_le_mul_of_nonneg_left hy.2 hlam_nonneg
        linarith
    have hdist : |z - x| < eps := by
      have hz_sub : z - x = lam * (y - x) := by
        rw [hz]
        ring
      rw [hz_sub, abs_mul, abs_of_pos hlam_pos]
      have hle : lam * |y - x| ≤ (eps / (2 * |y - x|)) * |y - x| :=
        mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
      have heq : (eps / (2 * |y - x|)) * |y - x| = eps / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right eps 2 (ne_of_gt hd)]
      nlinarith
    have h1 : f x ≤ f z := hmin z hz_mem hdist
    have h2 : f z ≤ (1 - lam) * f x + lam * f y := by
      have hconv := hf x hx y hy lam hlam_nonneg hlam_lt.le
      simpa [hz] using hconv
    have h3 : lam * f x ≤ lam * f y := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hlam_pos

end

end QatlibQuantumMeasurement.Papers.LocalMLE11
