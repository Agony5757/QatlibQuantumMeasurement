module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Quantitative tomography for continuous-variable quantum systems

Algebraic core of O. Landon-Cardinal, L. C. G. Govia and A. A. Clerk,
*Quantitative tomography for continuous variable quantum systems*,
arXiv:1706.07816v1.

Covered: the Padua point count and the Lagrange interpolation identity (Eq. (4)),
the Lebesgue-constant interpolation bound (Eq. (5)), the linear density-matrix
estimator built from interpolated Q-function coefficients together with its finite
cutoff and linear noise propagation (Eqs. (8), (9), (11)), the relative
reconstruction error and the quoted uncertainty budget (Eqs. (10), (12)), the
combinatorial factor of the pattern function (Eq. (14)), and the normalisation of
the Wigner and Husimi Q-functions (Eqs. (1), (2)).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.QuantCVQST17

open Finset

/-! ### Padua sampling and Lagrange interpolation, Eq. (4) -/

/-- Eq. (4): `N = (n+1)(n+2)/2`, the number of Padua points of total degree `n`. -/
public noncomputable def paduaCount (n : ℕ) : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2

/-- Eq. (4): the Padua grid of degree `n` carries `N = binom(n+2,2)` sampling points. -/
public theorem two_mul_paduaCount (n : ℕ) :
    2 * paduaCount n = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  unfold paduaCount
  ring

/-- Eq. (4): the Lagrange cardinal function `ℓ_k` of the node family `x`, evaluated at `t`. -/
public noncomputable def lagrangeBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ι) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, (t - x j) / (x k - x j)

/-- Eq. (4): the cardinal function `ℓ_k` takes the value `1` at its own node `α_k`. -/
public theorem lagrangeBasis_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : Function.Injective x) (k : ι) :
    lagrangeBasis x k (x k) = 1 := by
  unfold lagrangeBasis
  refine Finset.prod_eq_one ?_
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hne : x k - x j ≠ 0 := by
    intro hz
    exact hjk (hx (sub_eq_zero.mp hz)).symm
  exact div_self hne

/-- Eq. (4): the cardinal function `ℓ_k` vanishes at every other node `α_i`, `i ≠ k`. -/
public theorem lagrangeBasis_eq_zero_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {k i : ι} (hki : i ≠ k) :
    lagrangeBasis x k (x i) = 0 := by
  unfold lagrangeBasis
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ i⟩) ?_
  simp

/-- Eq. (4): the Lagrange interpolant `L_n[f] = ∑_k v_k ℓ_k` reproduces the data,
that is `L_n[f](α_i) = v_i`. -/
public theorem lagrangeInterpolant_apply_node {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : Function.Injective x) (v : ι → ℝ) (i : ι) :
    ∑ k, v k * lagrangeBasis x k (x i) = v i := by
  have hterm : ∀ k, v k * lagrangeBasis x k (x i) = if k = i then v i else 0 := by
    intro k
    by_cases h : k = i
    · subst h
      rw [lagrangeBasis_self x hx, mul_one]
      simp
    · rw [lagrangeBasis_eq_zero_of_ne x (fun h' => h h'.symm), mul_zero]
      simp [h]
  simp only [hterm]
  simp

/-! ### Lebesgue-constant error bound, Eq. (5) -/

/-- Eq. (5): if the interpolation scheme `L` reproduces the best uniform approximant `p`
and is bounded by `Λ` on the deviation `f - p`, then the reconstruction error obeys
`‖f - L f‖ ≤ (1 + Λ)‖f - p‖` at every sample point. -/
public theorem lebesgue_error_bound {ι : Type*}
    (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f p : ι → ℝ) (Lam M : ℝ)
    (hfix : L p = p)
    (hbest : ∀ i, |f i - p i| ≤ M)
    (hop : ∀ i, |L (f - p) i| ≤ Lam * M) :
    ∀ i, |f i - L f i| ≤ (1 + Lam) * M := by
  intro i
  have hsplit : f i - L f i = (f i - p i) - L (f - p) i := by
    have hsub : L (f - p) = L f - L p := map_sub L f p
    rw [hsub, hfix]
    simp only [Pi.sub_apply]
    ring
  have h1 : |f i - L f i| ≤ |f i - p i| + |L (f - p) i| := by
    have heq : f i - L f i = (f i - p i) + -(L (f - p) i) := by
      rw [hsplit]
      ring
    calc |f i - L f i| = |(f i - p i) + -(L (f - p) i)| := by rw [heq]
      _ ≤ |f i - p i| + |-(L (f - p) i)| := abs_add_le _ _
      _ = |f i - p i| + |L (f - p) i| := by rw [abs_neg]
  have h2 := hop i
  have h3 := hbest i
  have hexp : (1 + Lam) * M = M + Lam * M := by ring
  rw [hexp]
  linarith

/-! ### The pattern-function combinatorial factor, Eqs. (7) and (14) -/

/-- Eq. (14): the state-independent combinatorial factor
`C_{k,j} = √(k! j!) / (2 (k+j)!)` of the pattern function of `|k⟩⟨j|`. -/
public noncomputable def Ckj (k j : ℕ) : ℝ :=
  Real.sqrt ((k.factorial : ℝ) * (j.factorial : ℝ)) / (2 * ((k + j).factorial : ℝ))

/-- Eq. (14): the combinatorial factor `C_{k,j}` is strictly positive. -/
public theorem Ckj_pos (k j : ℕ) : 0 < Ckj k j := by
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hj : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hkj : (0 : ℝ) < ((k + j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + j))
  unfold Ckj
  positivity

/-! ### Linear density-matrix estimation, Eqs. (8), (9) and (11) -/

/-- Eq. (9): the estimate of a density-matrix element obtained from the interpolated
Q-function coefficients `c`, with prefactor `C_{k,j}` and the state-independent weights
`q! d_q^{j+k}`. -/
public noncomputable def rhoEstimate (C : ℝ) (d c : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * ∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * c q

/-- Eq. (9): the estimated element is additive in the measured Q-function coefficients. -/
public theorem rhoEstimate_add (C : ℝ) (d c1 c2 : ℕ → ℝ) (n : ℕ) :
    rhoEstimate C d (fun q => c1 q + c2 q) n
      = rhoEstimate C d c1 n + rhoEstimate C d c2 n := by
  unfold rhoEstimate
  have h : (∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * (c1 q + c2 q))
      = (∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * c1 q)
        + ∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * c2 q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro q _
    ring
  rw [h]
  ring

/-- Eq. (9): the estimated element is homogeneous in the Q-function coefficients, i.e. the
reconstruction constants `C_{k,j}` and `d_q^{j+k}` are state independent. -/
public theorem rhoEstimate_smul (C a : ℝ) (d c : ℕ → ℝ) (n : ℕ) :
    rhoEstimate C d (fun q => a * c q) n = a * rhoEstimate C d c n := by
  unfold rhoEstimate
  have h : (∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * (a * c q))
      = ∑ q ∈ Finset.range (n + 1), a * ((q.factorial : ℝ) * d q * c q) := by
    refine Finset.sum_congr rfl ?_
    intro q _
    ring
  rw [h, ← Finset.mul_sum]
  ring

/-- Eq. (11): coefficient noise of size `ε` propagates at most linearly, with the
state-independent amplification factor `|C_{k,j}| ∑_q |q! d_q^{j+k}|`. -/
public theorem rhoEstimate_noise_bound (C : ℝ) (d c delta : ℕ → ℝ) (n : ℕ) (eps : ℝ)
    (hdelta : ∀ q, |delta q| ≤ eps) :
    |rhoEstimate C d (fun q => c q + delta q) n - rhoEstimate C d c n|
      ≤ |C| * (∑ q ∈ Finset.range (n + 1), |(q.factorial : ℝ) * d q|) * eps := by
  have hdiff : rhoEstimate C d (fun q => c q + delta q) n - rhoEstimate C d c n
      = C * ∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * delta q := by
    unfold rhoEstimate
    have h : (∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * (c q + delta q))
        = (∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * c q)
          + ∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * delta q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro q _
      ring
    rw [h]
    ring
  rw [hdiff, abs_mul]
  have hsum : |∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * delta q|
      ≤ (∑ q ∈ Finset.range (n + 1), |(q.factorial : ℝ) * d q|) * eps := by
    refine le_trans
      (Finset.abs_sum_le_sum_abs (fun q => (q.factorial : ℝ) * d q * delta q) _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro q _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdelta q) (abs_nonneg _)
  calc |C| * |∑ q ∈ Finset.range (n + 1), (q.factorial : ℝ) * d q * delta q|
      ≤ |C| * ((∑ q ∈ Finset.range (n + 1), |(q.factorial : ℝ) * d q|) * eps) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg C)
    _ = |C| * (∑ q ∈ Finset.range (n + 1), |(q.factorial : ℝ) * d q|) * eps := by ring

/-- Eq. (9), finite cutoff: the sum runs only over `q ≤ j+k`, so once the coefficient of
order `n+1` vanishes the estimate no longer changes. -/
public theorem rhoEstimate_succ_of_eq_zero (C : ℝ) (d c : ℕ → ℝ) (n : ℕ)
    (h : c (n + 1) = 0) :
    rhoEstimate C d c (n + 1) = rhoEstimate C d c n := by
  unfold rhoEstimate
  rw [Finset.sum_range_succ, h]
  ring

/-! ### Relative reconstruction error and uncertainty budget, Eqs. (10) and (12) -/

/-- Eq. (10): the relative reconstruction error of a density-matrix element. -/
public noncomputable def relativeError (rhoIdeal rhoEst : ℝ) : ℝ :=
  (rhoIdeal - rhoEst) / rhoIdeal

/-- Eq. (10): the estimated element equals the ideal one up to the relative
reconstruction error. -/
public theorem relativeError_spec (rhoIdeal rhoEst : ℝ) (h : rhoIdeal ≠ 0) :
    rhoEst = rhoIdeal * (1 - relativeError rhoIdeal rhoEst) := by
  unfold relativeError
  field_simp
  ring

/-- Eq. (10): a relative reconstruction error bounded by `delta` produces an absolute
error bounded by `delta * |rhoIdeal|`. -/
public theorem abs_sub_le_of_relativeError (rhoIdeal rhoEst delta : ℝ) (h : rhoIdeal ≠ 0)
    (hrel : |relativeError rhoIdeal rhoEst| ≤ delta) :
    |rhoEst - rhoIdeal| ≤ delta * |rhoIdeal| := by
  have h1 : rhoEst - rhoIdeal = -(relativeError rhoIdeal rhoEst * rhoIdeal) := by
    unfold relativeError
    field_simp
    ring
  rw [h1, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right hrel (abs_nonneg rhoIdeal)

/-- Eq. (12): the systematic reconstruction bias and the measurement noise add up to the
quoted two-term uncertainty `Δ_jk[N] |ρ^ideal| + σ_jk[N, ε]`. -/
public theorem error_budget (rho rhoHat rhoIdeal delta sigma : ℝ)
    (hrec : |rho - rhoIdeal| ≤ delta * |rhoIdeal|)
    (hnoise : |rhoIdeal - rhoHat| ≤ sigma) :
    |rho - rhoHat| ≤ delta * |rhoIdeal| + sigma := by
  have hsplit : rho - rhoHat = (rho - rhoIdeal) + (rhoIdeal - rhoHat) := by ring
  calc |rho - rhoHat| = |(rho - rhoIdeal) + (rhoIdeal - rhoHat)| := by rw [hsplit]
    _ ≤ |rho - rhoIdeal| + |rhoIdeal - rhoHat| := abs_add_le _ _
    _ ≤ delta * |rhoIdeal| + sigma := by linarith

/-! ### Quasi-exponential decay of the reconstruction error, Fig. 2 -/

/-- Fig. 2: if the reconstruction error contracts geometrically, `e(N+1) ≤ rho * e(N)` with
`0 ≤ rho`, then `e(N) ≤ rho^N e(0)`; this is the formal content of the quasi-exponential
decrease of the error with the number of Padua points. -/
public theorem geometric_error_decay (e : ℕ → ℝ) (rho : ℝ)
    (hrho : 0 ≤ rho) (hstep : ∀ n, e (n + 1) ≤ rho * e n) :
    ∀ n, e n ≤ rho ^ n * e 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : e (k + 1) ≤ rho * e k := hstep k
      have h2 : rho * e k ≤ rho * (rho ^ k * e 0) := mul_le_mul_of_nonneg_left ih hrho
      have h3 : rho * (rho ^ k * e 0) = rho ^ (k + 1) * e 0 := by
        rw [pow_succ]
        ring
      linarith

/-! ### Wigner and Husimi Q-function normalisation, Eqs. (1) and (2) -/

/-- Eq. (2): the Husimi Q-function `Q(α) = π⁻¹ ⟨α|ρ|α⟩`, expressed through the vacuum
expectation value `⟨α|ρ|α⟩`. -/
public noncomputable def Qfunction {α : Type*} (vacExp : α → ℝ) (a : α) : ℝ :=
  (1 / Real.pi) * vacExp a

/-- Eq. (2): the Q-function is nonnegative at every phase-space point, because
`⟨α|ρ|α⟩ ≥ 0` for a positive-semidefinite density matrix `ρ`. -/
public theorem Qfunction_nonneg {α : Type*} (vacExp : α → ℝ) (a : α)
    (h : 0 ≤ vacExp a) : 0 ≤ Qfunction vacExp a := by
  unfold Qfunction
  have hpi : (0 : ℝ) < 1 / Real.pi := div_pos one_pos Real.pi_pos
  exact mul_nonneg (le_of_lt hpi) h

/-- Eq. (1): the Wigner function `W(α) = π⁻¹ Tr[Π̂ D̂(-α) ρ D̂(α)]`, expressed through the
displaced-parity expectation value. -/
public noncomputable def Wigner {α : Type*} (parityExp : α → ℝ) (a : α) : ℝ :=
  (1 / Real.pi) * parityExp a

/-- Eq. (1): on a state with parity expectation `-1` the Wigner function is negative at `α`,
in contrast with the Q-function of Eq. (2). -/
public theorem Wigner_of_parity_neg_one {α : Type*} (par : α → ℝ) (a : α)
    (h : par a = -1) : Wigner par a = -(1 / Real.pi) := by
  unfold Wigner
  rw [h]
  ring

end QatlibQuantumMeasurement.Papers.QuantCVQST17
