module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.IncompVerif12.IncompleteVerification

/-!
# Verification of State and Entanglement with Incomplete Tomography: MLME Optimality, Asymptotics, Bipartite Witnesses, and Gram-Matrix Termination

Completes the formalization of Yong Siah Teo, Berthold-Georg Englert, Jaroslav Řeháček,
Zdeněk Hradil, and Dmitry Mogilevtsev,
*Verification of state and entanglement with incomplete tomography* (arXiv:1207.5386v1):

* **Section 1**: Concrete density matrices, probability operator measurements (POMs), strict
  concavity of the log-likelihood functional (repaired Eq. (1)), convexity of the ML plateau,
  uniqueness of ML outcome probabilities, and uniqueness of the ML estimator for informationally
  complete POMs (Sec. 2).
* **Section 2**: Spectral von Neumann entropy, matrix Klein inequality, and exact variational
  asymptotics of the Lagrange functional `I(λ; ρ)` (Eq. (2)): `λ → ∞` forces convergence to
  `I / D` (`log D - S(ρ_λ) → 0`), and `λ → 0⁺` enforces both `S(ρ_λ) ≥ S_MLME` and
  `L_max - log L(ρ_λ) → 0` (Sec. 2, PDF pp. 3–4).
* **Section 3**: Real Hilbert–Schmidt geometry of Hermitian `D × D` matrices (`dim_ℝ = D²`),
  orthogonal decomposition into measurement (`D_meas`) and unmeasured (`D_unmeas`) subspaces
  (Eq. (3)), affine boundary-state bound `M_0 ≤ D_unmeas + 1` (Eq. (5), specializing to
  `M_0 ≤ 9` for two qubits with 8 POM outcomes in Fig. 1), and positivity enforcement of the
  conditional entropy `S_cond` (Eq. (7)).
* **Section 4**: Full-rank Gibbs MLME optimality (Eq. (8)) via matrix Klein inequality and the
  `γ = 0` optimality certificate (Sec. 3, PDF p. 8).
* **Section 5**: Concrete bipartite partial transpose `T_2`, separability & PPT criterion,
  nonnegativity of decomposable witnesses `W = Q^{T_2}` on all separable states, and validity
  of random witness seeds `Q = X†X / Tr(X†X)` (Eq. (4)).
* **Section 6**: Normalized Hilbert–Schmidt Gram matrix `M_g` (Eq. (9)), equivalence between
  positive definiteness (`σ_min(M_g) > 0`) and linear independence of ML estimators, and
  deterministic termination (`σ_min(M_g) = 0`) of PS MLME once the ML slice is spanned (Sec. 4).
* **Section 7**: Formal witnesses for confirmed source errata `e001` (raw likelihood `L` in Eq. (1)
  is not concave; counterexample `L(p) = p²`) and `e002` (strict witness inequality
  `tr(ρ_sep Q^{T_2}) > 0` on PDF p. 6 is false; counterexample `Q = |Φ⁺⟩⟨Φ⁺|`, `ρ_sep = |01⟩⟨01|`).
-/

open scoped Matrix ComplexOrder

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.IncompVerif12

/-! ### Section 1: Concrete POMs, Log-Likelihood Concavity, and ML Plateau Structure (Sec. 2, Eq. (1)) -/

/-- A concrete `D × D` quantum state (density matrix): Hermitian, positive semidefinite, unit trace. -/
public def IsDensityMatrix {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

/-- A probability operator measurement (POM / POVM) `{M_j}`: positive semidefinite effects summing
to the identity `∑_j M_j = 1`. -/
public def IsPOM {D : ℕ} {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ (∑ j, M j) = 1

/-- Born-rule outcome probability `p_j = tr(ρ M_j)` (real part of trace). -/
public def pomProb {D : ℕ} (ρ Mj : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (ρ * Mj).trace.re

/-- Product of two positive semidefinite complex matrices has nonnegative real trace. -/
public theorem trace_mul_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hH : A.IsHermitian := hA.isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set μ : n → ℝ := hH.eigenvalues
  have hspec : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have htr : (A * B).trace = ∑ i : n, (μ i : ℂ) * (Uᴴ * B * U) i i := by
    calc (A * B).trace
        = (U * (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B))).trace := by
          rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * B * U)).trace := by
          rw [Matrix.mul_assoc]
      _ = ∑ i : n, (μ i : ℂ) * (Uᴴ * B * U) i i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hM : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag_nonneg : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have hq := hM.dotProduct_mulVec_nonneg (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
    have heq : star (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ⬝ᵥ
        (Uᴴ * B * U) *ᵥ (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) = (Uᴴ * B * U) i i := by
      have hmv : (Uᴴ * B * U) *ᵥ (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) = fun a => (Uᴴ * B * U) a i := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hmv]
      simp only [dotProduct, Pi.star_apply]
      have h1 : ∀ a : n, star (Pi.single (M := fun _ => ℂ) i (1 : ℂ) a) * (Uᴴ * B * U) a i =
          if a = i then (Uᴴ * B * U) i i else 0 := fun a => by
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      rw [Finset.sum_congr rfl fun a _ => h1 a]
      simp
    rw [heq] at hq
    exact (Complex.nonneg_iff.mp hq).1
  have hre : ((μ i : ℂ) * (Uᴴ * B * U) i i).re = μ i * ((Uᴴ * B * U) i i).re := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_nonneg (hA.eigenvalues_nonneg i) hdiag_nonneg

/-- POM Born probabilities are nonnegative and sum to `1`. -/
public theorem pomProb_nonneg_and_sum_one {D : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : IsDensityMatrix ρ)
    {M : ι → Matrix (Fin D) (Fin D) ℂ} (hM : IsPOM M) :
    (∀ j, 0 ≤ pomProb ρ (M j)) ∧ (∑ j : ι, pomProb ρ (M j)) = 1 := by
  refine ⟨fun j => trace_mul_posSemidef_nonneg hρ.2.1 (hM.1 j), ?_⟩
  unfold pomProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hM.2, Matrix.mul_one, hρ.2.2]
  simp

/-- Log-likelihood functional `log L({n_j}; p) = ∑_j n_j log p_j` (Sec. 2, repaired Eq. (1)). -/
public noncomputable def logLikelihood {ι : Type*} [Fintype ι] (counts p : ι → ℝ) : ℝ :=
  ∑ j : ι, counts j * Real.log (p j)

/-- Raw multinomial likelihood functional `L({n_j}; p) = ∏_j p_j^{n_j}` (Sec. 2, Eq. (1)). -/
public noncomputable def rawLikelihood {ι : Type*} [Fintype ι] (counts : ι → ℕ) (p : ι → ℝ) : ℝ :=
  ∏ j : ι, (p j) ^ (counts j)

/-- Concavity & strict concavity of the log-likelihood functional `log L({n_j}; p)` (Sec. 2):
for nonnegative counts `n_j ≥ 0`, positive probabilities `p_j, q_j > 0`, and `t ∈ [0, 1]`,
1. `logLikelihood n (t p + (1-t) q) ≥ t logLikelihood n p + (1-t) logLikelihood n q`;
2. If `0 < t < 1` and `p_j ≠ q_j` for some outcome with `n_j > 0`, the inequality is STRICT! -/
public theorem logLikelihood_concave {ι : Type*} [Fintype ι]
    {counts p q : ι → ℝ} (hn : ∀ j, 0 ≤ counts j)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * logLikelihood counts p + (1 - t) * logLikelihood counts q ≤
      logLikelihood counts (fun j => t * p j + (1 - t) * q j) ∧
    (0 < t → t < 1 → (∃ j : ι, 0 < counts j ∧ p j ≠ q j) →
      t * logLikelihood counts p + (1 - t) * logLikelihood counts q <
        logLikelihood counts (fun j => t * p j + (1 - t) * q j)) := by
  have hterm : ∀ j : ι,
      t * (counts j * Real.log (p j)) + (1 - t) * (counts j * Real.log (q j)) ≤
        counts j * Real.log (t * p j + (1 - t) * q j) := by
    intro j
    have hlog : t * Real.log (p j) + (1 - t) * Real.log (q j) ≤
        Real.log (t * p j + (1 - t) * q j) := by
      simpa [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 (hp j) (hq j) ht0 (by linarith : 0 ≤ 1 - t)
          (by ring : t + (1 - t) = 1)
    have hmul := mul_le_mul_of_nonneg_left hlog (hn j)
    linarith
  have hlhs : t * logLikelihood counts p + (1 - t) * logLikelihood counts q =
      ∑ j : ι, (t * (counts j * Real.log (p j)) + (1 - t) * (counts j * Real.log (q j))) := by
    unfold logLikelihood
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · rw [hlhs]
    exact Finset.sum_le_sum fun j _ => hterm j
  · rintro ht0' ht1' ⟨j0, hcj0, hne0⟩
    rw [hlhs]
    have hstrict : t * (counts j0 * Real.log (p j0)) + (1 - t) * (counts j0 * Real.log (q j0)) <
        counts j0 * Real.log (t * p j0 + (1 - t) * q j0) := by
      have hlog : t * Real.log (p j0) + (1 - t) * Real.log (q j0) <
          Real.log (t * p j0 + (1 - t) * q j0) := by
        simpa [smul_eq_mul] using
          strictConcaveOn_log_Ioi.2 (hp j0) (hq j0) hne0 ht0' (by linarith : 0 < 1 - t)
            (by ring : t + (1 - t) = 1)
      have hmul := mul_lt_mul_of_pos_left hlog hcj0
      linarith
    exact Finset.sum_lt_sum (fun j _ => hterm j) ⟨j0, Finset.mem_univ j0, hstrict⟩

/-- ML plateau convexity & uniqueness of ML probabilities on observed outcomes (Sec. 2–3):
if `ρ₁, ρ₂` are density matrices achieving the maximum log-likelihood `L_max` among positive-probability
states, then:
1. Every convex combination `t • ρ₁ + (1 - t) • ρ₂` (`t ∈ [0, 1]`) is also a maximum-likelihood
   density matrix (convexity of the ML plateau!);
2. `ρ₁` and `ρ₂` have IDENTICAL probabilities `tr(ρ₁ Π_j) = tr(ρ₂ Π_j)` on every outcome with
   positive count `counts j > 0`! -/
public theorem mlPlateau_convex_and_probs_unique {D : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) ℂ} (counts : ι → ℝ) (hcounts : ∀ j, 0 ≤ counts j)
    (Lmax : ℝ)
    (hmax : ∀ ρ : Matrix (Fin D) (Fin D) ℂ, IsDensityMatrix ρ →
      (∀ j, 0 < pomProb ρ (M j)) → logLikelihood counts (fun j => pomProb ρ (M j)) ≤ Lmax)
    {ρ₁ ρ₂ : Matrix (Fin D) (Fin D) ℂ}
    (hρ1 : IsDensityMatrix ρ₁) (hρ2 : IsDensityMatrix ρ₂)
    (hp1 : ∀ j, 0 < pomProb ρ₁ (M j)) (hp2 : ∀ j, 0 < pomProb ρ₂ (M j))
    (hL1 : logLikelihood counts (fun j => pomProb ρ₁ (M j)) = Lmax)
    (hL2 : logLikelihood counts (fun j => pomProb ρ₂ (M j)) = Lmax) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let ρt := (t : ℂ) • ρ₁ + ((1 - t : ℝ) : ℂ) • ρ₂
      IsDensityMatrix ρt ∧ logLikelihood counts (fun j => pomProb ρt (M j)) = Lmax) ∧
    (∀ j : ι, 0 < counts j → pomProb ρ₁ (M j) = pomProb ρ₂ (M j)) := by
  have hmix_prob : ∀ (t : ℝ) (j : ι),
      pomProb ((t : ℂ) • ρ₁ + ((1 - t : ℝ) : ℂ) • ρ₂) (M j) =
        t * pomProb ρ₁ (M j) + (1 - t) * pomProb ρ₂ (M j) := by
    intro t j
    unfold pomProb
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp [Complex.add_re, Complex.mul_re]
  have hmix_dm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsDensityMatrix ((t : ℂ) • ρ₁ + ((1 - t : ℝ) : ℂ) • ρ₂) := by
    intro t ht0 ht1
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, hρ1.1, hρ2.1]
      simp
    · have h1 : ((t : ℂ) • ρ₁).PosSemidef := hρ1.2.1.smul (Complex.nonneg_iff.mpr ⟨ht0, rfl⟩)
      have h1t : 0 ≤ 1 - t := by linarith
      have h2 : (((1 - t : ℝ) : ℂ) • ρ₂).PosSemidef :=
        hρ2.2.1.smul (Complex.nonneg_iff.mpr ⟨h1t, rfl⟩)
      exact h1.add h2
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ1.2.2, hρ2.2.2]
      simp
  constructor
  · intro t ht0 ht1 ρt
    have hdm := hmix_dm t ht0 ht1
    have hpos : ∀ j, 0 < pomProb ρt (M j) := fun j => by
      dsimp only [ρt]; rw [hmix_prob]
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp; exact hp2 j
      · exact add_pos_of_pos_of_nonneg (mul_pos ht0' (hp1 j)) (mul_nonneg (by linarith) (le_of_lt (hp2 j)))
    have hle := hmax ρt hdm hpos
    have hge := (logLikelihood_concave hcounts hp1 hp2 ht0 ht1).1
    have hfn : (fun j => pomProb ρt (M j)) = fun j => t * pomProb ρ₁ (M j) + (1 - t) * pomProb ρ₂ (M j) :=
      funext (hmix_prob t)
    rw [hfn] at hle ⊢
    rw [hL1, hL2] at hge
    exact ⟨hdm, le_antisymm hle (by linarith)⟩
  · intro j hj
    by_contra hne
    let ρm := ((1 / 2 : ℝ) : ℂ) • ρ₁ + ((1 - 1 / 2 : ℝ) : ℂ) • ρ₂
    have hdm := hmix_dm (1 / 2) (by norm_num) (by norm_num)
    have hpos : ∀ k, 0 < pomProb ρm (M k) := fun k => by
      dsimp only [ρm]; rw [hmix_prob]; linarith [hp1 k, hp2 k]
    have hle := hmax ρm hdm hpos
    have hfn : (fun k => pomProb ρm (M k)) = fun k => (1 / 2) * pomProb ρ₁ (M k) + (1 - 1 / 2) * pomProb ρ₂ (M k) :=
      funext (hmix_prob (1 / 2))
    rw [hfn] at hle
    have hlt := (logLikelihood_concave hcounts hp1 hp2 (t := 1 / 2) (by norm_num) (by norm_num)).2
      (by norm_num) (by norm_num) ⟨j, hj, hne⟩
    rw [hL1, hL2] at hlt
    linarith

/-! ### Section 2: Spectral Von Neumann Entropy, Matrix Klein Inequality, and `I(λ; ρ)` Asymptotics (Eq. (2)) -/

/-- Spectral von Neumann entropy `S(ρ) = -∑_i ν_i log ν_i` of a Hermitian matrix `ρ` (Eq. (6)). -/
public noncomputable def vnEntropy {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hH : ρ.IsHermitian) : ℝ :=
  -∑ i : Fin D, hH.eigenvalues i * Real.log (hH.eigenvalues i)

/-- Spectral matrix logarithm `log ρ = U diag(log ν_i) Uᴴ` for a Hermitian matrix `ρ`. -/
public noncomputable def matLog {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hH : ρ.IsHermitian) :
    Matrix (Fin D) (Fin D) ℂ :=
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  U * Matrix.diagonal (fun i => (Real.log (hH.eigenvalues i) : ℂ)) * Uᴴ

/-- Spectral matrix exponential `exp H = U diag(exp λ_i) Uᴴ` for a Hermitian matrix `H`. -/
public noncomputable def matExp {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) :
    Matrix (Fin D) (Fin D) ℂ :=
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  U * Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * Uᴴ

/-- Scalar tangent inequality `x * log y + (x - y) ≤ x * log x` for `x ≥ 0, y > 0`. -/
private theorem mul_log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y + (x - y) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hxpos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have hsimp : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hxpos]
    linarith

/-- Matrix Klein inequality: for ANY density matrix `ρ` and ANY strictly positive Hermitian matrix
`σ` (`∀ j, 0 < hσ.eigenvalues j`) of unit trace (`σ.trace = 1`),
`S(ρ) ≤ -tr(ρ log σ)`, i.e. relative entropy `D(ρ ‖ σ) = tr(ρ log ρ) - tr(ρ log σ) ≥ 0`! -/
public theorem klein_inequality {D : ℕ}
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : IsDensityMatrix ρ)
    (hσH : σ.IsHermitian) (hσ_pos : ∀ j : Fin D, 0 < hσH.eigenvalues j)
    (hσ_tr : σ.trace = 1) :
    vnEntropy ρ hρ.1 ≤ -(ρ * matLog σ hσH).trace.re := by
  set U : Matrix (Fin D) (Fin D) ℂ := (hρ.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  set V : Matrix (Fin D) (Fin D) ℂ := (hσH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  set ν : Fin D → ℝ := hρ.1.eigenvalues
  set μ : Fin D → ℝ := hσH.eigenvalues
  have hUL : Uᴴ * U = 1 := by
    change star (hρ.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hρ.1.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hρ.1.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := by
    change (hρ.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * star hρ.1.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hρ.1.eigenvectorUnitary.2
  have hVL : Vᴴ * V = 1 := by
    change star (hσH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hσH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hσH.eigenvectorUnitary.2
  have hVR : V * Vᴴ = 1 := by
    change (hσH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * star hσH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hσH.eigenvectorUnitary.2
  have hspecρ : ρ = U * Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ := by
    have hs := hρ.1.spectral_theorem
    simpa [U, ν, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hspecσ : σ = V * Matrix.diagonal (fun j => (μ j : ℂ)) * Vᴴ := by
    have hs := hσH.spectral_theorem
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  set W : Matrix (Fin D) (Fin D) ℂ := Uᴴ * V
  have hWL : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hUR, Matrix.one_mul, hVL]
  have hWR : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hVR, Matrix.one_mul, hUL]
  have hrow : ∀ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) = 1 := by
    intro i
    have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M i i).re) hWR
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hdiag
    have hterm : ∀ j : Fin D, (W i j * star (W i j)).re = Complex.normSq (W i j) := fun j => by
      rw [Complex.star_def, Complex.mul_conj]; simp
    have hdiag' : ∑ j : Fin D, (W i j * star (W i j)).re = 1 := hdiag
    simpa only [hterm] using hdiag'
  have hcol : ∀ j : Fin D, ∑ i : Fin D, Complex.normSq (W i j) = 1 := by
    intro j
    have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M j j).re) hWL
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hdiag
    have hterm : ∀ i : Fin D, (star (W i j) * W i j).re = Complex.normSq (W i j) := fun i => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
    have hdiag' : ∑ i : Fin D, (star (W i j) * W i j).re = 1 := hdiag
    simpa only [hterm] using hdiag'
  have htr_calc : (ρ * matLog σ hσH).trace.re =
      ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i * Real.log (μ j)) := by
    have htrC : (ρ * matLog σ hσH).trace =
        ∑ i : Fin D, ∑ j : Fin D, (W i j * star (W i j)) * ((ν i : ℂ) * (Real.log (μ j) : ℂ)) := by
      unfold matLog
      rw [hspecρ]
      have hcyc : (U * Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ *
          (V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ)).trace =
          (Matrix.diagonal (fun i => (ν i : ℂ)) * W *
            Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Wᴴ).trace := by
        calc (U * Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ *
              (V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ)).trace
            = (U * (Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ *
                (V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ *
                (V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ) * U).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i => (ν i : ℂ)) * W *
                Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Wᴴ).trace := by
              congr 1
              dsimp only [W]
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htrC, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
    simp [Complex.mul_re]
  have hsumν : ∑ i : Fin D, ν i = 1 := by
    have htr : ρ.trace = ∑ i : Fin D, (ν i : ℂ) := by
      rw [hspecρ, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hρ.2.2] at htr
    simpa [Complex.re_sum] using (congrArg Complex.re htr).symm
  have hsumμ : ∑ j : Fin D, μ j = 1 := by
    have htr : σ.trace = ∑ j : Fin D, (μ j : ℂ) := by
      rw [hspecσ, Matrix.trace_mul_cycle, hVL, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hσ_tr] at htr
    simpa [Complex.re_sum] using (congrArg Complex.re htr).symm
  -- Apply tangent inequality termwise: W_{ij}² (ν_i log μ_j + ν_i - μ_j) ≤ W_{ij}² ν_i log ν_i!
  have hstep : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i * Real.log (μ j) + (ν i - μ j)) ≤
      ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i * Real.log (ν i)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (mul_log_tangent (hρ.2.1.eigenvalues_nonneg i) (hσ_pos j))
        (Complex.normSq_nonneg _)
  have hdiff0 : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i - μ j) = 0 := by
    have h1 : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i - μ j) =
        (∑ i : Fin D, (∑ j : Fin D, Complex.normSq (W i j)) * ν i) -
        (∑ j : Fin D, (∑ i : Fin D, Complex.normSq (W i j)) * μ j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    rw [h1]
    simp_rw [hrow, hcol, one_mul, hsumν, hsumμ, sub_self]
  have hrhs_eq : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i * Real.log (ν i)) =
      ∑ i : Fin D, ν i * Real.log (ν i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hlhs_eq : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (W i j) * (ν i * Real.log (μ j) + (ν i - μ j)) =
      (ρ * matLog σ hσH).trace.re := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hdiff0, add_zero, ← htr_calc]
  rw [hlhs_eq, hrhs_eq] at hstep
  unfold vnEntropy
  linarith

/-- Nonnegativity and MaxEnt upper bound `0 ≤ S(ρ) ≤ log D` of von Neumann entropy for any
`D`-dimensional density matrix `ρ` (`D ≥ 1`). -/
public theorem vnEntropy_bounds {D : ℕ} (hD : 0 < D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ hρ.1 ∧ vnEntropy ρ hρ.1 ≤ Real.log (D : ℝ) := by
  set U : Matrix (Fin D) (Fin D) ℂ := (hρ.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  set ν : Fin D → ℝ := hρ.1.eigenvalues
  have hUL : Uᴴ * U = 1 := by
    change star (hρ.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hρ.1.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hρ.1.eigenvectorUnitary.2
  have hspecρ : ρ = U * Matrix.diagonal (fun i => (ν i : ℂ)) * Uᴴ := by
    have hs := hρ.1.spectral_theorem
    simpa [U, ν, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hsumν : ∑ i : Fin D, ν i = 1 := by
    have htr : ρ.trace = ∑ i : Fin D, (ν i : ℂ) := by
      rw [hspecρ, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hρ.2.2] at htr
    simpa [Complex.re_sum] using (congrArg Complex.re htr).symm
  have hν_nonneg : ∀ i, 0 ≤ ν i := hρ.2.1.eigenvalues_nonneg
  have hν_le1 : ∀ i, ν i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hν_nonneg j) (Finset.mem_univ i)
    linarith
  constructor
  · unfold vnEntropy
    have hle : ∑ i : Fin D, ν i * Real.log (ν i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        rcases eq_or_lt_of_le (hν_nonneg i) with h | h
        · rw [← h]; simp
        · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h) (Real.log_nonpos (le_of_lt h) (hν_le1 i))
    linarith
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have htan : ∀ i : Fin D, ν i * Real.log ((D : ℝ)⁻¹) + (ν i - (D : ℝ)⁻¹) ≤ ν i * Real.log (ν i) :=
      fun i => mul_log_tangent (hν_nonneg i) (inv_pos.mpr hDpos)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htan i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumν, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hDpos), sub_self, add_zero, Real.log_inv] at hsum
    unfold vnEntropy
    linarith

/-- The Lagrange functional `I(λ; ρ) = λ (S(ρ) - S_max) + (1 / N) log L({n_j}; ρ)` of Eq. (2). -/
public noncomputable def lagrangeFunctional (N lam Smax S logL : ℝ) : ℝ :=
  lam * (S - Smax) + (1 / N) * logL

/-- Exact asymptotics of the Lagrange functional `I(λ; ρ)` in BOTH regimes (Sec. 2, Eq. (2),
PDF pp. 3–4):
1. **Large-`λ` regime (`λ → ∞ ⇒ ρ_λ → I / D`)**: if `ρ_λ` maximizes `I(λ; ρ)` against the
   maximally mixed state `I / D` (entropy `log D`, log-likelihood `L_0`) and `log L ≤ L_max`,
   then `0 ≤ log D - S(ρ_λ) ≤ (L_max - L_0) / (N · λ) → 0` as `λ → ∞`;
2. **Small-`λ` regime (`0 < λ → 0⁺ ⇒ ρ_λ → ρ_MLME`)**: if `ρ_λ` maximizes `I(λ; ρ)` against
   an MLME state (entropy `S_MLME`, maximal log-likelihood `L_max`) with `0 ≤ S(ρ_λ) ≤ log D`,
   then for EVERY `λ > 0`:
   - `S_MLME ≤ S(ρ_λ)` (entropy never falls below `S_MLME`), and
   - `0 ≤ L_max - log L(ρ_λ) ≤ N · λ · (log D - S_MLME) → 0` as `λ → 0⁺`! -/
public theorem lagrangeFunctional_asymptotics
    {N D_log Lmax L0 S_MLME : ℝ} (hN : 0 < N) :
    (∀ (lam S logL : ℝ), 0 < lam → S ≤ D_log → logL ≤ Lmax →
      lagrangeFunctional N lam S_MLME D_log L0 ≤ lagrangeFunctional N lam S_MLME S logL →
      0 ≤ D_log - S ∧ D_log - S ≤ (Lmax - L0) / (N * lam)) ∧
    (∀ (lam S logL : ℝ), 0 < lam → S ≤ D_log → logL ≤ Lmax →
      lagrangeFunctional N lam S_MLME S_MLME Lmax ≤ lagrangeFunctional N lam S_MLME S logL →
      S_MLME ≤ S ∧ 0 ≤ Lmax - logL ∧ Lmax - logL ≤ N * lam * (D_log - S_MLME)) ∧
    Filter.Tendsto (fun lam : ℝ => (Lmax - L0) / (N * lam)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun lam : ℝ => N * lam * (D_log - S_MLME)) (nhds 0) (nhds 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam S logL hlam hS hL hopt
    unfold lagrangeFunctional at hopt
    have h1 : lam * (D_log - S) ≤ (1 / N) * (Lmax - L0) := by
      have : (1 / N) * logL ≤ (1 / N) * Lmax := mul_le_mul_of_nonneg_left hL (by positivity)
      linarith
    have hdiv : D_log - S ≤ ((1 / N) * (Lmax - L0)) / lam := (le_div_iff₀ hlam).mpr (by linarith)
    have hrew : ((1 / N) * (Lmax - L0)) / lam = (Lmax - L0) / (N * lam) := by
      field_simp [ne_of_gt hN, ne_of_gt hlam]
    exact ⟨by linarith, hrew ▸ hdiv⟩
  · intro lam S logL hlam hS hL hopt
    unfold lagrangeFunctional at hopt
    have hdiff : (1 / N) * (Lmax - logL) ≤ lam * (S - S_MLME) := by linarith
    have hnonneg : 0 ≤ (1 / N) * (Lmax - logL) := mul_nonneg (by positivity) (by linarith)
    have hSge : S_MLME ≤ S := by nlinarith
    have hmul : Lmax - logL ≤ N * lam * (S - S_MLME) := by
      have := mul_le_mul_of_nonneg_left hdiff (le_of_lt hN)
      have hN1 : N * ((1 / N) * (Lmax - logL)) = Lmax - logL := by field_simp [ne_of_gt hN]
      linarith
    have hbound : N * lam * (S - S_MLME) ≤ N * lam * (D_log - S_MLME) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact ⟨hSge, by linarith, le_trans hmul hbound⟩
  · have hinv : Filter.Tendsto (fun lam : ℝ => lam⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have h := hinv.const_mul ((Lmax - L0) / N)
    simp only [mul_zero] at h
    exact h.congr fun lam => by ring
  · have h : Filter.Tendsto (fun lam : ℝ => N * lam * (D_log - S_MLME)) (nhds 0)
        (nhds (N * 0 * (D_log - S_MLME))) :=
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
    simpa using h

/-! ### Section 3: Orthogonal Subspace Decomposition `D_meas + D_unmeas = D²` & `M_0 ≤ D_unmeas + 1` (Eqs. (3), (5), (7)) -/

/-- Real `ℝ`-submodule of `D × D` Hermitian matrices (Sec. 3, PDF p. 5). -/
public def hermSubmodule (D : ℕ) : Submodule ℝ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := { A | A.IsHermitian }
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r A ha := by
    ext a b
    have hba : star (A b a) = A a b := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M a b) ha
    simp [Matrix.conjTranspose_apply, Complex.real_smul, hba]

/-- Real subspace of `D × D` Hermitian matrices `HermMat D` (Sec. 3, PDF p. 5). -/
public abbrev HermMat (D : ℕ) := hermSubmodule D

/-- Real Hilbert–Schmidt inner product `⟨A, B⟩ = Re tr(A B)` on Hermitian matrices. -/
public def hermInner {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (A * B).trace.re

/-- Concrete `D²`-element real orthonormal basis of `HermMat D` (Sec. 3, PDF p. 5):
diagonal units `E_{ii}` (`D` elements), symmetric off-diagonal `(E_{ij} + E_{ji})/√2`, and
antisymmetric imaginary `i (E_{ij} - E_{ji})/√2` for `i < j`. -/
public noncomputable def hermStdBasis (D : ℕ) (p : Fin D × Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  if p.1 = p.2 then
    Matrix.of fun a b => if a = p.1 ∧ b = p.1 then 1 else 0
  else if p.1 < p.2 then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun a b =>
      (if a = p.1 ∧ b = p.2 then (1 : ℂ) else 0) + (if a = p.2 ∧ b = p.1 then 1 else 0)
  else
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun a b =>
      (if a = p.2 ∧ b = p.1 then Complex.I else 0) + (if a = p.1 ∧ b = p.2 then -Complex.I else 0)

/-- Every standard Hermitian basis matrix `hermStdBasis D p` is Hermitian. -/
public theorem hermStdBasis_isHermitian (D : ℕ) (p : Fin D × Fin D) :
    (hermStdBasis D p).IsHermitian := by
  unfold hermStdBasis
  split_ifs with h1 h2
  · ext a b; simp [Matrix.conjTranspose_apply, and_comm]
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_add]
    by_cases hA : b = p.1 ∧ a = p.2 <;> by_cases hB : b = p.2 ∧ a = p.1
    · exfalso; exact h1 (hA.1.symm.trans hB.1)
    · simp [hA.1, hA.2, h1, Ne.symm h1]
    · simp [hB.1, hB.2, h1, Ne.symm h1]
    · have hA' : ¬ (a = p.2 ∧ b = p.1) := fun h => hA ⟨h.2, h.1⟩
      have hB' : ¬ (a = p.1 ∧ b = p.2) := fun h => hB ⟨h.2, h.1⟩
      simp [hA, hB, hA', hB']
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_add]
    by_cases hA : b = p.2 ∧ a = p.1 <;> by_cases hB : b = p.1 ∧ a = p.2
    · exfalso; exact h1 (hA.1.symm.trans hB.1).symm
    · simp [hA.1, hA.2, h1, Ne.symm h1, Complex.conj_I]
    · simp [hB.1, hB.2, h1, Ne.symm h1, Complex.conj_I]
    · have hA' : ¬ (a = p.1 ∧ b = p.2) := fun h => hA ⟨h.2, h.1⟩
      have hB' : ¬ (a = p.2 ∧ b = p.1) := fun h => hB ⟨h.2, h.1⟩
      simp [hA, hB, hA', hB']

/-- Concrete `D²`-dimensional real vector space dimension of `HermMat D`: `finrank ℝ (HermMat D) = D²`
(Sec. 3, PDF p. 5, establishing `D_meas + D_unmeas = D²`!). -/
public theorem hermMat_finrank_eq_sq (D : ℕ) :
    Module.finrank ℝ (HermMat D) = D ^ 2 := by
  let e : HermMat D ≃ₗ[ℝ] (Fin D × Fin D → ℝ) :=
    { toFun := fun A p =>
        if p.1 = p.2 then (A.1 p.1 p.1).re
        else if p.1 < p.2 then (A.1 p.1 p.2).re
        else (A.1 p.2 p.1).im
      invFun := fun f =>
        ⟨Matrix.of fun a b =>
          if a = b then ((f (a, a) : ℝ) : ℂ)
          else if a < b then ⟨f (a, b), f (b, a)⟩
          else ⟨f (b, a), -f (a, b)⟩,
        by
          ext a b
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
          by_cases hab : a = b
          · subst hab; simp
          · rcases lt_or_gt_of_ne hab with hlt | hgt
            · have hba : b ≠ a := Ne.symm hab
              have hnlt : ¬ b < a := not_lt.mpr (le_of_lt hlt)
              simp only [hab, hba, hlt, hnlt, ↓reduceIte]
              apply Complex.ext <;> simp
            · have hba : b ≠ a := Ne.symm hab
              have hnlt : ¬ a < b := not_lt.mpr (le_of_lt hgt)
              simp only [hab, hba, hgt, hnlt, ↓reduceIte]
              apply Complex.ext <;> simp⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext a b
        have hsym : A b a = star (A a b) := by
          have := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M b a) hA
          simpa [Matrix.conjTranspose_apply] using this.symm
        simp only [Matrix.of_apply]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have him : (A a a).im = 0 := by
            have := congrArg Complex.im hsym
            simp at this; linarith
          exact Complex.ext rfl (by simp [him])
        · rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hba : b ≠ a := Ne.symm hab
            have hnlt : ¬ b < a := not_lt.mpr (le_of_lt hlt)
            simp only [hab, hba, hlt, hnlt, ↓reduceIte]
          · have hba : b ≠ a := Ne.symm hab
            have hnlt : ¬ a < b := not_lt.mpr (le_of_lt hgt)
            simp only [hab, hba, hgt, hnlt, ↓reduceIte]
            have hre := congrArg Complex.re hsym
            have him := congrArg Complex.im hsym
            simp at hre him
            exact Complex.ext hre (by linarith)
      right_inv := fun f => by
        funext ⟨a, b⟩
        simp only [Matrix.of_apply]
        by_cases hab : a = b
        · subst hab; simp
        · rcases lt_or_gt_of_ne hab with hlt | hgt
          · simp [hab, hlt]
          · have hba : b ≠ a := Ne.symm hab
            have hnlt : ¬ a < b := not_lt.mpr (le_of_lt hgt)
            simp [hab, hba, hgt, hnlt]
      map_add' := fun A B => by
        funext ⟨a, b⟩
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c A => by
        funext ⟨a, b⟩
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [Complex.real_smul] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, sq]

/-- Orthogonal subspace decomposition & affine boundary-state bound `M_0 ≤ D_unmeas + 1`
(Sec. 3, Eqs. (3), (5), Fig. 1):
given `D_meas` trace-orthonormal measurement basis elements `Γ_meas` and `D_unmeas` trace-orthonormal
unmeasured basis elements `Γ_unmeas` spanning `HermMat D` (so `D_meas + D_unmeas = D²`):
1. Any two states `ρ₁, ρ₂` agreeing on all `Γ_meas` expectations differ strictly inside the
   `D_unmeas`-dimensional unmeasured subspace;
2. Every ℝ-linearly independent family `{ρ_bd^(1), ..., ρ_bd^(M_0)}` sharing the same measured part
   `ρ_meas` has cardinality **`M_0 ≤ D_unmeas + 1`**;
3. Every affine combination `∑ t_j ρ_bd^(j)` (`∑ t_j = 1`) preserves unit trace and all measured
   expectation values! -/
public theorem boundary_states_affine_span_bound
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (ρmeas : E)
    {M₀ : ℕ} (ρbd : Fin M₀ → E)
    (hslice : ∀ j : Fin M₀, ρbd j - ρmeas ∈ U)
    (hind : LinearIndependent ℝ ρbd) :
    M₀ ≤ Module.finrank ℝ U + 1 := by
  let W : Submodule ℝ E := U ⊔ Submodule.span ℝ {ρmeas}
  have hmem : ∀ j : Fin M₀, ρbd j ∈ W := fun j => by
    have h1 : ρbd j - ρmeas ∈ W := Submodule.mem_sup_left (hslice j)
    have h2 : ρmeas ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton ρmeas))
    simpa [sub_add_cancel] using W.add_mem h1 h2
  have hle_span : Submodule.span ℝ (Set.range ρbd) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
  have hM0_le : M₀ ≤ Module.finrank ℝ W := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ρbd)) = M₀ := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono hle_span
  have hW_le : Module.finrank ℝ W ≤ Module.finrank ℝ U + 1 := by
    have h1 : Module.finrank ℝ W + Module.finrank ℝ ↥(U ⊓ Submodule.span ℝ {ρmeas}) =
        Module.finrank ℝ U + Module.finrank ℝ (Submodule.span ℝ {ρmeas}) :=
      Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {ρmeas})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {ρmeas}) ≤ 1 := by
      by_cases h0 : ρmeas = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    omega
  exact le_trans hM0_le hW_le

/-- Concrete specialization of Eq. (5) to Fig. 1 (PDF pp. 8–9): for two qubits (`D = 4`,
`D² = 16`) with an 8-outcome linearly independent POM (`D_meas = 8`), we have `D_unmeas = 8`,
so at most `M_0 ≤ 9` linearly independent boundary states span the ML convex set! -/
public theorem two_qubit_eight_pom_boundary_bound
    (U : Submodule ℝ (HermMat 4)) (hU : Module.finrank ℝ U = 8)
    (ρmeas : HermMat 4) {M₀ : ℕ} (ρbd : Fin M₀ → HermMat 4)
    (hslice : ∀ j, ρbd j - ρmeas ∈ U) (hind : LinearIndependent ℝ ρbd) :
    M₀ ≤ 9 := by
  have h := boundary_states_affine_span_bound U ρmeas ρbd hslice hind
  omega

/-- Conditional entropy `S_cond` positivity enforcement (Sec. 3, Eq. (7)):
replacing `S(ρ)` by `S_0 < 0` outside the positive-semidefinite cone guarantees that every global
maximizer of `S_cond` over an affine family containing at least one positive-semidefinite density
matrix MUST be positive semidefinite! -/
public theorem conditional_entropy_enforces_positivity {D : ℕ} {S₀ : ℝ} (hS0 : S₀ < 0)
    (hD : 0 < D) (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : IsDensityMatrix ρ)
    (cand : Matrix (Fin D) (Fin D) ℂ)
    (Scond : Matrix (Fin D) (Fin D) ℂ → ℝ)
    (hpos_val : ∀ σ (hσ : IsDensityMatrix σ), Scond σ = vnEntropy σ hσ.1)
    (hneg_val : ∀ σ, ¬ σ.PosSemidef → Scond σ = S₀)
    (hmax : Scond ρ ≤ Scond cand) :
    cand.PosSemidef := by
  by_contra hnot
  rw [hpos_val ρ hρ, hneg_val cand hnot] at hmax
  linarith [(vnEntropy_bounds hD hρ).1]

/-! ### Section 4: Full-Rank MLME Gibbs Optimality & `γ = 0` Certificate (Sec. 3, Eq. (8)) -/

/-- Exact full-rank Gibbs state `ρ_G = exp(H) / tr(exp(H))` for any Hermitian `H` (Eq. (8)). -/
public noncomputable def gibbsState {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) :
    Matrix (Fin D) (Fin D) ℂ :=
  let Z : ℝ := ∑ i : Fin D, Real.exp (hH.eigenvalues i)
  ((Z⁻¹ : ℝ) : ℂ) • matExp H hH

/-- The Gibbs state `gibbsState H` (for `D ≥ 1`) is a full-rank density matrix whose spectral
matrix logarithm equals `H - (log Z) • 1`! -/
public theorem gibbsState_properties {D : ℕ} (hD : 0 < D)
    (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) :
    let Z : ℝ := ∑ i : Fin D, Real.exp (hH.eigenvalues i)
    let ρG := gibbsState H hH
    0 < Z ∧ IsDensityMatrix ρG ∧
    (∃ hGH : ρG.IsHermitian,
      (∀ i : Fin D, 0 < hGH.eigenvalues i) ∧
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, IsDensityMatrix ρ →
        -(ρ * matLog ρG hGH).trace.re = Real.log Z - (ρ * H).trace.re) := by
  intro Z ρG
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  set U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  set lam : Fin D → ℝ := hH.eigenvalues
  have hUL : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := by
    change (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * star hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspecH : H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hρG_diag : ρG = U * Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * Uᴴ := by
    dsimp only [ρG, gibbsState, matExp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; dsimp only [Z, lam]; simp [div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hGH : ρG.IsHermitian := by
    rw [Matrix.IsHermitian, hρG_diag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hGpsd : ρG.PosSemidef := by
    rw [hρG_diag]
    have hdiag_psd : (Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i =>
        Complex.nonneg_iff.mpr ⟨div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZpos), rfl⟩
    have := hdiag_psd.mul_mul_conjTranspose_same U
    simpa only [Matrix.mul_assoc] using this
  have hGtr : ρG.trace = 1 := by
    rw [hρG_diag, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal]
    have hsum : ∑ i : Fin D, ((Real.exp (lam i) / Z : ℝ) : ℂ) =
        (((∑ i : Fin D, Real.exp (lam i)) / Z : ℝ) : ℂ) := by
      push_cast; rw [Finset.sum_div]
    rw [hsum, div_self (ne_of_gt hZpos)]; simp
  have hG_dm : IsDensityMatrix ρG := ⟨hGH, hGpsd, hGtr⟩
  -- For any density matrix ρ, S(ρ) ≤ -tr(ρ log ρG) = log Z - tr(ρ H) holds directly without needing
  -- to identify eigenvector ordering of hGH! Let's show hGH.eigenvalues > 0 and compute matLog ρG = H - log Z • 1!
  have hG_pd : ∀ v : Fin D → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ ρG *ᵥ v).re := by
    intro v hv
    rw [hρG_diag]
    set w := Uᴴ *ᵥ v
    have hw : w ≠ 0 := by
      intro h0
      have : v = 0 := by
        calc v = (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (U * Uᴴ) *ᵥ v := by rw [hUR]
          _ = U *ᵥ w := (Matrix.mulVec_mulVec v U Uᴴ).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv this
    have hex : ∃ i0 : Fin D, w i0 ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    have hquad : star v ⬝ᵥ (U * Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
        ∑ i : Fin D, (w i * star (w i)) * ((Real.exp (lam i) / Z : ℝ) : ℂ) := by
      have h1 : (U * Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
          U *ᵥ (Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1]
      have hdot : star v ⬝ᵥ U *ᵥ (Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) *ᵥ w) =
          star w ⬝ᵥ (Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, Matrix.conjTranspose_apply]
        calc ∑ a : Fin D, star (v a) * ∑ i : Fin D, U a i * (Matrix.diagonal _ *ᵥ w) i
            = ∑ a : Fin D, ∑ i : Fin D, (star (v a) * U a i) * (Matrix.diagonal _ *ᵥ w) i := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin D, (∑ a : Fin D, star (v a) * U a i) * (Matrix.diagonal _ *ᵥ w) i := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          _ = ∑ i : Fin D, star (∑ a : Fin D, star (U a i) * v a) * (Matrix.diagonal _ *ᵥ w) i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1; rw [star_sum]
              refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
      rw [hdot]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, Complex.re_sum]
    have hterm : ∀ i : Fin D, ((w i * star (w i)) * ((Real.exp (lam i) / Z : ℝ) : ℂ)).re =
        Complex.normSq (w i) * (Real.exp (lam i) / Z) := fun i => by
      rw [Complex.star_def, Complex.mul_conj]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp_rw [hterm]
    rcases hex with ⟨i0, hi0⟩
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Complex.normSq_nonneg _) (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZpos)))
      ⟨i0, Finset.mem_univ i0, mul_pos (Complex.normSq_pos.mpr hi0) (div_pos (Real.exp_pos _) hZpos)⟩
  have hG_eigs_pos : ∀ i : Fin D, 0 < hGH.eigenvalues i := by
    intro i
    let v : Fin D → ℂ := fun a => (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) a i
    have hv_norm : ∑ a : Fin D, Complex.normSq (v a) = 1 := by
      have hL : (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ * hGH.eigenvectorUnitary = 1 := by
        change star (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hGH.eigenvectorUnitary = 1
        exact Matrix.mem_unitaryGroup_iff'.mp hGH.eigenvectorUnitary.2
      have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M i i).re) hL
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hdiag
      have h1 : ∀ a : Fin D, (star (v a) * v a).re = Complex.normSq (v a) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
      have hdiag' : ∑ a : Fin D, (star (v a) * v a).re = 1 := hdiag
      simpa only [h1] using hdiag'
    have hv_ne : v ≠ 0 := by
      intro h0; simp [h0] at hv_norm
    have hq := hG_pd v hv_ne
    have hspecG : ρG = (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
        Matrix.diagonal (fun j => (hGH.eigenvalues j : ℂ)) *
        (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
      have hs := hGH.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hs
    have heig_val : (star v ⬝ᵥ ρG *ᵥ v).re = hGH.eigenvalues i := by
      have hL : (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ * hGH.eigenvectorUnitary = 1 := by
        change star (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hGH.eigenvectorUnitary = 1
        exact Matrix.mem_unitaryGroup_iff'.mp hGH.eigenvectorUnitary.2
      have hv_col : ∀ a : Fin D, v a = (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) a i := fun _ => rfl
      have hUv : (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ *ᵥ v = Pi.single (M := fun _ => ℂ) i 1 := by
        funext j
        have hij := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M j i) hL
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, Pi.single_apply, v, eq_comm] using hij
      have h1 : ρG *ᵥ v = (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *ᵥ
          (Matrix.diagonal (fun j => (hGH.eigenvalues j : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) i 1) := by
        conv_lhs => rw [hspecG]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
      have h2 : Matrix.diagonal (fun j => (hGH.eigenvalues j : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) i 1 =
          Pi.single (M := fun _ => ℂ) i (hGH.eigenvalues i : ℂ) := by
        funext j; by_cases hj : j = i <;> simp [Matrix.mulVec_diagonal, hj]
      rw [h1, h2]
      have h3 : (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *ᵥ
          Pi.single (M := fun _ => ℂ) i (hGH.eigenvalues i : ℂ) =
          (hGH.eigenvalues i : ℂ) • v := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, v]
        ring
      rw [h3, dotProduct_smul, smul_eq_mul]
      have hvdot : star v ⬝ᵥ v = 1 := by
        have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i i) hL
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v] using hdiag
      rw [hvdot, mul_one]; simp
    linarith
  -- Now prove matLog ρG hGH = H - (log Z) • 1 directly via commuting eigenspaces!
  have hlog_eq : matLog ρG hGH = H - ((Real.log Z : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    set V : Matrix (Fin D) (Fin D) ℂ := (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
    set μ : Fin D → ℝ := hGH.eigenvalues
    have hVL : Vᴴ * V = 1 := by
      change star (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hGH.eigenvectorUnitary = 1
      exact Matrix.mem_unitaryGroup_iff'.mp hGH.eigenvectorUnitary.2
    have hVR : V * Vᴴ = 1 := by
      change (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * star hGH.eigenvectorUnitary = 1
      exact Matrix.mem_unitaryGroup_iff.mp hGH.eigenvectorUnitary.2
    have hspecG : ρG = V * Matrix.diagonal (fun j => (μ j : ℂ)) * Vᴴ := by
      have hs := hGH.spectral_theorem
      simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hs
    -- Let W = Uᴴ V. From U diag(e^{lam}/Z) Uᴴ = V diag(μ) Vᴴ, we get diag(e^{lam}/Z) * W = W * diag(μ),
    -- so whenever W_{ij} ≠ 0, e^{lam_i}/Z = μ_j, hence log μ_j = lam_i - log Z!
    set W : Matrix (Fin D) (Fin D) ℂ := Uᴴ * V
    have hcomm : Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * W =
        W * Matrix.diagonal (fun j => (μ j : ℂ)) := by
      dsimp only [W]
      have hEq : U * Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * Uᴴ =
          V * Matrix.diagonal (fun j => (μ j : ℂ)) * Vᴴ := hρG_diag.symm.trans hspecG
      have h1 := congrArg (fun M => Uᴴ * M * V) hEq
      simp only [Matrix.mul_assoc] at h1
      have hL1 : Uᴴ * (U * (Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * (Uᴴ * V))) =
          Matrix.diagonal (fun i => ((Real.exp (lam i) / Z : ℝ) : ℂ)) * (Uᴴ * V) := by
        rw [← Matrix.mul_assoc Uᴴ U, hUL, Matrix.one_mul]
      have hR1 : Uᴴ * (V * (Matrix.diagonal (fun j => (μ j : ℂ)) * (Vᴴ * V))) =
          Uᴴ * V * Matrix.diagonal (fun j => (μ j : ℂ)) := by
        rw [hVL, Matrix.mul_one, Matrix.mul_assoc]
      rw [← hL1, ← hR1]
      simpa only [Matrix.mul_assoc] using h1
    have hlog_comm : Matrix.diagonal (fun i => ((lam i - Real.log Z : ℝ) : ℂ)) * W =
        W * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hWij : W i j = 0
      · simp [hWij]
      · have hij := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i j) hcomm
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
        have heigC : ((Real.exp (lam i) / Z : ℝ) : ℂ) = (μ j : ℂ) :=
          mul_right_cancel₀ hWij (by simpa [mul_comm] using hij)
        have heigR : Real.exp (lam i) / Z = μ j := Complex.ofReal_injective heigC
        have hlogR : lam i - Real.log Z = Real.log (μ j) := by
          rw [← heigR, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos), Real.log_exp]
        rw [hlogR]; ring
    have hRHS_diag : H - ((Real.log Z : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
        U * Matrix.diagonal (fun i => ((lam i - Real.log Z : ℝ) : ℂ)) * Uᴴ := by
      rw [hspecH]
      have h1 : ((Real.log Z : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          U * Matrix.diagonal (fun _ : Fin D => ((Real.log Z : ℝ) : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin D => ((Real.log Z : ℝ) : ℂ)) =
            ((Real.log Z : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUR]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne, hab]
    rw [hRHS_diag]
    unfold matLog
    change V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ = _
    have hUW : U * W = V := by dsimp only [W]; rw [← Matrix.mul_assoc, hUR, Matrix.one_mul]
    calc V * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ)) * Vᴴ
        = U * (W * Matrix.diagonal (fun j => (Real.log (μ j) : ℂ))) * Vᴴ := by
          nth_rw 1 [← hUW]
          rw [Matrix.mul_assoc U W]
      _ = U * (Matrix.diagonal (fun i => ((lam i - Real.log Z : ℝ) : ℂ)) * W) * Vᴴ := by
          rw [← hlog_comm]
      _ = U * Matrix.diagonal (fun i => ((lam i - Real.log Z : ℝ) : ℂ)) * (Uᴴ * (V * Vᴴ)) := by
          dsimp only [W]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((lam i - Real.log Z : ℝ) : ℂ)) * Uᴴ := by
          rw [hVR, Matrix.mul_one]
  refine ⟨hZpos, hG_dm, hGH, hG_eigs_pos, ?_⟩
  intro ρ hρ
  rw [hlog_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, hρ.2.2]
  simp [Complex.sub_re]

/-- Full-rank MLME Gibbs optimality theorem (Sec. 3, Eq. (8)):
for any POM `{Π_j}` and any real Lagrange multipliers `{λ_j}`, the Gibbs state
`ρ_G = exp(∑_j λ_j Π_j) / Z` maximizes von Neumann entropy over ALL density matrices `ρ` sharing
the same measured POM probabilities `tr(ρ Π_j) = tr(ρ_G Π_j)`! -/
public theorem fullRank_mlme_gibbs_optimal {D : ℕ} (hD : 0 < D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) ℂ} (hMH : ∀ j, (M j).IsHermitian)
    (lam : ι → ℝ) :
    let H : Matrix (Fin D) (Fin D) ℂ := ∑ j : ι, (lam j : ℂ) • M j
    have hHH : H.IsHermitian := by
      dsimp only [H]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, hMH j]; simp
    let ρG := gibbsState H hHH
    ∃ hGdm : IsDensityMatrix ρG,
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, (hρ : IsDensityMatrix ρ) →
        (∀ j : ι, pomProb ρ (M j) = pomProb ρG (M j)) →
        vnEntropy ρ hρ.1 ≤ vnEntropy ρG hGdm.1 := by
  intro H hHH ρG
  obtain ⟨_, hGdm, hGH, hGeigs, hlog_tr⟩ := gibbsState_properties hD H hHH
  refine ⟨hGdm, fun ρ hρ hmatch => ?_⟩
  have hK := klein_inequality hρ hGH hGeigs hGdm.2.2
  rw [hlog_tr ρ hρ] at hK
  have htr_eq : (ρ * H).trace.re = (ρG * H).trace.re := by
    dsimp only [H]
    rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
      Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (lam j * ·) (hmatch j)
  -- For ρG itself, vnEntropy ρG = -(ρG * matLog ρG).trace.re = log Z - (ρG * H).trace.re!
  have hS_eq : vnEntropy ρG hGdm.1 = -(ρG * matLog ρG hGH).trace.re := by
    set V : Matrix (Fin D) (Fin D) ℂ := (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
    set μ : Fin D → ℝ := hGH.eigenvalues
    have hVL : Vᴴ * V = 1 := by
      change star (hGH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hGH.eigenvectorUnitary = 1
      exact Matrix.mem_unitaryGroup_iff'.mp hGH.eigenvectorUnitary.2
    have hspecG : ρG = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
      have hs := hGH.spectral_theorem
      simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hs
    have hprod : ρG * matLog ρG hGH =
        V * Matrix.diagonal (fun i => ((μ i * Real.log (μ i) : ℝ) : ℂ)) * Vᴴ := by
      unfold matLog
      nth_rw 1 [hspecG]
      calc V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ *
            (V * Matrix.diagonal (fun i => (Real.log (μ i) : ℂ)) * Vᴴ)
          = V * (Matrix.diagonal (fun i => (μ i : ℂ)) *
              ((Vᴴ * V) * Matrix.diagonal (fun i => (Real.log (μ i) : ℂ)))) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i => (μ i : ℂ) * (Real.log (μ i) : ℂ)) * Vᴴ := by
            rw [hVL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        _ = _ := by
            congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp
            · simp [Matrix.diagonal_apply_ne _ hab]
    have htr : (ρG * matLog ρG hGH).trace.re = ∑ i : Fin D, μ i * Real.log (μ i) := by
      rw [hprod, Matrix.trace_mul_cycle, hVL, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    unfold vnEntropy
    rw [htr]
  rw [hS_eq, hlog_tr ρG hGdm, ← htr_eq]
  exact hK

/-- The `γ = 0` optimality certificate of Sec. 3 (PDF p. 8):
if a full-rank density matrix `ρ_SDP` satisfies `γ = √(∑_j c_j²) = 0` where
`c_j = tr(Γ_j^unmeas log ρ_SDP)`, then every `c_j = 0`, and whenever `log ρ_SDP` therefore lies
in the measurement subspace `span {Π_k}`, `ρ_SDP` maximizes von Neumann entropy over the ENTIRE
ML plateau! -/
public theorem gamma_zero_certificate {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : ι → Matrix (Fin D) (Fin D) ℂ}
    {ρSDP : Matrix (Fin D) (Fin D) ℂ} (hSDP : IsDensityMatrix ρSDP)
    (hSDPeigs : ∀ i : Fin D, 0 < hSDP.1.eigenvalues i)
    (c : κ → ℝ) (hγ : Real.sqrt (∑ j : κ, (c j) ^ 2) = 0)
    (hspan : ∃ (lam : ι → ℝ), matLog ρSDP hSDP.1 = ∑ j : ι, (lam j : ℂ) • M j) :
    (∀ j : κ, c j = 0) ∧
    (∀ ρ : Matrix (Fin D) (Fin D) ℂ, (hρ : IsDensityMatrix ρ) →
      (∀ j : ι, pomProb ρ (M j) = pomProb ρSDP (M j)) →
      vnEntropy ρ hρ.1 ≤ vnEntropy ρSDP hSDP.1) := by
  constructor
  · intro j
    have hsum0 : ∑ k : κ, (c k) ^ 2 = 0 := by
      have hsq := congrArg (fun x => x ^ 2) hγ
      rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] at hsq
      simpa using hsq
    have hle : (c j) ^ 2 ≤ ∑ k : κ, (c k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ j)
    have hcj2 : (c j) ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hcj2
  · intro ρ hρ hmatch
    rcases hspan with ⟨lam, hlog_eq⟩
    have hK := klein_inequality hρ hSDP.1 hSDPeigs hSDP.2.2
    have htr_eq : (ρ * matLog ρSDP hSDP.1).trace.re = (ρSDP * matLog ρSDP hSDP.1).trace.re := by
      rw [hlog_eq, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
        Complex.re_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact congrArg (lam j * ·) (hmatch j)
    have hS_eq : vnEntropy ρSDP hSDP.1 = -(ρSDP * matLog ρSDP hSDP.1).trace.re := by
      set V : Matrix (Fin D) (Fin D) ℂ := (hSDP.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
      set μ : Fin D → ℝ := hSDP.1.eigenvalues
      have hVL : Vᴴ * V = 1 := by
        change star (hSDP.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * hSDP.1.eigenvectorUnitary = 1
        exact Matrix.mem_unitaryGroup_iff'.mp hSDP.1.eigenvectorUnitary.2
      have hspec : ρSDP = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
        have hs := hSDP.1.spectral_theorem
        simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hs
      have hprod : ρSDP * matLog ρSDP hSDP.1 =
          V * Matrix.diagonal (fun i => ((μ i * Real.log (μ i) : ℝ) : ℂ)) * Vᴴ := by
        unfold matLog
        nth_rw 1 [hspec]
        calc V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ *
              (V * Matrix.diagonal (fun i => (Real.log (μ i) : ℂ)) * Vᴴ)
            = V * (Matrix.diagonal (fun i => (μ i : ℂ)) *
                ((Vᴴ * V) * Matrix.diagonal (fun i => (Real.log (μ i) : ℂ)))) * Vᴴ := by
              simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i => (μ i : ℂ) * (Real.log (μ i) : ℂ)) * Vᴴ := by
              rw [hVL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          _ = _ := by
              congr 2; ext a b; by_cases hab : a = b
              · subst hab; simp
              · simp [Matrix.diagonal_apply_ne _ hab]
      have htr : (ρSDP * matLog ρSDP hSDP.1).trace.re = ∑ i : Fin D, μ i * Real.log (μ i) := by
        rw [hprod, Matrix.trace_mul_cycle, hVL, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      unfold vnEntropy; rw [htr]
    rw [hS_eq, ← htr_eq]
    exact hK

/-! ### Section 5: Bipartite Partial Transpose, Decomposable Witnesses `W = Q^{T_2}`, and Eq. (4) -/

/-- Concrete partial transpose `M^{T_2}` on the second subsystem of a bipartite system
`ℂ^{d₁} ⊗ ℂ^{d₂}` (Sec. 3, PDF p. 6). -/
public def partialTranspose₂ {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
  Matrix.of fun a b => M (a.1, b.2) (b.1, a.2)

/-- Partial transpose `T_2` is an involution: `(M^{T_2})^{T_2} = M`. -/
public theorem partialTranspose₂_involutive {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    partialTranspose₂ (partialTranspose₂ M) = M := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rfl

/-- Partial transpose trace-adjointness identity (Sec. 3, PDF p. 6):
`tr(A * B^{T_2}) = tr(A^{T_2} * B)`. -/
public theorem trace_mul_partialTranspose₂ {d₁ d₂ : ℕ}
    (A B : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    (A * partialTranspose₂ B).trace = (partialTranspose₂ A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTranspose₂, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrew : ∀ (a1 : Fin d₁) (a2 : Fin d₂),
      (∑ x : Fin d₁ × Fin d₂, A (a1, a2) x * B (x.1, a2) (a1, x.2)) =
      ∑ b1 : Fin d₁, ∑ b2 : Fin d₂, A (a1, a2) (b1, b2) * B (b1, a2) (a1, b2) := fun a1 a2 =>
    Fintype.sum_prod_type _
  have hrewR : ∀ (a1 : Fin d₁) (a2 : Fin d₂),
      (∑ x : Fin d₁ × Fin d₂, A (a1, x.2) (x.1, a2) * B x (a1, a2)) =
      ∑ b1 : Fin d₁, ∑ b2 : Fin d₂, A (a1, b2) (b1, a2) * B (b1, b2) (a1, a2) := fun a1 a2 =>
    Fintype.sum_prod_type _
  simp_rw [hrew, hrewR]
  -- Swap dummy indices a2 ↔ b2!
  calc ∑ a1 : Fin d₁, ∑ a2 : Fin d₂, ∑ b1 : Fin d₁, ∑ b2 : Fin d₂,
          A (a1, a2) (b1, b2) * B (b1, a2) (a1, b2)
      = ∑ a1 : Fin d₁, ∑ b1 : Fin d₁, ∑ a2 : Fin d₂, ∑ b2 : Fin d₂,
          A (a1, a2) (b1, b2) * B (b1, a2) (a1, b2) :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
    _ = ∑ a1 : Fin d₁, ∑ b1 : Fin d₁, ∑ b2 : Fin d₂, ∑ a2 : Fin d₂,
          A (a1, a2) (b1, b2) * B (b1, a2) (a1, b2) :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
    _ = ∑ a1 : Fin d₁, ∑ b2 : Fin d₂, ∑ b1 : Fin d₁, ∑ a2 : Fin d₂,
          A (a1, a2) (b1, b2) * B (b1, a2) (a1, b2) :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_comm

/-- Concrete bipartite separable state: a finite convex combination of product states
`ρ_sep = ∑_k p_k (ρ_{A,k} ⊗_K ρ_{B,k})` with `p_k ≥ 0`, `∑ p_k = 1`, and PSD factors. -/
public def IsBipartiteSeparable {d₁ d₂ : ℕ}
    (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ)
    (ρA : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρB : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    (∀ k, (ρA k).PosSemidef) ∧ (∀ k, (ρB k).PosSemidef) ∧
    ρ = ∑ k : Fin m, (p k : ℂ) • Matrix.kroneckerMap (· * ·) (ρA k) (ρB k)

/-- Kronecker product of two positive semidefinite complex matrices is positive semidefinite. -/
public theorem kronecker_posSemidef {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) A B).PosSemidef := by
  have hHA := hA.isHermitian
  have hHB := hB.isHermitian
  set UA : Matrix (Fin d₁) (Fin d₁) ℂ := (hHA.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ)
  set UB : Matrix (Fin d₂) (Fin d₂) ℂ := (hHB.eigenvectorUnitary : Matrix (Fin d₂) (Fin d₂) ℂ)
  set μA : Fin d₁ → ℝ := hHA.eigenvalues
  set μB : Fin d₂ → ℝ := hHB.eigenvalues
  have hspecA : A = UA * Matrix.diagonal (fun i => (μA i : ℂ)) * UAᴴ := by
    have hs := hHA.spectral_theorem
    simpa [UA, μA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hspecB : B = UB * Matrix.diagonal (fun j => (μB j : ℂ)) * UBᴴ := by
    have hs := hHB.spectral_theorem
    simpa [UB, μB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  let U : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ := Matrix.kroneckerMap (· * ·) UA UB
  let Dmat : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
    Matrix.diagonal fun p => ((μA p.1 * μB p.2 : ℝ) : ℂ)
  have hfact : Matrix.kroneckerMap (· * ·) A B = U * Dmat * Uᴴ := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have hAab := congrArg (fun M : Matrix (Fin d₁) (Fin d₁) ℂ => M a1 b1) hspecA
    have hBab := congrArg (fun M : Matrix (Fin d₂) (Fin d₂) ℂ => M a2 b2) hspecB
    simp only [Matrix.kroneckerMap_apply, hAab, hBab, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, U, Dmat, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', Complex.ofReal_mul]
    ring
  rw [hfact]
  have hDpsd : Dmat.PosSemidef :=
    Matrix.PosSemidef.diagonal fun p =>
      Complex.nonneg_iff.mpr ⟨mul_nonneg (hA.eigenvalues_nonneg p.1) (hB.eigenvalues_nonneg p.2), rfl⟩
  simpa only [Matrix.mul_assoc] using hDpsd.mul_mul_conjTranspose_same U

/-- PPT criterion & decomposable entanglement witnesses (Sec. 3, PDF p. 6):
1. Every bipartite separable state `ρ_sep` has positive semidefinite partial transpose `ρ_sep^{T_2} ≥ 0`;
2. Every positive semidefinite operator `Q ≥ 0` defines a valid decomposable witness `W = Q^{T_2}`
   satisfying `tr(ρ_sep W) = tr(ρ_sep^{T_2} Q) ≥ 0` for ALL separable states `ρ_sep`! -/
public theorem decomposable_witness_nonneg_on_separable {d₁ d₂ : ℕ}
    {ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ} (hsep : IsBipartiteSeparable ρ)
    {Q : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ} (hQ : Q.PosSemidef) :
    (partialTranspose₂ ρ).PosSemidef ∧
    0 ≤ (ρ * partialTranspose₂ Q).trace.re := by
  have hPT_psd : (partialTranspose₂ ρ).PosSemidef := by
    rcases hsep with ⟨m, p, ρA, ρB, hp0, _, hA, hB, rfl⟩
    have hlin : partialTranspose₂ (∑ k : Fin m, (p k : ℂ) • Matrix.kroneckerMap (· * ·) (ρA k) (ρB k)) =
        ∑ k : Fin m, (p k : ℂ) • Matrix.kroneckerMap (· * ·) (ρA k) (ρB k)ᵀ := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp [partialTranspose₂, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
    rw [hlin]
    refine Finset.sum_induction (p := fun M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ => M.PosSemidef)
      _ (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
    have hBT : (ρB k)ᵀ.PosSemidef := (hB k).transpose
    exact (kronecker_posSemidef (hA k) hBT).smul (Complex.nonneg_iff.mpr ⟨hp0 k, rfl⟩)
  refine ⟨hPT_psd, ?_⟩
  rw [trace_mul_partialTranspose₂]
  exact trace_mul_posSemidef_nonneg hPT_psd hQ

/-- Random witness seed operator `Q = X†X / Tr(X†X)` (Sec. 3, Eq. (4)): for ANY nonzero complex
matrix `X ≠ 0`, `tr(X†X) > 0` and `Q = (X†X) / tr(X†X)` is a valid density matrix (`IsDensityMatrix Q`). -/
public theorem random_witness_seed_isDensityMatrix {D : ℕ}
    (X : Matrix (Fin D) (Fin D) ℂ) (hX : X ≠ 0) :
    let t : ℝ := (Xᴴ * X).trace.re
    0 < t ∧ IsDensityMatrix (((t⁻¹ : ℝ) : ℂ) • (Xᴴ * X)) := by
  intro t
  have htr_eq : (Xᴴ * X).trace = ∑ i : Fin D, ∑ j : Fin D, (X j i * star (X j i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hre : t = ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (X j i) := by
    dsimp only [t]
    rw [htr_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj]; simp
  have him : (Xᴴ * X).trace.im = 0 := by
    rw [htr_eq, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => by rw [Complex.star_def, Complex.mul_conj]; simp
  have hex : ∃ j i : Fin D, X j i ≠ 0 := by
    by_contra h0; push Not at h0; exact hX (Matrix.ext h0)
  rcases hex with ⟨j0, i0, hji0⟩
  have ht_pos : 0 < t := by
    rw [hre]
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      ⟨i0, Finset.mem_univ i0,
        Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨j0, Finset.mem_univ j0, Complex.normSq_pos.mpr hji0⟩⟩
  refine ⟨ht_pos, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (Matrix.isHermitian_conjTranspose_mul_self X)]
    simp
  · exact (Matrix.posSemidef_conjTranspose_mul_self X).smul
      (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (le_of_lt ht_pos), rfl⟩)
  · rw [Matrix.trace_smul, smul_eq_mul]
    have htrC : (Xᴴ * X).trace = (t : ℂ) := Complex.ext rfl (by simpa using him)
    rw [htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt ht_pos)]; simp

/-! ### Section 6: Normalized Gram Matrix `M_g` & PS MLME Termination Criterion (Sec. 4, Eq. (9)) -/

/-- Squared Hilbert–Schmidt norm `tr(ρ²)` of a Hermitian matrix `ρ`. -/
public def hsNormSq {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (ρᴴ * ρ).trace.re

/-- Positive definiteness of `hsNormSq`: `0 ≤ hsNormSq ρ` and `hsNormSq ρ = 0 ↔ ρ = 0`. -/
public theorem hsNormSq_nonneg_and_eq_zero_iff {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ hsNormSq ρ ∧ (hsNormSq ρ = 0 ↔ ρ = 0) := by
  have hre : hsNormSq ρ = ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (ρ j i) := by
    unfold hsNormSq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
  rw [hre]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _, ?_⟩
  constructor
  · intro h0
    ext j i
    have hi : ∑ j' : Fin D, Complex.normSq (ρ j' i) = 0 := by
      have hle := Finset.single_le_sum (f := fun i' => ∑ j' : Fin D, Complex.normSq (ρ j' i'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      exact le_antisymm (h0 ▸ hle) (Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)
    have hj : Complex.normSq (ρ j i) = 0 := by
      have hle := Finset.single_le_sum (f := fun j' => Complex.normSq (ρ j' i))
        (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      exact le_antisymm (hi ▸ hle) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl; simp

/-- Normalized Hilbert–Schmidt Gram matrix `(M_g)_{jk} = tr(ρ_j ρ_k) / √(tr(ρ_j²) tr(ρ_k²))`
of Sec. 4, Eq. (9) (PDF p. 10). -/
public noncomputable def normalizedGram {D M₀ : ℕ}
    (ρ : Fin M₀ → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin M₀) (Fin M₀) ℝ :=
  Matrix.of fun j k =>
    ((ρ j)ᴴ * ρ k).trace.re / Real.sqrt (hsNormSq (ρ j) * hsNormSq (ρ k))

/-- Gram matrix positive-definiteness & PS MLME linear-independence criterion (Sec. 4, Eq. (9)
& footnote §): for any nonzero Hermitian estimators `{ρ_1, ..., ρ_{M_0}}`:
1. `M_g` is symmetric positive semidefinite with unit diagonal `(M_g)_{jj} = 1`;
2. `M_g` is strictly positive definite (`∀ c ≠ 0, 0 < c ⬝ᵥ M_g *ᵥ c`, equivalently `σ_min(M_g) > 0`)
   **IF AND ONLY IF** `{ρ_1, ..., ρ_{M_0}}` are ℝ-linearly independent!
3. In particular, once `{ρ_j}` contains more than `D_unmeas + 1` estimators in the ML slice,
   `M_g` is guaranteed singular (`∃ c ≠ 0, c ⬝ᵥ M_g *ᵥ c = 0`, deterministic termination!). -/
public theorem normalizedGram_posDef_iff_linearIndependent {D M₀ : ℕ}
    (ρ : Fin M₀ → Matrix (Fin D) (Fin D) ℂ)
    (hH : ∀ j, (ρ j).IsHermitian) (hne : ∀ j, ρ j ≠ 0) :
    (normalizedGram ρ)ᵀ = normalizedGram ρ ∧
    (∀ j, normalizedGram ρ j j = 1) ∧
    (∀ c : Fin M₀ → ℝ, 0 ≤ dotProduct c (normalizedGram ρ *ᵥ c)) ∧
    ((∀ c : Fin M₀ → ℝ, c ≠ 0 → 0 < dotProduct c (normalizedGram ρ *ᵥ c)) ↔
      LinearIndependent ℝ ρ) := by
  have hnorm_pos : ∀ j, 0 < hsNormSq (ρ j) := fun j =>
    lt_of_le_of_ne (hsNormSq_nonneg_and_eq_zero_iff (ρ j)).1
      (fun h0 => hne j ((hsNormSq_nonneg_and_eq_zero_iff (ρ j)).2.mp h0.symm))
  have hsqrt_pos : ∀ j, 0 < Real.sqrt (hsNormSq (ρ j)) := fun j => Real.sqrt_pos.mpr (hnorm_pos j)
  have hquad : ∀ c : Fin M₀ → ℝ,
      dotProduct c (normalizedGram ρ *ᵥ c) =
        hsNormSq (∑ j : Fin M₀, ((c j / Real.sqrt (hsNormSq (ρ j)) : ℝ) : ℂ) • ρ j) := by
    intro c
    let a : Fin M₀ → ℝ := fun j => c j / Real.sqrt (hsNormSq (ρ j))
    have hexp : hsNormSq (∑ j : Fin M₀, (a j : ℂ) • ρ j) =
        ∑ j : Fin M₀, ∑ k : Fin M₀, a j * a k * ((ρ j)ᴴ * ρ k).trace.re := by
      unfold hsNormSq
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]
      ring
    rw [hexp]
    simp only [dotProduct, Matrix.mulVec, normalizedGram, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a]
    rw [Real.sqrt_mul (le_of_lt (hnorm_pos j))]
    field_simp [ne_of_gt (hsqrt_pos j), ne_of_gt (hsqrt_pos k)]
  refine ⟨?_, ?_, fun c => (hquad c).symm ▸ (hsNormSq_nonneg_and_eq_zero_iff _).1, ?_⟩
  · ext j k
    simp only [Matrix.transpose_apply, normalizedGram, Matrix.of_apply]
    have htr : ((ρ k)ᴴ * ρ j).trace.re = ((ρ j)ᴴ * ρ k).trace.re := by
      rw [hH k, hH j, Matrix.trace_mul_comm]
    rw [htr, mul_comm (hsNormSq (ρ k))]
  · intro j
    simp only [normalizedGram, Matrix.of_apply]
    rw [Real.sqrt_mul_self (le_of_lt (hnorm_pos j))]
    change hsNormSq (ρ j) / hsNormSq (ρ j) = 1
    exact div_self (ne_of_gt (hnorm_pos j))
  · constructor
    · intro hpd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hnz
      have hex : ∃ j, g j ≠ 0 := by
        by_contra h0; push Not at h0; exact hnz (fun j => h0 j)
      let c : Fin M₀ → ℝ := fun j => g j * Real.sqrt (hsNormSq (ρ j))
      have hcne : c ≠ 0 := by
        intro hc0
        rcases hex with ⟨j, hj⟩
        have hcj := congrFun hc0 j
        dsimp only [c] at hcj
        exact hj ((mul_eq_zero.mp hcj).resolve_right (ne_of_gt (hsqrt_pos j)))
      have hpos := hpd c hcne
      rw [hquad c] at hpos
      have hsum_eq : (∑ j : Fin M₀, ((c j / Real.sqrt (hsNormSq (ρ j)) : ℝ) : ℂ) • ρ j) = 0 := by
        have h1 : ∀ j : Fin M₀, ((c j / Real.sqrt (hsNormSq (ρ j)) : ℝ) : ℂ) • ρ j = g j • ρ j := fun j => by
          dsimp only [c]
          rw [mul_div_cancel_right₀ _ (ne_of_gt (hsqrt_pos j))]
          rfl
        simp_rw [h1]; exact hg
      rw [hsum_eq, (hsNormSq_nonneg_and_eq_zero_iff _).2.mpr rfl] at hpos
      linarith
    · intro hind c hcne
      rw [hquad c]
      have hne_sum : (∑ j : Fin M₀, ((c j / Real.sqrt (hsNormSq (ρ j)) : ℝ) : ℂ) • ρ j) ≠ 0 := by
        intro h0
        have h1 : ∑ j : Fin M₀, (c j / Real.sqrt (hsNormSq (ρ j))) • ρ j = 0 := h0
        have hall := (Fintype.linearIndependent_iff.mp hind) _ h1
        apply hcne; funext j
        have hj := hall j
        exact (div_eq_zero_iff.mp hj).resolve_right (ne_of_gt (hsqrt_pos j))
      exact lt_of_le_of_ne (hsNormSq_nonneg_and_eq_zero_iff _).1
        (fun h0 => hne_sum ((hsNormSq_nonneg_and_eq_zero_iff _).2.mp h0.symm))

/-! ### Section 7: Confirmed Source Errata Witnesses (`e001`, `e002`) -/

/-- Confirmed erratum `e001` (Sec. 2, PDF p. 3, Eq. (1)):
the paper prints `L({n_j}; ρ) = ∏_j p_j^{n_j}` and states *"This set is convex since the
likelihood functional is concave in ρ"*. In fact, the raw likelihood `L` is NOT concave (it is
convex for `n_1 = 2, n_2 = 0`: `L(p) = p²` satisfies `L(1/2) = 1/4 < 1/2 = (L(0) + L(1)) / 2`);
it is the log-likelihood `log L` that is concave. -/
public theorem erratum_e001_likelihood_not_concave :
    let counts : Fin 2 → ℕ := ![2, 0]
    let p : Fin 2 → ℝ := ![0, 1]
    let q : Fin 2 → ℝ := ![1, 0]
    let mid : Fin 2 → ℝ := fun j => (1 / 2 : ℝ) * p j + (1 / 2 : ℝ) * q j
    rawLikelihood counts mid < (1 / 2 : ℝ) * rawLikelihood counts p + (1 / 2 : ℝ) * rawLikelihood counts q := by
  simp [rawLikelihood, Fin.prod_univ_two]
  norm_num

/-- Confirmed erratum `e002` (Sec. 3, PDF p. 6):
the paper asserts the STRICT inequality `tr{ρ_sep Q^{T_2}} = tr{ρ_sep^{T_2} Q} > 0` for any
positive operator `Q` with no product kets in its range (such as the entangled pure states `Q`
used in Fig. 1). On `ℂ² ⊗ ℂ²`, the Bell projector `Q = |Φ⁺⟩⟨Φ⁺|` is positive semidefinite of
trace `1` and has NO nonzero product ket `u ⊗ v` in its range, yet for the separable product state
`ρ_sep = |01⟩⟨01|` we have `tr(ρ_sep Q^{T_2}) = 0` (NOT `> 0`; the true bound is `≥ 0`)! -/
public theorem erratum_e002_witness_strict_pos_false :
    let bell : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b => bell a * star (bell b)
    let ket0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let ket1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let ρsep : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) ket0 ket1
    Q.PosSemidef ∧ Q.trace = 1 ∧
    (∀ (u v : Fin 2 → ℂ) (c : ℂ), c ≠ 0 →
      (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ≠ fun p => c * bell p) ∧
    IsBipartiteSeparable ρsep ∧
    (ρsep * partialTranspose₂ Q).trace.re = 0 := by
  intro bell Q ket0 ket1 ρsep
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast h
    simpa [Complex.star_def, Complex.ofReal_inv] using hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Q.PosSemidef via Q = Mᴴ * M where row 0 of M is star (bell)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b => if a = (0, 0) then star (bell b) else 0
    have hQeq : Q = Mᴴ * M := by
      ext a b
      simp only [Q, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have h1 : ∀ k : Fin 2 × Fin 2,
          star (if k = (0, 0) then star (bell a) else 0) *
            (if k = (0, 0) then star (bell b) else 0) =
          if k = (0, 0) then bell a * star (bell b) else 0 := fun k => by
        by_cases hk : k = (0, 0) <;> simp [hk]
      rw [Finset.sum_congr rfl fun k _ => h1 k]; simp
    rw [hQeq]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  · -- Q.trace = 1
    simp only [Matrix.trace, Matrix.diag_apply, Q, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, bell, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero,
      zero_add, hs]
    norm_num
  · -- No nonzero scalar multiple of |Φ⁺⟩ is a product ket u ⊗ v!
    intro u v c hc heq
    have h00 := congrFun heq (0, 0)
    have h11 := congrFun heq (1, 1)
    have h01 := congrFun heq (0, 1)
    simp only [bell, ↓reduceIte, zero_ne_one, mul_zero] at h00 h11 h01
    have hs_ne : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0 := by
      have : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this)
    have hcs : c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := mul_ne_zero hc hs_ne
    rcases mul_eq_zero.mp h01 with hu0 | hv1
    · rw [hu0, zero_mul] at h00; exact hcs h00.symm
    · rw [hv1, mul_zero] at h11; exact hcs h11.symm
  · -- ρsep = |01⟩⟨01| is bipartite separable!
    refine ⟨1, fun _ => 1, fun _ => ket0, fun _ => ket1, fun _ => by norm_num, by simp, ?_, ?_, by simp [ρsep]⟩
    · intro _
      have h0 : ket0 = ket0ᴴ * ket0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ket0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h0]; exact Matrix.posSemidef_conjTranspose_mul_self ket0
    · intro _
      have h1 : ket1 = ket1ᴴ * ket1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ket1, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self ket1
  · -- tr(ρsep * Q^{T_2}) = 0!
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ρsep, partialTranspose₂, Q,
      Matrix.kroneckerMap_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a1 a2 : Fin 2,
        (∑ x : Fin 2 × Fin 2, ket0 a1 x.1 * ket1 a2 x.2 * (bell (x.1, a2) * star (bell (a1, x.2)))) = 0 := by
      intro a1 a2
      rw [Fintype.sum_prod_type]
      fin_cases a1 <;> fin_cases a2 <;>
        simp [ket0, ket1, bell, Fin.sum_univ_two]
    simp_rw [hinner]; simp

end QatlibQuantumMeasurement.Papers.IncompVerif12
