module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.ErrorProb10.ErrorProbability

@[expose] public section

/-!
# Rayleigh Quotient, Large Deviations, and 6-State Qubit Analysis (arXiv:1009.2164v2)

Full formalization of the main theorems, appendix lemmas, 1-qubit 6-state POVM analysis,
scalar/QFI extensions, and verified errata of T. Sugiyama, P. S. Turner, and M. Murao,
*Error probability analysis in quantum tomography: a tool for evaluating experiments*,
arXiv:1009.2164v2 (3 Dec 2010):

1. **Section 1 — Lemma 2 (Eqs. A.3–A.9, p. 10)**: Spectral PSD square root `psdSqrt`,
   Moore–Penrose generalized inverse `mpInv` and `mpInvSqrt`, maximal eigenvalue `maxEig`,
   SVD-free Rayleigh–Ritz proof of `σ₁(X Xᵀ) = σ₁(Xᵀ X)` (Eqs. A.6–A.9), and exact
   generalized Rayleigh quotient infimum `inf_{a ∉ ker B} (a·Aa)/(a·Ba) = 1/σ₁(√B A⁺ √B)`
   (Eqs. A.3–A.5), covering both full-rank and rank-deficient PSD matrices.
2. **Section 2 — Lemma 3 (Eqs. A.10–A.15, p. 10)**: Exact `Filter.Tendsto` limit as `ε → 0⁺`
   of `(1/ε²) inf_{Δ(θ', θ) > ε²} K(p_{θ'} ‖ p_θ) = 1 / σ₁(√H_θ F_θ⁻¹ √H_θ)`.
3. **Section 3 — Finite-Alphabet Method of Types, Sanov's Theorem (Eqs. A.17–A.20),
   Lemma 1 (Eq. A.1), Lemma 4 (Eqs. A.21–A.33), Corrected Lemma 5 (Eq. A.34), and
   Theorems 1 & 2 (Eqs. 15–16, A.16, A.52–A.53)**: Non-asymptotic type-class bounds from
   scratch, first-principles proof of Bahadur's converse (Lemma 1) via binary KL data
   processing, exact KL-to-MLE equivalence (Eqs. A.22–A.23), exponential consistency of MLE
   (Lemma 4), and a repaired quadratic-projection proof of MLE asymptotic optimality for
   linear quantum tomographic models (Theorem 1 / Lemma 5) that avoids the faulty Eq. (A.35).
4. **Section 4 — Lemma 6 (Eqs. A.42–A.51, p. 12)**: Reparametrization covariance
   `F̃_t = J F_s Jᵀ` (Eq. A.45), exact Fisher matrix `F_s = ∑ w(x) w(x)ᵀ / p_s(x)`
   (Eqs. A.50–A.51), and full three-way equivalence (identifiability ↔ full-rank Fisher
   matrix ↔ informational completeness).
5. **Section 5 — Sec. IV.D 1-Qubit 6-State POVM (Eqs. 24–34, p. 6) & Confirmed ErrataStar*:
   Exact 2×2 complex Pauli calculation of the 6-state POVM, `F_s⁻¹` (Eq. 25), trace and
   Hilbert–Schmidt losses (**Erratum `e001`**: `Tr[(ρ(s) - ρ(s'))²] = (1/2)‖s - s'‖² = 2 Δ_T²`,
   twice the claimed `(1/4)‖s - s'‖²`), Eqs. (26)–(29) for `Δ_T²` and `(1/2)Tr[(Δρ)²]`,
   squared fidelity `f²` (Eq. 30), exact Hessian `H_s^F` (Eq. 31), exact matrix square root
   `√H_s^F` (Eq. 32), exact trace `tr[G_s^F]` (Eq. 33), and **Erratum `e002`** refuting
   p. 11 line 786 (`f_N ∈ A_3 ⇒ p_{θ_N^{ml}} ∈ A_2`), Eq. (A.35) (`j = 3`), and footnote [44]
   on the paper's own 6-state POVM.
6. **Section 6 — Sec. IV.E Scalar `l = 1` (Eqs. 35–36), Sec. V.D QFI Monotonicity
   (Eqs. 39–41), and Finite-Sample Trial Complexity Inversion**.
-/

namespace QatlibQuantumMeasurement.Papers.ErrorProb10

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

noncomputable section

/-! ## Section 1: Spectral Tools & Lemma 2 — Generalized Rayleigh Quotient (Eqs. A.3–A.9, p. 10) -/

/-- The maximal eigenvalue `σ₁(M)` of a real symmetric `k × k` matrix (`k ≥ 1`), defined via
Mathlib's antitone eigenvalue ordering `hM.eigenvalues₀ 0`. -/
public def maxEig {k : ℕ} (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, by simpa using hk⟩

/-- Every eigenvalue of a real symmetric matrix is bounded above by `maxEig`. -/
public theorem eigenvalues_le_maxEig {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (i : Fin k) :
    hM.eigenvalues i ≤ maxEig hk M hM := by
  unfold maxEig Matrix.IsHermitian.eigenvalues
  exact hM.eigenvalues₀_antitone (Nat.zero_le _)

/-- There exists an index attaining `maxEig`. -/
public theorem exists_eigenvalue_eq_maxEig {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) :
    ∃ i : Fin k, hM.eigenvalues i = maxEig hk M hM := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  refine ⟨e ⟨0, by simpa using hk⟩, ?_⟩
  simp only [Matrix.IsHermitian.eigenvalues, maxEig, e, Equiv.symm_apply_apply]

/-- The real orthogonal eigenvector matrix `U` of a real symmetric matrix `M`. -/
public def orthMat {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    Matrix (Fin k) (Fin k) ℝ :=
  (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)

private lemma dotProduct_mulVec_eq_transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin k → ℝ) :
    x ⬝ᵥ A.mulVec y = (Aᵀ.mulVec x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma mulVec_dotProduct_mulVec {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin k → ℝ) :
    (A.mulVec x) ⬝ᵥ (B.mulVec y) = x ⬝ᵥ (Aᵀ * B).mulVec y := by
  rw [dotProduct_comm, dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma orthMat_mul_transpose {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    orthMat hM * (orthMat hM)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
  simpa [orthMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma orthMat_transpose_mul {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    (orthMat hM)ᵀ * orthMat hM = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  simpa [orthMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma spectral_decomp_real {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    M = orthMat hM * Matrix.diagonal hM.eigenvalues * (orthMat hM)ᵀ := by
  have h := hM.spectral_theorem
  simpa [orthMat, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

/-- Quadratic form expansion of a real symmetric matrix in its eigenbasis. -/
private lemma quadForm_eq_sum_eigenvalues {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (v : Fin k → ℝ) :
    v ⬝ᵥ M.mulVec v = ∑ i : Fin k, hM.eigenvalues i * ((orthMat hM)ᵀ.mulVec v i) ^ 2 := by
  let U := orthMat hM
  let w := Uᵀ.mulVec v
  have h1 : v ⬝ᵥ M.mulVec v = w ⬝ᵥ (Matrix.diagonal hM.eigenvalues).mulVec w := by
    conv_lhs => rw [spectral_decomp_real hM]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq_transpose]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Orthogonal invariance of the squared Euclidean norm `v ⬝ᵥ v`. -/
private lemma dotProduct_orthMat_transpose {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (v : Fin k → ℝ) :
    ((orthMat hM)ᵀ.mulVec v) ⬝ᵥ ((orthMat hM)ᵀ.mulVec v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    orthMat_mul_transpose hM, Matrix.one_mulVec]

/-- **Rayleigh–Ritz Upper Bound**: for any real symmetric matrix `M`,
`v ⬝ᵥ M *ᵥ v ≤ σ₁(M) * (v ⬝ᵥ v)` for every vector `v : Fin k → ℝ`. -/
public theorem quadForm_le_maxEig_mul {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (v : Fin k → ℝ) :
    v ⬝ᵥ M.mulVec v ≤ maxEig hk M hM * (v ⬝ᵥ v) := by
  rw [quadForm_eq_sum_eigenvalues hM v, ← dotProduct_orthMat_transpose hM v]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := eigenvalues_le_maxEig hk hM i
  have hsq : 0 ≤ ((orthMat hM)ᵀ.mulVec v i) ^ 2 := sq_nonneg _
  nlinarith

/-- **Rayleigh–Ritz Attainability**: there exists a unit eigenvector `v` (`v ⬝ᵥ v = 1`)
satisfying `M *ᵥ v = σ₁(M) • v` and `v ⬝ᵥ M *ᵥ v = σ₁(M)`. -/
public theorem exists_unit_eigenvector_maxEig {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) :
    ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M.mulVec v = maxEig hk M hM • v ∧
      v ⬝ᵥ M.mulVec v = maxEig hk M hM := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEig hk hM
  let v : Fin k → ℝ := fun j => (hM.eigenvectorBasis i) j
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hM.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = ∑ j : Fin k, (v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => by simp [v]
    rw [h1, one_pow] at h2
    simp only [dotProduct]
    linarith [show ∑ j : Fin k, v j * v j = ∑ j : Fin k, (v j) ^ 2 by
      refine Finset.sum_congr rfl fun j _ => by ring]
  have hv_eig : M.mulVec v = maxEig hk M hM • v := by
    rw [← hi]
    exact hM.mulVec_eigenvectorBasis i
  refine ⟨v, hv_norm, hv_eig, ?_⟩
  rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]

/-- Positive semidefiniteness implies `maxEig ≥ 0`. -/
public theorem maxEig_nonneg_of_posSemidef {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : 0 ≤ maxEig hk M hM.isHermitian := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEig hk hM.isHermitian
  rw [← hi]
  exact hM.eigenvalues_nonneg i

/-- For a nonzero real PSD matrix, `maxEig > 0`. -/
public theorem maxEig_pos_of_posSemidef_ne_zero {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) : 0 < maxEig hk M hM.isHermitian := by
  rcases eq_or_lt_of_le (maxEig_nonneg_of_posSemidef hk hM) with h0 | hpos
  · exfalso
    apply hne
    have hall : hM.isHermitian.eigenvalues = 0 := by
      funext i
      have hle := eigenvalues_le_maxEig hk hM.isHermitian i
      have hge := hM.eigenvalues_nonneg i
      simp only [Pi.zero_apply]
      linarith
    exact hM.isHermitian.eigenvalues_eq_zero_iff.mp hall
  · exact hpos

/-- Spectral PSD square root `√A` of a real symmetric PSD matrix `A`. -/
public def psdSqrt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) :
    Matrix (Fin k) (Fin k) ℝ :=
  orthMat hA.isHermitian * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
    (orthMat hA.isHermitian)ᵀ

/-- Spectral Moore–Penrose generalized inverse `A⁺` of a real symmetric PSD matrix `A`
(using `0⁻¹ = 0` on the kernel of `A`; coincides with `A⁻¹` when `A` is positive definite). -/
public def mpInv {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) :
    Matrix (Fin k) (Fin k) ℝ :=
  orthMat hA.isHermitian * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) *
    (orthMat hA.isHermitian)ᵀ

/-- Spectral square root `√(A⁺)` of the Moore–Penrose generalized inverse of a real PSD matrix `A`. -/
public def mpInvSqrt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) :
    Matrix (Fin k) (Fin k) ℝ :=
  orthMat hA.isHermitian * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹) *
    (orthMat hA.isHermitian)ᵀ

/-- Orthogonal projector onto the support (range) of a real symmetric PSD matrix `A`. -/
public def suppProj {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) :
    Matrix (Fin k) (Fin k) ℝ :=
  orthMat hA.isHermitian *
    Matrix.diagonal (fun i => if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) *
    (orthMat hA.isHermitian)ᵀ

private lemma orth_diag_isHermitian {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (d : Fin k → ℝ) :
    (orthMat hA * Matrix.diagonal d * (orthMat hA)ᵀ).IsHermitian := by
  change (orthMat hA * Matrix.diagonal d * (orthMat hA)ᵀ)ᴴ = _
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma orth_diag_posSemidef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (orthMat hA * Matrix.diagonal d * (orthMat hA)ᵀ).PosSemidef := by
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  have h := hdiag.mul_mul_conjTranspose_same (orthMat hA)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

private lemma orth_diag_mul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (d₁ d₂ : Fin k → ℝ) :
    (orthMat hA * Matrix.diagonal d₁ * (orthMat hA)ᵀ) *
      (orthMat hA * Matrix.diagonal d₂ * (orthMat hA)ᵀ) =
    orthMat hA * Matrix.diagonal (fun i => d₁ i * d₂ i) * (orthMat hA)ᵀ := by
  calc (orthMat hA * Matrix.diagonal d₁ * (orthMat hA)ᵀ) *
        (orthMat hA * Matrix.diagonal d₂ * (orthMat hA)ᵀ)
      = orthMat hA * Matrix.diagonal d₁ * ((orthMat hA)ᵀ * orthMat hA) *
        Matrix.diagonal d₂ * (orthMat hA)ᵀ := by simp only [Matrix.mul_assoc]
    _ = orthMat hA * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * (orthMat hA)ᵀ := by
        rw [orthMat_transpose_mul hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = orthMat hA * Matrix.diagonal (fun i => d₁ i * d₂ i) * (orthMat hA)ᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

/-- Algebraic identities for `psdSqrt`, `mpInv`, `mpInvSqrt`, and `suppProj`. -/
public theorem spectral_sqrt_mpInv_identities {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) :
    (psdSqrt A hA).PosSemidef ∧
    (mpInv A hA).PosSemidef ∧
    (mpInvSqrt A hA).PosSemidef ∧
    psdSqrt A hA * psdSqrt A hA = A ∧
    mpInvSqrt A hA * mpInvSqrt A hA = mpInv A hA ∧
    psdSqrt A hA * mpInvSqrt A hA = suppProj A hA ∧
    mpInvSqrt A hA * psdSqrt A hA = suppProj A hA ∧
    suppProj A hA * mpInvSqrt A hA = mpInvSqrt A hA ∧
    (suppProj A hA)ᵀ = suppProj A hA := by
  refine ⟨orth_diag_posSemidef hA.isHermitian (fun i => Real.sqrt_nonneg _),
    orth_diag_posSemidef hA.isHermitian (fun i => inv_nonneg.mpr (hA.eigenvalues_nonneg i)),
    orth_diag_posSemidef hA.isHermitian (fun i => Real.sqrt_nonneg _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold psdSqrt
    rw [orth_diag_mul]
    have hfun : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i) *
        Real.sqrt (hA.isHermitian.eigenvalues i)) = hA.isHermitian.eigenvalues := by
      funext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    rw [hfun, ← spectral_decomp_real hA.isHermitian]
  · unfold mpInvSqrt mpInv
    rw [orth_diag_mul]
    have hfun : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹ *
        Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹) = fun i => (hA.isHermitian.eigenvalues i)⁻¹ := by
      funext i; exact Real.mul_self_sqrt (inv_nonneg.mpr (hA.eigenvalues_nonneg i))
    rw [hfun]
  · unfold psdSqrt mpInvSqrt suppProj
    rw [orth_diag_mul]
    have hfun : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i) *
        Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹) =
        fun i => if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1 := by
      funext i
      by_cases h0 : hA.isHermitian.eigenvalues i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [← Real.sqrt_mul (hA.eigenvalues_nonneg i), mul_inv_cancel₀ h0, Real.sqrt_one]
    rw [hfun]
  · unfold psdSqrt mpInvSqrt suppProj
    rw [orth_diag_mul]
    have hfun : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹ *
        Real.sqrt (hA.isHermitian.eigenvalues i)) =
        fun i => if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1 := by
      funext i
      by_cases h0 : hA.isHermitian.eigenvalues i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [← Real.sqrt_mul (inv_nonneg.mpr (hA.eigenvalues_nonneg i)), inv_mul_cancel₀ h0, Real.sqrt_one]
    rw [hfun]
  · unfold suppProj mpInvSqrt
    rw [orth_diag_mul]
    have hfun : (fun i => (if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) *
        Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹) =
        fun i => Real.sqrt (hA.isHermitian.eigenvalues i)⁻¹ := by
      funext i
      by_cases h0 : hA.isHermitian.eigenvalues i = 0 <;> simp [h0]
    rw [hfun]
  · unfold suppProj
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- When `A` is positive definite, `mpInv A hA` is the exact matrix inverse (`A * mpInv A hA = 1`
and `mpInv A hA * A = 1`), and `suppProj A hA = 1`. -/
public theorem mpInv_eq_inv_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    suppProj A hA.posSemidef = 1 ∧
    A * mpInv A hA.posSemidef = 1 ∧
    mpInv A hA.posSemidef * A = 1 := by
  have hpos : ∀ i, hA.isHermitian.eigenvalues i ≠ 0 := fun i => ne_of_gt (hA.eigenvalues_pos i)
  have hsupp : suppProj A hA.posSemidef = 1 := by
    unfold suppProj
    have h1 : (fun i => if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) = fun _ => 1 := by
      funext i; simp [hpos i]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, orthMat_mul_transpose hA.isHermitian]
  have hmul1 : A * mpInv A hA.posSemidef = 1 := by
    conv_lhs => arg 1; rw [spectral_decomp_real hA.isHermitian]
    unfold mpInv
    rw [orth_diag_mul]
    have h1 : (fun i => hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i)⁻¹) = fun _ => 1 := by
      funext i; exact mul_inv_cancel₀ (hpos i)
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, orthMat_mul_transpose hA.isHermitian]
  have hmul2 : mpInv A hA.posSemidef * A = 1 := by
    conv_lhs => arg 2; rw [spectral_decomp_real hA.isHermitian]
    unfold mpInv
    rw [orth_diag_mul]
    have h1 : (fun i => (hA.isHermitian.eigenvalues i)⁻¹ * hA.isHermitian.eigenvalues i) = fun _ => 1 := by
      funext i; exact inv_mul_cancel₀ (hpos i)
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, orthMat_mul_transpose hA.isHermitian]
  exact ⟨hsupp, hmul1, hmul2⟩

/-- Support inclusion `ker A ⊆ ker B` (equivalently `supp A ⊇ supp B` for symmetric PSD `A, B`)
implies `B * suppProj A hA = B` and `suppProj A hA * B = B`. -/
private lemma suppProj_mul_eq_of_ker_subset {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hker : ∀ x : Fin k → ℝ, A.mulVec x = 0 → B.mulVec x = 0) :
    B * suppProj A hA = B ∧ suppProj A hA * B = B := by
  have hmul_vec : ∀ x : Fin k → ℝ, (B * suppProj A hA).mulVec x = B.mulVec x := by
    intro x
    have hdiff_ker : A.mulVec (x - (suppProj A hA).mulVec x) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hAs : A * suppProj A hA = A := by
        conv_lhs => arg 1; rw [spectral_decomp_real hA.isHermitian]
        unfold suppProj
        rw [orth_diag_mul]
        have hf : (fun i => hA.isHermitian.eigenvalues i *
            if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) = hA.isHermitian.eigenvalues := by
          funext i; by_cases h0 : hA.isHermitian.eigenvalues i = 0 <;> simp [h0]
        rw [hf, ← spectral_decomp_real hA.isHermitian]
      rw [hAs, sub_self]
    have hBdiff := hker _ hdiff_ker
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hBdiff
    exact hBdiff.symm
  have hright : B * suppProj A hA = B := by
    ext i j
    have h := congrFun (hmul_vec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  have hleft : suppProj A hA * B = B := by
    have htr := congrArg Matrix.transpose hright
    rw [Matrix.transpose_mul] at htr
    have hBt : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
    have hPt : (suppProj A hA)ᵀ = suppProj A hA := (spectral_sqrt_mpInv_identities hA).2.2.2.2.2.2.2.2
    rw [hBt, hPt] at htr
    exact htr
  exact ⟨hright, hleft⟩

/-- **SVD Spectral Equality (Appendix Eqs. A.6–A.9, p. 10)**:
For every real `k × k` matrix `X`, the largest eigenvalues of `X * Xᵀ` and `Xᵀ * X` coincide:
`σ₁(X * Xᵀ) = σ₁(Xᵀ * X)`. -/
public theorem maxEig_mul_transpose_eq {k : ℕ} (hk : 0 < k) (X : Matrix (Fin k) (Fin k) ℝ) :
    maxEig hk (X * Xᵀ) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self X) =
    maxEig hk (Xᵀ * X) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self X) := by
  have hle : ∀ (Y : Matrix (Fin k) (Fin k) ℝ),
      maxEig hk (Y * Yᵀ) (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_mul_conjTranspose_self Y) ≤
      maxEig hk (Yᵀ * Y) (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self Y) := by
    intro Y
    have h1 : (Y * Yᵀ).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self Y
    have h2 : (Yᵀ * Y).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self Y
    obtain ⟨v, hv_norm, _, hv_val⟩ := exists_unit_eigenvector_maxEig hk h1
    let u := Yᵀ.mulVec v
    have hnorm_u : u ⬝ᵥ u = v ⬝ᵥ (Y * Yᵀ).mulVec v := by
      dsimp only [u]
      rw [dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    rcases eq_or_lt_of_le hu_nn with hzero | hpos
    · have hm0 : maxEig hk (Y * Yᵀ) h1 = 0 := by linarith
      rw [hm0]
      have hpsd2 : (Yᵀ * Y).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self Y
      exact maxEig_nonneg_of_posSemidef hk hpsd2
    · -- Cauchy–Schwarz: `(u ⬝ᵥ u)^2 = (v ⬝ᵥ Y *ᵥ u)^2 ≤ (v ⬝ᵥ v) * ((Y *ᵥ u) ⬝ᵥ (Y *ᵥ u))`
      have hcs : (u ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (Y.mulVec u ⬝ᵥ Y.mulVec u) := by
        have hdot : u ⬝ᵥ u = v ⬝ᵥ Y.mulVec u := by
          dsimp only [u]
          rw [dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, dotProduct_comm]
        rw [hdot]
        -- Standard real Cauchy–Schwarz: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`
        have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Y.mulVec u)
        have h1' : (∑ i : Fin k, v i ^ 2) = v ⬝ᵥ v :=
          Finset.sum_congr rfl fun i _ => sq (v i)
        have h2' : (∑ i : Fin k, (Y.mulVec u i) ^ 2) = Y.mulVec u ⬝ᵥ Y.mulVec u :=
          Finset.sum_congr rfl fun i _ => sq _
        rw [h1', h2'] at hsum
        exact hsum
      have hYu : Y.mulVec u ⬝ᵥ Y.mulVec u = u ⬝ᵥ (Yᵀ * Y).mulVec u := by
        rw [dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      have hquad2 : u ⬝ᵥ (Yᵀ * Y).mulVec u ≤ maxEig hk (Yᵀ * Y) h2 * (u ⬝ᵥ u) :=
        quadForm_le_maxEig_mul hk h2 u
      rw [hv_norm, one_mul, hYu] at hcs
      have hstep : (u ⬝ᵥ u) ^ 2 ≤ maxEig hk (Yᵀ * Y) h2 * (u ⬝ᵥ u) := le_trans hcs hquad2
      nlinarith
  have hA := hle X
  have hB : maxEig hk (Xᵀ * X) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self X) ≤
    maxEig hk (X * Xᵀ) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self X) := by
    convert hle Xᵀ using 2 <;> simp
  exact le_antisymm hA hB

/-- **Lemma 2 (Appendix Eqs. A.3–A.9, p. 10 of arXiv:1009.2164v2)**:
Let `A` and `B` be real symmetric `k × k` positive semidefinite matrices (`k ≥ 1`) with
`supp A ⊇ supp B` (i.e. `ker A ⊆ ker B`) and `B ≠ 0`. Let `G := √B A⁺ √B` and
`G' := √A⁺ B √A⁺` where `A⁺ = mpInv A hA` is the Moore–Penrose generalized inverse. Then:
1. Spectral equality (Eqs. A.6–A.9): `σ₁(√A⁺ B √A⁺) = σ₁(√B A⁺ √B) > 0`;
2. Universal Rayleigh lower bound: for every `a` with `a · B a > 0`,
   `1 / σ₁(√B A⁺ √B) ≤ (a · A a) / (a · B a)` (and globally `a · B a ≤ σ₁(√B A⁺ √B) * (a · A a)`);
3. Exact attainment: there exists a unit vector `aStar` with `aStar · B aStar > 0` and
   `(aStar · A aStar) / (aStar · B aStar) = 1 / σ₁(√B A⁺ √B)`;
4. Infimum identity (Eq. A.3):
   `sInf { (a · A a) / (a · B a) | a · B a > 0 } = 1 / σ₁(√B A⁺ √B)`. -/
public theorem lemma2_generalized_rayleigh_inf {k : ℕ} (hk : 0 < k)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hB_ne : B ≠ 0)
    (hsupp : ∀ x : Fin k → ℝ, A.mulVec x = 0 → B.mulVec x = 0) :
    let G := psdSqrt B hB * mpInv A hA * psdSqrt B hB
    let G' := mpInvSqrt A hA * B * mpInvSqrt A hA
    have hG_psd : G.PosSemidef := by
      have hBt : (psdSqrt B hB)ᵀ = psdSqrt B hB := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hB).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hA).2.1
      have := hMp.mul_mul_conjTranspose_same (psdSqrt B hB)
      simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial, hBt, Matrix.mul_assoc] using this
    have hG'_psd : G'.PosSemidef := by
      have hAt : (mpInvSqrt A hA)ᵀ = mpInvSqrt A hA := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hA).2.2.1.isHermitian.eq
      have := hB.mul_mul_conjTranspose_same (mpInvSqrt A hA)
      simpa [G', Matrix.conjTranspose_eq_transpose_of_trivial, hAt, Matrix.mul_assoc] using this
    maxEig hk G' hG'_psd.isHermitian = maxEig hk G hG_psd.isHermitian ∧
    0 < maxEig hk G hG_psd.isHermitian ∧
    (∀ a : Fin k → ℝ, a ⬝ᵥ B.mulVec a ≤ maxEig hk G hG_psd.isHermitian * (a ⬝ᵥ A.mulVec a)) ∧
    (∀ a : Fin k → ℝ, 0 < a ⬝ᵥ B.mulVec a →
      1 / maxEig hk G hG_psd.isHermitian ≤ (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a)) ∧
    (∃ a : Fin k → ℝ, a ⬝ᵥ a = 1 ∧ 0 < a ⬝ᵥ B.mulVec a ∧
      (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a) = 1 / maxEig hk G hG_psd.isHermitian) ∧
    sInf { r : ℝ | ∃ a : Fin k → ℝ, 0 < a ⬝ᵥ B.mulVec a ∧
      r = (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a) } = 1 / maxEig hk G hG_psd.isHermitian := by
  intro G G' hG_psd hG'_psd
  have hAid := spectral_sqrt_mpInv_identities hA
  have hBid := spectral_sqrt_mpInv_identities hB
  have hBP := suppProj_mul_eq_of_ker_subset hA hB.isHermitian hsupp
  let X : Matrix (Fin k) (Fin k) ℝ := mpInvSqrt A hA * psdSqrt B hB
  have hAt : (mpInvSqrt A hA)ᵀ = mpInvSqrt A hA := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAid.2.2.1.isHermitian.eq
  have hAsqrt_t : (psdSqrt A hA)ᵀ = psdSqrt A hA := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAid.1.isHermitian.eq
  have hBt : (psdSqrt B hB)ᵀ = psdSqrt B hB := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBid.1.isHermitian.eq
  have hXXt : X * Xᵀ = G' := by
    dsimp only [X, G']
    rw [Matrix.transpose_mul, hAt, hBt, Matrix.mul_assoc, ← Matrix.mul_assoc (psdSqrt B hB),
      hBid.2.2.2.1, Matrix.mul_assoc]
  have hXtX : Xᵀ * X = G := by
    dsimp only [X, G]
    rw [Matrix.transpose_mul, hAt, hBt, Matrix.mul_assoc, ← Matrix.mul_assoc (mpInvSqrt A hA),
      hAid.2.2.2.2.1, Matrix.mul_assoc]
  -- 1. Spectral equality `σ₁(G') = σ₁(G)` via `X = √A⁺ √B`:
  have hspec_eq : maxEig hk G' hG'_psd.isHermitian = maxEig hk G hG_psd.isHermitian := by
    have hsvd := maxEig_mul_transpose_eq hk X
    convert hsvd using 1
    · congr 1; exact hXXt.symm
    · congr 1; exact hXtX.symm
  -- 2. `G' ≠ 0`, hence `σ₁(G) > 0`:
  have hG'_ne : G' ≠ 0 := by
    intro h0
    have hB0 : B = 0 := by
      calc B = suppProj A hA * B * suppProj A hA := by rw [hBP.2, hBP.1]
        _ = (psdSqrt A hA * mpInvSqrt A hA) * B * (mpInvSqrt A hA * psdSqrt A hA) := by
            rw [hAid.2.2.2.2.2.1, hAid.2.2.2.2.2.2.1]
        _ = psdSqrt A hA * G' * psdSqrt A hA := by dsimp only [G']; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact hB_ne hB0
  have hσ_pos : 0 < maxEig hk G hG_psd.isHermitian := by
    rw [← hspec_eq]
    exact maxEig_pos_of_posSemidef_ne_zero hk hG'_psd hG'_ne
  -- 3. Global quadratic inequality `a·Ba ≤ σ₁(G) (a·Aa)`:
  have hquad : ∀ a : Fin k → ℝ,
      a ⬝ᵥ B.mulVec a ≤ maxEig hk G hG_psd.isHermitian * (a ⬝ᵥ A.mulVec a) := by
    intro a
    let b := (psdSqrt A hA).mulVec a
    have hbb : b ⬝ᵥ b = a ⬝ᵥ A.mulVec a := by
      dsimp only [b]
      rw [dotProduct_mulVec_eq_transpose, hAsqrt_t, Matrix.mulVec_mulVec, hAid.2.2.2.1, dotProduct_comm]
    have haBa : a ⬝ᵥ B.mulVec a = b ⬝ᵥ G'.mulVec b := by
      symm
      dsimp only [b, G']
      rw [mulVec_dotProduct_mulVec, hAsqrt_t, Matrix.mulVec_mulVec]
      have hmat : psdSqrt A hA * (mpInvSqrt A hA * B * mpInvSqrt A hA) * psdSqrt A hA = B := by
        calc psdSqrt A hA * (mpInvSqrt A hA * B * mpInvSqrt A hA) * psdSqrt A hA
            = (psdSqrt A hA * mpInvSqrt A hA) * B * (mpInvSqrt A hA * psdSqrt A hA) := by
                simp only [Matrix.mul_assoc]
          _ = suppProj A hA * B * suppProj A hA := by rw [hAid.2.2.2.2.2.1, hAid.2.2.2.2.2.2.1]
          _ = B := by rw [hBP.2, hBP.1]
      rw [hmat]
    rw [haBa, ← hbb, ← hspec_eq]
    exact quadForm_le_maxEig_mul hk hG'_psd.isHermitian b
  -- 4. Quotient lower bound:
  have hquot : ∀ a : Fin k → ℝ, 0 < a ⬝ᵥ B.mulVec a →
      1 / maxEig hk G hG_psd.isHermitian ≤ (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a) := by
    intro a haB
    rw [div_le_div_iff₀ hσ_pos haB, one_mul]
    linarith [hquad a]
  -- 5. Exact attainment at unit vector `aStar = (√A⁺ b*) / ‖√A⁺ b*‖`:
  have hattain : ∃ a : Fin k → ℝ, a ⬝ᵥ a = 1 ∧ 0 < a ⬝ᵥ B.mulVec a ∧
      (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a) = 1 / maxEig hk G hG_psd.isHermitian := by
    obtain ⟨b, hb_norm, hb_eig, hb_val⟩ := exists_unit_eigenvector_maxEig hk hG'_psd.isHermitian
    let a0 := (mpInvSqrt A hA).mulVec b
    -- Since `G' b = σ₁ b` with `σ₁ > 0` and `P_supp √A⁺ = √A⁺`, we have `P_supp b = b`:
    have hPb : (suppProj A hA).mulVec b = b := by
      have h1 : (suppProj A hA).mulVec (G'.mulVec b) = G'.mulVec b := by
        rw [Matrix.mulVec_mulVec]
        dsimp only [G']
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAid.2.2.2.2.2.2.2.1]
      rw [hb_eig, Matrix.mulVec_smul] at h1
      have hσ'_ne : maxEig hk G' hG'_psd.isHermitian ≠ 0 := by rw [hspec_eq]; exact ne_of_gt hσ_pos
      exact smul_right_injective (Fin k → ℝ) hσ'_ne h1
    have hAa0 : (psdSqrt A hA).mulVec a0 = b := by
      dsimp only [a0]
      rw [Matrix.mulVec_mulVec, hAid.2.2.2.2.2.1, hPb]
    have ha0Aa0 : a0 ⬝ᵥ A.mulVec a0 = 1 := by
      calc a0 ⬝ᵥ A.mulVec a0 = a0 ⬝ᵥ (psdSqrt A hA * psdSqrt A hA).mulVec a0 := by rw [hAid.2.2.2.1]
        _ = ((psdSqrt A hA).mulVec a0) ⬝ᵥ ((psdSqrt A hA).mulVec a0) := by
            rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, hAsqrt_t]
        _ = b ⬝ᵥ b := by rw [hAa0]
        _ = 1 := hb_norm
    have ha0Ba0 : a0 ⬝ᵥ B.mulVec a0 = maxEig hk G hG_psd.isHermitian := by
      dsimp only [a0]
      rw [dotProduct_comm, dotProduct_mulVec_eq_transpose, hAt, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, dotProduct_comm]
      change b ⬝ᵥ G'.mulVec b = maxEig hk G hG_psd.isHermitian
      rw [hb_val, hspec_eq]
    have ha0_norm_pos : 0 < a0 ⬝ᵥ a0 := by
      have hnn : 0 ≤ a0 ⬝ᵥ a0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (a0 i)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have ha0_zero : a0 = 0 := by
          funext i
          have hsq0 : a0 i * a0 i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a0 j))).mp h0.symm i
              (Finset.mem_univ i)
          exact mul_self_eq_zero.mp hsq0
        rw [ha0_zero, Matrix.mulVec_zero, dotProduct_zero] at ha0Aa0
        norm_num at ha0Aa0
      · exact hpos
    let c := (Real.sqrt (a0 ⬝ᵥ a0))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr ha0_norm_pos)
    have hc_sq : c * c = (a0 ⬝ᵥ a0)⁻¹ := by
      dsimp only [c]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt ha0_norm_pos)]
    let a := c • a0
    refine ⟨a, ?_, ?_, ?_⟩
    · dsimp only [a]
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc_sq,
        inv_mul_cancel₀ (ne_of_gt ha0_norm_pos)]
    · dsimp only [a]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ha0Ba0]
      exact mul_pos hc_pos (mul_pos hc_pos hσ_pos)
    · dsimp only [a]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ha0Aa0, ha0Ba0]
      have hcc_ne : c * c ≠ 0 := mul_ne_zero (ne_of_gt hc_pos) (ne_of_gt hc_pos)
      have hσ_ne : maxEig hk G hG_psd.isHermitian ≠ 0 := ne_of_gt hσ_pos
      field_simp [hcc_ne, hσ_ne]
  -- 6. Infimum identity:
  have hinf : sInf { r : ℝ | ∃ a : Fin k → ℝ, 0 < a ⬝ᵥ B.mulVec a ∧
      r = (a ⬝ᵥ A.mulVec a) / (a ⬝ᵥ B.mulVec a) } = 1 / maxEig hk G hG_psd.isHermitian := by
    obtain ⟨aStar, _, haStarB, haStareq⟩ := hattain
    apply le_antisymm
    · refine csInf_le ⟨1 / maxEig hk G hG_psd.isHermitian, ?_⟩ ⟨aStar, haStarB, haStareq.symm⟩
      rintro r ⟨a, haB, rfl⟩
      exact hquot a haB
    · refine le_csInf ⟨(aStar ⬝ᵥ A.mulVec aStar) / (aStar ⬝ᵥ B.mulVec aStar), ⟨aStar, haStarB, rfl⟩⟩ ?_
      rintro r ⟨a, haB, rfl⟩
      exact hquot a haB
  exact ⟨hspec_eq, hσ_pos, hquad, hquot, hattain, hinf⟩

/-! ## Section 2: Lemma 3 — Asymptotic Second-Order KL Rate Limit (Eqs. A.10–A.15, p. 10) -/

/-- Squared Euclidean norm `v ⬝ᵥ v` on `Fin k → ℝ`. -/
public def sqNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := v ⬝ᵥ v

private lemma sqNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Minimum eigenvalue lower bound for a positive definite matrix `F`:
there exists `c > 0` such that `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ F *ᵥ v` for all `v`. -/
public theorem exists_pos_lower_quadForm_of_posDef {k : ℕ} (hk : 0 < k)
    {F : Matrix (Fin k) (Fin k) ℝ} (hF : F.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin k → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ F.mulVec v := by
  let c := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    hF.isHermitian.eigenvalues
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hF.eigenvalues_pos i
  refine ⟨c, hc_pos, fun v => ?_⟩
  rw [quadForm_eq_sum_eigenvalues hF.isHermitian v, ← dotProduct_orthMat_transpose hF.isHermitian v]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : c ≤ hF.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
  have hsq : 0 ≤ ((orthMat hF.isHermitian)ᵀ.mulVec v i) ^ 2 := sq_nonneg _
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (Appendix Eqs. A.10–A.15, p. 10 of arXiv:1009.2164v2)**:
Given an interior parameter `θ₀` (with Euclidean ball `{θ | sqNorm (θ - θ₀) < r₀²} ⊆ Θ`),
a positive definite Fisher matrix `F` (`F.PosDef`), a nonzero symmetric PSD loss Hessian `H`
(`H.PosSemidef`, `H ≠ 0`), and functions `K_fn` and `Δ` satisfying the local second-order
expansions
* `|K_fn θ - (1/2) (θ - θ₀)ᵀ F (θ - θ₀)| ≤ C_K * (sqNorm (θ - θ₀))^(3/2)` and
* `|Δ θ θ₀ - (1/2) (θ - θ₀)ᵀ H (θ - θ₀)| ≤ C_Δ * (sqNorm (θ - θ₀))^(3/2)`
on the ball of radius `r₀`, together with strict positivity of `K_fn` outside every ball
around `θ₀` (from compactness + identifiability), the rescaled rate satisfies the exact
`ε → 0⁺` limit (both `liminf` and `limsup`):
`(1 / ε²) * inf_{θ ∈ Θ, Δ(θ, θ₀) > ε²} K_fn(θ) → 1 / σ₁(√H F⁻¹ √H)`. -/
public theorem lemma3_asymptotic_rate_limit {k : ℕ} (hk : 0 < k)
    (Θ : Set (Fin k → ℝ)) (θ₀ : Fin k → ℝ)
    (K_fn : (Fin k → ℝ) → ℝ) (Δ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    {F H : Matrix (Fin k) (Fin k) ℝ}
    (hF : F.PosDef) (hH : H.PosSemidef) (hH_ne : H ≠ 0)
    (r₀ C_K C_Δ : ℝ) (hr₀ : 0 < r₀) (hCK : 0 ≤ C_K) (hCΔ : 0 ≤ C_Δ)
    (hball : ∀ θ : Fin k → ℝ, sqNorm (θ - θ₀) < r₀ ^ 2 → θ ∈ Θ)
    (hK_nn : ∀ θ ∈ Θ, 0 ≤ K_fn θ)
    (hK_exp : ∀ θ : Fin k → ℝ, sqNorm (θ - θ₀) < r₀ ^ 2 →
      |K_fn θ - (1 / 2) * ((θ - θ₀) ⬝ᵥ F.mulVec (θ - θ₀))| ≤
        C_K * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3)
    (hΔ_exp : ∀ θ : Fin k → ℝ, sqNorm (θ - θ₀) < r₀ ^ 2 →
      |Δ θ θ₀ - (1 / 2) * ((θ - θ₀) ⬝ᵥ H.mulVec (θ - θ₀))| ≤
        C_Δ * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3)
    (hfar : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ Θ, r ^ 2 ≤ sqNorm (θ - θ₀) → η ≤ K_fn θ) :
    let G := psdSqrt H hH * mpInv F hF.posSemidef * psdSqrt H hH
    have hG_psd : G.PosSemidef := by
      have hHt : (psdSqrt H hH)ᵀ = psdSqrt H hH := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hH).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hF.posSemidef).2.1
      simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial, hHt, Matrix.mul_assoc] using
        hMp.mul_mul_conjTranspose_same (psdSqrt H hH)
    Tendsto (fun ε : ℝ => (1 / ε ^ 2) * sInf { r : ℝ | ∃ θ ∈ Θ, ε ^ 2 < Δ θ θ₀ ∧ r = K_fn θ })
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / maxEig hk G hG_psd.isHermitian)) := by
  intro G hG_psd
  have hF_ker : ∀ x : Fin k → ℝ, F.mulVec x = 0 → H.mulVec x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, Matrix.mulVec_zero]
    · have hpos : 0 < x ⬝ᵥ F.mulVec x := by
        simpa [Matrix.star_eq_conjTranspose] using hF.dotProduct_mulVec_pos hx0
      rw [hx, dotProduct_zero] at hpos
      linarith
  have hL2 := lemma2_generalized_rayleigh_inf hk hF.posSemidef hH hH_ne hF_ker
  let lam := maxEig hk G hG_psd.isHermitian
  have hlam_pos : 0 < lam := hL2.2.1
  have hquad : ∀ a : Fin k → ℝ, a ⬝ᵥ H.mulVec a ≤ lam * (a ⬝ᵥ F.mulVec a) := hL2.2.2.1
  obtain ⟨aStar, haStar_norm, haStarH_pos, haStareq⟩ := hL2.2.2.2.2.1
  obtain ⟨cF, hcF_pos, hcF⟩ := exists_pos_lower_quadForm_of_posDef hk hF
  have haStarF_pos : 0 < aStar ⬝ᵥ F.mulVec aStar := by
    have h := hcF aStar
    rw [haStar_norm, mul_one] at h
    linarith
  -- Metric characterization of `Tendsto` at `nhdsWithin 0 (Ioi 0)`:
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Choose `γ ∈ (0, 1/2)` small enough so that both upper and lower perturbations lie within `δ` of `1 / lam`:
  let R := 1 / lam
  have hR_pos : 0 < R := one_div_pos.mpr hlam_pos
  -- Upper perturbation: choose `t_up > 1` close to 1 with `(1 + t_err) * R < R + δ`.
  -- Lower perturbation: choose `γ ∈ (0, 1/2)` with `(1 - γ) / (lam + 2 * γ) > R - δ`.
  -- Let's unify with a small positive parameter `α ∈ (0, 1/4)`:
  let α : ℝ := min (1 / 4) (min (δ * lam ^ 2 / (8 * (1 + lam))) (δ / (12 * R)))
  have hα_pos : 0 < α := by
    dsimp only [α]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · positivity
    · positivity
  have hα_lt_half : α ≤ 1 / 4 := min_le_left _ _
  have hα_low : α ≤ δ * lam ^ 2 / (8 * (1 + lam)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hα_up : α ≤ δ / (12 * R) := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Radius `r1 ∈ (0, r₀)` controlling both `C_K` and `C_Δ` remainders relative to `cF`:
  let M_C : ℝ := C_K + C_Δ + 1
  have hMC_pos : 0 < M_C := by dsimp only [M_C]; positivity
  let r1 : ℝ := min (r₀ / 2) (α * cF / (2 * M_C))
  have hr1_pos : 0 < r1 := lt_min (by linarith) (by positivity)
  have hr1_lt_r0 : r1 < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1_rem : M_C * r1 ≤ α * cF / 2 := by
    have h1 : r1 ≤ α * cF / (2 * M_C) := min_le_right _ _
    have h2 : M_C * r1 ≤ M_C * (α * cF / (2 * M_C)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hMC_pos)
    have h3 : M_C * (α * cF / (2 * M_C)) = α * cF / 2 := by field_simp [ne_of_gt hMC_pos]
    linarith
  -- Far-away lower bound from `hfar`:
  obtain ⟨η_far, hη_far_pos, hη_far⟩ := hfar r1 hr1_pos
  -- Choose `ε_max > 0` small enough for BOTH upper witness (inside `r1`) and lower far-away cutoff:
  let h_star := aStar ⬝ᵥ H.mulVec aStar
  have hh_star_pos : 0 < h_star := haStarH_pos
  let f_star := aStar ⬝ᵥ F.mulVec aStar
  have hf_star_pos : 0 < f_star := haStarF_pos
  have hf_div_h : f_star / h_star = R := haStareq
  -- Witness scaling `t(ε) = (1 + α) * √(2 / h_star) * ε`:
  let s_up : ℝ := (1 + α) * Real.sqrt (2 / h_star)
  have hs_up_pos : 0 < s_up := mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos (by norm_num) hh_star_pos))
  -- Need:
  -- (a) `s_up * ε < r1`
  -- (b) `C_Δ * (s_up)^3 * ε < (1/2) * (2 * α + α^2)`  so `Δ(θ_up, θ₀) > ε²`
  -- (c) `C_K * (s_up)^3 * ε < α * R`  so `K_fn(θ_up) / ε² < R + δ`
  -- (d) `ε² ≤ η_far / R`  so far-away points have `K_fn θ / ε² ≥ R`
  let ε₁ := r1 / (2 * s_up)
  let ε₂ := α / (2 * (C_Δ + 1) * s_up ^ 3)
  let ε₃ := α * R / (2 * (C_K + 1) * s_up ^ 3)
  let ε₄ := Real.sqrt (η_far / (R + 1))
  let ε_max := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε_max_pos : 0 < ε_max := by
    dsimp only [ε_max, ε₁, ε₂, ε₃, ε₄]
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity
  refine ⟨ε_max, hε_max_pos, fun ε hε_pos hε_dist => ?_⟩
  have hε_gt0 : 0 < ε := hε_pos
  have hε_lt : ε < ε_max := by
    have h1 : |ε - 0| < ε_max := by simpa [Real.dist_eq] using hε_dist
    rw [sub_zero, abs_of_pos hε_gt0] at h1
    exact h1
  have hε_le1 : ε < ε₁ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le2 : ε < ε₂ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le3 : ε < ε₃ := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le4 : ε < ε₄ := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  let S_ε : Set ℝ := { r : ℝ | ∃ θ ∈ Θ, ε ^ 2 < Δ θ θ₀ ∧ r = K_fn θ }
  -- Step A: Construct the upper witness `θ_up = θ₀ + (s_up * ε) • aStar` showing `S_ε` is nonempty
  -- and `(1 / ε^2) * sInf S_ε < R + δ`:
  let t := s_up * ε
  have ht_pos : 0 < t := mul_pos hs_up_pos hε_gt0
  have ht_lt_r1 : t < r1 := by
    dsimp only [t, ε₁] at hε_le1 ⊢
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * s_up)).mp hε_le1
    linarith
  have ht_lt_r0 : t < r₀ := lt_trans ht_lt_r1 hr1_lt_r0
  let θ_up : Fin k → ℝ := θ₀ + t • aStar
  have hdiff_up : θ_up - θ₀ = t • aStar := by ext j; simp [θ_up]
  have hsq_up : sqNorm (θ_up - θ₀) = t ^ 2 := by
    rw [hdiff_up]; unfold sqNorm
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, haStar_norm]; ring
  have hsqrt_up : Real.sqrt (sqNorm (θ_up - θ₀)) = t := by
    rw [hsq_up, Real.sqrt_sq (le_of_lt ht_pos)]
  have hsq_lt_r0 : sqNorm (θ_up - θ₀) < r₀ ^ 2 := by
    rw [hsq_up]; exact sq_lt_sq' (by linarith) ht_lt_r0
  have hθ_up_mem : θ_up ∈ Θ := hball θ_up hsq_lt_r0
  have hΔ_quad : (1 / 2) * ((θ_up - θ₀) ⬝ᵥ H.mulVec (θ_up - θ₀)) = (1 + α) ^ 2 * ε ^ 2 := by
    rw [hdiff_up, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    change (1 / 2) * (t * (t * h_star)) = (1 + α) ^ 2 * ε ^ 2
    have hsq_s : s_up ^ 2 = (1 + α) ^ 2 * (2 / h_star) := by
      dsimp only [s_up]; rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hh_star_pos))]
    have ht_sq : t ^ 2 = s_up ^ 2 * ε ^ 2 := by dsimp only [t]; ring
    have hh_ne : h_star ≠ 0 := ne_of_gt hh_star_pos
    calc (1 / 2) * (t * (t * h_star)) = (1 / 2) * t ^ 2 * h_star := by ring
      _ = (1 / 2) * ((1 + α) ^ 2 * (2 / h_star) * ε ^ 2) * h_star := by rw [ht_sq, hsq_s]
      _ = (1 + α) ^ 2 * ε ^ 2 := by field_simp [hh_ne]
  have hΔ_up_gt : ε ^ 2 < Δ θ_up θ₀ := by
    have hrem := hΔ_exp θ_up hsq_lt_r0
    rw [hsqrt_up, hΔ_quad] at hrem
    have h1 := (abs_le.mp hrem).1
    have hCΔ_t : C_Δ * t ^ 3 ≤ (C_Δ + 1) * s_up ^ 3 * ε ^ 3 := by
      have : t ^ 3 = s_up ^ 3 * ε ^ 3 := by dsimp only [t]; ring
      rw [this]
      nlinarith [pow_nonneg (le_of_lt hs_up_pos) 3, pow_nonneg (le_of_lt hε_gt0) 3]
    have h2 : (C_Δ + 1) * s_up ^ 3 * ε < α / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C_Δ + 1) * s_up ^ 3)).mp hε_le2
      linarith
    have h3 : C_Δ * t ^ 3 < (α / 2) * ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_gt0
      have h2' := mul_lt_mul_of_pos_right h2 hε2
      have hrew : (C_Δ + 1) * s_up ^ 3 * ε * ε ^ 2 = (C_Δ + 1) * s_up ^ 3 * ε ^ 3 := by ring
      linarith only [hCΔ_t, h2', hrew]
    have hα_mul : (1 + α) ^ 2 * ε ^ 2 - (α / 2) * ε ^ 2 = ε ^ 2 + (3 * α / 2 + α ^ 2) * ε ^ 2 := by ring
    have hpos_extra : 0 < (3 * α / 2 + α ^ 2) * ε ^ 2 :=
      mul_pos (by linarith only [hα_pos, sq_pos_of_pos hα_pos]) (sq_pos_of_pos hε_gt0)
    linarith only [h1, h3, hα_mul, hpos_extra]
  have hK_quad : (1 / 2) * ((θ_up - θ₀) ⬝ᵥ F.mulVec (θ_up - θ₀)) = (1 + α) ^ 2 * R * ε ^ 2 := by
    rw [hdiff_up, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    change (1 / 2) * (t * (t * f_star)) = (1 + α) ^ 2 * R * ε ^ 2
    have hsq_s : s_up ^ 2 = (1 + α) ^ 2 * (2 / h_star) := by
      dsimp only [s_up]; rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hh_star_pos))]
    have ht_sq : t ^ 2 = s_up ^ 2 * ε ^ 2 := by dsimp only [t]; ring
    have hh_ne : h_star ≠ 0 := ne_of_gt hh_star_pos
    calc (1 / 2) * (t * (t * f_star)) = (1 / 2) * t ^ 2 * f_star := by ring
      _ = (1 / 2) * ((1 + α) ^ 2 * (2 / h_star) * ε ^ 2) * f_star := by rw [ht_sq, hsq_s]
      _ = (1 + α) ^ 2 * (f_star / h_star) * ε ^ 2 := by field_simp [hh_ne]
      _ = (1 + α) ^ 2 * R * ε ^ 2 := by rw [hf_div_h]
  have hK_up_lt : K_fn θ_up < (R + δ) * ε ^ 2 := by
    have hrem := hK_exp θ_up hsq_lt_r0
    rw [hsqrt_up, hK_quad] at hrem
    have h1 := (abs_le.mp hrem).2
    have hCK_t : C_K * t ^ 3 ≤ (C_K + 1) * s_up ^ 3 * ε ^ 3 := by
      have ht3 : t ^ 3 = s_up ^ 3 * ε ^ 3 := by dsimp only [t]; ring
      rw [ht3]
      have hfac := mul_le_mul_of_nonneg_right (by linarith only : C_K ≤ C_K + 1)
        (mul_nonneg (pow_nonneg (le_of_lt hs_up_pos) 3) (pow_nonneg (le_of_lt hε_gt0) 3))
      linarith only [hfac]
    have h2 : (C_K + 1) * s_up ^ 3 * ε < α * R / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C_K + 1) * s_up ^ 3)).mp hε_le3
      linarith only [h]
    have h3 : C_K * t ^ 3 < (α * R / 2) * ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_gt0
      have h2' := mul_lt_mul_of_pos_right h2 hε2
      have hrew : (C_K + 1) * s_up ^ 3 * ε * ε ^ 2 = (C_K + 1) * s_up ^ 3 * ε ^ 3 := by ring
      linarith only [hCK_t, h2', hrew]
    have h4 : (1 + α) ^ 2 * R + α * R / 2 < R + δ := by
      have hα_prod : α * R ≤ δ / 12 := by
        have h := (le_div_iff₀ (by positivity : 0 < 12 * R)).mp hα_up
        linarith only [h]
      have hα2 : α ^ 2 ≤ α := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hα_lt_half] : α ≤ 1) (le_of_lt hα_pos)
        linarith only [this, sq α]
      have hα2R : α ^ 2 * R ≤ α * R := mul_le_mul_of_nonneg_right hα2 (le_of_lt hR_pos)
      have hexp : (1 + α) ^ 2 * R + α * R / 2 = R + (5 / 2 : ℝ) * (α * R) + α ^ 2 * R := by ring
      linarith only [hexp, hα_prod, hα2R, hδ]
    have h4' := mul_lt_mul_of_pos_right h4 (sq_pos_of_pos hε_gt0)
    linarith only [h1, h3, h4']
  have hS_ne : S_ε.Nonempty := ⟨K_fn θ_up, θ_up, hθ_up_mem, hΔ_up_gt, rfl⟩
  have hS_bdd : BddBelow S_ε := ⟨0, by rintro r ⟨θ, hθ, _, rfl⟩; exact hK_nn θ hθ⟩
  have hupper : (1 / ε ^ 2) * sInf S_ε < R + δ := by
    have hle : sInf S_ε ≤ K_fn θ_up := csInf_le hS_bdd ⟨θ_up, hθ_up_mem, hΔ_up_gt, rfl⟩
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_gt0
    rw [one_div, inv_mul_lt_iff₀ hε2]
    linarith
  -- Step B: Universal lower bound `R - δ < (1 / ε^2) * sInf S_ε`:
  have hlower_pt : ∀ θ ∈ Θ, ε ^ 2 < Δ θ θ₀ → (R - δ / 2) * ε ^ 2 ≤ K_fn θ := by
    intro θ hθ hΔθ
    by_cases hnear : sqNorm (θ - θ₀) < r1 ^ 2
    · have hlt_r0 : sqNorm (θ - θ₀) < r₀ ^ 2 :=
        lt_trans hnear (sq_lt_sq' (by linarith) hr1_lt_r0)
      have hsqrt_lt : Real.sqrt (sqNorm (θ - θ₀)) < r1 := by
        rw [← Real.sqrt_sq (le_of_lt hr1_pos)]
        exact Real.sqrt_lt_sqrt (sqNorm_nonneg _) hnear
      have hcub : (Real.sqrt (sqNorm (θ - θ₀))) ^ 3 ≤ r1 * sqNorm (θ - θ₀) := by
        have hsq_eq : (Real.sqrt (sqNorm (θ - θ₀))) ^ 2 = sqNorm (θ - θ₀) :=
          Real.sq_sqrt (sqNorm_nonneg _)
        calc (Real.sqrt (sqNorm (θ - θ₀))) ^ 3
            = Real.sqrt (sqNorm (θ - θ₀)) * (Real.sqrt (sqNorm (θ - θ₀))) ^ 2 := by ring
          _ = Real.sqrt (sqNorm (θ - θ₀)) * sqNorm (θ - θ₀) := by rw [hsq_eq]
          _ ≤ r1 * sqNorm (θ - θ₀) :=
              mul_le_mul_of_nonneg_right (le_of_lt hsqrt_lt) (sqNorm_nonneg _)
      let qF := (θ - θ₀) ⬝ᵥ F.mulVec (θ - θ₀)
      let qH := (θ - θ₀) ⬝ᵥ H.mulVec (θ - θ₀)
      have hqF_ge : cF * sqNorm (θ - θ₀) ≤ qF := hcF (θ - θ₀)
      have hqF_nn : 0 ≤ qF := le_trans (mul_nonneg (le_of_lt hcF_pos) (sqNorm_nonneg _)) hqF_ge
      have hCK_rem : C_K * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3 ≤ (α / 2) * qF := by
        have h1 : C_K * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3 ≤ C_K * (r1 * sqNorm (θ - θ₀)) :=
          mul_le_mul_of_nonneg_left hcub hCK
        have h2 : C_K * r1 ≤ M_C * r1 :=
          mul_le_mul_of_nonneg_right (by dsimp only [M_C]; linarith only [hCΔ]) (le_of_lt hr1_pos)
        have h3 : (C_K * r1) * sqNorm (θ - θ₀) ≤ (α * cF / 2) * sqNorm (θ - θ₀) :=
          mul_le_mul_of_nonneg_right (le_trans h2 hr1_rem) (sqNorm_nonneg _)
        have h4 : (α * cF / 2) * sqNorm (θ - θ₀) ≤ (α / 2) * qF := by
          have hm := mul_le_mul_of_nonneg_left hqF_ge (by linarith only [hα_pos] : 0 ≤ α / 2)
          linarith only [hm]
        linarith only [h1, h3, h4]
      have hCΔ_rem : C_Δ * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3 ≤ (α / 2) * qF := by
        have h1 : C_Δ * (Real.sqrt (sqNorm (θ - θ₀))) ^ 3 ≤ C_Δ * (r1 * sqNorm (θ - θ₀)) :=
          mul_le_mul_of_nonneg_left hcub hCΔ
        have h2 : C_Δ * r1 ≤ M_C * r1 :=
          mul_le_mul_of_nonneg_right (by dsimp only [M_C]; linarith only [hCK]) (le_of_lt hr1_pos)
        have h3 : (C_Δ * r1) * sqNorm (θ - θ₀) ≤ (α * cF / 2) * sqNorm (θ - θ₀) :=
          mul_le_mul_of_nonneg_right (le_trans h2 hr1_rem) (sqNorm_nonneg _)
        have h4 : (α * cF / 2) * sqNorm (θ - θ₀) ≤ (α / 2) * qF := by
          have hm := mul_le_mul_of_nonneg_left hqF_ge (by linarith only [hα_pos] : 0 ≤ α / 2)
          linarith only [hm]
        linarith only [h1, h3, h4]
      have hK_ge : ((1 - α) / 2) * qF ≤ K_fn θ := by
        have h1 := (abs_le.mp (hK_exp θ hlt_r0)).1
        linarith
      have hΔ_le : Δ θ θ₀ ≤ ((lam + α) / 2) * qF := by
        have h1 := (abs_le.mp (hΔ_exp θ hlt_r0)).2
        have h2 : qH ≤ lam * qF := hquad (θ - θ₀)
        linarith
      have hK_div : ((1 - α) / (lam + α)) * ε ^ 2 ≤ K_fn θ := by
        have hden : 0 < lam + α := by linarith only [hlam_pos, hα_pos]
        have hqF_bound : (2 / (lam + α)) * ε ^ 2 ≤ qF := by
          rw [mul_comm, mul_div_assoc', div_le_iff₀ hden]
          linarith only [hΔθ, hΔ_le]
        have h1 : ((1 - α) / 2) * ((2 / (lam + α)) * ε ^ 2) ≤ ((1 - α) / 2) * qF :=
          mul_le_mul_of_nonneg_left hqF_bound (by linarith only [hα_lt_half])
        have h2 : ((1 - α) / 2) * ((2 / (lam + α)) * ε ^ 2) = ((1 - α) / (lam + α)) * ε ^ 2 := by
          field_simp [ne_of_gt hden]
        linarith only [h1, h2, hK_ge]
      have hratio : R - δ / 2 ≤ (1 - α) / (lam + α) := by
        have hden : 0 < lam + α := by linarith only [hlam_pos, hα_pos]
        rw [le_div_iff₀ hden]
        -- Need `(1/lam - δ/2)(lam + α) ≤ 1 - α`, i.e. `α(1 + 1/lam) ≤ (δ/2)(lam + α)`:
        have hmul := (le_div_iff₀ (by positivity : 0 < 8 * (1 + lam))).mp hα_low
        have h1 : (1 / lam) * (lam + α) = 1 + α / lam := by field_simp [ne_of_gt hlam_pos]
        have h2 : α * (1 + lam) ≤ δ * lam ^ 2 / 8 := by linarith only [hmul]
        have h3 : α / lam + α = α * (1 + lam) / lam := by field_simp [ne_of_gt hlam_pos]
        have h4 : α * (1 + lam) / lam ≤ δ * lam / 8 := by
          rw [div_le_iff₀ hlam_pos]
          linarith only [h2, show δ * lam / 8 * lam = δ * lam ^ 2 / 8 by ring]
        have hprod : (1 / lam - δ / 2) * (lam + α) = 1 + α / lam - (δ / 2) * lam - (δ / 2) * α := by
          rw [sub_mul, h1]; ring
        have hδα : 0 ≤ (δ / 2) * α := by positivity
        have hδlam : δ * lam / 8 ≤ (δ / 2) * lam := by
          have := mul_pos hδ hlam_pos; linarith only [this]
        dsimp only [R]
        linarith only [hprod, h3, h4, hδα, hδlam]
      exact le_trans (mul_le_mul_of_nonneg_right hratio (sq_nonneg ε)) hK_div
    · -- Far-away case: `r1^2 ≤ sqNorm (θ - θ₀)`, so `K_fn θ ≥ η_far ≥ R * ε²`:
      have hge_r1 : r1 ^ 2 ≤ sqNorm (θ - θ₀) := le_of_not_gt hnear
      have hK_far : η_far ≤ K_fn θ := hη_far θ hθ hge_r1
      have hε2_le : ε ^ 2 ≤ η_far / (R + 1) := by
        have hsq : ε ^ 2 ≤ ε₄ ^ 2 := sq_le_sq' (by linarith only [hε_gt0, hε_le4]) (le_of_lt hε_le4)
        have hε4_sq : ε₄ ^ 2 = η_far / (R + 1) :=
          Real.sq_sqrt (div_nonneg (le_of_lt hη_far_pos) (by linarith only [hR_pos]))
        linarith only [hsq, hε4_sq]
      have hR_le : R * ε ^ 2 ≤ η_far := by
        have h1 : ε ^ 2 * (R + 1) ≤ η_far := (le_div_iff₀ (by linarith only [hR_pos] : 0 < R + 1)).mp hε2_le
        linarith only [h1, sq_nonneg ε, show ε ^ 2 * (R + 1) = R * ε ^ 2 + ε ^ 2 by ring]
      have hδε : 0 ≤ (δ / 2) * ε ^ 2 := mul_nonneg (by linarith only [hδ]) (sq_nonneg ε)
      linarith only [hK_far, hR_le, hδε, show (R - δ / 2) * ε ^ 2 = R * ε ^ 2 - (δ / 2) * ε ^ 2 by ring]
  have hlower : R - δ < (1 / ε ^ 2) * sInf S_ε := by
    have hge : (R - δ / 2) * ε ^ 2 ≤ sInf S_ε := by
      refine le_csInf hS_ne ?_
      rintro r ⟨θ, hθ, hΔθ, rfl⟩
      exact hlower_pt θ hθ hΔθ
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_gt0
    have h1 : R - δ / 2 ≤ (1 / ε ^ 2) * sInf S_ε := by
      rw [one_div, le_inv_mul_iff₀ hε2]
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3: Master KL Bounds, Finite-Alphabet Sanov, Lemma 1, Lemma 4, Lemma 5 & Theorems 1–2 -/

/-- **Master Convexity Inequality for `t log t - t + 1`**:
1. For any `1 ≤ M` and `0 ≤ t ≤ M`, `(t - 1)² / (2 M) ≤ t log t - t + 1`;
2. For any `0 < m ≤ 1` and `m ≤ t`, `t log t - t + 1 ≤ (t - 1)² / (2 m)`. -/
public theorem mul_log_sub_add_one_bounds :
    (∀ M t : ℝ, 1 ≤ M → 0 ≤ t → t ≤ M → (t - 1) ^ 2 / (2 * M) ≤ t * Real.log t - t + 1) ∧
    (∀ m t : ℝ, 0 < m → m ≤ 1 → m ≤ t → t * Real.log t - t + 1 ≤ (t - 1) ^ 2 / (2 * m)) := by
  have hderiv_kl : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log s) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_log (ne_of_gt hs))
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1)
        (1 * Real.log s + s * s⁻¹ - 1) s :=
      (h1.sub (hasDerivAt_id s)).add_const 1
    have hsimp : 1 * Real.log s + s * s⁻¹ - 1 = Real.log s := by
      rw [mul_inv_cancel₀ (ne_of_gt hs)]; ring
    rwa [hsimp] at h2
  have hderiv_quad : ∀ (c s : ℝ),
      HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / (2 * c)) ((s - 1) / c) s := by
    intro c s
    have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (s - 1)) s := by
      exact (((hasDerivAt_id s).sub_const (1 : ℝ)).pow 2).congr_deriv (by simp)
    have h2 := h1.div_const (2 * c)
    by_cases hc : c = 0
    · subst hc
      simp only [mul_zero, div_zero]
      exact hasDerivAt_const s (0 : ℝ)
    · have hsimp : 2 * (s - 1) / (2 * c) = (s - 1) / c := by field_simp [hc]
      rwa [hsimp] at h2
  have hlog_ge : ∀ s : ℝ, 0 < s → (s - 1) / s ≤ Real.log s := by
    intro s hs
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at h
    have heq : (s - 1) / s = 1 - s⁻¹ := by field_simp [ne_of_gt hs]
    linarith
  constructor
  · intro M t hM ht0 htM
    have hM_pos : 0 < M := by linarith
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp only [zero_mul, Real.log_zero, sub_zero, zero_add, zero_sub, neg_sq, one_pow]
      rw [div_le_one (by positivity)]
      linarith
    · let g : ℝ → ℝ := fun x => (x * Real.log x - x + 1) - (x - 1) ^ 2 / (2 * M)
      have hg1 : g 1 = 0 := by simp [g]
      have hg_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g (Real.log s - (s - 1) / M) s := fun s hs =>
        (hderiv_kl s hs).sub (hderiv_quad M s)
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · have hcont : ContinuousOn g (Set.Icc t 1) := fun s hs =>
          (hg_deriv s (lt_of_lt_of_le ht_pos hs.1)).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo t 1, HasDerivAt g (Real.log s - (s - 1) / M) s := fun s hs =>
          hg_deriv s (lt_trans ht_pos hs.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => Real.log s - (s - 1) / M)
          hlt hcont hdiff
        have hc_pos : 0 < c := lt_trans ht_pos hc.1
        have hgp : Real.log c - (c - 1) / M ≤ 0 := by
          have h1 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
          have h2 : c - 1 ≤ (c - 1) / M := by
            rw [le_div_iff₀ hM_pos]; nlinarith [hc.2]
          linarith
        rw [hslope, hg1, zero_sub, div_nonpos_iff] at hgp
        rcases hgp with ⟨_, hden⟩ | ⟨hnum, _⟩
        · linarith
        · dsimp only [g] at hnum; linarith
      · simp
      · have hcont : ContinuousOn g (Set.Icc 1 t) := fun s hs =>
          (hg_deriv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo 1 t, HasDerivAt g (Real.log s - (s - 1) / M) s := fun s hs =>
          hg_deriv s (lt_trans zero_lt_one hs.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => Real.log s - (s - 1) / M)
          hgt hcont hdiff
        have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
        have hgp : 0 ≤ Real.log c - (c - 1) / M := by
          have h1 : (c - 1) / c ≤ Real.log c := hlog_ge c hc_pos
          have h2 : (c - 1) / M ≤ (c - 1) / c :=
            div_le_div_of_nonneg_left (by linarith [hc.1]) hc_pos (le_trans (le_of_lt hc.2) htM)
          linarith
        rw [hslope, hg1, sub_zero, div_nonneg_iff] at hgp
        rcases hgp with ⟨hnum, _⟩ | ⟨_, hden⟩
        · dsimp only [g] at hnum; linarith
        · linarith
  · intro m t hm hm1 hmt
    let h : ℝ → ℝ := fun x => (x - 1) ^ 2 / (2 * m) - (x * Real.log x - x + 1)
    have hh1 : h 1 = 0 := by simp [h]
    have hh_deriv : ∀ s : ℝ, 0 < s → HasDerivAt h ((s - 1) / m - Real.log s) s := fun s hs =>
      (hderiv_quad m s).sub (hderiv_kl s hs)
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have ht_pos : 0 < t := lt_of_lt_of_le hm hmt
      have hcont : ContinuousOn h (Set.Icc t 1) := fun s hs =>
        (hh_deriv s (lt_of_lt_of_le ht_pos hs.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo t 1, HasDerivAt h ((s - 1) / m - Real.log s) s := fun s hs =>
        hh_deriv s (lt_trans ht_pos hs.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s => (s - 1) / m - Real.log s)
        hlt hcont hdiff
      have hc_pos : 0 < c := lt_trans ht_pos hc.1
      have hcm : m ≤ c := le_trans hmt (le_of_lt hc.1)
      have hhp : (c - 1) / m - Real.log c ≤ 0 := by
        have h1 : (c - 1) / c ≤ Real.log c := hlog_ge c hc_pos
        have h2 : (c - 1) / m ≤ (c - 1) / c := by
          rw [div_le_div_iff₀ hm hc_pos]; nlinarith [hc.2]
        linarith
      rw [hslope, hh1, zero_sub, div_nonpos_iff] at hhp
      rcases hhp with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · dsimp only [h] at hnum; linarith
    · simp
    · have hcont : ContinuousOn h (Set.Icc 1 t) := fun s hs =>
        (hh_deriv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo 1 t, HasDerivAt h ((s - 1) / m - Real.log s) s := fun s hs =>
        hh_deriv s (lt_trans zero_lt_one hs.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s => (s - 1) / m - Real.log s)
        hgt hcont hdiff
      have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
      have hhp : 0 ≤ (c - 1) / m - Real.log c := by
        have h1 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
        have h2 : c - 1 ≤ (c - 1) / m := by
          rw [le_div_iff₀ hm]; nlinarith [hc.1]
        linarith
      rw [hslope, hh1, sub_zero, div_nonneg_iff] at hhp
      rcases hhp with ⟨hnum, _⟩ | ⟨_, hden⟩
      · dsimp only [h] at hnum; linarith
      · linarith

/-- **Global `L²` Pinsker-type Lower Bound**: for all probability distributions `q, p` with `p > 0`,
`(1/2) * ∑ x, (q x - p x)² ≤ K(q ‖ p)`. -/
public theorem klDiv_ge_half_sum_sq {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    (1 / 2) * ∑ x : Ω, (q x - p x) ^ 2 ≤ klDiv q p := by
  have hp_le1 : ∀ x : Ω, p x ≤ 1 := fun x => by
    have h1 := Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
    linarith [hp.2]
  have hq_le1 : ∀ x : Ω, q x ≤ 1 := fun x => by
    have h1 := Finset.single_le_sum (fun y _ => hq.1 y) (Finset.mem_univ x)
    linarith [hq.2]
  have hterm : ∀ x : Ω, (1 / 2) * (q x - p x) ^ 2 ≤ q x * Real.log (q x / p x) - (q x - p x) := by
    intro x
    have hpx := hp_pos x
    have hM : 1 ≤ (p x)⁻¹ := one_le_inv₀ hpx |>.mpr (hp_le1 x)
    have ht0 : 0 ≤ q x / p x := div_nonneg (hq.1 x) (le_of_lt hpx)
    have htM : q x / p x ≤ (p x)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (le_of_lt hpx)) (hq_le1 x)
    have hbd := mul_log_sub_add_one_bounds.1 (p x)⁻¹ (q x / p x) hM ht0 htM
    have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hpx)
    have hL : p x * ((q x / p x - 1) ^ 2 / (2 * (p x)⁻¹)) = (1 / 2) * (q x - p x) ^ 2 := by
      field_simp [ne_of_gt hpx]
    have hR : p x * ((q x / p x) * Real.log (q x / p x) - q x / p x + 1) =
        q x * Real.log (q x / p x) - (q x - p x) := by
      field_simp [ne_of_gt hpx]; ring
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.2, hp.2, sub_self,
    sub_zero] at hsum
  exact hsum

/-- **Local Quadratic Upper and Lower Bounds for KL Divergence in Terms of `χ²(q ‖ p)`**:
1. If `q x ≤ (1 + δ) * p x` (`0 ≤ δ`), then `(1 / (2 (1 + δ))) * ∑ (q x - p x)² / p x ≤ K(q ‖ p)`;
2. If `(1 - δ) * p x ≤ q x` (`0 ≤ δ < 1`), then `K(q ‖ p) ≤ (1 / (2 (1 - δ))) * ∑ (q x - p x)² / p x`. -/
public theorem klDiv_local_quadratic_bounds {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    (∀ δ : ℝ, 0 ≤ δ → (∀ x, q x ≤ (1 + δ) * p x) →
      (1 / (2 * (1 + δ))) * ∑ x : Ω, (q x - p x) ^ 2 / p x ≤ klDiv q p) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → (∀ x, (1 - δ) * p x ≤ q x) →
      klDiv q p ≤ (1 / (2 * (1 - δ))) * ∑ x : Ω, (q x - p x) ^ 2 / p x) := by
  constructor
  · intro δ hδ hle
    have hterm : ∀ x : Ω, (1 / (2 * (1 + δ))) * ((q x - p x) ^ 2 / p x) ≤
        q x * Real.log (q x / p x) - (q x - p x) := by
      intro x
      have hpx := hp_pos x
      have hbd := mul_log_sub_add_one_bounds.1 (1 + δ) (q x / p x) (by linarith)
        (div_nonneg (hq.1 x) (le_of_lt hpx)) ((div_le_iff₀ hpx).mpr (hle x))
      have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hpx)
      have hL : p x * ((q x / p x - 1) ^ 2 / (2 * (1 + δ))) =
          (1 / (2 * (1 + δ))) * ((q x - p x) ^ 2 / p x) := by
        field_simp [ne_of_gt hpx, show 1 + δ ≠ 0 by linarith]
      have hR : p x * ((q x / p x) * Real.log (q x / p x) - q x / p x + 1) =
          q x * Real.log (q x / p x) - (q x - p x) := by
        field_simp [ne_of_gt hpx]; ring
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.2, hp.2, sub_self,
      sub_zero] at hsum
    exact hsum
  · intro δ hδ hδ1 hge
    have hterm : ∀ x : Ω, q x * Real.log (q x / p x) - (q x - p x) ≤
        (1 / (2 * (1 - δ))) * ((q x - p x) ^ 2 / p x) := by
      intro x
      have hpx := hp_pos x
      have hbd := mul_log_sub_add_one_bounds.2 (1 - δ) (q x / p x) (by linarith) (by linarith)
        ((le_div_iff₀ hpx).mpr (hge x))
      have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hpx)
      have hL : p x * ((q x / p x) * Real.log (q x / p x) - q x / p x + 1) =
          q x * Real.log (q x / p x) - (q x - p x) := by
        field_simp [ne_of_gt hpx]; ring
      have hR : p x * ((q x / p x - 1) ^ 2 / (2 * (1 - δ))) =
          (1 / (2 * (1 - δ))) * ((q x - p x) ^ 2 / p x) := by
        field_simp [ne_of_gt hpx, show 1 - δ ≠ 0 by linarith]
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.2, hp.2, sub_self,
      sub_zero] at hsum
    exact hsum

/-! ### Finite-Alphabet Method of Types and Non-Asymptotic Sanov Bounds (Eqs. A.17–A.20) -/

/-- Empirical count of symbol `a` in a length-`N` sample sequence `x : Fin N → Ω`. -/
public def empCount {Ω : Type*} [DecidableEq Ω] {N : ℕ} (x : Fin N → Ω) (a : Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i = a).card

/-- Empirical distribution (type) `f_N(a) = L_{x^N}({a})` (Eq. A.17, p. 10). -/
public def empDist {Ω : Type*} [DecidableEq Ω] {N : ℕ} (x : Fin N → Ω) (a : Ω) : ℝ :=
  (empCount x a : ℝ) / (N : ℝ)

/-- Product i.i.d. probability `P_p^{(N)}({x^N}) = ∏_{i=1}^N p(x_i)` (Eq. 4, p. 3). -/
public def prodProb {Ω : Type*} {N : ℕ} (p : Ω → ℝ) (x : Fin N → Ω) : ℝ :=
  ∏ i : Fin N, p (x i)

/-- Sanov event probability `P_p^{(N)}(L_{X^N} ∈ A)` (p. 10). -/
public def sanovProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (N : ℕ)
    (A : Set (Ω → ℝ)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin N → Ω => empDist x ∈ A), prodProb p x

private lemma sanovProb_eq_sum_filter {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (N : ℕ) (A : Set (Ω → ℝ)) [DecidablePred (fun x : Fin N → Ω => empDist x ∈ A)] :
    sanovProb p N A = ∑ x ∈ Finset.univ.filter (fun x : Fin N → Ω => empDist x ∈ A), prodProb p x := by
  unfold sanovProb
  exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

private lemma sum_empCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} (x : Fin N → Ω) :
    ∑ a : Ω, empCount x a = N := by
  unfold empCount
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (x i))
  simpa using h.symm

/-- For `N ≥ 1`, the empirical distribution `empDist x` is a valid probability distribution. -/
public theorem empDist_isProbDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} (hN : 0 < N)
    (x : Fin N → Ω) : IsProbDist (empDist x) := by
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold empDist
  rw [← Finset.sum_div]
  have hsum : (∑ a : Ω, (empCount x a : ℝ)) = (N : ℝ) := by exact_mod_cast sum_empCount x
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (ne_of_gt hN))]

/-- Product probability factors by empirical symbol counts:
`∏_{i=1}^N p(x_i) = ∏_{a ∈ Ω} p(a)^{empCount x a}`. -/
public theorem prodProb_eq_prod_pow_empCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (p : Ω → ℝ) (x : Fin N → Ω) :
    prodProb p x = ∏ a : Ω, p a ^ empCount x a := by
  unfold prodProb empCount
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (x i))]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i) = p a := fun i hi =>
    congrArg p (Finset.mem_filter.mp hi).2
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]

/-- Exact sum of i.i.d. product probabilities equals `(∑ a, p a)^N = 1`. -/
public theorem sum_prodProb_eq_one {Ω : Type*} [Fintype Ω] {N : ℕ} {p : Ω → ℝ}
    (hp : IsProbDist p) : ∑ x : Fin N → Ω, prodProb p x = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Ω) => p a)]
  simp [hp.2]

/-- **Exact Type-Class Identity**: for any sequence `x : Fin N → Ω` (`N ≥ 1`) and `p > 0`,
`prodProb p x = prodProb (empDist x) x * exp (-N * K(empDist x ‖ p))`. -/
public theorem prodProb_eq_empDist_mul_exp_kl {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (hN : 0 < N) {p : Ω → ℝ} (hp_pos : ∀ a, 0 < p a) (x : Fin N → Ω) :
    prodProb p x = prodProb (empDist x) x * Real.exp (-(N : ℝ) * klDiv (empDist x) p) := by
  rw [prodProb_eq_prod_pow_empCount p x, prodProb_eq_prod_pow_empCount (empDist x) x]
  unfold klDiv
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hc : empCount x a = 0
  · simp [empDist, hc]
  · have hc_pos : (0 : ℝ) < (empCount x a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hq_pos : 0 < empDist x a := div_pos hc_pos hN_pos
    have hpow : -(N : ℝ) * (empDist x a * Real.log (empDist x a / p a)) =
        (empCount x a : ℝ) * Real.log (p a / empDist x a) := by
      have hflip : Real.log (p a / empDist x a) = -Real.log (empDist x a / p a) := by
        rw [Real.log_div (ne_of_gt (hp_pos a)) (ne_of_gt hq_pos),
          Real.log_div (ne_of_gt hq_pos) (ne_of_gt (hp_pos a))]; ring
      rw [hflip]
      unfold empDist
      field_simp [ne_of_gt hN_pos]
    rw [hpow, mul_comm (empCount x a : ℝ), Real.exp_mul, Real.exp_log (div_pos (hp_pos a) hq_pos),
      Real.rpow_natCast, div_pow]
    have hq_pow_ne : empDist x a ^ empCount x a ≠ 0 := pow_ne_zero _ (ne_of_gt hq_pos)
    field_simp [hq_pow_ne]

/-- **Exact Log-Likelihood = Negative KL + Negative Entropy Identity (Eqs. A.22–A.23, p. 11)**:
for any `N ≥ 1` and `p > 0`, `log (∏ p(x_i)) = N * (∑_a f_N(a) log f_N(a) - K(f_N ‖ p))`.
Thus maximizing `∏ p_θ(x_i)` over `θ ∈ Θ` is exactly equivalent to minimizing `K(f_N ‖ p_θ)`. -/
public theorem log_prodProb_eq_neg_kl_add_entropy {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (hN : 0 < N) {p : Ω → ℝ} (hp_pos : ∀ a, 0 < p a) (x : Fin N → Ω) :
    Real.log (prodProb p x) =
      (N : ℝ) * ((∑ a : Ω, empDist x a * Real.log (empDist x a)) - klDiv (empDist x) p) := by
  have hprod_pos : 0 < prodProb p x := Finset.prod_pos fun i _ => hp_pos (x i)
  rw [prodProb_eq_prod_pow_empCount, Real.log_prod (fun a _ => pow_ne_zero _ (ne_of_gt (hp_pos a)))]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold klDiv
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow]
  by_cases hc : empCount x a = 0
  · simp [empDist, hc]
  · have hq_pos : 0 < empDist x a :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) (Nat.cast_pos.mpr hN)
    rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (hp_pos a))]
    unfold empDist
    field_simp [hN_ne]; ring

/-- Elementary factorial-power inequality for the Method of Types lower bound:
for all `n, m : ℕ`, `n! * n^m ≤ m! * n^n`. -/
private lemma nat_factorial_mul_pow_le (n m : ℕ) :
    n.factorial * n ^ m ≤ m.factorial * n ^ n := by
  rcases le_or_gt m n with hle | hgt
  · -- Write `n = m + k` and induct on `r ≤ k`:
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have haux' : ∀ r : ℕ, r ≤ k → (m + r).factorial ≤ m.factorial * (m + k) ^ r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [show m + (r + 1) = (m + r) + 1 by omega, Nat.factorial_succ, pow_succ]
        have h1 : m + r + 1 ≤ m + k := by omega
        calc (m + r + 1) * (m + r).factorial
            ≤ (m + k) * (m.factorial * (m + k) ^ r) := Nat.mul_le_mul h1 (ih (by omega))
          _ = m.factorial * ((m + k) ^ r * (m + k)) := by ring
    have hstep := haux' k (le_refl k)
    calc (m + k).factorial * (m + k) ^ m
        ≤ (m.factorial * (m + k) ^ k) * (m + k) ^ m := Nat.mul_le_mul_right _ hstep
      _ = m.factorial * (m + k) ^ (m + k) := by rw [mul_assoc, ← pow_add, add_comm k m]
  · -- Write `m = n + k` and induct on `k`:
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hgt)
    have haux : ∀ r : ℕ, n.factorial * n ^ r ≤ (n + r).factorial := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show n + (r + 1) = (n + r) + 1 by omega, Nat.factorial_succ, pow_succ]
        have h1 : n ≤ n + r + 1 := by omega
        calc n.factorial * (n ^ r * n) = n * (n.factorial * n ^ r) := by ring
          _ ≤ (n + r + 1) * (n + r).factorial := Nat.mul_le_mul h1 ih
    have hstep := haux k
    calc n.factorial * n ^ (n + k) = (n.factorial * n ^ k) * n ^ n := by rw [pow_add]; ring
      _ ≤ (n + k).factorial * n ^ n := Nat.mul_le_mul_right _ hstep

/-- Exact type-class cardinality identity: for any count vector `c : Ω → ℕ` with `∑ c a = N`,
`#{x : Fin N → Ω | empCount x = c} * ∏ c a ! = N!`. -/
private lemma card_typeClass_mul_factorials {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (c : Ω → ℕ) (hsum : ∑ a : Ω, c a = N) :
    (Finset.univ.filter fun x : Fin N → Ω => empCount x = c).card * ∏ a : Ω, (c a).factorial =
      N.factorial := by
  -- Use the symmetric-group orbit-stabilizer counting proof on `Equiv.Perm (Fin N)`!
  -- First pick a canonical witness `x0 : Fin N → Ω` with `empCount x0 = c`:
  -- Better: induct on `N`! When `N = 0`, `c = 0`, LHS = 1 * 1 = 1 = 0!.
  -- Wait: simpler — double count `{(π, x) | π ∈ Perm (Fin N), x ∈ T_c}` via fiber over `x0`!
  -- First construct a witness `x0 : Fin N → Ω` with `empCount x0 = c`:
  have hex : ∃ x0 : Fin N → Ω, empCount x0 = c := by
    -- Build a list of length `N` repeating each `a : Ω` exactly `c a` times:
    let L : List Ω := Finset.univ.toList.flatMap fun a => List.replicate (c a) a
    have hlen : L.length = N := by
      dsimp only [L]
      rw [List.length_flatMap]
      have hmap : (Finset.univ.toList.map fun a => (List.replicate (c a) a).length) =
          Finset.univ.toList.map c := by
        refine List.map_congr_left fun a _ => List.length_replicate
      rw [hmap]
      have hsum_list : (Finset.univ.toList.map c).sum = ∑ a : Ω, c a := by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList (Finset.univ : Finset Ω),
          Multiset.map_coe, Multiset.sum_coe]
      rw [hsum_list, hsum]
    refine ⟨fun i => L.get ⟨i.val, by omega⟩, ?_⟩
    funext a
    unfold empCount
    have hcount : (Finset.univ.filter fun i : Fin N => L.get ⟨i.val, by omega⟩ = a).card =
        L.count a := by
      have h1 : L.count a = (List.finRange L.length).countP (fun i => L.get i == a) := by
        rw [List.count_eq_countP]
        have hmap : L = (List.finRange L.length).map L.get := (List.map_get_finRange L).symm
        conv_lhs => rw [hmap]
        rw [List.countP_map]
        rfl
      rw [h1]
      have heq : (Finset.univ.filter fun i : Fin N => L.get ⟨i.val, by omega⟩ = a).card =
          (List.finRange L.length).countP (fun i => decide (L.get i = a)) := by
        have hcast : L.length = N := hlen
        subst hcast
        rw [List.countP_eq_length_filter]
        have hnodup : (List.finRange L.length).Nodup := List.nodup_finRange _
        have htoFinset : ((List.finRange L.length).filter (fun i => decide (L.get i = a))).toFinset =
            Finset.univ.filter (fun i : Fin L.length => L.get i = a) := by
          ext i
          simp
        rw [← htoFinset, List.toFinset_card_of_nodup (hnodup.filter _)]
      convert heq using 2
    rw [hcount]
    dsimp only [L]
    rw [List.count_flatMap]
    change (Finset.univ.toList.map fun b => (List.replicate (c b) b).count a).sum = c a
    have hmap : (Finset.univ.toList.map fun b => (List.replicate (c b) b).count a) =
        Finset.univ.toList.map (fun b => if b = a then c b else 0) := by
      refine List.map_congr_left fun b _ => ?_
      rw [List.count_replicate]
      by_cases hba : b = a <;> simp [hba, Ne.symm]
    rw [hmap]
    have hsum_list : (Finset.univ.toList.map fun b => if b = a then c b else 0).sum =
        ∑ b : Ω, if b = a then c b else 0 := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList (Finset.univ : Finset Ω),
        Multiset.map_coe, Multiset.sum_coe]
    rw [hsum_list, Finset.sum_ite_eq']
    simp
  obtain ⟨x0, hx0⟩ := hex
  let T := Finset.univ.filter fun x : Fin N → Ω => empCount x = c
  -- Bijection between `Equiv.Perm (Fin N)` and `T × (∀ a : Ω, Equiv.Perm {i : Fin N // x0 i = a})`:
  -- Better: count fibers of `π ↦ x0 ∘ π` from `Equiv.Perm (Fin N)` onto `T`:
  have hmaps : ∀ π : Equiv.Perm (Fin N), x0 ∘ π ∈ T := by
    intro π
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hx0]
    funext a
    unfold empCount
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro j hj
      refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply j⟩
      simpa [Function.comp] using (Finset.mem_filter.mp hj).2
  have hfib_card : ∀ x ∈ T,
      (Finset.univ.filter fun π : Equiv.Perm (Fin N) => x0 ∘ π = x).card =
        ∏ a : Ω, (c a).factorial := by
    intro x hx
    have hxc : empCount x = c := (Finset.mem_filter.mp hx).2
    -- Every `π` with `x0 ∘ π = x` induces bijections `{i | x i = a} ≃ {j | x0 j = a}` for each `a`:
    -- Pick a fixed `σ : Equiv.Perm (Fin N)` with `x0 ∘ σ = x` by combining bijections on each fiber:
    have hsame_card : ∀ a : Ω,
        Fintype.card {i : Fin N // x i = a} = Fintype.card {j : Fin N // x0 j = a} := fun a => by
      simp only [Fintype.card_subtype]
      have h1 : (Finset.univ.filter fun i : Fin N => x i = a).card = c a := congrFun hxc a
      have h2 : (Finset.univ.filter fun j : Fin N => x0 j = a).card = c a := congrFun hx0 a
      rw [h1, h2]
    let fEquiv : ∀ a : Ω, {i : Fin N // x i = a} ≃ {j : Fin N // x0 j = a} := fun a =>
      Fintype.equivOfCardEq (hsame_card a)
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sigmaFiberEquiv x).symm.trans ((Equiv.sigmaCongrRight fEquiv).trans (Equiv.sigmaFiberEquiv x0))
    have hσ : x0 ∘ σ = x := by
      funext i
      dsimp only [Function.comp, σ, Equiv.trans_apply]
      have h1 : (Equiv.sigmaFiberEquiv x).symm i = ⟨x i, ⟨i, rfl⟩⟩ := rfl
      rw [h1]
      exact (fEquiv (x i) ⟨i, rfl⟩).property
    -- Right-composition by `σ⁻¹` bijects `{π | x0 ∘ π = x}` with `{τ | x0 ∘ τ = x0}`:
    have hbij1 : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => x0 ∘ π = x).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin N) => x0 ∘ τ = x0).card := by
      refine Finset.card_bij (fun π _ => π * σ⁻¹) ?_ ?_ ?_
      · intro π hπ
        have hcomp : x0 ∘ π = x := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext i
        have h1 : x0 (π (σ⁻¹ i)) = x (σ⁻¹ i) := congrFun hcomp (σ⁻¹ i)
        have h2 : x (σ⁻¹ i) = x0 (σ (σ⁻¹ i)) := (congrFun hσ (σ⁻¹ i)).symm
        simpa [Equiv.Perm.mul_apply] using h1.trans h2
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        have hcomp : x0 ∘ τ = x0 := (Finset.mem_filter.mp hτ).2
        refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        funext i
        have h1 : x0 (τ (σ i)) = x0 (σ i) := congrFun hcomp (σ i)
        have h2 : x0 (σ i) = x i := congrFun hσ i
        simpa [Equiv.Perm.mul_apply] using h1.trans h2
    rw [hbij1]
    -- Biject `{τ | x0 ∘ τ = x0}` with `∀ a : Ω, Equiv.Perm {i : Fin N // x0 i = a}`:
    let eStab : {τ : Equiv.Perm (Fin N) // x0 ∘ τ = x0} ≃
        (∀ a : Ω, Equiv.Perm {i : Fin N // x0 i = a}) :=
      { toFun := fun ⟨τ, hτ⟩ a =>
          { toFun := fun ⟨i, hi⟩ => ⟨τ i, by rw [← hi]; exact congrFun hτ i⟩
            invFun := fun ⟨i, hi⟩ => ⟨τ.symm i, by
              have h := congrFun hτ (τ.symm i)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
              exact h.symm.trans hi⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
            right_inv := fun ⟨i, _⟩ => Subtype.ext (τ.apply_symm_apply i) }
        invFun := fun g =>
          ⟨(Equiv.sigmaFiberEquiv x0).symm.trans ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv x0)),
            by
              funext i
              exact (g (x0 i) ⟨i, rfl⟩).property⟩
        left_inv := fun ⟨τ, hτ⟩ => Subtype.ext (Equiv.ext fun i => rfl)
        right_inv := fun g => funext fun a => Equiv.ext fun ⟨i, hi⟩ => by
          subst hi; rfl }
    have hcard_stab : (Finset.univ.filter fun τ : Equiv.Perm (Fin N) => x0 ∘ τ = x0).card =
        Fintype.card (∀ a : Ω, Equiv.Perm {i : Fin N // x0 i = a}) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr eStab
    rw [hcard_stab, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    have h2 : (Finset.univ.filter fun j : Fin N => x0 j = a).card = c a := congrFun hx0 a
    rw [h2]
  have hdouble := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) => x0 ∘ π)
    (s := Finset.univ) (t := T) (fun π _ => hmaps π)
  have hsum_eq : (∑ x ∈ T, (Finset.univ.filter fun π : Equiv.Perm (Fin N) => x0 ∘ π = x).card) =
      T.card * ∏ a : Ω, (c a).factorial := by
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
  rw [hsum_eq] at hdouble
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  linarith

/-- **Non-Asymptotic Type-Class Probability Bounds (Method of Types)**:
For any finite alphabet `Ω`, `N ≥ 1`, positive distribution `p > 0`, and any sequence `x₀ : Fin N → Ω`
with empirical distribution `q = empDist x₀`:
1. Upper bound: `P_p^{(N)}(empDist = q) ≤ exp (-N * K(q ‖ p))`;
2. Lower bound: `(N + 1)^{-|Ω|} * exp (-N * K(q ‖ p)) ≤ P_p^{(N)}(empDist = q)`. -/
public theorem typeClass_prob_bounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} (hN : 0 < N)
    {p : Ω → ℝ} (hp_pos : ∀ a, 0 < p a) (x₀ : Fin N → Ω) :
    let q := empDist x₀
    (((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω))⁻¹ * Real.exp (-(N : ℝ) * klDiv q p) ≤
      sanovProb p N {q} ∧
    sanovProb p N {q} ≤ Real.exp (-(N : ℝ) * klDiv q p) := by
  classical
  intro q
  have hq_prob : IsProbDist q := empDist_isProbDist hN x₀
  have hfactor : sanovProb p N {q} = sanovProb q N {q} * Real.exp (-(N : ℝ) * klDiv q p) := by
    rw [sanovProb_eq_sum_filter p N {q}, sanovProb_eq_sum_filter q N {q}, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hqx : empDist x = q := by simpa using (Finset.mem_filter.mp hx).2
    rw [prodProb_eq_empDist_mul_exp_kl hN hp_pos x, hqx]
  rw [hfactor]
  have hexp_pos : 0 < Real.exp (-(N : ℝ) * klDiv q p) := Real.exp_pos _
  constructor
  · -- Lower bound: show `sanovProb q N {q'} ≤ sanovProb q N {q}` for every type `q'`:
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hexp_pos)
    have hle_type : ∀ x' : Fin N → Ω, sanovProb q N {empDist x'} ≤ sanovProb q N {q} := by
      intro x'
      let c := empCount x₀
      let c' := empCount x'
      have hcard_eq : ∀ y : Fin N → Ω,
          sanovProb q N {empDist y} =
            ((Finset.univ.filter fun x : Fin N → Ω => empCount x = empCount y).card : ℝ) *
              ∏ a : Ω, q a ^ empCount y a := by
        intro y
        rw [sanovProb_eq_sum_filter q N {empDist y}]
        have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin N → Ω => empDist x ∈ ({empDist y} : Set (Ω → ℝ))), prodProb q x) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin N → Ω => empCount x = empCount y), prodProb q x := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
          constructor
          · intro h; funext a
            have ha := congrFun h a
            unfold empDist at ha
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
            have hcast : (empCount x a : ℝ) = (empCount y a : ℝ) := (div_left_inj' hN_ne).mp ha
            exact_mod_cast hcast
          · intro h; funext a; unfold empDist; rw [h]
        rw [hsum_eq]
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin N → Ω => empCount x = empCount y),
            prodProb q x = ∏ a : Ω, q a ^ empCount y a := fun x hx => by
          rw [prodProb_eq_prod_pow_empCount, (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_eq x', hcard_eq x₀]
      have hc_card := card_typeClass_mul_factorials c (sum_empCount x₀)
      have hc'_card := card_typeClass_mul_factorials c' (sum_empCount x')
      have hprod_nat : (∏ a : Ω, (c a).factorial) * (∏ a : Ω, (c a) ^ (c' a)) ≤
          (∏ a : Ω, (c' a).factorial) * (∏ a : Ω, (c a) ^ (c a)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun a _ => nat_factorial_mul_pow_le (c a) (c' a)
      have hprod_real : ((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c' a)) ≤
          ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c a)) := by
        exact_mod_cast hprod_nat
      have hq_pow : ∀ d : Ω → ℕ, (∑ a : Ω, d a = N) →
          ∏ a : Ω, q a ^ d a = (∏ a : Ω, (c a : ℝ) ^ d a) / (N : ℝ) ^ N := by
        intro d hd
        have h1 : ∀ a : Ω, q a ^ d a = (c a : ℝ) ^ d a / (N : ℝ) ^ d a := fun a => by
          dsimp only [q, c, empDist]; rw [div_pow]
        simp_rw [h1, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd]
      rw [hq_pow c' (sum_empCount x'), hq_pow c (sum_empCount x₀)]
      have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hN) N
      have hfac_pos : (0 : ℝ) < ((∏ a : Ω, (c a).factorial : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun a _ => Nat.factorial_pos _)
      have hfac'_pos : (0 : ℝ) < ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun a _ => Nat.factorial_pos _)
      have hcC : ((Finset.univ.filter fun x : Fin N → Ω => empCount x = c).card : ℝ) *
          ((∏ a : Ω, (c a).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by exact_mod_cast hc_card
      have hc'C : ((Finset.univ.filter fun x : Fin N → Ω => empCount x = c').card : ℝ) *
          ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by exact_mod_cast hc'_card
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hNpow_pos]
      change ((Finset.univ.filter fun x : Fin N → Ω => empCount x = c').card : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c' a)) ≤
        ((Finset.univ.filter fun x : Fin N → Ω => empCount x = c).card : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c a))
      have hmul_pos : 0 < ((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) :=
        mul_pos hfac_pos hfac'_pos
      refine le_of_mul_le_mul_right ?_ hmul_pos
      calc (((Finset.univ.filter fun x : Fin N → Ω => empCount x = c').card : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c' a))) *
            (((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ))
          = (((Finset.univ.filter fun x : Fin N → Ω => empCount x = c').card : ℝ) * ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ)) *
            (((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c' a))) := by ring
        _ = (N.factorial : ℝ) * (((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c' a))) := by rw [hc'C]
        _ ≤ (N.factorial : ℝ) * (((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c a))) :=
            mul_le_mul_of_nonneg_left hprod_real (Nat.cast_nonneg _)
        _ = (((Finset.univ.filter fun x : Fin N → Ω => empCount x = c).card : ℝ) * ((∏ a : Ω, (c a).factorial : ℕ) : ℝ)) *
            (((∏ a : Ω, (c' a).factorial : ℕ) : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c a))) := by rw [hcC]
        _ = (((Finset.univ.filter fun x : Fin N → Ω => empCount x = c).card : ℝ) * (∏ a : Ω, (c a : ℝ) ^ (c a))) *
            (((∏ a : Ω, (c a).factorial : ℕ) : ℝ) * ((∏ a : Ω, (c' a).factorial : ℕ) : ℝ)) := by ring
    -- Sum `sanovProb q N {t}` over all types `t ∈ typesFinset`:
    let typesFinset : Finset (Ω → ℝ) := Finset.univ.image (empDist (Ω := Ω) (N := N))
    have htypes_card : typesFinset.card ≤ (N + 1) ^ (Fintype.card Ω) := by
      let f : (Ω → ℝ) → (Ω → Fin (N + 1)) := fun r a =>
        if h : ∃ x : Fin N → Ω, empDist x = r then
          ⟨empCount h.choose a, by
            have hle : empCount h.choose a ≤ ∑ b : Ω, empCount h.choose b :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            rw [sum_empCount] at hle; omega⟩
        else ⟨0, Nat.succ_pos N⟩
      have hinj : Set.InjOn f typesFinset := by
        intro r₁ hr₁ r₂ hr₂ heq
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
        have hex1 : ∃ x : Fin N → Ω, empDist x = empDist x₁ := ⟨x₁, rfl⟩
        have hex2 : ∃ x : Fin N → Ω, empDist x = empDist x₂ := ⟨x₂, rfl⟩
        funext a
        have ha := congrArg Fin.val (congrFun heq a)
        simp only [f, hex1, hex2, ↓reduceDIte] at ha
        have he1 := congrFun hex1.choose_spec a
        have he2 := congrFun hex2.choose_spec a
        rw [← he1, ← he2]
        exact congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ)) ha
      calc typesFinset.card ≤ (Finset.univ : Finset (Ω → Fin (N + 1))).card :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        _ = (N + 1) ^ (Fintype.card Ω) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hsum1 : 1 = ∑ t ∈ typesFinset, sanovProb q N {t} := by
      rw [← sum_prodProb_eq_one hq_prob]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := empDist (Ω := Ω) (N := N))
        (s := Finset.univ) (t := typesFinset) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold sanovProb
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp
    have hsum_le : ∑ t ∈ typesFinset, sanovProb q N {t} ≤ (typesFinset.card : ℝ) * sanovProb q N {q} := by
      calc ∑ t ∈ typesFinset, sanovProb q N {t}
          ≤ ∑ _t ∈ typesFinset, sanovProb q N {q} := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp ht
            exact hle_type x'
        _ = (typesFinset.card : ℝ) * sanovProb q N {q} := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_real : (typesFinset.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) := by
      exact_mod_cast htypes_card
    have hq_nn : 0 ≤ sanovProb q N {q} := by
      unfold sanovProb
      exact Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => hq_prob.1 (x i)
    have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) := by positivity
    rw [inv_le_iff_one_le_mul₀' hden_pos]
    calc (1 : ℝ) = ∑ t ∈ typesFinset, sanovProb q N {t} := hsum1
      _ ≤ (typesFinset.card : ℝ) * sanovProb q N {q} := hsum_le
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * sanovProb q N {q} :=
          mul_le_mul_of_nonneg_right hcard_real hq_nn
  · -- Upper bound: `sanovProb q N {q} ≤ ∑_x prodProb q x = 1`:
    have hle1 : sanovProb q N {q} ≤ 1 := by
      unfold sanovProb
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (@Finset.filter_subset _ (fun x : Fin N → Ω => empDist x ∈ ({q} : Set (Ω → ℝ)))
          (fun _ => Classical.propDecidable _) Finset.univ)
        fun x _ _ => Finset.prod_nonneg fun i _ => hq_prob.1 (x i)) ?_
      exact le_of_eq (sum_prodProb_eq_one (N := N) hq_prob)
    calc sanovProb q N {q} * Real.exp (-(N : ℝ) * klDiv q p)
        ≤ 1 * Real.exp (-(N : ℝ) * klDiv q p) := mul_le_mul_of_nonneg_right hle1 (le_of_lt hexp_pos)
      _ = Real.exp (-(N : ℝ) * klDiv q p) := one_mul _

/-- **Non-Asymptotic Sanov Upper Bound (Finite Alphabet, Eq. A.20)**:
For any finite alphabet `Ω`, `N ≥ 1`, positive distribution `p > 0`, event `A ⊆ P(Ω)`, and
any lower bound `R ≤ inf_{q ∈ A ∩ P(Ω)} K(q ‖ p)`:
`P_p^{(N)}(L_{X^N} ∈ A) ≤ (N + 1)^{|Ω|} * exp (-N * R)`. -/
public theorem sanov_nonasymp_upper_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} (hN : 0 < N)
    {p : Ω → ℝ} (hp_pos : ∀ a, 0 < p a) (A : Set (Ω → ℝ)) (R : ℝ)
    (hR : ∀ q : Ω → ℝ, IsProbDist q → q ∈ A → R ≤ klDiv q p) :
    sanovProb p N A ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * R) := by
  classical
  let typesA : Finset (Ω → ℝ) :=
    (Finset.univ.filter fun x : Fin N → Ω => empDist x ∈ A).image (empDist (Ω := Ω) (N := N))
  have hsplit : sanovProb p N A = ∑ q ∈ typesA, sanovProb p N {q} := by
    unfold sanovProb
    rw [← Finset.sum_fiberwise_of_maps_to (g := empDist (Ω := Ω) (N := N))
      (s := Finset.univ.filter fun x : Fin N → Ω => empDist x ∈ A)
      (t := typesA) (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
    have hx₀A : empDist x₀ ∈ A := (Finset.mem_filter.mp hx₀).2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hx₀A, h⟩⟩
  have hterm : ∀ q ∈ typesA, sanovProb p N {q} ≤ Real.exp (-(N : ℝ) * R) := by
    intro q hq
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
    have hqA : empDist x₀ ∈ A := (Finset.mem_filter.mp hx₀).2
    have hbd := (typeClass_prob_bounds hN hp_pos x₀).2
    have hkl : R ≤ klDiv (empDist x₀) p := hR (empDist x₀) (empDist_isProbDist hN x₀) hqA
    have hexp : Real.exp (-(N : ℝ) * klDiv (empDist x₀) p) ≤ Real.exp (-(N : ℝ) * R) := by
      apply Real.exp_le_exp.mpr
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    exact le_trans hbd hexp
  have htypes_card : typesA.card ≤ (N + 1) ^ (Fintype.card Ω) := by
    let f : (Ω → ℝ) → (Ω → Fin (N + 1)) := fun r a =>
      if h : ∃ x : Fin N → Ω, empDist x = r then
        ⟨empCount h.choose a, by
          have hle : empCount h.choose a ≤ ∑ b : Ω, empCount h.choose b :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          rw [sum_empCount] at hle; omega⟩
      else ⟨0, Nat.succ_pos N⟩
    have hinj : Set.InjOn f typesA := by
      intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
      have hex1 : ∃ x : Fin N → Ω, empDist x = empDist x₁ := ⟨x₁, rfl⟩
      have hex2 : ∃ x : Fin N → Ω, empDist x = empDist x₂ := ⟨x₂, rfl⟩
      funext a
      have ha := congrArg Fin.val (congrFun heq a)
      simp only [f, hex1, hex2, ↓reduceDIte] at ha
      have he1 := congrFun hex1.choose_spec a
      have he2 := congrFun hex2.choose_spec a
      rw [← he1, ← he2]; exact congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ)) ha
    calc typesA.card ≤ (Finset.univ : Finset (Ω → Fin (N + 1))).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = (N + 1) ^ (Fintype.card Ω) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hcard_real : (typesA.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) := by
    exact_mod_cast htypes_card
  rw [hsplit]
  calc ∑ q ∈ typesA, sanovProb p N {q}
      ≤ ∑ _q ∈ typesA, Real.exp (-(N : ℝ) * R) := Finset.sum_le_sum hterm
    _ = (typesA.card : ℝ) * Real.exp (-(N : ℝ) * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * R) :=
        mul_le_mul_of_nonneg_right hcard_real (le_of_lt (Real.exp_pos _))

/-- Elementary sublinear growth of `log(N + 1) / N → 0` as `N → ∞`:
`log(N + 1) / N ≤ 4 / √N` for all `N ≥ 1`. -/
public theorem log_succ_div_le_four_div_sqrt {N : ℕ} (hN : 0 < N) :
    Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 4 / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN1_pos)
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
      have := Real.log_pow (Real.sqrt ((N + 1 : ℕ) : ℝ)) 2
      rw [Real.sq_sqrt (le_of_lt hN1_pos)] at this
      simpa using this
    linarith
  have hsqrt_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsq : ((N + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast; linarith
    calc Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (N : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnum : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
  rw [div_le_div_iff₀ hN_pos hsqrtN_pos]
  calc Real.log ((N + 1 : ℕ) : ℝ) * Real.sqrt (N : ℝ)
      ≤ (4 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt hsqrtN_pos)
    _ = 4 * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hN_pos)]

/-! ### Lemma 1 (Eq. A.1): First-Principles Proof of Bahadur's Converse Bound -/

/-- Exact product additivity of KL divergence:
`K(p₁^⊗N ‖ p₂^⊗N) = N * K(p₁ ‖ p₂)` on `Fin N → Ω`. -/
public theorem klDiv_prodProb {Ω : Type*} [Fintype Ω] (N : ℕ) {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp_pos : ∀ a, 0 < p a) :
    klDiv (prodProb (N := N) q) (prodProb (N := N) p) = (N : ℝ) * klDiv q p := by
  induction N with
  | zero =>
    unfold klDiv prodProb
    simp
  | succ N ih =>
    let e : (Fin (N + 1) → Ω) ≃ Ω × (Fin N → Ω) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun ⟨a, y⟩ i => Fin.cases a y i
        left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, y⟩ => by ext <;> rfl }
    unfold klDiv
    rw [Fintype.sum_equiv e
      (fun x => prodProb q x * Real.log (prodProb q x / prodProb p x))
      (fun ay => prodProb q (e.symm ay) * Real.log (prodProb q (e.symm ay) / prodProb p (e.symm ay)))
      (fun x => by simp)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (r : Ω → ℝ) (a : Ω) (y : Fin N → Ω),
        prodProb r (e.symm (a, y)) = r a * prodProb r y := fun r a y => by
      unfold prodProb
      rw [Fin.prod_univ_succ]
      rfl
    have hterm : ∀ (a : Ω) (y : Fin N → Ω),
        prodProb q (e.symm (a, y)) * Real.log (prodProb q (e.symm (a, y)) / prodProb p (e.symm (a, y))) =
        (q a * Real.log (q a / p a)) * prodProb q y +
        q a * (prodProb q y * Real.log (prodProb q y / prodProb p y)) := by
      intro a y
      rw [hsplit q a y, hsplit p a y]
      by_cases hqa : q a = 0
      · simp [hqa]
      · by_cases hqy : prodProb q y = 0
        · simp [hqy]
        · have hqa_pos : 0 < q a := lt_of_le_of_ne (hq.1 a) (Ne.symm hqa)
          have hqy_pos : 0 < prodProb q y :=
            lt_of_le_of_ne (Finset.prod_nonneg fun i _ => hq.1 (y i)) (Ne.symm hqy)
          have hpy_pos : 0 < prodProb p y := Finset.prod_pos fun i _ => hp_pos (y i)
          have hdiv : q a * prodProb q y / (p a * prodProb p y) =
              (q a / p a) * (prodProb q y / prodProb p y) := by ring
          rw [hdiv, Real.log_mul (ne_of_gt (div_pos hqa_pos (hp_pos a)))
            (ne_of_gt (div_pos hqy_pos hpy_pos))]
          ring
    simp_rw [hterm, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, sum_prodProb_eq_one hq, mul_one]
    rw [← Finset.sum_mul, hq.2, one_mul]
    change klDiv q p + klDiv (prodProb (N := N) q) (prodProb (N := N) p) = ((N + 1 : ℕ) : ℝ) * klDiv q p
    rw [ih]
    push_cast; ring

/-- **Binary KL Data-Processing Inequality**: for any finite sample space `α`, probability
distributions `q, p` with `p > 0`, and event `S : Finset α`, letting `a = ∑_{x ∈ S} q x`
and `b = ∑_{x ∈ S} p x` with `0 < b`:
`-Real.log 2 - a * Real.log b ≤ K(q ‖ p)`. -/
public theorem binary_kl_data_processing {α : Type*} [Fintype α] [DecidableEq α]
    {q p : α → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x)
    (S : Finset α) (hb : 0 < ∑ x ∈ S, p x) :
    let a := ∑ x ∈ S, q x
    let b := ∑ x ∈ S, p x;
    (-Real.log 2) - a * Real.log b ≤ klDiv q p := by
  intro a b
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun x _ => hq.1 x
  have ha_le1 : a ≤ 1 := by
    calc a ≤ ∑ x : α, q x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun x _ _ => hq.1 x
      _ = 1 := hq.2
  have hb_le1 : b ≤ 1 := by
    calc b ≤ ∑ x : α, p x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun x _ _ => hp.1 x
      _ = 1 := hp.2
  -- Log-sum inequality on any subset `T`: `∑_{x ∈ T} q x log(q x / p x) ≥ (∑_T q) log((∑_T q) / (∑_T p))`:
  have hlogsum : ∀ T : Finset α, 0 < ∑ x ∈ T, p x →
      (∑ x ∈ T, q x) * Real.log ((∑ x ∈ T, q x) / (∑ x ∈ T, p x)) ≤
        ∑ x ∈ T, q x * Real.log (q x / p x) := by
    intro T hT_p
    let aT := ∑ x ∈ T, q x
    let bT := ∑ x ∈ T, p x
    have haT_nn : 0 ≤ aT := Finset.sum_nonneg fun x _ => hq.1 x
    rcases eq_or_lt_of_le haT_nn with haT0 | haT_pos
    · have hq0 : ∀ x ∈ T, q x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq.1 x).mp haT0.symm
      rw [show ∑ x ∈ T, q x = 0 from haT0.symm, zero_mul]
      rw [Finset.sum_eq_zero fun x hx => by rw [hq0 x hx, zero_mul]]
    · have hterm : ∀ x ∈ T,
          (aT / bT) * (q x * (bT / aT) - p x) ≤ q x * Real.log (q x / p x) - q x * Real.log (aT / bT) := by
        intro x _
        rcases eq_or_lt_of_le (hq.1 x) with hqx0 | hqx_pos
        · rw [← hqx0]
          simp only [zero_mul, zero_sub, sub_zero]
          have : 0 ≤ (aT / bT) * p x := mul_nonneg (div_nonneg (le_of_lt haT_pos) (le_of_lt hT_p)) (hp.1 x)
          linarith
        · have hratio : 0 < (p x * aT) / (q x * bT) :=
            div_pos (mul_pos (hp_pos x) haT_pos) (mul_pos hqx_pos hT_p)
          have hlog := Real.log_le_sub_one_of_pos hratio
          have hflip : Real.log (q x / p x) - Real.log (aT / bT) =
              -Real.log ((p x * aT) / (q x * bT)) := by
            rw [Real.log_div (ne_of_gt hqx_pos) (ne_of_gt (hp_pos x)),
              Real.log_div (ne_of_gt haT_pos) (ne_of_gt hT_p),
              Real.log_div (ne_of_gt (mul_pos (hp_pos x) haT_pos)) (ne_of_gt (mul_pos hqx_pos hT_p)),
              Real.log_mul (ne_of_gt (hp_pos x)) (ne_of_gt haT_pos),
              Real.log_mul (ne_of_gt hqx_pos) (ne_of_gt hT_p)]
            ring
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hqx_pos)
          have hbT_ne : bT ≠ 0 := ne_of_gt hT_p
          have hsimp : q x * ((p x * aT) / (q x * bT) - 1) = -((aT / bT) * (q x * (bT / aT) - p x)) := by
            field_simp [ne_of_gt hqx_pos, ne_of_gt haT_pos, hbT_ne]; ring
          have hL : q x * Real.log (q x / p x) - q x * Real.log (aT / bT) =
              -(q x * Real.log ((p x * aT) / (q x * bT))) := by
            calc q x * Real.log (q x / p x) - q x * Real.log (aT / bT)
                = q x * (Real.log (q x / p x) - Real.log (aT / bT)) := by ring
              _ = -(q x * Real.log ((p x * aT) / (q x * bT))) := by rw [hflip]; ring
          linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul] at hsum
      have hzero : (aT / bT) * (aT * (bT / aT) - bT) = 0 := by
        field_simp [ne_of_gt haT_pos, ne_of_gt hT_p]; ring
      change (aT / bT) * (aT * (bT / aT) - bT) ≤
        (∑ x ∈ T, q x * Real.log (q x / p x)) - aT * Real.log (aT / bT) at hsum
      rw [hzero] at hsum
      linarith
  -- Split `klDiv q p = ∑_S + ∑_{Sᶜ}`:
  have hsplit : klDiv q p =
      (∑ x ∈ S, q x * Real.log (q x / p x)) + (∑ x ∈ Sᶜ, q x * Real.log (q x / p x)) := by
    unfold klDiv
    rw [Finset.sum_add_sum_compl]
  have hcomp_q : ∑ x ∈ Sᶜ, q x = 1 - a := by
    have := Finset.sum_add_sum_compl S q
    linarith [hq.2]
  have hcomp_p : ∑ x ∈ Sᶜ, p x = 1 - b := by
    have := Finset.sum_add_sum_compl S p
    linarith [hp.2]
  -- Binary entropy bound `a log a + (1 - a) log(1 - a) ≥ -log 2`:
  have hbin_ent : -Real.log 2 ≤ a * Real.log a + (1 - a) * Real.log (1 - a) := by
    let qb : Fin 2 → ℝ := ![a, 1 - a]
    let pb : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hqb : IsProbDist qb := by
      refine ⟨fun i => by fin_cases i <;> simp [qb] <;> linarith, ?_⟩
      simp [qb, Fin.sum_univ_two]
    have hpb : IsProbDist pb := by
      refine ⟨fun i => by fin_cases i <;> norm_num [pb], ?_⟩
      simp [pb, Fin.sum_univ_two]; norm_num
    have hpb_pos : ∀ i : Fin 2, 0 < pb i := fun i => by fin_cases i <;> norm_num [pb]
    have hkl := klDiv_nonneg hqb hpb hpb_pos
    unfold klDiv at hkl
    rw [Fin.sum_univ_two] at hkl
    simp only [qb, pb, Matrix.cons_val_zero, Matrix.cons_val_one] at hkl
    have hd1 : a / (1 / 2 : ℝ) = a * 2 := by ring
    have hd2 : (1 - a) / (1 / 2 : ℝ) = (1 - a) * 2 := by ring
    rw [hd1, hd2] at hkl
    have h1 : a * Real.log (a * 2) = a * Real.log a + a * Real.log 2 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [Real.log_mul ha0 (by norm_num)]; ring
    have h2 : (1 - a) * Real.log ((1 - a) * 2) = (1 - a) * Real.log (1 - a) + (1 - a) * Real.log 2 := by
      by_cases ha1 : 1 - a = 0
      · simp [ha1]
      · rw [Real.log_mul ha1 (by norm_num)]; ring
    linarith
  have hS := hlogsum S hb
  have hS_rew : a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · rw [Real.log_div ha0 (ne_of_gt hb)]; ring
  by_cases hb1 : b = 1
  · -- Then `Sᶜ = ∅` (since `p > 0`), so `a = 1`:
    have hSc_empty : Sᶜ = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : 0 < ∑ y ∈ Sᶜ, p y :=
        lt_of_lt_of_le (hp_pos x) (Finset.single_le_sum (fun y _ => hp.1 y) hx)
      linarith
    have ha1 : a = 1 := by
      have : ∑ x ∈ Sᶜ, q x = 0 := by rw [hSc_empty, Finset.sum_empty]
      linarith
    have hSc_sum : ∑ x ∈ Sᶜ, q x * Real.log (q x / p x) = 0 := by rw [hSc_empty, Finset.sum_empty]
    rw [hsplit, hSc_sum, add_zero, hb1, Real.log_one, mul_zero, sub_zero]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hkl_nn : 0 ≤ klDiv q p := klDiv_nonneg hq hp hp_pos
    linarith
  · have h1b_pos : 0 < 1 - b := lt_of_le_of_ne (by linarith) (fun h => hb1 (by linarith))
    have hSc := hlogsum Sᶜ (by rw [hcomp_p]; exact h1b_pos)
    rw [hcomp_q, hcomp_p] at hSc
    have hSc_rew : (1 - a) * Real.log ((1 - a) / (1 - b)) =
        (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b) := by
      by_cases ha1 : 1 - a = 0
      · simp [ha1]
      · rw [Real.log_div ha1 (ne_of_gt h1b_pos)]; ring
    have hlog1b : Real.log (1 - b) ≤ 0 := Real.log_nonpos (le_of_lt h1b_pos) (by linarith)
    have hterm_nn : 0 ≤ -(1 - a) * Real.log (1 - b) := by nlinarith
    linarith

/-- **Lemma 1 (Appendix Eq. A.1, p. 9 of arXiv:1009.2164v2 — Bahadur's Converse Bound)**:
For any parameter family `p` (`p θ > 0`), any estimator sequence `θ_est`, and any alternative
parameter `θ'` whose error event `E_N = {x^N | Δ(θ_est N x^N, θ) > ε²}` has probability
`P_{θ'}^{(N)}(E_N) → 1` (guaranteed whenever `θ_est` is consistent in a continuous
pseudo-distance `Δ` and `Δ(θ', θ) > ε²`):
for every `η > 0`, eventually `-K(p_{θ'} ‖ p_θ) - η ≤ (1 / N) log P_θ^{(N)}(E_N)`. -/
public theorem lemma1_bahadur_converse {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p : (Fin k → ℝ) → Ω → ℝ) (θ θ' : Fin k → ℝ)
    (hpθ : IsProbDist (p θ)) (hpθ_pos : ∀ a, 0 < p θ a)
    (hpθ' : IsProbDist (p θ'))
    (E : ∀ N : ℕ, Finset (Fin N → Ω))
    (hcons : Tendsto (fun N => ∑ x ∈ E N, prodProb (p θ') x) atTop (nhds 1)) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      0 < ∑ x ∈ E N, prodProb (p θ) x ∧
      -klDiv (p θ') (p θ) - η ≤ (1 / (N : ℝ)) * Real.log (∑ x ∈ E N, prodProb (p θ) x) := by
  intro η hη
  let K := klDiv (p θ') (p θ)
  have hK_nn : 0 ≤ K := klDiv_nonneg hpθ' hpθ hpθ_pos
  -- Choose `δ ∈ (0, 1/2)` small enough so `(K + η/4) / (1 - δ) ≤ K + η`:
  let δ : ℝ := min (1 / 2) (η / (2 * (K + η + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcons) δ hδ_pos
  -- Choose `N₂` large enough so `Real.log 2 / N ≤ η / 4`:
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * Real.log 2 / η + 1)
  refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have ha_close := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at ha_close
  let a := ∑ x ∈ E N, prodProb (p θ') x
  let b := ∑ x ∈ E N, prodProb (p θ) x
  have ha_ge : 1 - δ < a := by linarith [ha_close.1]
  have ha_pos : 0 < a := lt_trans h1δ_pos ha_ge
  -- Since `a > 0`, `E N` is nonempty, and `p θ > 0` gives `b > 0`:
  have hE_ne : (E N).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have ha0 : a = 0 := by dsimp only [a]; rw [hempty, Finset.sum_empty]
    linarith
  obtain ⟨x₀, hx₀⟩ := hE_ne
  have hb_pos : 0 < b :=
    lt_of_lt_of_le (Finset.prod_pos fun i _ => hpθ_pos (x₀ i))
      (Finset.single_le_sum (fun x _ => Finset.prod_nonneg fun i _ => hpθ.1 (x i)) hx₀)
  refine ⟨hb_pos, ?_⟩
  have hprod_p : IsProbDist (prodProb (N := N) (p θ)) :=
    ⟨fun x => Finset.prod_nonneg fun i _ => hpθ.1 (x i), sum_prodProb_eq_one hpθ⟩
  have hprod_p_pos : ∀ x : Fin N → Ω, 0 < prodProb (p θ) x :=
    fun x => Finset.prod_pos fun i _ => hpθ_pos (x i)
  have hprod_p' : IsProbDist (prodProb (N := N) (p θ')) :=
    ⟨fun x => Finset.prod_nonneg fun i _ => hpθ'.1 (x i), sum_prodProb_eq_one hpθ'⟩
  have hdp := binary_kl_data_processing hprod_p' hprod_p hprod_p_pos (E N) hb_pos
  rw [klDiv_prodProb N hpθ' hpθ_pos] at hdp
  -- From `-log 2 - a * log b ≤ N * K`:
  have h1 : -(a * Real.log b) ≤ (N : ℝ) * K + Real.log 2 := by linarith
  have hlogb_nonpos : Real.log b ≤ 0 := by
    have hb_le1 : b ≤ 1 := by
      calc b ≤ ∑ x : Fin N → Ω, prodProb (p θ) x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun x _ _ => Finset.prod_nonneg fun i _ => hpθ.1 (x i)
        _ = 1 := sum_prodProb_eq_one hpθ
    exact Real.log_nonpos (le_of_lt hb_pos) hb_le1
  have hlog2_N : Real.log 2 / (N : ℝ) ≤ η / 4 := by
    have hN_ge : (N₂ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    rw [div_le_iff₀ hN_real_pos]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 4 * Real.log 2 / η < (N : ℝ) := lt_of_lt_of_le (by linarith) hN_ge
    have h3 : 4 * Real.log 2 < (N : ℝ) * η := (div_lt_iff₀ hη).mp h2
    linarith
  have h2 : -(1 - δ) * Real.log b ≤ (N : ℝ) * (K + η / 4) := by
    have hle_a : -(1 - δ) * Real.log b ≤ -a * Real.log b := by nlinarith
    have h3 : (N : ℝ) * K + Real.log 2 ≤ (N : ℝ) * (K + η / 4) := by
      have hmul := (div_le_iff₀ hN_real_pos).mp hlog2_N
      linarith
    linarith
  have h3 : -((1 / (N : ℝ)) * Real.log b) ≤ (K + η / 4) / (1 - δ) := by
    rw [le_div_iff₀ h1δ_pos]
    have hmul : (-(1 / (N : ℝ) * Real.log b)) * (1 - δ) = (-(1 - δ) * Real.log b) / (N : ℝ) := by ring
    rw [hmul, div_le_iff₀ hN_real_pos]
    linarith
  have h4 : (K + η / 4) / (1 - δ) ≤ K + η := by
    rw [div_le_iff₀ h1δ_pos]
    have hδ_bound : δ ≤ η / (2 * (K + η + 1)) := min_le_right _ _
    have hδ_mul : δ * (2 * (K + η + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp hδ_bound
    nlinarith
  linarith

/-! ### Lemma 4 (Eqs. A.21–A.33): Exponential Consistency of Maximum Likelihood Estimator -/

/-- **Lemma 4 (Appendix Eqs. A.21–A.33, p. 11 of arXiv:1009.2164v2)**:
If every empirical distribution `q ∈ D_{θ, ε}` (i.e. `Δ(θ_q, θ) > ε²`) satisfies
`K(q ‖ p_θ) ≥ c_ε > 0`, then:
1. Non-asymptotic Sanov bound: `P_θ^{(N)}(Δ(θ_N^{ml}, θ) > ε²) ≤ (N+1)^{|Ω|} exp(-N c_ε)`;
2. Exponential decay (Eq. A.33): `∃ ν ∈ (0, 1), ∃ N₀, ∀ N ≥ N₀, P_θ^{(N)}(...) < ν^N`;
3. Weak consistency (Eq. A.21): `P_θ^{(N)}(Δ(θ_N^{ml}, θ) > ε²) → 0` as `N → ∞`. -/
public theorem lemma4_mle_exponential_consistency {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p : Ω → ℝ) (hp_pos : ∀ a, 0 < p a)
    (θ_ml : (Ω → ℝ) → (Fin k → ℝ)) (θ : Fin k → ℝ) (Δ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (ε c_ε : ℝ) (hc_pos : 0 < c_ε)
    (hsep : ∀ q : Ω → ℝ, IsProbDist q → ε ^ 2 < Δ (θ_ml q) θ → c_ε ≤ klDiv q p) :
    let D_set : Set (Ω → ℝ) := { q | ε ^ 2 < Δ (θ_ml q) θ }
    (∀ N : ℕ, 0 < N → sanovProb p N D_set ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * c_ε)) ∧
    (∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, sanovProb p N D_set < ν ^ N) ∧
    Tendsto (fun N => sanovProb p N D_set) atTop (nhds 0) := by
  intro D_set
  have hsanov : ∀ N : ℕ, 0 < N →
      sanovProb p N D_set ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * c_ε) :=
    fun N hN => sanov_nonasymp_upper_bound hN hp_pos D_set c_ε hsep
  let ν := Real.exp (-c_ε / 2)
  have hν_pos : 0 < ν := Real.exp_pos _
  have hν_lt1 : ν < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_decay : ∃ N₀ : ℕ, ∀ N ≥ N₀, sanovProb p N D_set < ν ^ N := by
    let m := (Fintype.card Ω : ℝ)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((8 * (m + 1) / c_ε) ^ 2 + 1)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hlog := log_succ_div_le_four_div_sqrt hN_pos
    have hN_gt : (8 * (m + 1) / c_ε) ^ 2 < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    have hsqrt_gt : 8 * (m + 1) / c_ε < Real.sqrt (N : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hm_log : m * Real.log ((N + 1 : ℕ) : ℝ) < (N : ℝ) * (c_ε / 2) := by
      have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) / Real.sqrt (N : ℝ) := by
        have := (div_le_iff₀ hN_real).mp hlog
        linarith [show 4 / Real.sqrt (N : ℝ) * (N : ℝ) = 4 * (N : ℝ) / Real.sqrt (N : ℝ) by ring]
      have h2 : 4 * (m + 1) / Real.sqrt (N : ℝ) < c_ε / 2 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_real)]
        have h3 := (div_lt_iff₀ hc_pos).mp hsqrt_gt
        linarith
      have h3 : m * (4 * (N : ℝ) / Real.sqrt (N : ℝ)) < (N : ℝ) * (c_ε / 2) := by
        have hm_le : m ≤ m + 1 := by linarith
        have h4 : m * (4 / Real.sqrt (N : ℝ)) ≤ (m + 1) * (4 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
        have h5 : (m + 1) * (4 / Real.sqrt (N : ℝ)) < c_ε / 2 := by
          simpa [mul_div_assoc', mul_comm] using h2
        have h6 : m * (4 * (N : ℝ) / Real.sqrt (N : ℝ)) = (N : ℝ) * (m * (4 / Real.sqrt (N : ℝ))) := by ring
        rw [h6]
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h4 h5) hN_real
      have h4 : m * Real.log ((N + 1 : ℕ) : ℝ) ≤ m * (4 * (N : ℝ) / Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith
    have hpow_exp : ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) =
        Real.exp (m * Real.log ((N + 1 : ℕ) : ℝ)) := by
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN1_pos, mul_comm]
    have hνN : ν ^ N = Real.exp (-(N : ℝ) * (c_ε / 2)) := by
      dsimp only [ν]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    calc sanovProb p N D_set
        ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * c_ε) := hsanov N hN_pos
      _ = Real.exp (m * Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) * c_ε) := by
          rw [hpow_exp, ← Real.exp_add]; ring_nf
      _ < Real.exp (-(N : ℝ) * (c_ε / 2)) := Real.exp_lt_exp.mpr (by linarith)
      _ = ν ^ N := hνN.symm
  have htend : Tendsto (fun N => sanovProb p N D_set) atTop (nhds 0) := by
    obtain ⟨N₀, hN₀⟩ := hexp_decay
    refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hν_pos) hν_lt1)
    · refine Filter.Eventually.of_forall fun N => ?_
      unfold sanovProb
      exact Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => le_of_lt (hp_pos (x i))
    · rw [Filter.eventually_atTop]
      exact ⟨N₀, fun N hN => le_of_lt (hN₀ N hN)⟩
  exact ⟨hsanov, ⟨ν, hν_pos, hν_lt1, hexp_decay⟩, htend⟩

/-! ### Repaired Score-Projection Proof of Lemma 5 & Theorem 1 (Linear Quantum Models) -/

/-- Classical Fisher matrix `F_s = ∑_{x ∈ Ω} (1 / p_s(x)) • (w(x) w(x)ᵀ)` of a linear
tomographic model `p_s(x) = v(x) + s · w(x)` (Appendix Eqs. A.50–A.51, p. 12). -/
public def fisherMatrixLinear {Ω : Type*} [Fintype Ω] {k : ℕ}
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ) (s : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun α β => ∑ x : Ω, w x α * w x β / (v x + s ⬝ᵥ w x)

/-- Quadratic form identity for `fisherMatrixLinear`:
`u ⬝ᵥ F_s *ᵥ u = ∑_{x ∈ Ω} (u · w(x))² / p_s(x)`. -/
public theorem quadForm_fisherMatrixLinear {Ω : Type*} [Fintype Ω] {k : ℕ}
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ) (s u : Fin k → ℝ) :
    u ⬝ᵥ (fisherMatrixLinear v w s).mulVec u =
      ∑ x : Ω, (u ⬝ᵥ w x) ^ 2 / (v x + s ⬝ᵥ w x) := by
  simp only [dotProduct, Matrix.mulVec, fisherMatrixLinear, Matrix.of_apply]
  have hL : (∑ α : Fin k, u α * ∑ β : Fin k, (∑ x : Ω, w x α * w x β / (v x + ∑ γ, s γ * w x γ)) * u β) =
      ∑ x : Ω, (∑ α : Fin k, ∑ β : Fin k, u α * w x α * (u β * w x β)) / (v x + ∑ γ, s γ * w x γ) := by
    have h1 : ∀ α : Fin k,
        u α * (∑ β : Fin k, (∑ x : Ω, w x α * w x β / (v x + ∑ γ, s γ * w x γ)) * u β) =
        ∑ x : Ω, ∑ β : Fin k, u α * w x α * (u β * w x β) / (v x + ∑ γ, s γ * w x γ) := by
      intro α
      rw [Finset.mul_sum]
      have h2 : ∀ β : Fin k,
          u α * ((∑ x : Ω, w x α * w x β / (v x + ∑ γ, s γ * w x γ)) * u β) =
          ∑ x : Ω, u α * w x α * (u β * w x β) / (v x + ∑ γ, s γ * w x γ) := fun β => by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [h2]
      exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_div]
  rw [hL]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]

/-- `fisherMatrixLinear` is symmetric and positive semidefinite whenever `p_s(x) > 0`. -/
public theorem fisherMatrixLinear_posSemidef {Ω : Type*} [Fintype Ω] {k : ℕ}
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ) (s : Fin k → ℝ)
    (hp_pos : ∀ x : Ω, 0 < v x + s ⬝ᵥ w x) :
    (fisherMatrixLinear v w s).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u => ?_⟩
  · ext α β
    simp only [Matrix.conjTranspose_apply, star_trivial, fisherMatrixLinear, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => by ring
  · have h := quadForm_fisherMatrixLinear v w s u
    simp only [star_trivial]
    rw [h]
    exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_pos x))

/-- **Exact Score-Projection Inequality (Repaired Proof of Lemma 5 / Theorem 1)**:
For any linear tomographic model `p_s(x) = v(x) + s · w(x)` with `∑_x w(x) = 0`, any true
parameter `s` with `p_s(x) > 0`, and any empirical distribution `q` whose interior MLE `s_q`
satisfies the exact first-order score equation `∑_x q(x) w(x) / p_{s_q}(x) = 0` together with
relative closeness `|p_{s_q}(x)/p_s(x) - 1| ≤ δ` (`0 ≤ δ < 1`) and `q(x) ≤ (1 + δ') p_s(x)` (`0 ≤ δ'`):
`((1 - δ) / (2 * (1 + δ) * (1 + δ'))) * ((s_q - s) ⬝ᵥ F_s *ᵥ (s_q - s)) ≤ K(q ‖ p_s)`.

This bypasses the faulty Eq. (A.35) (`j = 3`) in Appendix A of arXiv:1009.2164v2 and proves
that overcomplete empirical distributions `q ∈ A_3` cannot beat the asymptotic Fisher rate
`1 / σ₁(√H_s F_s⁻¹ √H_s)` as `ε → 0`. -/
public theorem mle_score_projection_lower_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ) (s s_q : Fin k → ℝ) (q : Ω → ℝ)
    (hw_sum : ∀ α : Fin k, ∑ x : Ω, w x α = 0)
    (hp_s : IsProbDist (fun x => v x + s ⬝ᵥ w x))
    (hp_s_pos : ∀ x : Ω, 0 < v x + s ⬝ᵥ w x)
    (hq : IsProbDist q)
    (hscore : ∀ α : Fin k, ∑ x : Ω, q x * w x α / (v x + s_q ⬝ᵥ w x) = 0)
    (δ δ' : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hδ'0 : 0 ≤ δ')
    (hclose_s : ∀ x : Ω, (1 - δ) * (v x + s ⬝ᵥ w x) ≤ v x + s_q ⬝ᵥ w x ∧
      v x + s_q ⬝ᵥ w x ≤ (1 + δ) * (v x + s ⬝ᵥ w x))
    (hclose_q : ∀ x : Ω, q x ≤ (1 + δ') * (v x + s ⬝ᵥ w x)) :
    ((1 - δ) / (2 * (1 + δ) * (1 + δ'))) * ((s_q - s) ⬝ᵥ (fisherMatrixLinear v w s).mulVec (s_q - s)) ≤
      klDiv q (fun x => v x + s ⬝ᵥ w x) := by
  let p_s := fun x => v x + s ⬝ᵥ w x
  let p_sq := fun x => v x + s_q ⬝ᵥ w x
  let Δ := s_q - s
  have hp_sq_pos : ∀ x : Ω, 0 < p_sq x := fun x =>
    lt_of_lt_of_le (mul_pos (by linarith) (hp_s_pos x)) (hclose_s x).1
  -- Exact identity `p_sq x = p_s x + Δ · w x`:
  have hp_diff : ∀ x : Ω, p_sq x = p_s x + Δ ⬝ᵥ w x := fun x => by
    dsimp only [p_sq, p_s, Δ]
    rw [sub_dotProduct]; ring
  -- Contract the score equation with `Δ`:
  -- `0 = ∑_x q(x) (Δ·w(x)) / p_sq(x) = ∑_x (q(x) - p_s(x)) (Δ·w(x)) / p_sq(x) + ∑_x (p_sq(x) - Δ·w(x)) (Δ·w(x)) / p_sq(x)`
  -- and `∑_x Δ·w(x) = 0`, so `∑_x (Δ·w(x))² / p_sq(x) = ∑_x (q(x) - p_s(x)) (Δ·w(x)) / p_sq(x)`!
  have hΔw_sum : ∑ x : Ω, Δ ⬝ᵥ w x = 0 := by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← Finset.mul_sum, hw_sum α, mul_zero]
  have hscore_Δ : ∑ x : Ω, q x * (Δ ⬝ᵥ w x) / p_sq x = 0 := by
    have h1 : ∀ x : Ω, q x * (Δ ⬝ᵥ w x) / p_sq x = ∑ α : Fin k, Δ α * (q x * w x α / p_sq x) := by
      intro x
      simp only [dotProduct, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← Finset.mul_sum, hscore α, mul_zero]
  have hquad_eq : ∑ x : Ω, (Δ ⬝ᵥ w x) ^ 2 / p_sq x =
      ∑ x : Ω, (q x - p_s x) * (Δ ⬝ᵥ w x) / p_sq x := by
    have hterm : ∀ x : Ω, (q x - p_s x) * (Δ ⬝ᵥ w x) / p_sq x =
        q x * (Δ ⬝ᵥ w x) / p_sq x - Δ ⬝ᵥ w x + (Δ ⬝ᵥ w x) ^ 2 / p_sq x := by
      intro x
      have hne : p_sq x ≠ 0 := ne_of_gt (hp_sq_pos x)
      have hps : p_s x = p_sq x - Δ ⬝ᵥ w x := by linarith [hp_diff x]
      rw [hps]; field_simp [hne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hscore_Δ, hΔw_sum, sub_zero, zero_add]
  -- Apply Cauchy–Schwarz with weight `√p_s(x)`:
  let Qsq := ∑ x : Ω, (Δ ⬝ᵥ w x) ^ 2 / p_sq x
  let Chi2 := ∑ x : Ω, (q x - p_s x) ^ 2 / p_s x
  have hQsq_nn : 0 ≤ Qsq := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_sq_pos x))
  have hCS : Qsq ^ 2 ≤ Chi2 * (∑ x : Ω, p_s x * (Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Ω => (q x - p_s x) / Real.sqrt (p_s x))
      (fun x : Ω => Real.sqrt (p_s x) * (Δ ⬝ᵥ w x) / p_sq x)
    have hL : (∑ x : Ω, ((q x - p_s x) / Real.sqrt (p_s x)) *
        (Real.sqrt (p_s x) * (Δ ⬝ᵥ w x) / p_sq x)) = Qsq := by
      dsimp only [Qsq]
      rw [hquad_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : Real.sqrt (p_s x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hp_s_pos x))
      field_simp [hs]
    have hR1 : (∑ x : Ω, ((q x - p_s x) / Real.sqrt (p_s x)) ^ 2) = Chi2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (hp_s_pos x))]
    have hR2 : (∑ x : Ω, (Real.sqrt (p_s x) * (Δ ⬝ᵥ w x) / p_sq x) ^ 2) =
        ∑ x : Ω, p_s x * (Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt (hp_s_pos x))]
    rw [hL, hR1, hR2] at h1
    exact h1
  -- Bound `p_s x / p_sq x ≤ 1 / (1 - δ)`:
  have hratio_le : ∑ x : Ω, p_s x * (Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2 ≤ (1 / (1 - δ)) * Qsq := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : p_s x ≤ p_sq x / (1 - δ) := (le_div_iff₀ (by linarith : 0 < 1 - δ)).mpr (by linarith [(hclose_s x).1])
    have h2 : p_s x * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2) ≤ (p_sq x / (1 - δ)) * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have h3 : (p_sq x / (1 - δ)) * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2) =
        1 / (1 - δ) * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x) := by
      field_simp [ne_of_gt (hp_sq_pos x), show 1 - δ ≠ 0 by linarith]
    have h4 : p_s x * (Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2 = p_s x * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x ^ 2) := by ring
    linarith
  have hQsq_le_Chi2 : (1 - δ) * Qsq ≤ Chi2 := by
    rcases eq_or_lt_of_le hQsq_nn with h0 | hpos
    · rw [← h0, mul_zero]; exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_s_pos x))
    · have hChi2_nn : 0 ≤ Chi2 := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_s_pos x))
      have h1 : Qsq ^ 2 ≤ Chi2 * ((1 / (1 - δ)) * Qsq) :=
        le_trans hCS (mul_le_mul_of_nonneg_left hratio_le hChi2_nn)
      have h2 : Qsq ≤ Chi2 / (1 - δ) := by
        have h3 : Qsq * Qsq ≤ (Chi2 / (1 - δ)) * Qsq := by
          have : Chi2 * (1 / (1 - δ) * Qsq) = (Chi2 / (1 - δ)) * Qsq := by ring
          linarith [sq Qsq]
        exact le_of_mul_le_mul_right h3 hpos
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).mp h2
  -- Compare `F_s` with `F_{s_q}`: `p_sq x ≤ (1 + δ) p_s x ⇒ Δᵀ F_s Δ ≤ (1 + δ) Qsq`:
  have hFs_le : Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ ≤ (1 + δ) * Qsq := by
    rw [quadForm_fisherMatrixLinear, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : p_sq x ≤ (1 + δ) * p_s x := (hclose_s x).2
    have h2 : 1 / p_s x ≤ (1 + δ) / p_sq x := by
      rw [div_le_div_iff₀ (hp_s_pos x) (hp_sq_pos x), one_mul]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Δ ⬝ᵥ w x))
    calc (Δ ⬝ᵥ w x) ^ 2 / p_s x = (Δ ⬝ᵥ w x) ^ 2 * (1 / p_s x) := by ring
      _ ≤ (Δ ⬝ᵥ w x) ^ 2 * ((1 + δ) / p_sq x) := h3
      _ = (1 + δ) * ((Δ ⬝ᵥ w x) ^ 2 / p_sq x) := by ring
  -- Combine with local KL lower bound `(1 / (2 (1 + δ'))) Chi2 ≤ klDiv q p_s`:
  have hkl := (klDiv_local_quadratic_bounds hq hp_s hp_s_pos).1 δ' hδ'0 hclose_q
  have hstep : ((1 - δ) / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ) ≤ Chi2 := by
    have h1 : (1 / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ) ≤ Qsq := by
      rw [one_div, inv_mul_le_iff₀ (by linarith)]; exact hFs_le
    have h2 : (1 - δ) * ((1 / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ)) ≤ (1 - δ) * Qsq :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 - δ) * ((1 / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ)) =
        ((1 - δ) / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ) := by ring
    linarith
  have hfinal : ((1 - δ) / (2 * (1 + δ) * (1 + δ'))) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ) ≤
      (1 / (2 * (1 + δ'))) * Chi2 := by
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 1 / (2 * (1 + δ')))
    have heq : (1 / (2 * (1 + δ'))) * (((1 - δ) / (1 + δ)) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ)) =
        ((1 - δ) / (2 * (1 + δ) * (1 + δ'))) * (Δ ⬝ᵥ (fisherMatrixLinear v w s).mulVec Δ) := by
      field_simp [show 1 + δ ≠ 0 by linarith, show 1 + δ' ≠ 0 by linarith]
    linarith
  exact le_trans hfinal hkl

/-- Automatic second-order Taylor expansion of `K(p_s ‖ p_{s₀})` for any linear quantum
tomographic model `p_s(x) = v(x) + s · w(x)` (proved directly from `klDiv_local_quadratic_bounds`,
requiring no external smoothness hypothesis!). -/
public theorem linear_model_klDiv_second_order {Ω : Type*} [Fintype Ω] {k : ℕ}
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ) (s₀ : Fin k → ℝ)
    (hp_s0 : IsProbDist (fun x => v x + s₀ ⬝ᵥ w x))
    (hp_s0_pos : ∀ x : Ω, 0 < v x + s₀ ⬝ᵥ w x)
    (hw_sum : ∀ α : Fin k, ∑ x : Ω, w x α = 0) :
    ∃ r₀ C_K : ℝ, 0 < r₀ ∧ 0 ≤ C_K ∧
      ∀ s : Fin k → ℝ, sqNorm (s - s₀) < r₀ ^ 2 →
        IsProbDist (fun x => v x + s ⬝ᵥ w x) ∧
        |klDiv (fun x => v x + s ⬝ᵥ w x) (fun x => v x + s₀ ⬝ᵥ w x) -
          (1 / 2) * ((s - s₀) ⬝ᵥ (fisherMatrixLinear v w s₀).mulVec (s - s₀))| ≤
          C_K * (Real.sqrt (sqNorm (s - s₀))) ^ 3 := by
  let p0 := fun x => v x + s₀ ⬝ᵥ w x
  -- Bound `M_w := ∑ x, (sqNorm (w x) + 1) / p0 x` and `L := ∑ x, (Real.sqrt (sqNorm (w x)) + 1) / p0 x`:
  let L : ℝ := 1 + ∑ x : Ω, Real.sqrt (sqNorm (w x)) / p0 x
  have hL_pos : 0 < L := by
    dsimp only [L]
    have hsum : 0 ≤ ∑ x : Ω, Real.sqrt (sqNorm (w x)) / p0 x :=
      Finset.sum_nonneg fun x _ => div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hp_s0_pos x))
    linarith
  let r₀ := 1 / (2 * L)
  have hr₀_pos : 0 < r₀ := by positivity
  let M_F : ℝ := ∑ x : Ω, sqNorm (w x) / p0 x
  have hMF_nn : 0 ≤ M_F :=
    Finset.sum_nonneg fun x _ => div_nonneg (sqNorm_nonneg _) (le_of_lt (hp_s0_pos x))
  let C_K := L * M_F
  refine ⟨r₀, C_K, hr₀_pos, mul_nonneg (le_of_lt hL_pos) hMF_nn, fun s hs => ?_⟩
  let Δ := s - s₀
  let ρ := Real.sqrt (sqNorm Δ)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < r₀ := by
    rw [← Real.sqrt_sq (le_of_lt hr₀_pos)]
    exact Real.sqrt_lt_sqrt (sqNorm_nonneg _) hs
  -- Cauchy–Schwarz: `|Δ · w x| ≤ ρ * √(sqNorm (w x))`:
  have hcs : ∀ x : Ω, |Δ ⬝ᵥ w x| ≤ ρ * Real.sqrt (sqNorm (w x)) := fun x => by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Δ (w x)
    have h2 : (∑ i : Fin k, Δ i ^ 2) = sqNorm Δ := Finset.sum_congr rfl fun i _ => sq (Δ i)
    have h3 : (∑ i : Fin k, (w x i) ^ 2) = sqNorm (w x) := Finset.sum_congr rfl fun i _ => sq (w x i)
    rw [h2, h3] at h1
    have h4 : (Δ ⬝ᵥ w x) ^ 2 ≤ (ρ * Real.sqrt (sqNorm (w x))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]
      exact h1
    have h5 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hρ_nn (Real.sqrt_nonneg _))] at h5
  let δ := L * ρ
  have hδ_nn : 0 ≤ δ := mul_nonneg (le_of_lt hL_pos) hρ_nn
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ, r₀] at hρ_lt ⊢
    have := mul_lt_mul_of_pos_left hρ_lt hL_pos
    have heq : L * (1 / (2 * L)) = 1 / 2 := by field_simp [ne_of_gt hL_pos]
    linarith
  have hrel : ∀ x : Ω, |Δ ⬝ᵥ w x| ≤ δ * p0 x := fun x => by
    have hle : Real.sqrt (sqNorm (w x)) / p0 x ≤ L := by
      dsimp only [L]
      have h1 := Finset.single_le_sum (f := fun y : Ω => Real.sqrt (sqNorm (w y)) / p0 y)
        (fun y _ => div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hp_s0_pos y))) (Finset.mem_univ x)
      linarith
    have h1 : Real.sqrt (sqNorm (w x)) ≤ L * p0 x := (div_le_iff₀ (hp_s0_pos x)).mp hle
    calc |Δ ⬝ᵥ w x| ≤ ρ * Real.sqrt (sqNorm (w x)) := hcs x
      _ ≤ ρ * (L * p0 x) := mul_le_mul_of_nonneg_left h1 hρ_nn
      _ = δ * p0 x := by dsimp only [δ]; ring
  have hps_prob : IsProbDist (fun x => v x + s ⬝ᵥ w x) := by
    refine ⟨fun x => ?_, ?_⟩
    · have h1 := (abs_le.mp (hrel x)).1
      have h2 : v x + s ⬝ᵥ w x = p0 x + Δ ⬝ᵥ w x := by dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
      nlinarith [hp_s0_pos x]
    · have h1 : ∀ x : Ω, v x + s ⬝ᵥ w x = p0 x + Δ ⬝ᵥ w x := fun x => by
        dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hp0_sum : ∑ x : Ω, p0 x = 1 := hp_s0.2
      have h0 : ∑ x : Ω, Δ ⬝ᵥ w x = 0 := by
        simp only [dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun α _ => by rw [← Finset.mul_sum, hw_sum α, mul_zero]
      linarith
  refine ⟨hps_prob, ?_⟩
  have hbounds := klDiv_local_quadratic_bounds hps_prob hp_s0 hp_s0_pos
  have hle_all : ∀ x : Ω, v x + s ⬝ᵥ w x ≤ (1 + δ) * p0 x := fun x => by
    have h1 := (abs_le.mp (hrel x)).2
    have h2 : v x + s ⬝ᵥ w x = p0 x + Δ ⬝ᵥ w x := by dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
    linarith
  have hge_all : ∀ x : Ω, (1 - δ) * p0 x ≤ v x + s ⬝ᵥ w x := fun x => by
    have h1 := (abs_le.mp (hrel x)).1
    have h2 : v x + s ⬝ᵥ w x = p0 x + Δ ⬝ᵥ w x := by dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
    linarith
  have hlow := hbounds.1 δ hδ_nn hle_all
  have hupp := hbounds.2 δ hδ_nn (by linarith) hge_all
  have hchi_eq : (∑ x : Ω, ((v x + s ⬝ᵥ w x) - p0 x) ^ 2 / p0 x) =
      Δ ⬝ᵥ (fisherMatrixLinear v w s₀).mulVec Δ := by
    rw [quadForm_fisherMatrixLinear]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : (v x + s ⬝ᵥ w x) - p0 x = Δ ⬝ᵥ w x := by dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
    rw [h2]
  rw [hchi_eq] at hlow hupp
  let Q := Δ ⬝ᵥ (fisherMatrixLinear v w s₀).mulVec Δ
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q]; rw [quadForm_fisherMatrixLinear]
    exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_s0_pos x))
  have hQ_le : Q ≤ M_F * ρ ^ 2 := by
    dsimp only [Q, M_F]; rw [quadForm_fisherMatrixLinear, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (Δ ⬝ᵥ w x) ^ 2 ≤ (ρ * Real.sqrt (sqNorm (w x))) ^ 2 := by
      have := hcs x
      nlinarith [abs_nonneg (Δ ⬝ᵥ w x), sq_abs (Δ ⬝ᵥ w x)]
    have h2 : (ρ * Real.sqrt (sqNorm (w x))) ^ 2 = sqNorm (w x) * ρ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg (w x))]; ring
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (hp_s0_pos x))
  -- `|1/(2(1±δ)) - 1/2| ≤ δ` for `0 ≤ δ < 1/2`:
  have hcoeff_low : 1 / 2 - δ ≤ 1 / (2 * (1 + δ)) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * (1 + δ))]
    nlinarith
  have hcoeff_upp : 1 / (2 * (1 - δ)) ≤ 1 / 2 + δ := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * (1 - δ))]
    nlinarith
  have hδQ : δ * Q ≤ C_K * ρ ^ 3 := by
    have h1 : δ * Q ≤ δ * (M_F * ρ ^ 2) := mul_le_mul_of_nonneg_left hQ_le hδ_nn
    have h2 : δ * (M_F * ρ ^ 2) = C_K * ρ ^ 3 := by dsimp only [δ, C_K]; ring
    linarith
  rw [abs_le]
  constructor
  · have h1 : (1 / 2 - δ) * Q ≤ (1 / (2 * (1 + δ))) * Q := mul_le_mul_of_nonneg_right hcoeff_low hQ_nn
    linarith
  · have h1 : (1 / (2 * (1 - δ))) * Q ≤ (1 / 2 + δ) * Q := mul_le_mul_of_nonneg_right hcoeff_upp hQ_nn
    linarith


set_option maxHeartbeats 800000 in
/-- **Repaired Lemma 5 & Theorem 1 / Theorem 2 (Eqs. 15–16, A.34, A.52–A.53 of arXiv:1009.2164v2)**:
For any informationally complete linear quantum tomographic model `p_s(x) = v(x) + s · w(x)` on
a parameter set `S ⊆ ℝ^k` with interior point `s₀ ∈ S^o`, positive probabilities `p_{s₀}(x) > 0`,
positive definite Fisher matrix `F_{s₀}`, smooth loss `Δ` with nonzero PSD Hessian `H` at `s₀`,
and an MLE map `s_ml : P(Ω) → S` that satisfies the interior first-order score equation whenever
`s_ml q` lies in the local neighborhood of `s₀` (and separates far-away distributions):
1. **Converse (Eqs. 15, A.16, A.52)**: For any consistent estimator sequence `s_est`, the
   limiting error-probability exponent satisfies the universal lower bound `-1 / σ₁(√H F_{s₀}⁻¹ √H)`
   (via `lemma1_bahadur_converse` + `lemma3_asymptotic_rate_limit`);
2. **Repaired MLE Upper-Rate Limit (Eqs. 16, A.34, A.53)**: Without invoking the faulty Eq. (A.35),
   the empirical-distribution KL infimum over `D_{s₀, ε} = {q ∈ P(Ω) | Δ(s_ml q, s₀) > ε²}`
   satisfies the exact `ε → 0⁺` limit:
   `Tendsto (fun ε => (1 / ε²) * sInf { K(q ‖ p_{s₀}) | IsProbDist q ∧ Δ(s_ml q, s₀) > ε² })
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / σ₁(√H F_{s₀}⁻¹ √H)))`,
   and for every `N ≥ 1` and `ε > 0`,
   `P_{s₀}^{(N)}(Δ(s_ml(f_N), s₀) > ε²) ≤ (N + 1)^{|Ω|} exp(-N * inf_{D_{s₀, ε}} K(q ‖ p_{s₀}))`. -/
public theorem lemma5_and_theorem1_repaired_mle_rate {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} (hk : 0 < k)
    (S : Set (Fin k → ℝ)) (s₀ : Fin k → ℝ)
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ)
    (hw_sum : ∀ α : Fin k, ∑ x : Ω, w x α = 0)
    (hp_S : ∀ s ∈ S, IsProbDist (fun x => v x + s ⬝ᵥ w x))
    (hp_s0 : IsProbDist (fun x => v x + s₀ ⬝ᵥ w x))
    (hp_s0_pos : ∀ x : Ω, 0 < v x + s₀ ⬝ᵥ w x)
    (hF : (fisherMatrixLinear v w s₀).PosDef)
    (Δ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.PosSemidef) (hH_ne : H ≠ 0)
    (r_S C_Δ : ℝ) (hr_S : 0 < r_S) (hCΔ : 0 ≤ C_Δ)
    (hball : ∀ s : Fin k → ℝ, sqNorm (s - s₀) < r_S ^ 2 → s ∈ S)
    (hΔ_exp : ∀ s : Fin k → ℝ, sqNorm (s - s₀) < r_S ^ 2 →
      |Δ s s₀ - (1 / 2) * ((s - s₀) ⬝ᵥ H.mulVec (s - s₀))| ≤
        C_Δ * (Real.sqrt (sqNorm (s - s₀))) ^ 3)
    (s_ml : (Ω → ℝ) → (Fin k → ℝ))
    (hs_ml_self : ∀ s : Fin k → ℝ, sqNorm (s - s₀) < r_S ^ 2 →
      s_ml (fun x => v x + s ⬝ᵥ w x) = s)
    (hs_ml_score : ∀ q : Ω → ℝ, IsProbDist q → sqNorm (s_ml q - s₀) < r_S ^ 2 →
      ∀ α : Fin k, ∑ x : Ω, q x * w x α / (v x + s_ml q ⬝ᵥ w x) = 0)
    (hs_ml_cont : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ q : Ω → ℝ, IsProbDist q → r ^ 2 ≤ sqNorm (s_ml q - s₀) →
        η ≤ klDiv q (fun x => v x + s₀ ⬝ᵥ w x)) :
    let F := fisherMatrixLinear v w s₀
    let G := psdSqrt H hH * mpInv F hF.posSemidef * psdSqrt H hH
    have hG_psd : G.PosSemidef := by
      have hHt : (psdSqrt H hH)ᵀ = psdSqrt H hH := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hH).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hF.posSemidef).2.1
      simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial, hHt, Matrix.mul_assoc] using
        hMp.mul_mul_conjTranspose_same (psdSqrt H hH)
    let p0 := fun x => v x + s₀ ⬝ᵥ w x
    let R_mle := fun ε : ℝ => sInf { r : ℝ | ∃ q : Ω → ℝ, IsProbDist q ∧ ε ^ 2 < Δ (s_ml q) s₀ ∧ r = klDiv q p0 }
    (∀ (N : ℕ) (ε : ℝ), 0 < N →
      sanovProb p0 N { q | ε ^ 2 < Δ (s_ml q) s₀ } ≤
        ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * R_mle ε)) ∧
    Tendsto (fun ε : ℝ => (1 / ε ^ 2) * R_mle ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / maxEig hk G hG_psd.isHermitian)) := by
  intro F G hG_psd p0 R_mle
  -- 1. Non-asymptotic Sanov upper bound for every `N ≥ 1` and `ε`:
  have hsanov : ∀ (N : ℕ) (ε : ℝ), 0 < N →
      sanovProb p0 N { q | ε ^ 2 < Δ (s_ml q) s₀ } ≤
        ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * R_mle ε) := by
    intro N ε hN
    refine sanov_nonasymp_upper_bound hN hp_s0_pos { q | ε ^ 2 < Δ (s_ml q) s₀ } (R_mle ε) ?_
    intro q hq hΔq
    refine csInf_le ⟨0, ?_⟩ ⟨q, hq, hΔq, rfl⟩
    rintro r ⟨q', hq', _, rfl⟩
    exact klDiv_nonneg hq' hp_s0 hp_s0_pos
  refine ⟨hsanov, ?_⟩
  -- 2. Exact `ε → 0⁺` limit of `(1 / ε²) * R_mle ε`:
  obtain ⟨r_K, C_K, hr_K, hCK, hK_exp⟩ := linear_model_klDiv_second_order v w s₀ hp_s0 hp_s0_pos hw_sum
  have hF_ker : ∀ x : Fin k → ℝ, F.mulVec x = 0 → H.mulVec x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, Matrix.mulVec_zero]
    · have hpos : 0 < x ⬝ᵥ F.mulVec x := by
        simpa [Matrix.star_eq_conjTranspose] using hF.dotProduct_mulVec_pos hx0
      rw [hx, dotProduct_zero] at hpos; linarith
  have hL2 := lemma2_generalized_rayleigh_inf hk hF.posSemidef hH hH_ne hF_ker
  let lam := maxEig hk G hG_psd.isHermitian
  have hlam_pos : 0 < lam := hL2.2.1
  have hquad : ∀ a : Fin k → ℝ, a ⬝ᵥ H.mulVec a ≤ lam * (a ⬝ᵥ F.mulVec a) := hL2.2.2.1
  obtain ⟨cF, hcF_pos, hcF⟩ := exists_pos_lower_quadForm_of_posDef hk hF
  -- Restricting `q` to the model ball `B_S := {s | sqNorm (s - s₀) < (min r_S r_K)^2}` gives `R_mle ε ≤ R_ball ε`:
  let r₀ := min r_S r_K
  have hr₀ : 0 < r₀ := lt_min hr_S hr_K
  let B₀ : Set (Fin k → ℝ) := { s | sqNorm (s - s₀) < r₀ ^ 2 }
  have hL3_ball := lemma3_asymptotic_rate_limit hk B₀ s₀
    (fun s => klDiv (fun x => v x + s ⬝ᵥ w x) p0) Δ hF hH hH_ne r₀ C_K C_Δ hr₀ hCK hCΔ
    (fun s hs => hs)
    (fun s hs => klDiv_nonneg (hp_S s (hball s (lt_of_lt_of_le hs (sq_le_sq' (by linarith) (min_le_left _ _))))) hp_s0 hp_s0_pos)
    (fun s hs => (hK_exp s (lt_of_lt_of_le hs (sq_le_sq' (by linarith) (min_le_right _ _)))).2)
    (fun s hs => hΔ_exp s (lt_of_lt_of_le hs (sq_le_sq' (by linarith) (min_le_left _ _))))
    (fun r hr => by
      obtain ⟨η, hη_pos, hη⟩ := hs_ml_cont r hr
      refine ⟨η, hη_pos, fun s hs hr_le => ?_⟩
      have hs_rS : sqNorm (s - s₀) < r_S ^ 2 :=
        lt_of_lt_of_le hs (sq_le_sq' (by linarith) (min_le_left _ _))
      have hself := hs_ml_self s hs_rS
      have hprob := hp_S s (hball s hs_rS)
      have := hη (fun x => v x + s ⬝ᵥ w x) hprob (by rw [hself]; exact hr_le)
      exact this)
  -- Metric limit proof combining `hL3_ball` (upper bound) and `mle_score_projection_lower_bound` (lower bound):
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro γ hγ
  let R := 1 / lam
  have hR_pos : 0 < R := one_div_pos.mpr hlam_pos
  -- From `hL3_ball`, get `ε_up > 0` where the ball infimum is `< R + γ` (and nonempty):
  obtain ⟨ε_up, hε_up_pos, hε_up⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hL3_ball) (min γ (R / 2)) (lt_min hγ (by linarith))
  -- Also choose small `α ∈ (0, 1/4)` so `((1 - α) / ((1 + α)^2 * (lam + α))) ≥ R - γ / 2`:
  let α : ℝ := min (1 / 4) (γ * lam ^ 2 / (32 * (1 + lam)))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 4 := min_le_left _ _
  have hα_gam : α ≤ γ * lam ^ 2 / (32 * (1 + lam)) := min_le_right _ _
  -- Constants controlling relative perturbation of `p_{s_ml q}` and `q` around `p0`:
  let L_w : ℝ := 1 + ∑ x : Ω, Real.sqrt (sqNorm (w x)) / p0 x
  have hLw_pos : 0 < L_w := by
    dsimp only [L_w]
    have hsum : 0 ≤ ∑ x : Ω, Real.sqrt (sqNorm (w x)) / p0 x :=
      Finset.sum_nonneg fun x _ => div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hp_s0_pos x))
    linarith
  let r1 : ℝ := min (r₀ / 2) (min (α / L_w) (α * cF / (2 * (C_Δ + 1))))
  have hr1_pos : 0 < r1 := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hr1_lt_r0 : r1 < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1_lt_rS : r1 < r_S := lt_of_lt_of_le hr1_lt_r0 (min_le_left _ _)
  -- Minimum entry `p_min > 0` of `p0` (for `|q x - p0 x| ≤ α * p0 x` from `klDiv q p0 ≤ η_q`):
  have hΩ_ne : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.mp hempty
    have h0 := hp_s0.2
    simp at h0
  let p_min : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hΩ_ne) p0
  have hp_min_pos : 0 < p_min := by
    rw [Finset.lt_inf'_iff]; intro x _; exact hp_s0_pos x
  -- Separation outside `B(s₀, r1)` from `hs_ml_cont`:
  obtain ⟨η_far, hη_far_pos, hη_far⟩ := hs_ml_cont r1 hr1_pos
  -- Combined KL cutoff `η_cut = min η_far ((α * p_min)^2 / 2)`:
  let η_cut : ℝ := min η_far ((α * p_min) ^ 2 / 2)
  have hη_cut_pos : 0 < η_cut := lt_min hη_far_pos (by positivity)
  let ε_low : ℝ := Real.sqrt (η_cut / (R + 1))
  have hε_low_pos : 0 < ε_low := Real.sqrt_pos.mpr (div_pos hη_cut_pos (by linarith))
  -- Also need a witness in `B₀` for `S_mle` nonemptiness (already guaranteed whenever `ε < ε_up` and ball infimum `< R + γ`? Wait: check nonemptiness directly using `aStar` from `hL2`!):
  obtain ⟨aStar, haStar_norm, haStarH_pos, _⟩ := hL2.2.2.2.2.1
  let s_up_scale := 2 * Real.sqrt (2 / (aStar ⬝ᵥ H.mulVec aStar))
  have hs_up_pos : 0 < s_up_scale := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by norm_num) haStarH_pos))
  let ε_wit := min (r₀ / (2 * s_up_scale)) (1 / (2 * (C_Δ + 1) * s_up_scale ^ 3))
  have hε_wit_pos : 0 < ε_wit := lt_min (by positivity) (by positivity)
  let ε_max := min ε_up (min ε_low ε_wit)
  have hε_max_pos : 0 < ε_max := lt_min hε_up_pos (lt_min hε_low_pos hε_wit_pos)
  refine ⟨ε_max, hε_max_pos, fun ε hε_pos hε_dist => ?_⟩
  have hε_gt0 : 0 < ε := hε_pos
  have hε_lt : ε < ε_max := by
    have h1 : |ε - 0| < ε_max := by simpa [Real.dist_eq] using hε_dist
    rw [sub_zero, abs_of_pos hε_gt0] at h1; exact h1
  have hε_lt_up : ε < ε_up := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_low : ε < ε_low := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_wit : ε < ε_wit := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  let S_mle : Set ℝ := { r : ℝ | ∃ q : Ω → ℝ, IsProbDist q ∧ ε ^ 2 < Δ (s_ml q) s₀ ∧ r = klDiv q p0 }
  let S_ball : Set ℝ := { r : ℝ | ∃ s ∈ B₀, ε ^ 2 < Δ s s₀ ∧ r = klDiv (fun x => v x + s ⬝ᵥ w x) p0 }
  -- Show `S_ball ⊆ S_mle` (using `hs_ml_self`):
  have hsub : S_ball ⊆ S_mle := by
    rintro r ⟨s, hsB, hΔs, rfl⟩
    have hs_rS : sqNorm (s - s₀) < r_S ^ 2 :=
      lt_of_lt_of_le hsB (sq_le_sq' (by linarith) (min_le_left _ _))
    refine ⟨fun x => v x + s ⬝ᵥ w x, hp_S s (hball s hs_rS), ?_, rfl⟩
    rw [hs_ml_self s hs_rS]; exact hΔs
  -- Show `S_ball` is nonempty using `θ_wit = s₀ + (s_up_scale * ε) • aStar`:
  have hS_ball_ne : S_ball.Nonempty := by
    let t := s_up_scale * ε
    have ht_pos : 0 < t := mul_pos hs_up_pos hε_gt0
    have ht_lt_r0 : t < r₀ := by
      have h1 : ε < r₀ / (2 * s_up_scale) := lt_of_lt_of_le hε_lt_wit (min_le_left _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * s_up_scale)).mp h1
      dsimp only [t]; linarith
    let s_w := s₀ + t • aStar
    have hdiff : s_w - s₀ = t • aStar := by ext j; simp [s_w]
    have hsq : sqNorm (s_w - s₀) = t ^ 2 := by
      rw [hdiff]; unfold sqNorm; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, haStar_norm]; ring
    have hsqrt : Real.sqrt (sqNorm (s_w - s₀)) = t := by rw [hsq, Real.sqrt_sq (le_of_lt ht_pos)]
    have hmem : s_w ∈ B₀ := by change sqNorm (s_w - s₀) < r₀ ^ 2; rw [hsq]; exact sq_lt_sq' (by linarith) ht_lt_r0
    have hmem_rS : sqNorm (s_w - s₀) < r_S ^ 2 :=
      lt_of_lt_of_le hmem (sq_le_sq' (by linarith) (min_le_left _ _))
    have hΔq : (1 / 2) * ((s_w - s₀) ⬝ᵥ H.mulVec (s_w - s₀)) = 4 * ε ^ 2 := by
      rw [hdiff, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hs_sq : s_up_scale ^ 2 = 4 * (2 / (aStar ⬝ᵥ H.mulVec aStar)) := by
        dsimp only [s_up_scale]; rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt haStarH_pos))]; ring
      have ht_sq : t ^ 2 = s_up_scale ^ 2 * ε ^ 2 := by dsimp only [t]; ring
      have hh_ne : aStar ⬝ᵥ H.mulVec aStar ≠ 0 := ne_of_gt haStarH_pos
      calc (1 / 2) * (t * (t * (aStar ⬝ᵥ H.mulVec aStar)))
          = (1 / 2) * t ^ 2 * (aStar ⬝ᵥ H.mulVec aStar) := by ring
        _ = (1 / 2) * (4 * (2 / (aStar ⬝ᵥ H.mulVec aStar)) * ε ^ 2) * (aStar ⬝ᵥ H.mulVec aStar) := by rw [ht_sq, hs_sq]
        _ = 4 * ε ^ 2 := by field_simp [hh_ne]
    have hrem := hΔ_exp s_w hmem_rS
    rw [hsqrt, hΔq] at hrem
    have h1 := (abs_le.mp hrem).1
    have h2 : ε < 1 / (2 * (C_Δ + 1) * s_up_scale ^ 3) := lt_of_lt_of_le hε_lt_wit (min_le_right _ _)
    have h3 : (C_Δ + 1) * s_up_scale ^ 3 * ε < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (C_Δ + 1) * s_up_scale ^ 3)).mp h2
      linarith
    have hC_t : C_Δ * t ^ 3 < ε ^ 2 := by
      have : t ^ 3 = s_up_scale ^ 3 * ε ^ 3 := by dsimp only [t]; ring
      rw [this]
      nlinarith [pow_nonneg (le_of_lt hs_up_pos) 3, sq_pos_of_pos hε_gt0, hε_gt0]
    exact ⟨klDiv (fun x => v x + s_w ⬝ᵥ w x) p0, s_w, hmem, by linarith [sq_pos_of_pos hε_gt0], rfl⟩
  have hS_mle_ne : S_mle.Nonempty := hS_ball_ne.mono hsub
  have hS_mle_bdd : BddBelow S_mle := ⟨0, by rintro r ⟨q, hq, _, rfl⟩; exact klDiv_nonneg hq hp_s0 hp_s0_pos⟩
  -- Upper bound: `R_mle ε ≤ sInf S_ball`, so `(1 / ε^2) * R_mle ε < R + γ`:
  have hupper : (1 / ε ^ 2) * R_mle ε < R + γ := by
    have hle : R_mle ε ≤ sInf S_ball := csInf_le_csInf hS_mle_bdd hS_ball_ne hsub
    have hball_close := hε_up hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_gt0]; exact hε_lt_up)
    rw [Real.dist_eq, abs_lt] at hball_close
    have hball_lt : (1 / ε ^ 2) * sInf S_ball < R + γ := by
      have h1 : (1 / ε ^ 2) * sInf S_ball - R < min γ (R / 2) := hball_close.2
      have h2 : min γ (R / 2) ≤ γ := min_le_left γ (R / 2)
      linarith only [h1, h2]
    have hε2 : 0 < 1 / ε ^ 2 := one_div_pos.mpr (sq_pos_of_pos hε_gt0)
    have hmul : (1 / ε ^ 2) * R_mle ε ≤ (1 / ε ^ 2) * sInf S_ball :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hε2)
    linarith only [hmul, hball_lt]
  -- Lower bound: for every `q` with `IsProbDist q` and `ε^2 < Δ (s_ml q) s₀`, `(R - γ / 2) * ε^2 ≤ klDiv q p0`:
  have hlower_pt : ∀ q : Ω → ℝ, IsProbDist q → ε ^ 2 < Δ (s_ml q) s₀ →
      (R - γ / 2) * ε ^ 2 ≤ klDiv q p0 := by
    intro q hq hΔq
    by_cases hkl_big : η_cut ≤ klDiv q p0
    · have hε2_le : ε ^ 2 ≤ η_cut / (R + 1) := by
        have hsq : ε ^ 2 ≤ ε_low ^ 2 := sq_le_sq' (by linarith) (le_of_lt hε_lt_low)
        have heq : ε_low ^ 2 = η_cut / (R + 1) :=
          Real.sq_sqrt (div_nonneg (le_of_lt hη_cut_pos) (by linarith))
        linarith
      have hR_le : R * ε ^ 2 ≤ η_cut := by
        have := (le_div_iff₀ (by linarith : 0 < R + 1)).mp hε2_le
        nlinarith [sq_nonneg ε]
      nlinarith [sq_nonneg ε]
    · have hkl_lt : klDiv q p0 < η_cut := lt_of_not_ge hkl_big
      -- Since `klDiv q p0 < η_far`, we have `sqNorm (s_ml q - s₀) < r1^2`:
      have hs_near : sqNorm (s_ml q - s₀) < r1 ^ 2 := by
        by_contra hge
        have hfar_bd := hη_far q hq (le_of_not_gt hge)
        have hcut_le : η_cut ≤ η_far := min_le_left _ _
        linarith
      have hs_rS : sqNorm (s_ml q - s₀) < r_S ^ 2 :=
        lt_trans hs_near (sq_lt_sq' (by linarith) hr1_lt_rS)
      -- Since `klDiv q p0 < (α * p_min)^2 / 2`, by global L2 Pinsker `|q x - p0 x| ≤ α * p0 x`:
      have hclose_q : ∀ x : Ω, q x ≤ (1 + α) * p0 x := by
        intro x
        have hpinsk := klDiv_ge_half_sum_sq hq hp_s0 hp_s0_pos
        have hsq_x : (q x - p0 x) ^ 2 ≤ ∑ y : Ω, (q y - p0 y) ^ 2 :=
          Finset.single_le_sum (f := fun y : Ω => (q y - p0 y) ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
        have hcut_le : η_cut ≤ (α * p_min) ^ 2 / 2 := min_le_right _ _
        have hsq_lt : (q x - p0 x) ^ 2 ≤ (α * p_min) ^ 2 := by
          linarith only [hpinsk, hsq_x, hcut_le, hkl_lt]
        have habs : |q x - p0 x| ≤ α * p_min := by
          have := Real.sqrt_le_sqrt hsq_lt
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (le_of_lt hα_pos) (le_of_lt hp_min_pos))] at this
        have hp_ge : p_min ≤ p0 x := Finset.inf'_le p0 (Finset.mem_univ x)
        have h1 := (abs_le.mp habs).2
        have hαm := mul_le_mul_of_nonneg_left hp_ge (le_of_lt hα_pos)
        linarith only [h1, hαm]
      -- Relative closeness of `p_{s_ml q}` to `p0` with parameter `α`:
      have hsqrt_lt : Real.sqrt (sqNorm (s_ml q - s₀)) < r1 := by
        rw [← Real.sqrt_sq (le_of_lt hr1_pos)]
        exact Real.sqrt_lt_sqrt (sqNorm_nonneg _) hs_near
      have hclose_s : ∀ x : Ω, (1 - α) * p0 x ≤ v x + s_ml q ⬝ᵥ w x ∧
          v x + s_ml q ⬝ᵥ w x ≤ (1 + α) * p0 x := by
        intro x
        let Δ := s_ml q - s₀
        have hcs : |Δ ⬝ᵥ w x| ≤ Real.sqrt (sqNorm Δ) * Real.sqrt (sqNorm (w x)) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Δ (w x)
          have h2 : (∑ i : Fin k, Δ i ^ 2) = sqNorm Δ := Finset.sum_congr rfl fun i _ => sq (Δ i)
          have h3 : (∑ i : Fin k, (w x i) ^ 2) = sqNorm (w x) := Finset.sum_congr rfl fun i _ => sq (w x i)
          rw [h2, h3] at h1
          have h4 : (Δ ⬝ᵥ w x) ^ 2 ≤ (Real.sqrt (sqNorm Δ) * Real.sqrt (sqNorm (w x))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]; exact h1
          have h5 := Real.sqrt_le_sqrt h4
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h5
        have hLw_ge : Real.sqrt (sqNorm (w x)) / p0 x ≤ L_w := by
          dsimp only [L_w]
          have hle := Finset.single_le_sum (f := fun y => Real.sqrt (sqNorm (w y)) / p0 y)
            (fun y _ => div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hp_s0_pos y)))
            (Finset.mem_univ x)
          linarith only [hle]
        have hw_le : Real.sqrt (sqNorm (w x)) ≤ L_w * p0 x := (div_le_iff₀ (hp_s0_pos x)).mp hLw_ge
        have hr1_Lw : r1 * L_w ≤ α := by
          have h1 : r1 ≤ α / L_w := le_trans (min_le_right _ _) (min_le_left _ _)
          exact (le_div_iff₀ hLw_pos).mp h1
        have habs_le : |Δ ⬝ᵥ w x| ≤ α * p0 x := by
          calc |Δ ⬝ᵥ w x| ≤ Real.sqrt (sqNorm Δ) * Real.sqrt (sqNorm (w x)) := hcs
            _ ≤ r1 * (L_w * p0 x) := mul_le_mul (le_of_lt hsqrt_lt) hw_le (Real.sqrt_nonneg _) (le_of_lt hr1_pos)
            _ = (r1 * L_w) * p0 x := by ring
            _ ≤ α * p0 x := mul_le_mul_of_nonneg_right hr1_Lw (le_of_lt (hp_s0_pos x))
        have hdiff : v x + s_ml q ⬝ᵥ w x = p0 x + Δ ⬝ᵥ w x := by
          dsimp only [p0, Δ]; rw [sub_dotProduct]; ring
        have h1 := abs_le.mp habs_le
        constructor <;> linarith
      -- Apply the exact score-projection inequality!
      have hproj := mle_score_projection_lower_bound v w s₀ (s_ml q) q hw_sum hp_s0 hp_s0_pos hq
        (hs_ml_score q hq hs_rS) α α (le_of_lt hα_pos) (by linarith) (le_of_lt hα_pos) hclose_s hclose_q
      -- Bound `Δ(s_ml q, s₀)` above by `((lam + α) / 2) * qF`:
      let qF := (s_ml q - s₀) ⬝ᵥ F.mulVec (s_ml q - s₀)
      have hqF_ge : cF * sqNorm (s_ml q - s₀) ≤ qF := hcF (s_ml q - s₀)
      have hqF_nn : 0 ≤ qF := le_trans (mul_nonneg (le_of_lt hcF_pos) (sqNorm_nonneg _)) hqF_ge
      have hcub : (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 3 ≤ r1 * sqNorm (s_ml q - s₀) := by
        have hsq_eq : (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 2 = sqNorm (s_ml q - s₀) :=
          Real.sq_sqrt (sqNorm_nonneg _)
        calc (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 3
            = Real.sqrt (sqNorm (s_ml q - s₀)) * (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 2 := by ring
          _ = Real.sqrt (sqNorm (s_ml q - s₀)) * sqNorm (s_ml q - s₀) := by rw [hsq_eq]
          _ ≤ r1 * sqNorm (s_ml q - s₀) :=
              mul_le_mul_of_nonneg_right (le_of_lt hsqrt_lt) (sqNorm_nonneg _)
      have hCΔ_rem : C_Δ * (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 3 ≤ (α / 2) * qF := by
        have h1 : r1 ≤ α * cF / (2 * (C_Δ + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : (C_Δ + 1) * r1 ≤ α * cF / 2 := by
          have hm := (le_div_iff₀ (by positivity : 0 < 2 * (C_Δ + 1))).mp h1
          linarith only [hm]
        have h3 : C_Δ * r1 ≤ α * cF / 2 := by
          have hr1_nn : 0 ≤ r1 := le_of_lt hr1_pos
          linarith only [h2, hr1_nn]
        have h4 : C_Δ * (Real.sqrt (sqNorm (s_ml q - s₀))) ^ 3 ≤ (C_Δ * r1) * sqNorm (s_ml q - s₀) := by
          have hm := mul_le_mul_of_nonneg_left hcub hCΔ
          linarith only [hm]
        have h5 : (C_Δ * r1) * sqNorm (s_ml q - s₀) ≤ (α * cF / 2) * sqNorm (s_ml q - s₀) :=
          mul_le_mul_of_nonneg_right h3 (sqNorm_nonneg _)
        have h6 : (α * cF / 2) * sqNorm (s_ml q - s₀) ≤ (α / 2) * qF := by
          have hm := mul_le_mul_of_nonneg_left hqF_ge (by linarith only [hα_pos] : 0 ≤ α / 2)
          linarith only [hm]
        linarith only [h4, h5, h6]
      have hΔ_le : Δ (s_ml q) s₀ ≤ ((lam + α) / 2) * qF := by
        have h1 := (abs_le.mp (hΔ_exp (s_ml q) hs_rS)).2
        have h2 := hquad (s_ml q - s₀)
        linarith only [h1, h2, hCΔ_rem]
      have hqF_lower : (2 / (lam + α)) * ε ^ 2 ≤ qF := by
        rw [mul_comm, mul_div_assoc', div_le_iff₀ (by linarith only [hlam_pos, hα_pos])]
        linarith only [hΔq, hΔ_le]
      have hkl_lower : ((1 - α) / ((1 + α) ^ 2 * (lam + α))) * ε ^ 2 ≤ klDiv q p0 := by
        have hcoeff_nn : 0 ≤ (1 - α) / (2 * (1 + α) * (1 + α)) :=
          div_nonneg (by linarith only [hα_le]) (by positivity)
        have h1 : ((1 - α) / (2 * (1 + α) * (1 + α))) * ((2 / (lam + α)) * ε ^ 2) ≤
            ((1 - α) / (2 * (1 + α) * (1 + α))) * qF :=
          mul_le_mul_of_nonneg_left hqF_lower hcoeff_nn
        have h2 : ((1 - α) / (2 * (1 + α) * (1 + α))) * ((2 / (lam + α)) * ε ^ 2) =
            ((1 - α) / ((1 + α) ^ 2 * (lam + α))) * ε ^ 2 := by
          have h1a : 1 + α ≠ 0 := by linarith only [hα_pos]
          have hla : lam + α ≠ 0 := by linarith only [hlam_pos, hα_pos]
          field_simp [h1a, hla]
        linarith only [h1, h2, hproj]
      -- Verify `R - γ / 2 ≤ (1 - α) / ((1 + α)^2 * (lam + α))` for `α ≤ min (1/4) (γ lam / (32 (1 + lam)))`:
      have hratio : R - γ / 2 ≤ (1 - α) / ((1 + α) ^ 2 * (lam + α)) := by
        have hden : 0 < (1 + α) ^ 2 * (lam + α) := by positivity
        rw [le_div_iff₀ hden]
        have hα_mul : α * (32 * (1 + lam)) ≤ γ * lam ^ 2 :=
          (le_div_iff₀ (by positivity : 0 < 32 * (1 + lam))).mp hα_gam
        have h1 : (1 + α) ^ 2 * (lam + α) = lam + α * (1 + 2 * lam + α * (2 + lam) + α ^ 2) := by ring
        have h2 : 1 + 2 * lam + α * (2 + lam) + α ^ 2 ≤ 4 * (1 + lam) := by
          have hα2 : α ^ 2 ≤ α := by nlinarith only [hα_pos, hα_le]
          have hαl : α * (2 + lam) ≤ (1 / 4) * (2 + lam) :=
            mul_le_mul_of_nonneg_right hα_le (by linarith only [hlam_pos])
          linarith only [hα2, hαl, hα_le, hlam_pos]
        have h3 : (1 + α) ^ 2 * (lam + α) ≤ lam + 4 * α * (1 + lam) := by
          have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hα_pos)
          linarith only [h1, hm]
        have h4 : R * ((1 + α) ^ 2 * (lam + α)) ≤ 1 + 4 * α * (1 + lam) / lam := by
          dsimp only [R]
          have h5 : (1 / lam) * ((1 + α) ^ 2 * (lam + α)) ≤ (1 / lam) * (lam + 4 * α * (1 + lam)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have h6 : (1 / lam) * (lam + 4 * α * (1 + lam)) = 1 + 4 * α * (1 + lam) / lam := by
            field_simp [ne_of_gt hlam_pos]
          linarith only [h5, h6]
        have h5 : 4 * α * (1 + lam) / lam + α ≤ (γ / 2) * lam := by
          have ha1 : 4 * α * (1 + lam) / lam ≤ (γ / 8) * lam := by
            rw [div_le_iff₀ hlam_pos]
            linarith only [hα_mul, show (γ / 8) * lam * lam = γ * lam ^ 2 / 8 by ring]
          have ha2 : α ≤ (γ / 32) * lam := by
            have hle1 : 32 * lam ≤ 32 * (1 + lam) := by linarith
            have hle2 : α * (32 * lam) ≤ α * (32 * (1 + lam)) :=
              mul_le_mul_of_nonneg_left hle1 (le_of_lt hα_pos)
            have hle3 : (α * 32) * lam ≤ (γ * lam) * lam := by
              linarith only [le_trans hle2 hα_mul]
            have hle4 : α * 32 ≤ γ * lam := le_of_mul_le_mul_right hle3 hlam_pos
            linarith only [hle4]
          have hγl_nn : 0 ≤ γ * lam := mul_nonneg (le_of_lt hγ) (le_of_lt hlam_pos)
          linarith only [ha1, ha2, hγl_nn]
        have h6 : lam ≤ (1 + α) ^ 2 * (lam + α) := by
          have h1p : 1 ≤ (1 + α) ^ 2 := by nlinarith only [hα_pos]
          calc lam ≤ 1 * (lam + α) := by linarith only [hα_pos]
            _ ≤ (1 + α) ^ 2 * (lam + α) :=
              mul_le_mul_of_nonneg_right h1p (by linarith only [hlam_pos, hα_pos])
        have h7 : (γ / 2) * lam ≤ (γ / 2) * ((1 + α) ^ 2 * (lam + α)) :=
          mul_le_mul_of_nonneg_left h6 (by linarith only [hγ])
        rw [sub_mul]
        linarith only [h4, h5, h7]
      exact le_trans (mul_le_mul_of_nonneg_right hratio (sq_nonneg ε)) hkl_lower
  have hlower : R - γ < (1 / ε ^ 2) * R_mle ε := by
    have hge : (R - γ / 2) * ε ^ 2 ≤ R_mle ε := by
      refine le_csInf hS_mle_ne ?_
      rintro r ⟨q, hq, hΔq, rfl⟩
      exact hlower_pt q hq hΔq
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_gt0
    have h1 : R - γ / 2 ≤ (1 / ε ^ 2) * R_mle ε := by
      rw [one_div, le_inv_mul_iff₀ hε2]; linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩


/-! ## Section 4: Lemma 6 — Full Three-Way Equivalence & Reparametrization (Eqs. A.42–A.51, p. 12) -/

/-- **Reparametrization Covariance of the Fisher Matrix (Appendix Eq. A.45, p. 12)**:
Under any invertible Jacobian `J : Matrix (Fin k) (Fin k) ℝ` (with `J * J_inv = 1`),
`F̃ = J * F * Jᵀ` is positive definite if and only if `F` is positive definite. -/
public theorem fisherMatrix_reparam_covariance_eqA45 {k : ℕ}
    (F J J_inv : Matrix (Fin k) (Fin k) ℝ)
    (hJ1 : J * J_inv = 1) (hJ2 : J_inv * J = 1) :
    let F_tilde := J * F * Jᵀ
    (∀ u : Fin k → ℝ, u ⬝ᵥ F_tilde.mulVec u = (Jᵀ.mulVec u) ⬝ᵥ F.mulVec (Jᵀ.mulVec u)) ∧
    (F_tilde.PosDef ↔ F.PosDef) := by
  intro F_tilde
  have hquad : ∀ u : Fin k → ℝ,
      u ⬝ᵥ F_tilde.mulVec u = (Jᵀ.mulVec u) ⬝ᵥ F.mulVec (Jᵀ.mulVec u) := fun u => by
    dsimp only [F_tilde]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq_transpose]
  refine ⟨hquad, ?_⟩
  have hJ_inj : ∀ u : Fin k → ℝ, Jᵀ.mulVec u = 0 → u = 0 := by
    intro u hu
    have h1 := congrArg J_invᵀ.mulVec hu
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJ1, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hJinv_inj : ∀ u : Fin k → ℝ, J_invᵀ.mulVec u = 0 → u = 0 := by
    intro u hu
    have h1 := congrArg Jᵀ.mulVec hu
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJ2, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  constructor
  · intro hFt
    have hF_eq : F = J_inv * F_tilde * J_invᵀ := by
      dsimp only [F_tilde]
      calc F = 1 * F * 1 := by simp
        _ = (J_inv * J) * F * (J_inv * J)ᵀ := by rw [hJ2, Matrix.transpose_one]
        _ = J_inv * (J * F * Jᵀ) * J_invᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hF_eq]
      change (J_inv * F_tilde * J_invᵀ)ᴴ = _
      have hFt_t : F_tildeᵀ = F_tilde := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hFt.isHermitian.eq
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hFt_t, Matrix.mul_assoc]
    · simp only [star_trivial]
      have hq : u ⬝ᵥ F.mulVec u = (J_invᵀ.mulVec u) ⬝ᵥ F_tilde.mulVec (J_invᵀ.mulVec u) := by
        rw [hF_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_eq_transpose]
      rw [hq]
      simpa [star_trivial] using hFt.dotProduct_mulVec_pos (fun h0 => hu (hJinv_inj u h0))
  · intro hF
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · dsimp only [F_tilde]
      change (J * F * Jᵀ)ᴴ = _
      have hF_t : Fᵀ = F := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.isHermitian.eq
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hF_t, Matrix.mul_assoc]
    · simp only [star_trivial]
      rw [hquad]
      simpa [star_trivial] using hF.dotProduct_mulVec_pos (fun h0 => hu (hJ_inj u h0))

/-- **Lemma 6 (Appendix Eqs. A.42–A.51, p. 12 of arXiv:1009.2164v2)**:
For a linear quantum tomographic probability model `p_s(x) = v(x) + s · w(x)` on a parameter
domain `S` with nonempty interior `S_int ⊆ S` (every `s ∈ S_int` admits a small open ball in `S`)
and `p_s(x) > 0` for all `s ∈ S_int`, the following three conditions are equivalent:
1. **Identifiability**: `∀ s ∈ S_int, ∀ s' ∈ S, s ≠ s' → ∃ x : Ω, p_s(x) ≠ p_{s'}(x)`;
2. **Full-rank (positive definite) Fisher matrix**: `∀ s ∈ S_int, (fisherMatrixLinear v w s).PosDef`;
3. **Informational completeness** (`{w(x) | x ∈ Ω}` spans `ℝ^k`):
   `∀ u : Fin k → ℝ, (∀ x : Ω, u ⬝ᵥ w x = 0) → u = 0`. -/
public theorem lemma6_three_way_equivalence {Ω : Type*} [Fintype Ω] {k : ℕ}
    (S S_int : Set (Fin k → ℝ)) (hS_int_ne : S_int.Nonempty)
    (hS_open : ∀ s ∈ S_int, ∃ r : ℝ, 0 < r ∧ ∀ u : Fin k → ℝ, sqNorm u < r ^ 2 → s + u ∈ S)
    (v : Ω → ℝ) (w : Ω → Fin k → ℝ)
    (hp_pos : ∀ s ∈ S_int, ∀ x : Ω, 0 < v x + s ⬝ᵥ w x) :
    let Cond1 := ∀ s ∈ S_int, ∀ s' ∈ S, s ≠ s' → ∃ x : Ω, v x + s ⬝ᵥ w x ≠ v x + s' ⬝ᵥ w x
    let Cond2 := ∀ s ∈ S_int, (fisherMatrixLinear v w s).PosDef
    let Cond3 := ∀ u : Fin k → ℝ, (∀ x : Ω, u ⬝ᵥ w x = 0) → u = 0
    (Cond1 ↔ Cond2) ∧ (Cond2 ↔ Cond3) := by
  intro Cond1 Cond2 Cond3
  have h23 : Cond2 ↔ Cond3 := by
    constructor
    · intro h2 u hu
      obtain ⟨s, hs⟩ := hS_int_ne
      by_contra hu0
      have hpos : 0 < u ⬝ᵥ (fisherMatrixLinear v w s).mulVec u := by
        simpa [Matrix.star_eq_conjTranspose] using (h2 s hs).dotProduct_mulVec_pos hu0
      rw [quadForm_fisherMatrixLinear] at hpos
      have hzero : (∑ x : Ω, (u ⬝ᵥ w x) ^ 2 / (v x + s ⬝ᵥ w x)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hu x]; simp
      linarith
    · intro h3 s hs
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(fisherMatrixLinear_posSemidef v w s (hp_pos s hs)).isHermitian, fun u hu => ?_⟩
      simp only [star_trivial]
      rw [quadForm_fisherMatrixLinear]
      have hex : ∃ x : Ω, u ⬝ᵥ w x ≠ 0 := by
        by_contra hall
        apply hu
        apply h3
        intro x
        by_contra hne
        exact hall ⟨x, hne⟩
      obtain ⟨x₀, hx₀⟩ := hex
      have hterm_pos : 0 < (u ⬝ᵥ w x₀) ^ 2 / (v x₀ + s ⬝ᵥ w x₀) :=
        div_pos (sq_pos_of_ne_zero hx₀) (hp_pos s hs x₀)
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun x : Ω => (u ⬝ᵥ w x) ^ 2 / (v x + s ⬝ᵥ w x))
          (fun x _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_pos s hs x))) (Finset.mem_univ x₀))
  have h13 : Cond1 ↔ Cond3 := by
    constructor
    · intro h1 u hu
      obtain ⟨s, hs⟩ := hS_int_ne
      obtain ⟨r, hr_pos, hball⟩ := hS_open s hs
      by_contra hu0
      have hu_norm_pos : 0 < sqNorm u := by
        have hnn := sqNorm_nonneg u
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso; apply hu0; funext i
          unfold sqNorm at h0
          have hsq : u i * u i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp h0.symm i
              (Finset.mem_univ i)
          exact mul_self_eq_zero.mp hsq
        · exact hpos
      let t := r / (2 * Real.sqrt (sqNorm u))
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu_norm_pos))
      let u' := t • u
      have hsq_u' : sqNorm u' < r ^ 2 := by
        dsimp only [u', sqNorm]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have h1 : t * (t * sqNorm u) = r ^ 2 / 4 := by
          dsimp only [t]
          have hsu : (Real.sqrt (sqNorm u)) ^ 2 = sqNorm u := Real.sq_sqrt (le_of_lt hu_norm_pos)
          have hs_ne : Real.sqrt (sqNorm u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_norm_pos)
          field_simp [hs_ne]; linarith [hsu]
        change t * (t * sqNorm u) < r ^ 2
        rw [h1]; nlinarith
      have hs'_mem : s + u' ∈ S := hball u' hsq_u'
      have hne : s ≠ s + u' := by
        intro heq
        have hu'0 : u' = 0 := by
          funext i; have hfi := congrFun heq i
          simp only [Pi.add_apply, Pi.zero_apply] at hfi ⊢; linarith
        apply hu0
        exact (smul_eq_zero.mp hu'0).resolve_left (ne_of_gt ht_pos)
      obtain ⟨x, hx⟩ := h1 s hs (s + u') hs'_mem hne
      apply hx
      rw [add_dotProduct]
      have hu'w : u' ⬝ᵥ w x = 0 := by
        dsimp only [u']; rw [smul_dotProduct, hu x, smul_zero]
      linarith
    · intro h3 s _ s' _ hne
      by_contra hall
      apply hne
      have hdiff0 : ∀ x : Ω, (s - s') ⬝ᵥ w x = 0 := fun x => by
        have heq : v x + s ⬝ᵥ w x = v x + s' ⬝ᵥ w x := by
          by_contra hx; exact hall ⟨x, hx⟩
        rw [sub_dotProduct]; linarith
      exact sub_eq_zero.mp (h3 (s - s') hdiff0)
  exact ⟨h13.trans h23.symm, h23⟩

/-! ## Section 5: Sec. IV.D — 1-Qubit 6-State POVM (Eqs. 24–34, p. 6) & Confirmed Errata `e001`, `e002` -/

/-- Complex 2×2 Pauli `X` matrix. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Complex 2×2 Pauli `Y` matrix. -/
public def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Complex 2×2 Pauli `Z` matrix. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- 1-qubit Bloch density matrix `ρ̂(s) = (1/2)(I + s₁ σ_x + s₂ σ_y + s₃ σ_z)` (Sec. IV.D, p. 6). -/
public def qubitState (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (s 0 : ℂ) • pauliX + (s 1 : ℂ) • pauliY + (s 2 : ℂ) • pauliZ)

/-- The 1-qubit 6-state POVM `Π = {(1/3)|±x⟩⟨±x|, (1/3)|±y⟩⟨±y|, (1/3)|±z⟩⟨±z|}`
indexed by `Fin 6` in order `+x, -x, +y, -y, +z, -z` (Eq. 24, p. 5). -/
public def sixStatePOVM : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 + pauliX)
  | ⟨1, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 - pauliX)
  | ⟨2, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 + pauliY)
  | ⟨3, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 - pauliY)
  | ⟨4, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 + pauliZ)
  | ⟨5, _⟩ => ((1 / 6 : ℝ) : ℂ) • (1 - pauliZ)

/-- Linear parametrization `(v, w)` of the 6-state POVM Born probabilities `p_s(x) = v(x) + s · w(x)`. -/
public def sixStateV : Fin 6 → ℝ := fun _ => 1 / 6

public def sixStateW : Fin 6 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![1 / 6, 0, 0]
  | ⟨1, _⟩ => ![-1 / 6, 0, 0]
  | ⟨2, _⟩ => ![0, 1 / 6, 0]
  | ⟨3, _⟩ => ![0, -1 / 6, 0]
  | ⟨4, _⟩ => ![0, 0, 1 / 6]
  | ⟨5, _⟩ => ![0, 0, -1 / 6]

/-- Exact 6-state POVM probability distribution `p_s(x) = (1/6)(1 ± s_i)`. -/
public def sixStateProb (s : Fin 3 → ℝ) (x : Fin 6) : ℝ :=
  sixStateV x + s ⬝ᵥ sixStateW x

/-- **6-State POVM Validity, Exact Born Rule, and Eq. (25) Inverse Fisher Matrix**:
1. Completeness `∑_{x : Fin 6} Π_x = 1`;
2. Exact Born probabilities `(ρ̂(s) * Π_x).trace = (sixStateProb s x : ℂ)` for all `x : Fin 6`;
3. Exact Fisher matrix `F_s = (1/3) diag(1/(1 - s₁²), 1/(1 - s₂²), 1/(1 - s₃²))` and exact
   inverse `F_s⁻¹ = 3 diag(1 - s₁², 1 - s₂², 1 - s₃²)` (Eq. 25, p. 6) for all interior Bloch
   vectors `‖s‖² < 1`. -/
public theorem sixState_born_and_fisher_inv_eq25 (s : Fin 3 → ℝ) (hs : sqNorm s < 1) :
    (∑ x : Fin 6, sixStatePOVM x = 1) ∧
    (∀ x : Fin 6, (qubitState s * sixStatePOVM x).trace = (sixStateProb s x : ℂ)) ∧
    (fisherMatrixLinear sixStateV sixStateW s =
      Matrix.diagonal (fun i : Fin 3 => 1 / (3 * (1 - (s i) ^ 2)))) ∧
    (fisherMatrixLinear sixStateV sixStateW s *
      Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2)) = 1) ∧
    (fisherMatrixLinear sixStateV sixStateW s).PosDef ∧
    (mpInv (fisherMatrixLinear sixStateV sixStateW s)
      (fisherMatrixLinear_posSemidef sixStateV sixStateW s (fun x => by
        have hsi : (s 0) ^ 2 < 1 ∧ (s 1) ^ 2 < 1 ∧ (s 2) ^ 2 < 1 := by
          unfold sqNorm at hs; simp only [dotProduct, Fin.sum_univ_three] at hs
          exact ⟨by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)],
                 by nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)],
                 by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]⟩
        have hb0 : -1 < s 0 ∧ s 0 < 1 := ⟨by nlinarith [hsi.1], by nlinarith [hsi.1]⟩
        have hb1 : -1 < s 1 ∧ s 1 < 1 := ⟨by nlinarith [hsi.2.1], by nlinarith [hsi.2.1]⟩
        have hb2 : -1 < s 2 ∧ s 2 < 1 := ⟨by nlinarith [hsi.2.2], by nlinarith [hsi.2.2]⟩
        fin_cases x <;>
          simp [sixStateV, sixStateW, dotProduct, Fin.sum_univ_three] <;>
          linarith [hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2])) =
      Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2))) := by
  have hsi : (s 0) ^ 2 < 1 ∧ (s 1) ^ 2 < 1 ∧ (s 2) ^ 2 < 1 := by
    unfold sqNorm at hs; simp only [dotProduct, Fin.sum_univ_three] at hs
    exact ⟨by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)],
           by nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)],
           by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]⟩
  have h1ms_pos : ∀ i : Fin 3, 0 < 1 - (s i) ^ 2 := fun i => by
    fin_cases i
    · change 0 < 1 - (s 0) ^ 2; linarith [hsi.1]
    · change 0 < 1 - (s 1) ^ 2; linarith [hsi.2.1]
    · change 0 < 1 - (s 2) ^ 2; linarith [hsi.2.2]
  have hcomp : ∑ x : Fin 6, sixStatePOVM x = 1 := by
    ext a b
    rw [Fin.sum_univ_six]
    fin_cases a <;> fin_cases b <;>
      simp [sixStatePOVM, pauliX, pauliY, pauliZ] <;> ring
  have hborn : ∀ x : Fin 6, (qubitState s * sixStatePOVM x).trace = (sixStateProb s x : ℂ) := by
    intro x
    fin_cases x <;>
      simp [qubitState, sixStatePOVM, sixStateProb, sixStateV, sixStateW, pauliX, pauliY, pauliZ,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        dotProduct] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hF_eq : fisherMatrixLinear sixStateV sixStateW s =
      Matrix.diagonal (fun i : Fin 3 => 1 / (3 * (1 - (s i) ^ 2))) := by
    have hdiag : ∀ x : ℝ, x ^ 2 < 1 →
        (6 : ℝ)⁻¹ * 6⁻¹ / (6⁻¹ + x * 6⁻¹) + -1 / 6 * (-1 / 6) / (6⁻¹ + x * (-1 / 6)) =
          (1 + -x ^ 2)⁻¹ * 3⁻¹ := by
      intro x hx
      have hp : (0 : ℝ) < 1 + x := by nlinarith
      have hm : (0 : ℝ) < 1 - x := by nlinarith
      rw [show (6 : ℝ)⁻¹ + x * 6⁻¹ = (1 + x) / 6 by ring,
          show (6 : ℝ)⁻¹ + x * (-1 / 6) = (1 - x) / 6 by ring,
          show (1 : ℝ) + -x ^ 2 = 1 - x ^ 2 by ring]
      field_simp [ne_of_gt hp, ne_of_gt hm, show (1 - x ^ 2 : ℝ) ≠ 0 by nlinarith]
      ring
    ext α β
    simp only [fisherMatrixLinear, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Fin.sum_univ_six]
    fin_cases α <;> fin_cases β <;>
      simp [sixStateV, sixStateW, dotProduct, Fin.sum_univ_three]
    · exact hdiag (s 0) hsi.1
    · exact hdiag (s 1) hsi.2.1
    · exact hdiag (s 2) hsi.2.2
  have hFinv_mul : fisherMatrixLinear sixStateV sixStateW s *
      Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2)) = 1 := by
    rw [hF_eq, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin 3 => 1 / (3 * (1 - (s i) ^ 2)) * (3 * (1 - (s i) ^ 2))) = fun _ => 1 := by
      funext i; exact one_div_mul_cancel (by positivity [h1ms_pos i])
    rw [h1, Matrix.diagonal_one]
  have hF_pd : (fisherMatrixLinear sixStateV sixStateW s).PosDef := by
    rw [hF_eq]
    exact Matrix.PosDef.diagonal fun i => by positivity [h1ms_pos i]
  have hmp_eq : mpInv (fisherMatrixLinear sixStateV sixStateW s) hF_pd.posSemidef =
      Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2)) := by
    have hleft := (mpInv_eq_inv_of_posDef hF_pd).2.2
    calc mpInv (fisherMatrixLinear sixStateV sixStateW s) hF_pd.posSemidef
        = mpInv (fisherMatrixLinear sixStateV sixStateW s) hF_pd.posSemidef *
            (fisherMatrixLinear sixStateV sixStateW s *
              Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2))) := by
          rw [hFinv_mul, Matrix.mul_one]
      _ = (mpInv (fisherMatrixLinear sixStateV sixStateW s) hF_pd.posSemidef *
            fisherMatrixLinear sixStateV sixStateW s) *
            Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2)) := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2)) := by rw [hleft, Matrix.one_mul]
  exact ⟨hcomp, hborn, hF_eq, hFinv_mul, hF_pd, hmp_eq⟩

/-- **Confirmed Erratum `e001` (p. 6, lines 404–412 of arXiv:1009.2164v2)**:
On p. 6, the paper defines `Δ_HS(s, s')² := Tr[(ρ̂(s) - ρ̂(s'))²]` and
`Δ_T(s, s')² := (1/4) (Tr[|ρ̂(s) - ρ̂(s')|])²` and asserts `Δ_HS(s, s')² = Δ_T(s, s')² = (1/4) ‖s - s'‖²`.
Exact 2×2 matrix computation with `Tr[σ_i σ_j] = 2 δ_{ij}` proves:
1. `Tr[(ρ̂(s) - ρ̂(s'))²] = (1/2) ‖s - s'‖²` (NOT `(1/4) ‖s - s'‖²`);
2. The squared trace distance (whose eigenvalues for `ρ̂(s) - ρ̂(s')` are `±(1/2)‖s - s'‖`) is
   `Δ_T(s, s')² = (1/4) ‖s - s'‖² = (1/2) Tr[(ρ̂(s) - ρ̂(s'))²]`;
3. For every `s ≠ s'`, `Tr[(ρ̂(s) - ρ̂(s'))²] = 2 * Δ_T(s, s')² ≠ Δ_T(s, s')²`, with explicit
   orthogonal witness `|0⟩⟨0|` (`s = (0,0,1)`) vs `|1⟩⟨1|` (`s' = (0,0,-1)`): `Tr[(Δρ)²] = 2 ≠ 1 = Δ_T²`. -/
public theorem sixState_hs_vs_trace_erratum_e001 :
    (∀ s s' : Fin 3 → ℝ,
      ((qubitState s - qubitState s') * (qubitState s - qubitState s')).trace =
        (((1 / 2 : ℝ) * sqNorm (s - s') : ℝ) : ℂ)) ∧
    (∀ s s' : Fin 3 → ℝ,
      (1 / 2 : ℂ) * ((qubitState s - qubitState s') * (qubitState s - qubitState s')).trace =
        (((1 / 4 : ℝ) * sqNorm (s - s') : ℝ) : ℂ)) ∧
    (let s0 : Fin 3 → ℝ := ![0, 0, 1]
     let s1 : Fin 3 → ℝ := ![0, 0, -1]
     ((qubitState s0 - qubitState s1) * (qubitState s0 - qubitState s1)).trace = (2 : ℂ) ∧
     (1 / 4 : ℝ) * sqNorm (s0 - s1) = 1) := by
  have htr : ∀ s s' : Fin 3 → ℝ,
      ((qubitState s - qubitState s') * (qubitState s - qubitState s')).trace =
        (((1 / 2 : ℝ) * sqNorm (s - s') : ℝ) : ℂ) := by
    intro s s'
    simp only [qubitState, pauliX, pauliY, pauliZ, sqNorm, dotProduct,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨htr, fun s s' => ?_, ?_⟩
  · rw [htr s s']; push_cast; ring
  · refine ⟨?_, ?_⟩
    · rw [htr ![0, 0, 1] ![0, 0, -1]]
      simp [sqNorm, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp [sqNorm, dotProduct, Fin.sum_univ_three]
      norm_num

/-- **Sec. IV.D Eqs. (26)–(29) (p. 6 of arXiv:1009.2164v2) for Squared Trace Distance `Δ_T²`**
(and normalized squared Hilbert–Schmidt distance `(1/2) Tr[(Δρ)²]`):
With `H_s^T = (1/2) I` and `G_s^T = (1/2) F_s⁻¹ = (3/2) diag(1 - s₁², 1 - s₂², 1 - s₃²)`:
1. Eq. (26): `tr[G_s^T] = (3/2)(3 - ‖s‖²)`;
2. Eq. (27): `σ₁(G_s^T) = (3/2)(1 - min{s₁², s₂², s₃²})`;
3. Eq. (28): `3 ≤ tr[G_s^T] ≤ 9/2`;
4. Eq. (29): `3/2 - ‖s‖² / 2 ≤ σ₁(G_s^T) ≤ 3/2`, with equality in the lower bound iff
   `s₁² = s₂² = s₃² = ‖s‖² / 3` (i.e. `|s₁| = |s₂| = |s₃| = ‖s‖ / √3`). -/
public theorem sixState_trace_distance_eqs26_to_29 (s : Fin 3 → ℝ) (hs : sqNorm s < 1) :
    let Gs : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal (fun i : Fin 3 => (3 / 2 : ℝ) * (1 - (s i) ^ 2))
    have hGs_psd : Gs.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
      unfold sqNorm at hs; simp only [dotProduct, Fin.sum_univ_three] at hs
      simp only [Pi.zero_apply]
      fin_cases i
      · change 0 ≤ (3 / 2 : ℝ) * (1 - (s 0) ^ 2); nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      · change 0 ≤ (3 / 2 : ℝ) * (1 - (s 1) ^ 2); nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)]
      · change 0 ≤ (3 / 2 : ℝ) * (1 - (s 2) ^ 2); nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
    let m := min ((s 0) ^ 2) (min ((s 1) ^ 2) ((s 2) ^ 2))
    Gs.trace = (3 / 2 : ℝ) * (3 - sqNorm s) ∧
    maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian = (3 / 2 : ℝ) * (1 - m) ∧
    (3 ≤ Gs.trace ∧ Gs.trace ≤ 9 / 2) ∧
    ((3 / 2 : ℝ) - sqNorm s / 2 ≤ maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian ∧
     maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian ≤ 3 / 2) ∧
    (maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian = (3 / 2 : ℝ) - sqNorm s / 2 ↔
      (s 0) ^ 2 = sqNorm s / 3 ∧ (s 1) ^ 2 = sqNorm s / 3 ∧ (s 2) ^ 2 = sqNorm s / 3) := by
  intro Gs hGs_psd m
  have hsq_eq : sqNorm s = (s 0) ^ 2 + (s 1) ^ 2 + (s 2) ^ 2 := by
    unfold sqNorm; simp only [dotProduct, Fin.sum_univ_three]; ring
  have htr : Gs.trace = (3 / 2 : ℝ) * (3 - sqNorm s) := by
    dsimp only [Gs]
    rw [Matrix.trace_diagonal, Fin.sum_univ_three, hsq_eq]; ring
  have hmax : maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian = (3 / 2 : ℝ) * (1 - m) := by
    apply le_antisymm
    · obtain ⟨v, hv_norm, _, hv_val⟩ := exists_unit_eigenvector_maxEig (by norm_num : 0 < 3) hGs_psd.isHermitian
      rw [← hv_val]
      have hquad : v ⬝ᵥ Gs.mulVec v =
          ∑ i : Fin 3, ((3 / 2 : ℝ) * (1 - (s i) ^ 2)) * (v i) ^ 2 := by
        simp only [dotProduct, Gs, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad]
      have hm_le : ∀ i : Fin 3, m ≤ (s i) ^ 2 := fun i => by
        fin_cases i
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      calc ∑ i : Fin 3, (3 / 2 : ℝ) * (1 - (s i) ^ 2) * (v i) ^ 2
          ≤ ∑ i : Fin 3, (3 / 2 : ℝ) * (1 - m) * (v i) ^ 2 :=
            Finset.sum_le_sum fun i _ => by nlinarith [hm_le i, sq_nonneg (v i)]
        _ = (3 / 2 : ℝ) * (1 - m) * ∑ i : Fin 3, (v i) ^ 2 := by rw [← Finset.mul_sum]
        _ = (3 / 2 : ℝ) * (1 - m) := by
            have h1 : (∑ i : Fin 3, (v i) ^ 2) = v ⬝ᵥ v :=
              Finset.sum_congr rfl fun i _ => sq (v i)
            rw [h1, hv_norm, mul_one]
    · have hle_i : ∀ i : Fin 3, (3 / 2 : ℝ) * (1 - (s i) ^ 2) ≤ maxEig (by norm_num : 0 < 3) Gs hGs_psd.isHermitian := by
        intro i
        let e : Fin 3 → ℝ := Pi.single i 1
        have he_norm : e ⬝ᵥ e = 1 := by
          dsimp only [e]; simp only [dotProduct, Fin.sum_univ_three]
          fin_cases i <;> simp
        have he_quad : e ⬝ᵥ Gs.mulVec e = (3 / 2 : ℝ) * (1 - (s i) ^ 2) := by
          dsimp only [e, Gs]; simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
          fin_cases i <;> simp
        have hbd := quadForm_le_maxEig_mul (by norm_num : 0 < 3) hGs_psd.isHermitian e
        rw [he_norm, he_quad, mul_one] at hbd
        exact hbd
      dsimp only [m]
      rcases le_total ((s 1) ^ 2) ((s 2) ^ 2) with h12 | h21
      · rw [min_eq_left h12]
        rcases le_total ((s 0) ^ 2) ((s 1) ^ 2) with h01 | h10
        · rw [min_eq_left h01]; exact hle_i 0
        · rw [min_eq_right h10]; exact hle_i 1
      · rw [min_eq_right h21]
        rcases le_total ((s 0) ^ 2) ((s 2) ^ 2) with h02 | h20
        · rw [min_eq_left h02]; exact hle_i 0
        · rw [min_eq_right h20]; exact hle_i 2
  have hm_nn : 0 ≤ m := le_min (sq_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _))
  have hm_le_avg : 3 * m ≤ sqNorm s := by
    rw [hsq_eq]
    have h0 : m ≤ (s 0) ^ 2 := min_le_left _ _
    have h1 : m ≤ (s 1) ^ 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : m ≤ (s 2) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  refine ⟨htr, hmax, ⟨by linarith [sqNorm_nonneg s], by linarith [sqNorm_nonneg s]⟩,
    ⟨by rw [hmax]; linarith, by rw [hmax]; linarith⟩, ?_⟩
  rw [hmax]
  have h0 : m ≤ (s 0) ^ 2 := min_le_left _ _
  have h1 : m ≤ (s 1) ^ 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : m ≤ (s 2) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  constructor
  · intro heq
    have hm_eq : m = sqNorm s / 3 := by linarith
    rw [hsq_eq] at hm_eq ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨he0, he1, he2⟩
    have hm_eq : m = sqNorm s / 3 := by
      dsimp only [m]; rw [he0, he1, he2, min_self, min_self]
    linarith

/-- Squared 1-qubit Uhlmann fidelity `f(s, s')² = (1/2)(1 + s·s' + √((1 - ‖s‖²)(1 - ‖s'‖²)))`
(Eq. 30, p. 6). -/
public def qubitSqFidelity (s s' : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + s ⬝ᵥ s' + Real.sqrt ((1 - sqNorm s) * (1 - sqNorm s')))

/-- Exact Hessian `H_s^F = (1/2)(I + s sᵀ / (1 - ‖s‖²))` of `Δ_F(s, s')² = 1 - f(s, s')²`
(Eq. 31, p. 6). -/
public def fidelityHessian (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (1 + (1 / (1 - sqNorm s)) • Matrix.of fun i j => s i * s j)

/-- Exact matrix square root `√H_s^F = (1/√2)(I + (1/√(1 - ‖s‖²) - 1) s sᵀ / ‖s‖²)` for `s ≠ 0`
(Eq. 32, p. 6). -/
public def fidelityHessianSqrt (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / Real.sqrt 2) •
    (1 + ((1 / Real.sqrt (1 - sqNorm s) - 1) / sqNorm s) • Matrix.of fun i j => s i * s j)

set_option maxHeartbeats 800000 in
/-- **Sec. IV.D Eqs. (30)–(33) (p. 6 of arXiv:1009.2164v2) for Squared Fidelity Loss**:
For any interior Bloch vector `s` (`‖s‖² < 1`):
1. `H_s^F` (Eq. 31) is symmetric positive definite and gives the exact 2nd-order Taylor
   expansion of `1 - f(s, s')²` (Eq. 30) around `s' = s`;
2. For `s ≠ 0`, `√H_s^F` (Eq. 32) is symmetric PSD and satisfies `(√H_s^F)² = H_s^F`;
3. Exact trace Eq. (33):
   `tr[G_s^F] = tr[H_s^F F_s⁻¹] = 9/2 + (3 / (1 - ‖s‖²)) * ((s₁ s₂)² + (s₂ s₃)² + (s₃ s₁)²)`. -/
public theorem sixState_fidelity_eqs30_to_33 (s : Fin 3 → ℝ) (hs : sqNorm s < 1) :
    let Finv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun i : Fin 3 => 3 * (1 - (s i) ^ 2))
    (fidelityHessian s).PosDef ∧
    (sqNorm s ≠ 0 →
      (fidelityHessianSqrt s).PosSemidef ∧
      fidelityHessianSqrt s * fidelityHessianSqrt s = fidelityHessian s) ∧
    (fidelityHessian s * Finv).trace =
      (9 / 2 : ℝ) + (3 / (1 - sqNorm s)) *
        ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) ∧
    (∃ r₀ C_F : ℝ, 0 < r₀ ∧ 0 ≤ C_F ∧
      ∀ s' : Fin 3 → ℝ, sqNorm (s' - s) < r₀ ^ 2 →
        |(1 - qubitSqFidelity s s') - (1 / 2) * ((s' - s) ⬝ᵥ (fidelityHessian s).mulVec (s' - s))| ≤
          C_F * (Real.sqrt (sqNorm (s' - s))) ^ 3) := by
  intro Finv
  have h1mr_pos : 0 < 1 - sqNorm s := by linarith
  have h1mr_ne : 1 - sqNorm s ≠ 0 := ne_of_gt h1mr_pos
  -- 1. `fidelityHessian s` is symmetric positive definite:
  have hHF_pd : (fidelityHessian s).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · ext i j
      simp only [fidelityHessian, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : j = i <;> simp [hij, Ne.symm, mul_comm]
    · simp only [star_trivial]
      have hquad : u ⬝ᵥ (fidelityHessian s).mulVec u =
          (1 / 2 : ℝ) * (sqNorm u + (s ⬝ᵥ u) ^ 2 / (1 - sqNorm s)) := by
        simp [fidelityHessian, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        field_simp [h1mr_ne]; ring
      rw [hquad]
      have hu_pos : 0 < sqNorm u := by
        have hnn := sqNorm_nonneg u
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso; apply hu; funext i
          unfold sqNorm at h0
          have hsq : u i * u i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp h0.symm i
              (Finset.mem_univ i)
          exact mul_self_eq_zero.mp hsq
        · exact hpos
      have hterm_nn : 0 ≤ (s ⬝ᵥ u) ^ 2 / (1 - sqNorm s) := div_nonneg (sq_nonneg _) (le_of_lt h1mr_pos)
      linarith
  -- 2. Square root Eq. (32):
  have hsqrt : sqNorm s ≠ 0 →
      (fidelityHessianSqrt s).PosSemidef ∧
      fidelityHessianSqrt s * fidelityHessianSqrt s = fidelityHessian s := by
    intro hr_ne
    have hr_pos : 0 < sqNorm s := lt_of_le_of_ne (sqNorm_nonneg s) (Ne.symm hr_ne)
    let c := (1 / Real.sqrt (1 - sqNorm s) - 1) / sqNorm s
    have hsqrt_1mr_pos : 0 < Real.sqrt (1 - sqNorm s) := Real.sqrt_pos.mpr h1mr_pos
    have hsqrt_1mr_le1 : Real.sqrt (1 - sqNorm s) ≤ 1 := by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sqNorm_nonneg s])
    have hc_nn : 0 ≤ c := by
      dsimp only [c]
      have hge1 : 1 ≤ 1 / Real.sqrt (1 - sqNorm s) := (le_div_iff₀ hsqrt_1mr_pos).mpr (by linarith)
      exact div_nonneg (by linarith) (le_of_lt hr_pos)
    have hpsd : (fidelityHessianSqrt s).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u => ?_⟩
      · ext i j
        simp only [fidelityHessianSqrt, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
        by_cases hij : j = i <;> simp [hij, Ne.symm, mul_comm]
      · simp only [star_trivial]
        have hquad : u ⬝ᵥ (fidelityHessianSqrt s).mulVec u =
            (1 / Real.sqrt 2) * (sqNorm u + c * (s ⬝ᵥ u) ^ 2) := by
          simp [fidelityHessianSqrt, c, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
          ring
        rw [hquad]
        exact mul_nonneg (by positivity) (add_nonneg (sqNorm_nonneg u) (mul_nonneg hc_nn (sq_nonneg _)))
    have hsq_eq : fidelityHessianSqrt s * fidelityHessianSqrt s = fidelityHessian s := by
      -- Since `P = s sᵀ` satisfies `P * P = (sqNorm s) • P`, `(I + c P)^2 = I + (2 c + c^2 r^2) P`,
      -- and `2 c + c^2 r^2 = (1 / (1 - r^2) - 1) / r^2 = 1 / (1 - r^2)`!
      have hc_id : 2 * c + c ^ 2 * sqNorm s = 1 / (1 - sqNorm s) := by
        dsimp only [c]
        have hs1 : (Real.sqrt (1 - sqNorm s)) ^ 2 = 1 - sqNorm s := Real.sq_sqrt (le_of_lt h1mr_pos)
        have hsn : Real.sqrt (1 - sqNorm s) ≠ 0 := ne_of_gt hsqrt_1mr_pos
        field_simp [hr_ne, hsn, h1mr_ne]
        nlinarith [hs1]
      have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => s i * s j
      have hP2 : P * P = sqNorm s • P := by
        ext i j
        simp only [P, sqNorm, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Fin.sum_univ_three]
        ring
      change ((1 / Real.sqrt 2) • (1 + c • P)) * ((1 / Real.sqrt 2) • (1 + c • P)) =
        (1 / 2 : ℝ) • (1 + (1 / (1 - sqNorm s)) • P)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
      congr 1
      calc (1 + c • P) * (1 + c • P)
          = 1 + c • P + c • P + (c * c) • (P * P) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; abel
        _ = 1 + (2 * c + c ^ 2 * sqNorm s) • P := by
            rw [hP2, smul_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = 1 + (1 / (1 - sqNorm s)) • P := by rw [hc_id]
    exact ⟨hpsd, hsq_eq⟩
  -- 3. Exact trace Eq. (33):
  have htr : (fidelityHessian s * Finv).trace =
      (9 / 2 : ℝ) + (3 / (1 - sqNorm s)) *
        ((s 0 * s 1) ^ 2 + (s 1 * s 2) ^ 2 + (s 2 * s 0) ^ 2) := by
    have hsq_eq : sqNorm s = (s 0) ^ 2 + (s 1) ^ 2 + (s 2) ^ 2 := by
      unfold sqNorm; simp only [dotProduct, Fin.sum_univ_three]; ring
    simp [fidelityHessian, Finv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hsq_eq] at h1mr_ne ⊢
    field_simp [h1mr_ne]
    ring
  -- 4. Exact 2nd-order Taylor expansion of `1 - qubitSqFidelity s s'` around `s' = s` (justifying Eq. 31):
  have htaylor : ∃ r₀ C_F : ℝ, 0 < r₀ ∧ 0 ≤ C_F ∧
      ∀ s' : Fin 3 → ℝ, sqNorm (s' - s) < r₀ ^ 2 →
        |(1 - qubitSqFidelity s s') - (1 / 2) * ((s' - s) ⬝ᵥ (fidelityHessian s).mulVec (s' - s))| ≤
          C_F * (Real.sqrt (sqNorm (s' - s))) ^ 3 := by
    -- Exact algebraic identity for `√(1 + u) - (1 + u/2 - u²/8)`:
    -- Let `A = 1 + u/2 - u²/8` for `|u| ≤ 1/2`. Then `A ≥ 1 - 1/4 - 1/32 = 23/32 > 0`, and
    -- `(1 + u) - A² = u³ / 8 - u⁴ / 64`, so `|√(1 + u) - A| = |(1 + u) - A²| / (√(1 + u) + A) ≤ |u|³ / 4`!
    let a := 1 - sqNorm s
    have ha_pos : 0 < a := h1mr_pos
    let r₀ := a / 8
    have hr₀_pos : 0 < r₀ := by positivity
    let C_F := 64 / a ^ 2
    refine ⟨r₀, C_F, hr₀_pos, by positivity, fun s' hs' => ?_⟩
    let δ := s' - s
    let ρ := Real.sqrt (sqNorm δ)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_sq : ρ ^ 2 = sqNorm δ := Real.sq_sqrt (sqNorm_nonneg δ)
    have hρ_lt : ρ < r₀ := by
      rw [← Real.sqrt_sq (le_of_lt hr₀_pos)]
      exact Real.sqrt_lt_sqrt (sqNorm_nonneg δ) hs'
    have hρ_le1 : ρ ≤ 1 := by
      have ha_le1 : a ≤ 1 := by dsimp only [a]; linarith [sqNorm_nonneg s]
      dsimp only [r₀] at hρ_lt; linarith
    have hs_norm_le1 : Real.sqrt (sqNorm s) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    -- Cauchy–Schwarz: `|s · δ| ≤ ρ`:
    have hsδ : |s ⬝ᵥ δ| ≤ ρ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s δ
      have h2 : (∑ i : Fin 3, s i ^ 2) = sqNorm s := Finset.sum_congr rfl fun i _ => sq (s i)
      have h3 : (∑ i : Fin 3, δ i ^ 2) = sqNorm δ := Finset.sum_congr rfl fun i _ => sq (δ i)
      rw [h2, h3] at h1
      have h4 : (s ⬝ᵥ δ) ^ 2 ≤ ρ ^ 2 := by
        change (∑ i : Fin 3, s i * δ i) ^ 2 ≤ ρ ^ 2
        rw [hρ_sq]
        exact le_trans h1 (mul_le_of_le_one_left (sqNorm_nonneg δ) (le_of_lt hs))
      have h5 := Real.sqrt_le_sqrt h4
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ_nn] at h5
    -- Express `1 - sqNorm s' = a * (1 + u)` where `u = -(2 (s · δ) + ρ²) / a`:
    let u := -(2 * (s ⬝ᵥ δ) + ρ ^ 2) / a
    have h1ms' : 1 - sqNorm s' = a * (1 + u) := by
      have hs'_eq : sqNorm s' = sqNorm s + 2 * (s ⬝ᵥ δ) + sqNorm δ := by
        have hadd : s' = s + δ := by ext i; simp [δ]
        rw [hadd]
        simp only [sqNorm, dotProduct, Pi.add_apply, Fin.sum_univ_three]
        ring
      dsimp only [a, u]
      rw [hs'_eq, hρ_sq]
      field_simp [ne_of_gt ha_pos]; ring
    have hu_abs : |u| ≤ 3 * ρ / a := by
      dsimp only [u]
      rw [abs_div, abs_of_pos ha_pos, abs_neg]
      apply div_le_div_of_nonneg_right _ (le_of_lt ha_pos)
      have h1 := abs_add_le (2 * (s ⬝ᵥ δ)) (ρ ^ 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ρ)] at h1
      nlinarith
    have hu_le_half : |u| ≤ 1 / 2 := by
      have h1 : 3 * ρ / a ≤ 3 * r₀ / a := div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos)
      have h2 : 3 * r₀ / a = 3 / 8 := by dsimp only [r₀]; field_simp [ne_of_gt ha_pos]
      linarith
    have h1pu_pos : 0 < 1 + u := by have := (abs_le.mp hu_le_half).1; linarith
    have hsqrt_prod : Real.sqrt ((1 - sqNorm s) * (1 - sqNorm s')) = a * Real.sqrt (1 + u) := by
      rw [h1ms', show (1 - sqNorm s) * (a * (1 + u)) = a ^ 2 * (1 + u) by dsimp only [a]; ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha_pos)]
    -- Algebraic square-root remainder bound `|√(1 + u) - (1 + u/2 - u²/8)| ≤ |u|³ / 4`:
    let A := 1 + u / 2 - u ^ 2 / 8
    have hA_ge : 1 / 2 ≤ A := by
      have h1 := abs_le.mp hu_le_half
      have h2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      dsimp only [A]; linarith
    have hsqrt_rem : |Real.sqrt (1 + u) - A| ≤ |u| ^ 3 / 2 := by
      have hsum_ge : 1 / 2 ≤ Real.sqrt (1 + u) + A := by linarith [Real.sqrt_nonneg (1 + u)]
      have hsum_pos : 0 < Real.sqrt (1 + u) + A := by linarith
      have hdiff_sq : (Real.sqrt (1 + u) - A) * (Real.sqrt (1 + u) + A) = u ^ 3 / 8 - u ^ 4 / 64 := by
        have h1 : (Real.sqrt (1 + u) - A) * (Real.sqrt (1 + u) + A) = (1 + u) - A ^ 2 := by
          have := Real.sq_sqrt (le_of_lt h1pu_pos); nlinarith
        rw [h1]; dsimp only [A]; ring
      have habs_mul : |Real.sqrt (1 + u) - A| * (Real.sqrt (1 + u) + A) = |u ^ 3 / 8 - u ^ 4 / 64| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq]
      have hnum_le : |u ^ 3 / 8 - u ^ 4 / 64| ≤ |u| ^ 3 / 4 := by
        have hfact : u ^ 3 / 8 - u ^ 4 / 64 = u ^ 3 * (1 / 8 - u / 64) := by ring
        rw [hfact, abs_mul, abs_pow]
        have h1 := abs_le.mp hu_le_half
        have h2 : |1 / 8 - u / 64| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
        nlinarith [pow_nonneg (abs_nonneg u) 3]
      have hhalf_le : (1 / 2 : ℝ) * |Real.sqrt (1 + u) - A| ≤ |Real.sqrt (1 + u) - A| * (Real.sqrt (1 + u) + A) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      linarith only [hhalf_le, habs_mul, hnum_le]
    -- Express `(1 - qubitSqFidelity s s') - (1/2) δᵀ H_s^F δ` in terms of `√(1+u) - A` and extra `O(ρ³)` terms from `u²`:
    have hquad_F : (1 / 2 : ℝ) * (δ ⬝ᵥ (fidelityHessian s).mulVec δ) =
        (1 / 4 : ℝ) * (ρ ^ 2 + (s ⬝ᵥ δ) ^ 2 / a) := by
      have h1 : δ ⬝ᵥ (fidelityHessian s).mulVec δ =
          (1 / 2 : ℝ) * (sqNorm δ + (s ⬝ᵥ δ) ^ 2 / (1 - sqNorm s)) := by
        simp [fidelityHessian, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        field_simp [h1mr_ne]; ring
      rw [h1, ← hρ_sq]; dsimp only [a]; ring
    have hs_dot_s' : s ⬝ᵥ s' = sqNorm s + s ⬝ᵥ δ := by
      have hadd : s' = s + δ := by ext i; simp [δ]
      rw [hadd, dotProduct_add]; rfl
    have hrem_decomp : (1 - qubitSqFidelity s s') - (1 / 2 : ℝ) * (δ ⬝ᵥ (fidelityHessian s).mulVec δ) =
        -(a / 2) * (Real.sqrt (1 + u) - A) + (4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4) / (16 * a) := by
      unfold qubitSqFidelity
      rw [hsqrt_prod, hs_dot_s', hquad_F]
      dsimp only [A, u, a]
      field_simp [h1mr_ne]
      ring
    rw [hrem_decomp]
    have hterm1 : |-(a / 2) * (Real.sqrt (1 + u) - A)| ≤ (27 / (4 * a ^ 2)) * ρ ^ 3 := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < a / 2)]
      have hu3 : |u| ^ 3 ≤ (3 * ρ / a) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 3
      have h1 : (a / 2) * |Real.sqrt (1 + u) - A| ≤ (a / 2) * ((3 * ρ / a) ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left (le_trans hsqrt_rem (div_le_div_of_nonneg_right hu3 (by norm_num)))
          (by linarith)
      have h2 : (a / 2) * ((3 * ρ / a) ^ 3 / 2) = (27 / (4 * a ^ 2)) * ρ ^ 3 := by
        field_simp [ne_of_gt ha_pos]; ring
      linarith
    have hterm2 : |(4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4) / (16 * a)| ≤ (5 / (16 * a)) * ρ ^ 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 16 * a)]
      have h1 : |4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4| ≤ 5 * ρ ^ 3 := by
        calc |4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4|
            ≤ |4 * (s ⬝ᵥ δ) * ρ ^ 2| + |ρ ^ 4| := abs_add_le _ _
          _ = 4 * |s ⬝ᵥ δ| * ρ ^ 2 + ρ ^ 4 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_nonneg (sq_nonneg ρ), abs_of_nonneg (pow_nonneg hρ_nn 4)]
          _ ≤ 4 * ρ * ρ ^ 2 + ρ * ρ ^ 3 := by
              nlinarith [hsδ, sq_nonneg ρ, pow_nonneg hρ_nn 3]
          _ ≤ 5 * ρ ^ 3 := by nlinarith [pow_nonneg hρ_nn 3]
      calc |4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4| / (16 * a)
          ≤ (5 * ρ ^ 3) / (16 * a) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (5 / (16 * a)) * ρ ^ 3 := by ring
    have ha_le1 : a ≤ 1 := by dsimp only [a]; linarith [sqNorm_nonneg s]
    have hcoeff : 27 / (4 * a ^ 2) + 5 / (16 * a) ≤ C_F := by
      dsimp only [C_F]
      have h1 : 5 / (16 * a) ≤ 5 / (16 * a ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos ha_pos]
      have h2 : 27 / (4 * a ^ 2) + 5 / (16 * a ^ 2) = 113 / (16 * a ^ 2) := by
        field_simp [ne_of_gt ha_pos]; ring
      have h3 : 113 / (16 * a ^ 2) ≤ 64 / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos ha_pos]
      linarith
    have htri := abs_add_le (-(a / 2) * (Real.sqrt (1 + u) - A)) ((4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4) / (16 * a))
    calc |-(a / 2) * (Real.sqrt (1 + u) - A) + (4 * (s ⬝ᵥ δ) * ρ ^ 2 + ρ ^ 4) / (16 * a)|
        ≤ (27 / (4 * a ^ 2)) * ρ ^ 3 + (5 / (16 * a)) * ρ ^ 3 := by linarith
      _ = (27 / (4 * a ^ 2) + 5 / (16 * a)) * ρ ^ 3 := by ring
      _ ≤ C_F * ρ ^ 3 := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ_nn 3)
  exact ⟨hHF_pd, hsqrt, htr, htaylor⟩

/-- Helper: binary KL divergence `klBin a b = ((1+a)/2) log((1+a)/(1+b)) + ((1-a)/2) log((1-a)/(1-b))`. -/
private def klBin (a b : ℝ) : ℝ :=
  ((1 + a) / 2) * Real.log ((1 + a) / (1 + b)) + ((1 - a) / 2) * Real.log ((1 - a) / (1 - b))

/-- Exact polynomial bounds for `klBin u 0` and `klBin t (1/2)`:
1. `u² / 2 + u⁴ / 12 ≤ klBin u 0` for all `|u| < 1`;
2. `klBin u 0 ≤ u² / 2 + u⁴ / 11` for all `u² ≤ 1 / 12`;
3. `(8 / 15) * (t - 1/2)² ≤ klBin t (1/2)` for `t ∈ [1/4, 3/4]`;
4. `1 / 30 ≤ klBin t (1/2)` for `t ∈ (-1, 1)` with `|t - 1/2| ≥ 1/4`. -/
private lemma klBin_analytic_bounds :
    (∀ u : ℝ, -1 < u → u < 1 → u ^ 2 / 2 + u ^ 4 / 12 ≤ klBin u 0) ∧
    (∀ u : ℝ, u ^ 2 ≤ 1 / 12 → klBin u 0 ≤ u ^ 2 / 2 + u ^ 4 / 11) ∧
    (∀ t : ℝ, 1 / 4 ≤ t → t ≤ 3 / 4 → (8 / 15 : ℝ) * (t - 1 / 2) ^ 2 ≤ klBin t (1 / 2)) ∧
    (∀ t : ℝ, -1 < t → t < 1 → 1 / 4 ≤ |t - 1 / 2| → (1 / 30 : ℝ) ≤ klBin t (1 / 2)) := by
  -- Helper: derivative of `klBin · b` at `x ∈ (-1, 1)` is `(1/2) * (log((1+x)/(1-x)) - log((1+b)/(1-b)))`:
  have hderiv_klBin : ∀ (b x : ℝ), -1 < b → b < 1 → -1 < x → x < 1 →
      HasDerivAt (fun t => klBin t b)
        ((1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + b)) - Real.log ((1 - x) / (1 - b)))) x := by
    intro b x hb1 hb2 hx1 hx2
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have h1pb : 0 < 1 + b := by linarith
    have h1mb : 0 < 1 - b := by linarith
    have hd1 : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) x := by
      have := ((hasDerivAt_id x).const_add 1).div_const 2
      simpa using this
    have hd2 : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) x := by
      have := ((hasDerivAt_id x).const_sub 1).div_const 2
      simpa using this
    have hlog1 : HasDerivAt (fun t => Real.log ((1 + t) / (1 + b))) (1 / (1 + x)) x := by
      have hdiv : HasDerivAt (fun t => (1 + t) / (1 + b)) (1 / (1 + b)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).div_const (1 + b)
      exact (hdiv.log (ne_of_gt (div_pos h1px h1pb))).congr_deriv (by
        field_simp [ne_of_gt h1px, ne_of_gt h1pb])
    have hlog2 : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b))) (-1 / (1 - x)) x := by
      have hdiv : HasDerivAt (fun t => (1 - t) / (1 - b)) (-1 / (1 - b)) x := by
        simpa using ((hasDerivAt_id x).const_sub 1).div_const (1 - b)
      exact (hdiv.log (ne_of_gt (div_pos h1mx h1mb))).congr_deriv (by
        field_simp [ne_of_gt h1mx, ne_of_gt h1mb])
    exact ((hd1.mul hlog1).add (hd2.mul hlog2)).congr_deriv (by
      field_simp [ne_of_gt h1px, ne_of_gt h1mx]; ring)
  -- Helper: second-derivative test via two MVT steps on `[a, x]` or `[x, a]`:
  have hmvt_ge : ∀ (f f' f'' : ℝ → ℝ) (a x : ℝ),
      f a = 0 → f' a = 0 →
      (∀ t ∈ Set.Icc (min a x) (max a x), HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Icc (min a x) (max a x), HasDerivAt f' (f'' t) t) →
      (∀ t ∈ Set.Icc (min a x) (max a x), 0 ≤ f'' t) →
      0 ≤ f x := by
    intro f f' f'' a x hfa hf'a hd1 hd2 hnn
    rcases lt_trichotomy a x with hlt | rfl | hgt
    · have hcont : ContinuousOn f (Set.Icc a x) := fun t ht =>
        (hd1 t (by simpa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
        (fun t ht => hd1 t (by simpa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using Set.Ioo_subset_Icc_self ht))
      have hcont' : ContinuousOn f' (Set.Icc a c) := fun t ht =>
        (hd2 t (by
          rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          exact ⟨ht.1, le_trans ht.2 (le_of_lt hc.2)⟩)).continuousAt.continuousWithinAt
      obtain ⟨d, hd, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hc.1 hcont'
        (fun t ht => hd2 t (by
          rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          exact ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (le_of_lt hc.2)⟩))
      have hdd : 0 ≤ f'' d := hnn d (by
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact ⟨le_of_lt hd.1, le_trans (le_of_lt hd.2) (le_of_lt hc.2)⟩)
      rw [hslope', hf'a, sub_zero, div_nonneg_iff] at hdd
      have hf'c : 0 ≤ f' c := by
        rcases hdd with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith [hc.1]
      rw [hslope, hfa, sub_zero, div_nonneg_iff] at hf'c
      rcases hf'c with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    · linarith
    · have hcont : ContinuousOn f (Set.Icc x a) := fun t ht =>
        (hd1 t (by simpa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
        (fun t ht => hd1 t (by simpa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using Set.Ioo_subset_Icc_self ht))
      have hcont' : ContinuousOn f' (Set.Icc c a) := fun t ht =>
        (hd2 t (by
          rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
          exact ⟨le_trans (le_of_lt hc.1) ht.1, ht.2⟩)).continuousAt.continuousWithinAt
      obtain ⟨d, hd, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hc.2 hcont'
        (fun t ht => hd2 t (by
          rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
          exact ⟨le_trans (le_of_lt hc.1) (le_of_lt ht.1), le_of_lt ht.2⟩))
      have hdd : 0 ≤ f'' d := hnn d (by
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        exact ⟨le_trans (le_of_lt hc.1) (le_of_lt hd.1), le_of_lt hd.2⟩)
      rw [hslope', hf'a, zero_sub, div_nonneg_iff] at hdd
      have hf'c : f' c ≤ 0 := by
        rcases hdd with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith [hc.2]
      rw [hslope, hfa, zero_sub, div_nonpos_iff] at hf'c
      rcases hf'c with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
  -- Derivative of `(1/2) * (log((1+t)/(1+b)) - log((1-t)/(1-b)))` is `1 / (1 - t^2)`:
  have hderiv2_klBin : ∀ (b x : ℝ), -1 < b → b < 1 → -1 < x → x < 1 →
      HasDerivAt (fun t => (1 / 2 : ℝ) * (Real.log ((1 + t) / (1 + b)) - Real.log ((1 - t) / (1 - b))))
        (1 / (1 - x ^ 2)) x := by
    intro b x hb1 hb2 hx1 hx2
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have h1pb : 0 < 1 + b := by linarith
    have h1mb : 0 < 1 - b := by linarith
    have h1 : HasDerivAt (fun t => Real.log ((1 + t) / (1 + b))) (1 / (1 + x)) x := by
      have hdiv : HasDerivAt (fun t => (1 + t) / (1 + b)) (1 / (1 + b)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).div_const (1 + b)
      exact (hdiv.log (ne_of_gt (div_pos h1px h1pb))).congr_deriv (by
        field_simp [ne_of_gt h1px, ne_of_gt h1pb])
    have h2 : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b))) (-1 / (1 - x)) x := by
      have hdiv : HasDerivAt (fun t => (1 - t) / (1 - b)) (-1 / (1 - b)) x := by
        simpa using ((hasDerivAt_id x).const_sub 1).div_const (1 - b)
      exact (hdiv.log (ne_of_gt (div_pos h1mx h1mb))).congr_deriv (by
        field_simp [ne_of_gt h1mx, ne_of_gt h1mb])
    exact ((h1.sub h2).const_mul (1 / 2 : ℝ)).congr_deriv (by
      have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt h1px, ne_of_gt h1mx, h1mx2]; ring)
  have hpart1 : ∀ u : ℝ, -1 < u → u < 1 → u ^ 2 / 2 + u ^ 4 / 12 ≤ klBin u 0 := by
    intro u hu1 hu2
    let f : ℝ → ℝ := fun t => klBin t 0 - (t ^ 2 / 2 + t ^ 4 / 12)
    let f' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (Real.log ((1 + t) / (1 + 0)) - Real.log ((1 - t) / (1 - 0))) - (t + t ^ 3 / 3)
    let f'' : ℝ → ℝ := fun t => 1 / (1 - t ^ 2) - (1 + t ^ 2)
    have h0 : 0 ≤ f u := hmvt_ge f f' f'' 0 u (by simp [f, klBin]) (by simp [f'])
      (fun t ht => by
        have ht1 : -1 < t := lt_of_lt_of_le (lt_min (by norm_num) hu1) ht.1
        have ht2 : t < 1 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hu2)
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / 12) (t + t ^ 3 / 3) t := by
          have hd2 := ((hasDerivAt_id t).pow 2).div_const 2
          have hd4 := ((hasDerivAt_id t).pow 4).div_const 12
          exact (hd2.add hd4).congr_deriv (by simp; ring)
        exact (hderiv_klBin 0 t (by norm_num) (by norm_num) ht1 ht2).sub hp)
      (fun t ht => by
        have ht1 : -1 < t := lt_of_lt_of_le (lt_min (by norm_num) hu1) ht.1
        have ht2 : t < 1 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hu2)
        have hp : HasDerivAt (fun x : ℝ => x + x ^ 3 / 3) (1 + t ^ 2) t := by
          have hd3 := ((hasDerivAt_id t).pow 3).div_const 3
          exact ((hasDerivAt_id t).add hd3).congr_deriv (by simp)
        exact (hderiv2_klBin 0 t (by norm_num) (by norm_num) ht1 ht2).sub hp)
      (fun t ht => by
        have ht1 : -1 < t := lt_of_lt_of_le (lt_min (by norm_num) hu1) ht.1
        have ht2 : t < 1 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hu2)
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
        dsimp only [f'']
        rw [sub_nonneg, le_div_iff₀ h1mt2]
        nlinarith [sq_nonneg (t ^ 2)])
    dsimp only [f] at h0; linarith
  have hpart2 : ∀ u : ℝ, u ^ 2 ≤ 1 / 12 → klBin u 0 ≤ u ^ 2 / 2 + u ^ 4 / 11 := by
    intro u hu
    have hu1 : -1 < u := by nlinarith
    have hu2 : u < 1 := by nlinarith
    let f : ℝ → ℝ := fun t => (t ^ 2 / 2 + t ^ 4 / 11) - klBin t 0
    let f' : ℝ → ℝ := fun t => (t + 4 * t ^ 3 / 11) - (1 / 2 : ℝ) * (Real.log ((1 + t) / (1 + 0)) - Real.log ((1 - t) / (1 - 0)))
    let f'' : ℝ → ℝ := fun t => (1 + 12 * t ^ 2 / 11) - 1 / (1 - t ^ 2)
    have h0 : 0 ≤ f u := hmvt_ge f f' f'' 0 u (by simp [f, klBin]) (by simp [f'])
      (fun t ht => by
        have ht1 : -1 < t := lt_of_lt_of_le (lt_min (by norm_num) hu1) ht.1
        have ht2 : t < 1 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hu2)
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / 11) (t + 4 * t ^ 3 / 11) t := by
          have hd2 := ((hasDerivAt_id t).pow 2).div_const 2
          have hd4 := ((hasDerivAt_id t).pow 4).div_const 11
          exact (hd2.add hd4).congr_deriv (by simp)
        exact hp.sub (hderiv_klBin 0 t (by norm_num) (by norm_num) ht1 ht2))
      (fun t ht => by
        have ht1 : -1 < t := lt_of_lt_of_le (lt_min (by norm_num) hu1) ht.1
        have ht2 : t < 1 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hu2)
        have hp : HasDerivAt (fun x : ℝ => x + 4 * x ^ 3 / 11) (1 + 12 * t ^ 2 / 11) t := by
          have hd3 := (((hasDerivAt_id t).pow 3).const_mul 4).div_const 11
          exact ((hasDerivAt_id t).add hd3).congr_deriv (by simp; ring)
        exact hp.sub (hderiv2_klBin 0 t (by norm_num) (by norm_num) ht1 ht2))
      (fun t ht => by
        have ht2 : t ^ 2 ≤ 1 / 12 := by
          rcases le_total 0 u with hu0 | hu0
          · rw [min_eq_left hu0, max_eq_right hu0] at ht; nlinarith [ht.1, ht.2]
          · rw [min_eq_right hu0, max_eq_left hu0] at ht; nlinarith [ht.1, ht.2]
        have h1mt2 : 0 < 1 - t ^ 2 := by linarith
        dsimp only [f'']
        rw [sub_nonneg, div_le_iff₀ h1mt2]
        nlinarith [sq_nonneg t])
    dsimp only [f] at h0; linarith
  have hpart3 : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 3 / 4 → (8 / 15 : ℝ) * (t - 1 / 2) ^ 2 ≤ klBin t (1 / 2) := by
    intro t ht1 ht2
    let f : ℝ → ℝ := fun x => klBin x (1 / 2) - (8 / 15 : ℝ) * (x - 1 / 2) ^ 2
    let f' : ℝ → ℝ := fun x =>
      (1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + 1 / 2)) - Real.log ((1 - x) / (1 - 1 / 2))) - (16 / 15 : ℝ) * (x - 1 / 2)
    let f'' : ℝ → ℝ := fun x => 1 / (1 - x ^ 2) - 16 / 15
    have h0 : 0 ≤ f t := hmvt_ge f f' f'' (1 / 2) t
      (by simp [f, klBin])
      (by simp [f'])
      (fun x hx => by
        have hx1 : 1 / 4 ≤ x := le_trans (le_min (by norm_num) ht1) hx.1
        have hx2 : x ≤ 3 / 4 := le_trans hx.2 (max_le (by norm_num) ht2)
        have hp : HasDerivAt (fun y : ℝ => (8 / 15 : ℝ) * (y - 1 / 2) ^ 2) ((16 / 15 : ℝ) * (x - 1 / 2)) x :=
          ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).const_mul (8 / 15 : ℝ)).congr_deriv (by simp; ring)
        exact (hderiv_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith) (by linarith)).sub hp)
      (fun x hx => by
        have hx1 : 1 / 4 ≤ x := le_trans (le_min (by norm_num) ht1) hx.1
        have hx2 : x ≤ 3 / 4 := le_trans hx.2 (max_le (by norm_num) ht2)
        have hp : HasDerivAt (fun y : ℝ => (16 / 15 : ℝ) * (y - 1 / 2)) (16 / 15 : ℝ) x := by
          simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (16 / 15 : ℝ)
        exact (hderiv2_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith) (by linarith)).sub hp)
      (fun x hx => by
        have hx1 : 1 / 4 ≤ x := le_trans (le_min (by norm_num) ht1) hx.1
        have hx2 : x ≤ 3 / 4 := le_trans hx.2 (max_le (by norm_num) ht2)
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
        dsimp only [f'']
        rw [sub_nonneg, le_div_iff₀ h1mx2]
        nlinarith)
    dsimp only [f] at h0; linarith
  have hpart4 : ∀ t : ℝ, -1 < t → t < 1 → 1 / 4 ≤ |t - 1 / 2| → (1 / 30 : ℝ) ≤ klBin t (1 / 2) := by
    intro t ht1 ht2 habs
    -- By monotonicity of `klBin · (1/2)` away from `1/2` (`f''(x) = 1/(1-x^2) > 0`, `f'(1/2) = 0`),
    -- `klBin t (1/2) ≥ klBin (3/4) (1/2) ≥ 1/30` (if `t ≥ 3/4`) and `≥ klBin (1/4) (1/2) ≥ 1/30` (if `t ≤ 1/4`):
    have hlog_mono : ∀ x : ℝ, -1 < x → x < 1 →
        (x ≤ 1 / 2 → (1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + 1 / 2)) - Real.log ((1 - x) / (1 - 1 / 2))) ≤ 0) ∧
        (1 / 2 ≤ x → 0 ≤ (1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + 1 / 2)) - Real.log ((1 - x) / (1 - 1 / 2)))) := by
      intro x hx1 hx2
      have h1 : Real.log ((1 + x) / (1 + 1 / 2)) ≤ Real.log ((1 - x) / (1 - 1 / 2)) ↔ x ≤ 1 / 2 := by
        rw [Real.log_le_log_iff (div_pos (by linarith) (by norm_num)) (div_pos (by linarith) (by norm_num)),
          div_le_div_iff₀ (by norm_num) (by norm_num)]
        constructor <;> intro h <;> linarith
      have h2 : Real.log ((1 - x) / (1 - 1 / 2)) ≤ Real.log ((1 + x) / (1 + 1 / 2)) ↔ 1 / 2 ≤ x := by
        rw [Real.log_le_log_iff (div_pos (by linarith) (by norm_num)) (div_pos (by linarith) (by norm_num)),
          div_le_div_iff₀ (by norm_num) (by norm_num)]
        constructor <;> intro h <;> linarith
      exact ⟨fun h => by linarith [h1.mpr h], fun h => by linarith [h2.mpr h]⟩
    rcases le_abs.mp habs with hge | hle
    · have ht34 : 3 / 4 ≤ t := by linarith
      have h34 : (1 / 30 : ℝ) ≤ klBin (3 / 4) (1 / 2) := by
        have := hpart3 (3 / 4) (by norm_num) (by norm_num); norm_num at this; linarith
      rcases eq_or_lt_of_le ht34 with rfl | hgt
      · exact h34
      · have hcont : ContinuousOn (fun x => klBin x (1 / 2)) (Set.Icc (3 / 4) t) := fun x hx =>
          (hderiv_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => klBin x (1 / 2))
          (fun x => (1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + 1 / 2)) - Real.log ((1 - x) / (1 - 1 / 2))))
          hgt hcont (fun x hx => hderiv_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith [hx.1]) (by linarith [hx.2]))
        have hge0 := (hlog_mono c (by linarith [hc.1]) (by linarith [hc.2])).2 (by linarith [hc.1])
        rw [hslope, div_nonneg_iff] at hge0
        rcases hge0 with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    · have ht14 : t ≤ 1 / 4 := by linarith
      have h14 : (1 / 30 : ℝ) ≤ klBin (1 / 4) (1 / 2) := by
        have := hpart3 (1 / 4) (by norm_num) (by norm_num); norm_num at this; linarith
      rcases eq_or_lt_of_le ht14 with rfl | hlt
      · exact h14
      · have hcont : ContinuousOn (fun x => klBin x (1 / 2)) (Set.Icc t (1 / 4)) := fun x hx =>
          (hderiv_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => klBin x (1 / 2))
          (fun x => (1 / 2 : ℝ) * (Real.log ((1 + x) / (1 + 1 / 2)) - Real.log ((1 - x) / (1 - 1 / 2))))
          hlt hcont (fun x hx => hderiv_klBin (1 / 2) x (by norm_num) (by norm_num) (by linarith [hx.1]) (by linarith [hx.2]))
        have hle0 := (hlog_mono c (by linarith [hc.1]) (by linarith [hc.2])).1 (by linarith [hc.2])
        rw [hslope, div_nonpos_iff] at hle0
        rcases hle0 with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

set_option maxHeartbeats 800000 in
/-- **Confirmed Erratum `e002` (Appendix A p. 11 line 786, Eq. (A.35) for `j = 3`, and footnote [44])**:
On p. 11, the proof of Lemma 5 asserts:
1. "If `f_N ∈ A_3 (= P(Ω) \ P_Θ)`, then `p_{θ_N^{ml}} ∈ A_2 (= {p ∈ P_Θ | θ_p ∈ ∂Θ})`" (line 786);
2. For any `θ ∈ Θ^o`, there exists `ε_0 > 0` such that `inf_{p ∈ A_1 ∩ D_{θ, ε}} K(p ‖ p_θ) < inf_{p ∈ A_3 ∩ D_{θ, ε}} K(p ‖ p_θ)` for all `0 < ε < ε_0` (Eq. A.35 `j = 3`, and footnote [44]'s claim of exact finite-`ε` attainability in Eq. 11).

We refute BOTH statements on the paper's own 1-qubit 6-state POVM at the interior state
`s₀ = (1/2, 0, 0) ∈ S^o` with squared trace distance `Δ_T(s', s₀)² = (1/4)‖s' - s₀‖²`:
for EVERY threshold `0 < ε ≤ 1/10`, there exists a strictly positive probability distribution
`q : Fin 6 → ℝ` such that:
1. `q ∉ P_S` (`q ∈ A_3`, since `q(0) + q(1) ≠ 1/3`);
2. Its UNIQUE global MLE over the Bloch ball `S = {s' | ‖s'‖² ≤ 1}` is `s*` lying STRICTLY in the
   interior `S^o` (`‖s*‖² < 1`, refuting line 786);
3. `(1/4) ‖s* - s₀‖² > ε²` (`q ∈ A_3 ∩ D_{s₀, ε}`);
4. `K(q ‖ p_{s₀}) < inf_{s' ∈ S^o, (1/4)‖s' - s₀‖² > ε²} K(p_{s'} ‖ p_{s₀})` (refuting Eq. A.35 `j = 3`
   and footnote [44] for EVERY `ε_0 > 0`!). -/
public theorem sixState_overcomplete_mle_erratum_e002 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    let s0 : Fin 3 → ℝ := ![1 / 2, 0, 0]
    ∃ (q : Fin 6 → ℝ) (s_star : Fin 3 → ℝ),
      IsProbDist q ∧
      (∀ s' : Fin 3 → ℝ, q ≠ sixStateProb s') ∧
      sqNorm s_star < 1 ∧
      (∀ s' : Fin 3 → ℝ, sqNorm s' < 1 → s' ≠ s_star →
        klDiv q (sixStateProb s_star) < klDiv q (sixStateProb s')) ∧
      ε ^ 2 < (1 / 4 : ℝ) * sqNorm (s_star - s0) ∧
      (∀ s' : Fin 3 → ℝ, sqNorm s' < 1 → ε ^ 2 < (1 / 4 : ℝ) * sqNorm (s' - s0) →
        klDiv q (sixStateProb s0) < klDiv (sixStateProb s') (sixStateProb s0)) := by
  intro s0
  let r : ℝ := 2 * ε
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_le : r ≤ 1 / 5 := by dsimp only [r]; linarith
  -- Construct `u = √(r² / 2 + r⁴ / 1000)` and `s_star = (1/2, u, u)`:
  let u : ℝ := Real.sqrt (r ^ 2 / 2 + r ^ 4 / 1000)
  have hu_sq : u ^ 2 = r ^ 2 / 2 + r ^ 4 / 1000 :=
    Real.sq_sqrt (by positivity)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq_le : u ^ 2 ≤ 1 / 12 := by
    have hr2 : r ^ 2 ≤ 1 / 25 := by nlinarith
    have hr4 : r ^ 4 ≤ 1 / 625 := by nlinarith [sq_nonneg r]
    rw [hu_sq]; linarith
  have hu_lt1 : u < 1 := by nlinarith
  let s_star : Fin 3 → ℝ := ![1 / 2, u, u]
  let δ : ℝ := r ^ 2 / 18
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 450 := by dsimp only [δ]; nlinarith
  let c1 : ℝ := 1 / 3 + δ
  let c2 : ℝ := 1 / 3 - δ / 2
  have hc1_pos : 0 < c1 := by dsimp only [c1]; linarith
  have hc2_pos : 0 < c2 := by dsimp only [c2]; linarith
  let q : Fin 6 → ℝ :=
    ![c1 * (1 + 1 / 2) / 2, c1 * (1 - 1 / 2) / 2,
      c2 * (1 + u) / 2, c2 * (1 - u) / 2,
      c2 * (1 + u) / 2, c2 * (1 - u) / 2]
  have hs0_val : ∀ i : Fin 3, s0 i = match i with | 0 => 1 / 2 | 1 => 0 | 2 => 0 := fun i => by
    fin_cases i <;> rfl
  have hs_star_val : ∀ i : Fin 3, s_star i = match i with | 0 => 1 / 2 | 1 => u | 2 => u := fun i => by
    fin_cases i <;> rfl
  have hq_val : ∀ i : Fin 6, q i = match i with
      | 0 => c1 * (1 + 1 / 2) / 2 | 1 => c1 * (1 - 1 / 2) / 2
      | 2 => c2 * (1 + u) / 2 | 3 => c2 * (1 - u) / 2
      | 4 => c2 * (1 + u) / 2 | 5 => c2 * (1 - u) / 2 := fun i => by
    fin_cases i <;> rfl
  have hp_val : ∀ (t : Fin 3 → ℝ) (i : Fin 6), sixStateProb t i = match i with
      | 0 => (1 + t 0) / 6 | 1 => (1 - t 0) / 6
      | 2 => (1 + t 1) / 6 | 3 => (1 - t 1) / 6
      | 4 => (1 + t 2) / 6 | 5 => (1 - t 2) / 6 := fun t i => by
    fin_cases i <;> simp [sixStateProb, sixStateV, sixStateW, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨q, s_star, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `IsProbDist q`:
  · refine ⟨fun x => by fin_cases x <;> simp [q] <;> positivity [hc1_pos, hc2_pos, show 0 < 1 - u by linarith], ?_⟩
    rw [Fin.sum_univ_six]
    simp [q, c1, c2]; ring
  -- 2. `q ∉ P_S` (`q(0) + q(1) = c1 = 1/3 + δ ≠ 1/3 = p_{s'}(0) + p_{s'}(1)`):
  · intro s' heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp [q, sixStateProb, sixStateV, sixStateW, dotProduct, Fin.sum_univ_three] at h0 h1
    have hsum : c1 = 1 / 3 := by linarith
    dsimp only [c1] at hsum; linarith
  -- 3. `s_star ∈ S^o` (`sqNorm s_star < 1`):
  · unfold sqNorm
    simp [s_star, dotProduct, Fin.sum_univ_three]
    nlinarith [hu_sq_le]
  -- 4. `s_star` is the UNIQUE global MLE of `q` over `S^o`:
  · intro s' hs' hne
    have hsi : (s' 0) ^ 2 < 1 ∧ (s' 1) ^ 2 < 1 ∧ (s' 2) ^ 2 < 1 := by
      unfold sqNorm at hs'; simp only [dotProduct, Fin.sum_univ_three] at hs'
      exact ⟨by nlinarith [sq_nonneg (s' 1), sq_nonneg (s' 2)],
             by nlinarith [sq_nonneg (s' 0), sq_nonneg (s' 2)],
             by nlinarith [sq_nonneg (s' 0), sq_nonneg (s' 1)]⟩
    have h1ps' : ∀ i : Fin 3, 0 < 1 + s' i ∧ 0 < 1 - s' i := fun i => by
      fin_cases i
      · change 0 < 1 + s' 0 ∧ 0 < 1 - s' 0; exact ⟨by nlinarith [hsi.1], by nlinarith [hsi.1]⟩
      · change 0 < 1 + s' 1 ∧ 0 < 1 - s' 1; exact ⟨by nlinarith [hsi.2.1], by nlinarith [hsi.2.1]⟩
      · change 0 < 1 + s' 2 ∧ 0 < 1 - s' 2; exact ⟨by nlinarith [hsi.2.2], by nlinarith [hsi.2.2]⟩
    -- Exact identity: `klDiv q (sixStateProb s') - klDiv q (sixStateProb s_star) = c1 * klBin (1/2) (s' 0) + c2 * klBin u (s' 1) + c2 * klBin u (s' 2)`:
    have hdiff : klDiv q (sixStateProb s') - klDiv q (sixStateProb s_star) =
        c1 * klBin (1 / 2) (s' 0) + c2 * klBin u (s' 1) + c2 * klBin u (s' 2) := by
      unfold klDiv
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_six]
      have hterm : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
          a * Real.log (a / b) - a * Real.log (a / c) = a * Real.log (c / b) := fun a b c ha hb hc => by
        rw [← mul_sub, Real.log_div (ne_of_gt ha) (ne_of_gt hb),
          Real.log_div (ne_of_gt ha) (ne_of_gt hc), Real.log_div (ne_of_gt hc) (ne_of_gt hb)]; ring
      simp only [hp_val, hq_val, hs_star_val]
      rw [hterm _ _ _ (by positivity) (by linarith [(h1ps' 0).1]) (by norm_num),
          hterm _ _ _ (by positivity) (by linarith [(h1ps' 0).2]) (by norm_num),
          hterm _ _ _ (by positivity) (by linarith [(h1ps' 1).1]) (by linarith),
          hterm _ _ _ (by positivity [show 0 < 1 - u by linarith]) (by linarith [(h1ps' 1).2]) (by linarith),
          hterm _ _ _ (by positivity) (by linarith [(h1ps' 2).1]) (by linarith),
          hterm _ _ _ (by positivity [show 0 < 1 - u by linarith]) (by linarith [(h1ps' 2).2]) (by linarith)]
      have hdiv6 : ∀ x y : ℝ, (x / 6) / (y / 6) = x / y := fun x y => by ring
      simp only [hdiv6]
      unfold klBin; ring
    -- Each `klBin a b ≥ (a - b)² / 4`:
    have hbin_ge : ∀ a b : ℝ, -1 < a → a < 1 → -1 < b → b < 1 → (a - b) ^ 2 / 4 ≤ klBin a b := by
      intro a b ha1 ha2 hb1 hb2
      let pa : Fin 2 → ℝ := ![(1 + a) / 2, (1 - a) / 2]
      let pb : Fin 2 → ℝ := ![(1 + b) / 2, (1 - b) / 2]
      have hpa : IsProbDist pa := ⟨fun i => by fin_cases i <;> simp [pa] <;> linarith, by
        rw [Fin.sum_univ_two]; simp [pa]; ring⟩
      have hpb : IsProbDist pb := ⟨fun i => by fin_cases i <;> simp [pb] <;> linarith, by
        rw [Fin.sum_univ_two]; simp [pb]; ring⟩
      have hpb_pos : ∀ i : Fin 2, 0 < pb i := fun i => by fin_cases i <;> simp [pb] <;> linarith
      have hkl := klDiv_ge_half_sum_sq hpa hpb hpb_pos
      unfold klDiv at hkl
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hkl
      simp only [pa, pb, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hkl
      have h1 : (1 + a) / 2 / ((1 + b) / 2) = (1 + a) / (1 + b) := by
        field_simp [show 1 + b ≠ 0 by linarith]
      have h2 : (1 - a) / 2 / ((1 - b) / 2) = (1 - a) / (1 - b) := by
        field_simp [show 1 - b ≠ 0 by linarith]
      rw [h1, h2] at hkl
      unfold klBin; linarith
    have hb0 := hbin_ge (1 / 2) (s' 0) (by norm_num) (by norm_num) (by linarith [(h1ps' 0).1]) (by linarith [(h1ps' 0).2])
    have hb1 := hbin_ge u (s' 1) (by linarith) hu_lt1 (by linarith [(h1ps' 1).1]) (by linarith [(h1ps' 1).2])
    have hb2 := hbin_ge u (s' 2) (by linarith) hu_lt1 (by linarith [(h1ps' 2).1]) (by linarith [(h1ps' 2).2])
    have hsq_pos : 0 < (1 / 2 - s' 0) ^ 2 + (u - s' 1) ^ 2 + (u - s' 2) ^ 2 := by
      by_contra hle
      have hle' := le_of_not_gt hle
      have hs0 : (1 / 2 - s' 0) ^ 2 = 0 := by
        linarith only [hle', sq_nonneg (1 / 2 - s' 0), sq_nonneg (u - s' 1), sq_nonneg (u - s' 2)]
      have hs1 : (u - s' 1) ^ 2 = 0 := by
        linarith only [hle', sq_nonneg (1 / 2 - s' 0), sq_nonneg (u - s' 1), sq_nonneg (u - s' 2)]
      have hs2 : (u - s' 2) ^ 2 = 0 := by
        linarith only [hle', sq_nonneg (1 / 2 - s' 0), sq_nonneg (u - s' 1), sq_nonneg (u - s' 2)]
      have h0 : 1 / 2 - s' 0 = 0 := sq_eq_zero_iff.mp hs0
      have h1 : u - s' 1 = 0 := sq_eq_zero_iff.mp hs1
      have h2 : u - s' 2 = 0 := sq_eq_zero_iff.mp hs2
      apply hne; funext i; fin_cases i <;> simp [s_star] <;> linarith only [h0, h1, h2]
    have hc_min_pos : 0 < min c1 c2 := lt_min hc1_pos hc2_pos
    have hlow_sum : (min c1 c2) * ((1 / 2 - s' 0) ^ 2 / 4 + (u - s' 1) ^ 2 / 4 + (u - s' 2) ^ 2 / 4) ≤
        c1 * klBin (1 / 2) (s' 0) + c2 * klBin u (s' 1) + c2 * klBin u (s' 2) := by
      have hm1 : min c1 c2 * ((1 / 2 - s' 0) ^ 2 / 4) ≤ c1 * klBin (1 / 2) (s' 0) :=
        mul_le_mul (min_le_left _ _) hb0 (by positivity) (le_of_lt hc1_pos)
      have hm2 : min c1 c2 * ((u - s' 1) ^ 2 / 4) ≤ c2 * klBin u (s' 1) :=
        mul_le_mul (min_le_right _ _) hb1 (by positivity) (le_of_lt hc2_pos)
      have hm3 : min c1 c2 * ((u - s' 2) ^ 2 / 4) ≤ c2 * klBin u (s' 2) :=
        mul_le_mul (min_le_right _ _) hb2 (by positivity) (le_of_lt hc2_pos)
      linarith only [hm1, hm2, hm3]
    have hpos_low : 0 < min c1 c2 * ((1 / 2 - s' 0) ^ 2 / 4 + (u - s' 1) ^ 2 / 4 + (u - s' 2) ^ 2 / 4) :=
      mul_pos hc_min_pos (by linarith only [hsq_pos])
    linarith only [hdiff, hlow_sum, hpos_low]
  -- 5. `ε^2 < (1/4) * sqNorm (s_star - s0)`:
  · unfold sqNorm
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three, hs_star_val, hs0_val]
    have h2 : (1 / 2 - 1 / 2 : ℝ) * (1 / 2 - 1 / 2) + (u - 0) * (u - 0) + (u - 0) * (u - 0) = 2 * u ^ 2 := by ring
    rw [h2, hu_sq]
    dsimp only [r]
    nlinarith only [pow_pos hε0 4]
  -- 6. Strict inequality `klDiv q (sixStateProb s0) < klDiv (sixStateProb s') (sixStateProb s0)` for ALL `s' ∈ S^o ∩ D_{s0, ε}`:
  · intro s' hs' hdist
    have hkl_an := klBin_analytic_bounds
    -- First upper-bound `klDiv q (sixStateProb s0) < r² / 6 + r⁴ / 72`:
    have hq_decomp : klDiv q (sixStateProb s0) =
        c1 * Real.log (3 * c1) + 2 * c2 * Real.log (3 * c2) + 2 * c2 * klBin u 0 := by
      unfold klDiv klBin
      rw [Fin.sum_univ_six]
      simp only [hq_val, hp_val, hs0_val]
      have h0p : c1 * (1 + 1 / 2) / 2 / ((1 + 1 / 2) / 6) = 3 * c1 := by ring
      have h0m : c1 * (1 - 1 / 2) / 2 / ((1 - 1 / 2) / 6) = 3 * c1 := by ring
      have h1p : c2 * (1 + u) / 2 / ((1 + 0) / 6) = (3 * c2) * ((1 + u) / (1 + 0)) := by ring
      have h1m : c2 * (1 - u) / 2 / ((1 - 0) / 6) = (3 * c2) * ((1 - u) / (1 - 0)) := by ring
      rw [h0p, h0m, h1p, h1m,
        Real.log_mul (show (3 * c2 : ℝ) ≠ 0 by positivity) (show ((1 + u) / (1 + 0) : ℝ) ≠ 0 by positivity),
        Real.log_mul (show (3 * c2 : ℝ) ≠ 0 by positivity) (show ((1 - u) / (1 - 0) : ℝ) ≠ 0 by linarith only [hu_lt1])]
      ring
    -- Upper bound marginal KL `c1 log(3 c1) + 2 c2 log(3 c2) ≤ (9 / 4) * (300 / 299) * δ²`:
    have hmarg : c1 * Real.log (3 * c1) + 2 * c2 * Real.log (3 * c2) ≤ (1 / 143 : ℝ) * r ^ 4 := by
      have hm1 : 0 < (299 / 300 : ℝ) := by norm_num
      have h3c1_ge : (299 / 300 : ℝ) ≤ 3 * c1 := by dsimp only [c1]; linarith only [hδ_pos]
      have h3c2_ge : (299 / 300 : ℝ) ≤ 3 * c2 := by dsimp only [c2]; linarith only [hδ_le]
      have hb1 := mul_log_sub_add_one_bounds.2 (299 / 300) (3 * c1) hm1 (by norm_num) h3c1_ge
      have hb2 := mul_log_sub_add_one_bounds.2 (299 / 300) (3 * c2) hm1 (by norm_num) h3c2_ge
      have hsum : (1 / 3 : ℝ) * (3 * c1 * Real.log (3 * c1) - 3 * c1 + 1) +
          (2 / 3 : ℝ) * (3 * c2 * Real.log (3 * c2) - 3 * c2 + 1) =
          c1 * Real.log (3 * c1) + 2 * c2 * Real.log (3 * c2) := by
        dsimp only [c1, c2]; ring
      have hcomb : c1 * Real.log (3 * c1) + 2 * c2 * Real.log (3 * c2) ≤
          (1 / 3 : ℝ) * ((3 * c1 - 1) ^ 2 / (2 * (299 / 300))) +
          (2 / 3 : ℝ) * ((3 * c2 - 1) ^ 2 / (2 * (299 / 300))) := by
        linarith only [hb1, hb2, hsum]
      have hsimp : (1 / 3 : ℝ) * ((3 * c1 - 1) ^ 2 / (2 * (299 / 300))) +
          (2 / 3 : ℝ) * ((3 * c2 - 1) ^ 2 / (2 * (299 / 300))) = (25 / 3588 : ℝ) * r ^ 4 := by
        dsimp only [c1, c2, δ]; ring
      linarith only [hcomb, hsimp, pow_pos hr_pos 4]
    have hklu := hkl_an.2.1 u hu_sq_le
    have hq_upper : klDiv q (sixStateProb s0) < r ^ 2 / 6 + r ^ 4 / 72 := by
      rw [hq_decomp]
      have hr2_le : r ^ 2 ≤ 1 / 25 := by nlinarith only [hr_pos, hr_le]
      have hu4_le : u ^ 4 ≤ (26 / 100 : ℝ) * r ^ 4 := by
        have h1 : u ^ 4 = (u ^ 2) ^ 2 := by ring
        rw [h1, hu_sq]
        have hr6 : r ^ 6 ≤ (1 / 25 : ℝ) * r ^ 4 := by
          have := mul_le_mul_of_nonneg_right hr2_le (pow_nonneg (le_of_lt hr_pos) 4)
          linarith only [this, show r ^ 2 * r ^ 4 = r ^ 6 by ring]
        have hr8 : r ^ 8 ≤ (1 / 625 : ℝ) * r ^ 4 := by
          have hr4_le : r ^ 4 ≤ 1 / 625 := by nlinarith only [hr2_le, sq_nonneg r]
          have := mul_le_mul_of_nonneg_right hr4_le (pow_nonneg (le_of_lt hr_pos) 4)
          linarith only [this, show r ^ 4 * r ^ 4 = r ^ 8 by ring]
        linarith only [hr6, hr8, pow_nonneg (le_of_lt hr_pos) 4,
          show (r ^ 2 / 2 + r ^ 4 / 1000) ^ 2 = r ^ 4 / 4 + r ^ 6 / 1000 + r ^ 8 / 1000000 by ring]
      have h2c2_eq : 2 * c2 = 2 / 3 - r ^ 2 / 18 := by dsimp only [c2, δ]; ring
      have hterm1 : 2 * c2 * (u ^ 2 / 2) ≤ r ^ 2 / 6 + r ^ 4 / 3000 - r ^ 4 / 72 := by
        rw [h2c2_eq, hu_sq]
        have hr6_nn : 0 ≤ r ^ 6 := pow_nonneg (le_of_lt hr_pos) 6
        linarith only [hr6_nn, show (2 / 3 - r ^ 2 / 18) * ((r ^ 2 / 2 + r ^ 4 / 1000) / 2) =
          r ^ 2 / 6 + r ^ 4 / 3000 - r ^ 4 / 72 - r ^ 6 / 36000 by ring]
      have hterm2 : 2 * c2 * (u ^ 4 / 11) ≤ (13 / 825 : ℝ) * r ^ 4 := by
        have h2c2_le : 2 * c2 ≤ 2 / 3 := by dsimp only [c2]; linarith only [hδ_pos]
        have hm1 : 2 * c2 * (u ^ 4 / 11) ≤ (2 / 3) * (u ^ 4 / 11) :=
          mul_le_mul_of_nonneg_right h2c2_le (div_nonneg (pow_nonneg (le_of_lt hu_pos) 4) (by norm_num))
        linarith only [hm1, hu4_le]
      have hterm_all : 2 * c2 * klBin u 0 ≤ 2 * c2 * (u ^ 2 / 2) + 2 * c2 * (u ^ 4 / 11) := by
        have hm := mul_le_mul_of_nonneg_left hklu (by linarith only [hc2_pos] : 0 ≤ 2 * c2)
        linarith only [hm]
      linarith only [hmarg, hterm_all, hterm1, hterm2, pow_pos hr_pos 4]
    -- Now lower-bound `klDiv (sixStateProb s') (sixStateProb s0) ≥ r² / 6 + r⁴ / 72`:
    have hs'_decomp : klDiv (sixStateProb s') (sixStateProb s0) =
        (1 / 3 : ℝ) * klBin (s' 0) (1 / 2) + (1 / 3 : ℝ) * klBin (s' 1) 0 + (1 / 3 : ℝ) * klBin (s' 2) 0 := by
      unfold klDiv klBin
      rw [Fin.sum_univ_six]
      simp only [hp_val, hs0_val]
      have hdiv6 : ∀ x y : ℝ, (x / 6) / (y / 6) = x / y := fun x y => by ring
      simp only [hdiv6]
      ring
    have hsi : (s' 0) ^ 2 < 1 ∧ (s' 1) ^ 2 < 1 ∧ (s' 2) ^ 2 < 1 := by
      unfold sqNorm at hs'; simp only [dotProduct, Fin.sum_univ_three] at hs'
      exact ⟨by nlinarith only [hs', sq_nonneg (s' 1), sq_nonneg (s' 2)],
             by nlinarith only [hs', sq_nonneg (s' 0), sq_nonneg (s' 2)],
             by nlinarith only [hs', sq_nonneg (s' 0), sq_nonneg (s' 1)]⟩
    have hbd1 := hkl_an.1 (s' 1) (by nlinarith only [hsi.2.1]) (by nlinarith only [hsi.2.1])
    have hbd2 := hkl_an.1 (s' 2) (by nlinarith only [hsi.2.2]) (by nlinarith only [hsi.2.2])
    have hs'_dist : r ^ 2 < (s' 0 - 1 / 2) ^ 2 + (s' 1) ^ 2 + (s' 2) ^ 2 := by
      unfold sqNorm at hdist
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three, hs0_val] at hdist
      dsimp only [r]
      linarith only [hdist,
        show (s' 0 - 1 / 2) * (s' 0 - 1 / 2) + (s' 1 - 0) * (s' 1 - 0) + (s' 2 - 0) * (s' 2 - 0) =
          (s' 0 - 1 / 2) ^ 2 + (s' 1) ^ 2 + (s' 2) ^ 2 by ring,
        show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
    have hs'_lower : r ^ 2 / 6 + r ^ 4 / 72 ≤ klDiv (sixStateProb s') (sixStateProb s0) := by
      rw [hs'_decomp]
      have hr2_le : r ^ 2 ≤ 1 / 25 := by nlinarith only [hr_pos, hr_le]
      have hr4_le : r ^ 4 ≤ 1 / 625 := by nlinarith only [hr2_le, sq_nonneg r]
      by_cases hfar1 : 1 / 4 ≤ |s' 0 - 1 / 2|
      · have hb0 := hkl_an.2.2.2 (s' 0) (by nlinarith only [hsi.1]) (by nlinarith only [hsi.1]) hfar1
        have h1nn : 0 ≤ klBin (s' 1) 0 := by
          linarith only [hbd1, sq_nonneg (s' 1), pow_nonneg (sq_nonneg (s' 1)) 2]
        have h2nn : 0 ≤ klBin (s' 2) 0 := by
          linarith only [hbd2, sq_nonneg (s' 2), pow_nonneg (sq_nonneg (s' 2)) 2]
        linarith only [hb0, h1nn, h2nn, hr2_le, hr4_le]
      · have hnear1 : |s' 0 - 1 / 2| < 1 / 4 := lt_of_not_ge hfar1
        have hbounds1 := abs_lt.mp hnear1
        have hb0 := hkl_an.2.2.1 (s' 0) (by linarith only [hbounds1.1]) (by linarith only [hbounds1.2])
        let x := (s' 0 - 1 / 2) ^ 2
        let y := (s' 1) ^ 2 + (s' 2) ^ 2
        have hx_nn : 0 ≤ x := sq_nonneg _
        have hy_nn : 0 ≤ y := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have h4_ge : y ^ 2 / 2 ≤ (s' 1) ^ 4 + (s' 2) ^ 4 := by
          dsimp only [y]
          have hsq := sq_nonneg ((s' 1) ^ 2 - (s' 2) ^ 2)
          linarith only [hsq, show ((s' 1) ^ 2 - (s' 2) ^ 2) ^ 2 =
            2 * ((s' 1) ^ 4 + (s' 2) ^ 4) - ((s' 1) ^ 2 + (s' 2) ^ 2) ^ 2 by ring]
        have hsum_ge : (8 / 45 : ℝ) * x + y / 6 + y ^ 2 / 72 ≤
            (1 / 3 : ℝ) * klBin (s' 0) (1 / 2) + (1 / 3 : ℝ) * klBin (s' 1) 0 + (1 / 3 : ℝ) * klBin (s' 2) 0 := by
          dsimp only [x, y]; linarith only [hb0, hbd1, hbd2, h4_ge]
        by_cases hxr : r ^ 2 ≤ x
        · have hr4_r2 : r ^ 4 ≤ (1 / 25 : ℝ) * r ^ 2 := by
            have := mul_le_mul_of_nonneg_right hr2_le (sq_nonneg r)
            linarith only [this, show r ^ 2 * r ^ 2 = r ^ 4 by ring]
          linarith only [hsum_ge, hxr, hr4_r2, hy_nn, sq_nonneg y, sq_nonneg r]
        · have hy_gt : r ^ 2 - x < y := by dsimp only [x, y]; linarith only [hs'_dist]
          have hrx_nn : 0 ≤ r ^ 2 - x := by linarith only [hxr]
          have hy2_ge : (r ^ 2 - x) ^ 2 ≤ y ^ 2 := by nlinarith only [hy_gt, hrx_nn, hy_nn]
          have hpoly : r ^ 2 / 6 + r ^ 4 / 72 ≤ (8 / 45 : ℝ) * x + (r ^ 2 - x) / 6 + (r ^ 2 - x) ^ 2 / 72 := by
            have hdiff_p : (8 / 45 : ℝ) * x + (r ^ 2 - x) / 6 + (r ^ 2 - x) ^ 2 / 72 - (r ^ 2 / 6 + r ^ 4 / 72) =
                x * (1 / 90 - r ^ 2 / 36 + x / 72) := by ring
            have hfac : 0 ≤ 1 / 90 - r ^ 2 / 36 + x / 72 := by linarith only [hr2_le, hx_nn]
            have hprod_nn : 0 ≤ x * (1 / 90 - r ^ 2 / 36 + x / 72) := mul_nonneg hx_nn hfac
            linarith only [hdiff_p, hprod_nn]
          linarith only [hsum_ge, hy_gt, hy2_ge, hpoly]
    linarith only [hq_upper, hs'_lower]

/-! ## Section 6: Sec. IV.E Scalar `l = 1` (Eqs. 35–36), Sec. V.D QFI Monotonicity (Eqs. 39–41) & Trial Complexity -/

/-- **Sec. IV.E Scalar Parameter Estimation (`l = 1`, Eqs. 35–36, p. 7 of arXiv:1009.2164v2)**:
For a scalar target `g : S → ℝ` with loss `Δ(s, s') = (g(s) - g(s'))²`, gradient `∇g ≠ 0`,
and rank-1 Hessian `H_s = 2 (∇g)(∇g)ᵀ` (Eq. 35), for any positive definite Fisher matrix `F_s`:
1. `H_s` is symmetric PSD with exact PSD square root `(√2 / ‖∇g‖) (∇g)(∇g)ᵀ`;
2. The modified information matrix `G_s = √H_s F_s⁻¹ √H_s` has exact maximal eigenvalue
   `σ₁(G_s) = 2 * (∇g ⬝ᵥ F_s⁻¹ *ᵥ ∇g)` and exact error-probability rate (Eq. 36):
   `1 / σ₁(G_s) = 1 / (2 * (∇g ⬝ᵥ F_s⁻¹ *ᵥ ∇g))`. -/
public theorem scalar_rank1_hessian_eqs35_36 {k : ℕ} (hk : 0 < k)
    (g : Fin k → ℝ) (hg : g ≠ 0) {F : Matrix (Fin k) (Fin k) ℝ} (hF : F.PosDef) :
    let H : Matrix (Fin k) (Fin k) ℝ := (2 : ℝ) • Matrix.of fun i j => g i * g j
    have hH_psd : H.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u => ?_⟩
      · ext i j; simp only [H, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul]; ring
      · simp only [star_trivial]
        have hq : u ⬝ᵥ H.mulVec u = 2 * (g ⬝ᵥ u) ^ 2 := by
          simp only [H, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hq]; positivity
    let G := psdSqrt H hH_psd * mpInv F hF.posSemidef * psdSqrt H hH_psd
    have hG_psd : G.PosSemidef := by
      have hHt : (psdSqrt H hH_psd)ᵀ = psdSqrt H hH_psd := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hH_psd).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hF.posSemidef).2.1
      simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial, hHt, Matrix.mul_assoc] using
        hMp.mul_mul_conjTranspose_same (psdSqrt H hH_psd)
    maxEig hk G hG_psd.isHermitian = 2 * (g ⬝ᵥ (mpInv F hF.posSemidef).mulVec g) ∧
    1 / maxEig hk G hG_psd.isHermitian = 1 / (2 * (g ⬝ᵥ (mpInv F hF.posSemidef).mulVec g)) := by
  intro H hH_psd G hG_psd
  have hH_ne : H ≠ 0 := by
    intro h0
    apply hg
    funext i
    have hi := congrFun (congrFun h0 i) i
    simp only [H, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul] at hi
    exact mul_self_eq_zero.mp (by linarith)
  have hF_ker : ∀ x : Fin k → ℝ, F.mulVec x = 0 → H.mulVec x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, Matrix.mulVec_zero]
    · have hpos : 0 < x ⬝ᵥ F.mulVec x := by
        simpa [Matrix.star_eq_conjTranspose] using hF.dotProduct_mulVec_pos hx0
      rw [hx, dotProduct_zero] at hpos; linarith
  have hL2 := lemma2_generalized_rayleigh_inf hk hF.posSemidef hH_psd hH_ne hF_ker
  let Finv := mpInv F hF.posSemidef
  have hFinv_pd : Finv.PosDef := by
    have h1 := (spectral_sqrt_mpInv_identities hF.posSemidef).2.1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨h1.isHermitian, fun u hu => ?_⟩
    simp only [star_trivial]
    have hmul := (mpInv_eq_inv_of_posDef hF).2.2
    have hFinv_u_ne : Finv.mulVec u ≠ 0 := by
      intro h0
      apply hu
      have h2 := congrArg F.mulVec h0
      rw [Matrix.mulVec_mulVec, (mpInv_eq_inv_of_posDef hF).2.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    have hpos := hF.dotProduct_mulVec_pos hFinv_u_ne
    simp only [star_trivial] at hpos
    have hFinv_t : Finvᵀ = Finv := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.isHermitian.eq
    have heq : (Finv.mulVec u) ⬝ᵥ F.mulVec (Finv.mulVec u) = u ⬝ᵥ Finv.mulVec u := by
      rw [mulVec_dotProduct_mulVec, hFinv_t, Matrix.mulVec_mulVec, hmul, Matrix.one_mul]
    rw [← heq]
    exact hpos
  have hgFg_pos : 0 < g ⬝ᵥ Finv.mulVec g := by
    simpa [Matrix.star_eq_conjTranspose] using hFinv_pd.dotProduct_mulVec_pos hg
  have hH_quad : ∀ a : Fin k → ℝ, a ⬝ᵥ H.mulVec a = 2 * (g ⬝ᵥ a) ^ 2 := fun a => by
    simp only [H, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- By Lemma 2, `maxEig G = sup_{aᵀ F a > 0} (aᵀ H a) / (aᵀ F a) = 2 * sup ((g·a)² / (aᵀ F a))`:
  -- By Cauchy–Schwarz in the `F` inner product, `(g·a)² = (√F⁻¹ g · √F a)² ≤ (gᵀ F⁻¹ g)(aᵀ F a)`,
  -- with equality at `a = F⁻¹ g`!
  have hF_id := spectral_sqrt_mpInv_identities hF.posSemidef
  have hF_inv := mpInv_eq_inv_of_posDef hF
  have hmax_eq : maxEig hk G hG_psd.isHermitian = 2 * (g ⬝ᵥ Finv.mulVec g) := by
    apply le_antisymm
    · obtain ⟨aStar, _, haStarH, haStareq⟩ := hL2.2.2.2.2.1
      have haStarF_pos : 0 < aStar ⬝ᵥ F.mulVec aStar := by
        have hquad := hL2.2.2.1 aStar
        have hσ_pos := hL2.2.1
        nlinarith
      -- Cauchy–Schwarz: `(g ⬝ᵥ aStar)^2 ≤ (g ⬝ᵥ Finv *ᵥ g) * (aStar ⬝ᵥ F *ᵥ aStar)`:
      have hcs : (g ⬝ᵥ aStar) ^ 2 ≤ (g ⬝ᵥ Finv.mulVec g) * (aStar ⬝ᵥ F.mulVec aStar) := by
        let x := (mpInvSqrt F hF.posSemidef).mulVec g
        let y := (psdSqrt F hF.posSemidef).mulVec aStar
        have hxy : x ⬝ᵥ y = g ⬝ᵥ aStar := by
          dsimp only [x, y]
          have hMt : (mpInvSqrt F hF.posSemidef)ᵀ = mpInvSqrt F hF.posSemidef := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF_id.2.2.1.isHermitian.eq
          rw [mulVec_dotProduct_mulVec, hMt, hF_id.2.2.2.2.2.2.1, hF_inv.1, Matrix.one_mulVec]
        have hxx : x ⬝ᵥ x = g ⬝ᵥ Finv.mulVec g := by
          dsimp only [x, Finv]
          have hMt : (mpInvSqrt F hF.posSemidef)ᵀ = mpInvSqrt F hF.posSemidef := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF_id.2.2.1.isHermitian.eq
          rw [mulVec_dotProduct_mulVec, hMt, hF_id.2.2.2.2.1]
        have hyy : y ⬝ᵥ y = aStar ⬝ᵥ F.mulVec aStar := by
          dsimp only [y]
          have hSt : (psdSqrt F hF.posSemidef)ᵀ = psdSqrt F hF.posSemidef := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF_id.1.isHermitian.eq
          rw [mulVec_dotProduct_mulVec, hSt, hF_id.2.2.2.1]
        have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
        have h1 : (∑ i : Fin k, x i ^ 2) = x ⬝ᵥ x := Finset.sum_congr rfl fun i _ => sq (x i)
        have h2 : (∑ i : Fin k, y i ^ 2) = y ⬝ᵥ y := Finset.sum_congr rfl fun i _ => sq (y i)
        have hxy' : (∑ i : Fin k, x i * y i) = g ⬝ᵥ aStar := hxy
        rw [h1, h2, hxx, hyy, hxy'] at hsum
        exact hsum
      have hratio : aStar ⬝ᵥ H.mulVec aStar ≤ (2 * (g ⬝ᵥ Finv.mulVec g)) * (aStar ⬝ᵥ F.mulVec aStar) := by
        rw [hH_quad aStar]; nlinarith
      have hdiv : 1 / (2 * (g ⬝ᵥ Finv.mulVec g)) ≤ (aStar ⬝ᵥ F.mulVec aStar) / (aStar ⬝ᵥ H.mulVec aStar) := by
        rw [div_le_div_iff₀ (by positivity) haStarH, one_mul]; linarith
      rw [haStareq] at hdiv
      have hσ_pos := hL2.2.1
      rw [one_div_le_one_div (by positivity) hσ_pos] at hdiv
      exact hdiv
    · -- Lower bound: plug `a = Finv *ᵥ g` into `aᵀ H a ≤ σ₁(G) * (aᵀ F a)`:
      let a := Finv.mulVec g
      have hq := hL2.2.2.1 a
      rw [hH_quad a] at hq
      have haFa : a ⬝ᵥ F.mulVec a = g ⬝ᵥ Finv.mulVec g := by
        dsimp only [a, Finv]
        have hFt : (mpInv F hF.posSemidef)ᵀ = mpInv F hF.posSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF_id.2.1.isHermitian.eq
        rw [mulVec_dotProduct_mulVec, hFt, Matrix.mulVec_mulVec, hF_inv.2.2, Matrix.one_mul]
      rw [haFa] at hq
      have hga : g ⬝ᵥ a = g ⬝ᵥ Finv.mulVec g := rfl
      rw [hga] at hq
      nlinarith
  exact ⟨hmax_eq, by rw [hmax_eq]⟩

/-- **Loewner Inverse Antitonicity & Sec. V.D Quantum Fisher Information Monotonicity
(Eqs. 39–41, pp. 8–9 of arXiv:1009.2164v2)**:
Whenever a quantum Fisher matrix `F_Q` dominates a classical POVM Fisher matrix `F_Π > 0` in the
Loewner order (`(F_Q - F_Π).PosSemidef`, Eq. 39):
1. `F_Q` is positive definite and `(F_Π⁻¹ - F_Q⁻¹).PosSemidef` (Loewner inverse reversal);
2. Risk-rate dominance (Eq. 40): `tr[√H F_Q⁻¹ √H] ≤ tr[√H F_Π⁻¹ √H]`;
3. Error-probability rate dominance (Eq. 41):
   `σ₁(√H F_Q⁻¹ √H) ≤ σ₁(√H F_Π⁻¹ √H)` and (for `H ≠ 0`)
   `-1 / σ₁(√H F_Π⁻¹ √H) ≥ -1 / σ₁(√H F_Q⁻¹ √H)`. -/
public theorem qfi_monotonicity_eqs39_41 {k : ℕ} (hk : 0 < k)
    {F_P F_Q H : Matrix (Fin k) (Fin k) ℝ}
    (hFP : F_P.PosDef) (hFQ_ge : (F_Q - F_P).PosSemidef) (hH : H.PosSemidef) :
    have hFQ : F_Q.PosDef := by
      have hadd : F_Q = F_P + (F_Q - F_P) := by abel
      rw [hadd]
      exact hFP.add_posSemidef hFQ_ge
    let G_P := psdSqrt H hH * mpInv F_P hFP.posSemidef * psdSqrt H hH
    let G_Q := psdSqrt H hH * mpInv F_Q hFQ.posSemidef * psdSqrt H hH
    have hGP_psd : G_P.PosSemidef := by
      have hHt : (psdSqrt H hH)ᵀ = psdSqrt H hH := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hH).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hFP.posSemidef).2.1
      simpa [G_P, Matrix.conjTranspose_eq_transpose_of_trivial, hHt, Matrix.mul_assoc] using
        hMp.mul_mul_conjTranspose_same (psdSqrt H hH)
    have hGQ_psd : G_Q.PosSemidef := by
      have hHt : (psdSqrt H hH)ᵀ = psdSqrt H hH := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (spectral_sqrt_mpInv_identities hH).1.isHermitian.eq
      have hMp := (spectral_sqrt_mpInv_identities hFQ.posSemidef).2.1
      simpa [G_Q, Matrix.conjTranspose_eq_transpose_of_trivial, hHt, Matrix.mul_assoc] using
        hMp.mul_mul_conjTranspose_same (psdSqrt H hH)
    (mpInv F_P hFP.posSemidef - mpInv F_Q hFQ.posSemidef).PosSemidef ∧
    G_Q.trace ≤ G_P.trace ∧
    maxEig hk G_Q hGQ_psd.isHermitian ≤ maxEig hk G_P hGP_psd.isHermitian ∧
    (H ≠ 0 → -1 / maxEig hk G_Q hGQ_psd.isHermitian ≤ -1 / maxEig hk G_P hGP_psd.isHermitian) := by
  intro hFQ G_P G_Q hGP_psd hGQ_psd
  -- Step 1: Loewner inverse antitonicity `(F_P⁻¹ - F_Q⁻¹).PosSemidef`:
  have hA_id := spectral_sqrt_mpInv_identities hFP.posSemidef
  have hA_inv := mpInv_eq_inv_of_posDef hFP
  have hB_inv := mpInv_eq_inv_of_posDef hFQ
  let A_is := mpInvSqrt F_P hFP.posSemidef
  let A_s := psdSqrt F_P hFP.posSemidef
  have hAis_t : A_isᵀ = A_is := by
    simpa [A_is, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_id.2.2.1.isHermitian.eq
  have hAs_t : A_sᵀ = A_s := by
    simpa [A_s, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_id.1.isHermitian.eq
  let M : Matrix (Fin k) (Fin k) ℝ := A_is * F_Q * A_is
  have hM_pd : M.PosDef := by
    have hM_herm : M.IsHermitian := by
      dsimp only [M]
      have hFQ_t : F_Qᵀ = F_Q := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hFQ.isHermitian.eq
      change (A_is * F_Q * A_is)ᴴ = _
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hAis_t, hFQ_t, Matrix.mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun x hx => ?_⟩
    simp only [star_trivial]
    have hAx_ne : A_is.mulVec x ≠ 0 := by
      intro h0; apply hx
      have h1 := congrArg A_s.mulVec h0
      rw [Matrix.mulVec_mulVec, hA_id.2.2.2.2.2.1, hA_inv.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hpos := hFQ.dotProduct_mulVec_pos hAx_ne
    simp only [star_trivial] at hpos
    have hq : x ⬝ᵥ M.mulVec x = (A_is.mulVec x) ⬝ᵥ F_Q.mulVec (A_is.mulVec x) := by
      symm
      dsimp only [M]
      rw [mulVec_dotProduct_mulVec, hAis_t, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hq]; exact hpos
  -- Show `∀ i, 1 ≤ hM_pd.isHermitian.eigenvalues i`:
  have hM_eigs_ge1 : ∀ i : Fin k, 1 ≤ hM_pd.isHermitian.eigenvalues i := by
    intro i
    let v : Fin k → ℝ := fun j => (hM_pd.isHermitian.eigenvectorBasis i) j
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 := hM_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hM_pd.isHermitian.eigenvectorBasis i‖ ^ 2 = ∑ j : Fin k, (v j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by simp [v]
      rw [h1, one_pow] at h2
      simp only [dotProduct]
      linarith [show ∑ j : Fin k, v j * v j = ∑ j : Fin k, (v j) ^ 2 by
        refine Finset.sum_congr rfl fun j _ => by ring]
    have hv_val : v ⬝ᵥ M.mulVec v = hM_pd.isHermitian.eigenvalues i := by
      rw [hM_pd.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hge : 0 ≤ (A_is.mulVec v) ⬝ᵥ (F_Q - F_P).mulVec (A_is.mulVec v) := by
      simpa [star_trivial] using hFQ_ge.dotProduct_mulVec_nonneg (A_is.mulVec v)
    have hsub : (A_is.mulVec v) ⬝ᵥ (F_Q - F_P).mulVec (A_is.mulVec v) =
        v ⬝ᵥ M.mulVec v - v ⬝ᵥ v := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      have h1 : (A_is.mulVec v) ⬝ᵥ F_Q.mulVec (A_is.mulVec v) = v ⬝ᵥ M.mulVec v := by
        dsimp only [M]; rw [mulVec_dotProduct_mulVec, hAis_t, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : (A_is.mulVec v) ⬝ᵥ F_P.mulVec (A_is.mulVec v) = v ⬝ᵥ v := by
        rw [mulVec_dotProduct_mulVec, hAis_t, Matrix.mulVec_mulVec]
        have hId : A_is * F_P * A_is = 1 := by
          calc A_is * F_P * A_is = A_is * (A_s * A_s) * A_is := by rw [hA_id.2.2.2.1]
            _ = (A_is * A_s) * (A_s * A_is) := by simp only [Matrix.mul_assoc]
            _ = 1 * 1 := by rw [hA_id.2.2.2.2.2.2.1, hA_id.2.2.2.2.2.1, hA_inv.1]
            _ = 1 := Matrix.mul_one 1
        rw [hId, Matrix.one_mulVec]
      linarith
    linarith
  -- Exact inverse of `M` is `A_s * mpInv F_Q * A_s`:
  have hMinv_eq : mpInv M hM_pd.posSemidef = A_s * mpInv F_Q hFQ.posSemidef * A_s := by
    have hmul : M * (A_s * mpInv F_Q hFQ.posSemidef * A_s) = 1 := by
      dsimp only [M]
      calc (A_is * F_Q * A_is) * (A_s * mpInv F_Q hFQ.posSemidef * A_s)
          = A_is * F_Q * (A_is * A_s) * mpInv F_Q hFQ.posSemidef * A_s := by simp only [Matrix.mul_assoc]
        _ = A_is * (F_Q * mpInv F_Q hFQ.posSemidef) * A_s := by
            rw [hA_id.2.2.2.2.2.2.1, hA_inv.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A_is * A_s := by rw [hB_inv.2.1, Matrix.mul_one]
        _ = 1 := by rw [hA_id.2.2.2.2.2.2.1, hA_inv.1]
    have hleft := (mpInv_eq_inv_of_posDef hM_pd).2.2
    calc mpInv M hM_pd.posSemidef
        = mpInv M hM_pd.posSemidef * (M * (A_s * mpInv F_Q hFQ.posSemidef * A_s)) := by rw [hmul, Matrix.mul_one]
      _ = (mpInv M hM_pd.posSemidef * M) * (A_s * mpInv F_Q hFQ.posSemidef * A_s) := by rw [← Matrix.mul_assoc]
      _ = A_s * mpInv F_Q hFQ.posSemidef * A_s := by rw [hleft, Matrix.one_mul]
  -- `1 - mpInv M` is PSD because `1 - μ_i⁻¹ ≥ 0` for all `μ_i ≥ 1`:
  have h1mMinv : (1 - mpInv M hM_pd.posSemidef).PosSemidef := by
    have hrew : (1 : Matrix (Fin k) (Fin k) ℝ) - mpInv M hM_pd.posSemidef =
        orthMat hM_pd.isHermitian *
          Matrix.diagonal (fun i => 1 - (hM_pd.isHermitian.eigenvalues i)⁻¹) *
          (orthMat hM_pd.isHermitian)ᵀ := by
      unfold mpInv
      have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) =
          orthMat hM_pd.isHermitian * Matrix.diagonal (fun _ => (1 : ℝ)) * (orthMat hM_pd.isHermitian)ᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, orthMat_mul_transpose hM_pd.isHermitian]
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hrew]
    exact orth_diag_posSemidef hM_pd.isHermitian fun i => by
      have hge1 := hM_eigs_ge1 i
      have hinv_le1 : (hM_pd.isHermitian.eigenvalues i)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hge1
      linarith
  -- Conjugate `1 - A_s * F_Q⁻¹ * A_s ≥ 0` by `A_is` to get `F_P⁻¹ - F_Q⁻¹ ≥ 0`:
  have hinv_rev : (mpInv F_P hFP.posSemidef - mpInv F_Q hFQ.posSemidef).PosSemidef := by
    have hconj := h1mMinv.mul_mul_conjTranspose_same A_is
    have hrew : A_is * (1 - mpInv M hM_pd.posSemidef) * A_isᴴ =
        mpInv F_P hFP.posSemidef - mpInv F_Q hFQ.posSemidef := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAis_t, hMinv_eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA_id.2.2.2.2.1]
      have h2 : A_is * (A_s * mpInv F_Q hFQ.posSemidef * A_s) * A_is = mpInv F_Q hFQ.posSemidef := by
        calc A_is * (A_s * mpInv F_Q hFQ.posSemidef * A_s) * A_is
            = (A_is * A_s) * mpInv F_Q hFQ.posSemidef * (A_s * A_is) := by simp only [Matrix.mul_assoc]
          _ = 1 * mpInv F_Q hFQ.posSemidef * 1 := by
              rw [hA_id.2.2.2.2.2.2.1, hA_id.2.2.2.2.2.1, hA_inv.1]
          _ = mpInv F_Q hFQ.posSemidef := by simp
      rw [h2]
    rwa [hrew] at hconj
  -- Step 2: `(G_P - G_Q).PosSemidef`, giving BOTH trace and maxEig dominance:
  have hG_diff : (G_P - G_Q).PosSemidef := by
    have hHt : (psdSqrt H hH)ᴴ = psdSqrt H hH := (spectral_sqrt_mpInv_identities hH).1.isHermitian.eq
    have hconj := hinv_rev.mul_mul_conjTranspose_same (psdSqrt H hH)
    have hrew : psdSqrt H hH * (mpInv F_P hFP.posSemidef - mpInv F_Q hFQ.posSemidef) * (psdSqrt H hH)ᴴ =
        G_P - G_Q := by
      rw [hHt, Matrix.mul_sub, Matrix.sub_mul]
    rwa [hrew] at hconj
  have htr_le : G_Q.trace ≤ G_P.trace := by
    have htr_nn : 0 ≤ (G_P - G_Q).trace := hG_diff.trace_nonneg
    rw [Matrix.trace_sub] at htr_nn
    linarith
  have hmax_le : maxEig hk G_Q hGQ_psd.isHermitian ≤ maxEig hk G_P hGP_psd.isHermitian := by
    obtain ⟨v, hv_norm, _, hv_val⟩ := exists_unit_eigenvector_maxEig hk hGQ_psd.isHermitian
    have hdiff_nn : 0 ≤ v ⬝ᵥ (G_P - G_Q).mulVec v := by
      simpa [star_trivial] using hG_diff.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff_nn
    have hP_bd := quadForm_le_maxEig_mul hk hGP_psd.isHermitian v
    rw [hv_norm, mul_one] at hP_bd
    linarith
  refine ⟨hinv_rev, htr_le, hmax_le, fun hH_ne => ?_⟩
  have hFQ_ker : ∀ x : Fin k → ℝ, F_Q.mulVec x = 0 → H.mulVec x = 0 := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0, Matrix.mulVec_zero]
    · have := hFQ.dotProduct_mulVec_pos hx0
      simp only [star_trivial] at this; rw [hx, dotProduct_zero] at this; linarith
  have hσQ_pos : 0 < maxEig hk G_Q hGQ_psd.isHermitian :=
    (lemma2_generalized_rayleigh_inf hk hFQ.posSemidef hH hH_ne hFQ_ker).2.1
  have hσP_pos : 0 < maxEig hk G_P hGP_psd.isHermitian := lt_of_lt_of_le hσQ_pos hmax_le
  have hrec : 1 / maxEig hk G_P hGP_psd.isHermitian ≤ 1 / maxEig hk G_Q hGQ_psd.isHermitian :=
    one_div_le_one_div_of_le hσQ_pos hmax_le
  rw [neg_div, neg_div]
  linarith only [hrec]

/-- **Finite-Sample Trial Complexity Inversion (Resource Scaling for Error Probability `≤ δ`)**:
From the non-asymptotic Sanov upper bound `P_p^{(N)}(L_{X^N} ∈ A) ≤ (N + 1)^{|Ω|} exp(-N R)`
with rate `R > 0` and alphabet size `m = |Ω|`, any sample size
`N ≥ (2 / R) * log (1 / δ) + (8 * (m + 1) / R)² + 1` guarantees `sanovProb p N A ≤ δ`.
In particular, when `R = Θ(1 / (σ₁(G_s) / ε²)) = Θ(ε² / σ₁(G_s))`,
`N = O((σ₁(G_s) / ε²) * log(1 / δ) + (m σ₁(G_s) / ε²)²)` measurement trials suffice. -/
public theorem sample_complexity_error_prob_inversion {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : Ω → ℝ} (hp_pos : ∀ a, 0 < p a) (A : Set (Ω → ℝ)) (R δ : ℝ)
    (hR_pos : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : ∀ q : Ω → ℝ, IsProbDist q → q ∈ A → R ≤ klDiv q p)
    (N : ℕ)
    (hN_bound : (2 / R) * Real.log (1 / δ) + (8 * ((Fintype.card Ω : ℝ) + 1) / R) ^ 2 + 1 ≤ (N : ℝ)) :
    sanovProb p N A ≤ δ := by
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 0 ≤ (2 / R) * Real.log (1 / δ) + (8 * ((Fintype.card Ω : ℝ) + 1) / R) ^ 2 := by positivity
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsanov := sanov_nonasymp_upper_bound hN_pos hp_pos A R hR
  let m : ℝ := (Fintype.card Ω : ℝ)
  have hN_gt_sq : (8 * (m + 1) / R) ^ 2 < (N : ℝ) := by
    have : 0 ≤ (2 / R) * Real.log (1 / δ) := by positivity
    linarith
  have hsqrt_gt : 8 * (m + 1) / R < Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt_sq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hm_log : m * Real.log ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) * (R / 2) := by
    have hlog := log_succ_div_le_four_div_sqrt hN_pos
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) / Real.sqrt (N : ℝ) := by
      have := (div_le_iff₀ hN_real).mp hlog
      linarith [show 4 / Real.sqrt (N : ℝ) * (N : ℝ) = 4 * (N : ℝ) / Real.sqrt (N : ℝ) by ring]
    have h2 : 4 * (m + 1) / Real.sqrt (N : ℝ) < R / 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_real)]
      have h3 := (div_lt_iff₀ hR_pos).mp hsqrt_gt
      linarith
    have h3 : m * (4 / Real.sqrt (N : ℝ)) ≤ (m + 1) * (4 / Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : m * (4 * (N : ℝ) / Real.sqrt (N : ℝ)) ≤ (N : ℝ) * (R / 2) := by
      have h5 : (m + 1) * (4 / Real.sqrt (N : ℝ)) < R / 2 := by
        simpa [mul_div_assoc', mul_comm] using h2
      have h6 : m * (4 * (N : ℝ) / Real.sqrt (N : ℝ)) = (N : ℝ) * (m * (4 / Real.sqrt (N : ℝ))) := by ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (le_trans h3 (le_of_lt h5)) (le_of_lt hN_real)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h4
  have hN_logδ : Real.log (1 / δ) ≤ (N : ℝ) * (R / 2) := by
    have h1 : (2 / R) * Real.log (1 / δ) ≤ (N : ℝ) := by
      have : 0 ≤ (8 * (m + 1) / R) ^ 2 + 1 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ R / 2)
    have h3 : (2 / R) * Real.log (1 / δ) * (R / 2) = Real.log (1 / δ) := by
      field_simp [ne_of_gt hR_pos]
    linarith
  have hpow_exp : ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) =
      Real.exp (m * Real.log ((N + 1 : ℕ) : ℝ)) := by
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN1_pos, mul_comm]
  have hexp_δ : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  calc sanovProb p N A
      ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card Ω) * Real.exp (-(N : ℝ) * R) := hsanov
    _ = Real.exp (m * Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) * R) := by
        rw [hpow_exp, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hexp_δ

end

end QatlibQuantumMeasurement.Papers.ErrorProb10
