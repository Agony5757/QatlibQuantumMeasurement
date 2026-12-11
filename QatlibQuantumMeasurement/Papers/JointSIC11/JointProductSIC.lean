module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.DualFrameTomography

@[expose] public section

/-!
# Joint SIC-POVM and Product SIC-POVM State Tomography

Formalizes the finite-dimensional algebraic structure of joint and product
symmetric informationally complete probability operator measurements (SIC POMs)
from Huangjun Zhu and Berthold-Georg Englert,
*Quantum State Tomography with Joint SIC POMs and Product SIC POMs*
(`arXiv:1105.4561v1`):

* SIC-POVM overlap (Gram) matrix `Tr(Π_j Π_k) = (d δ_{jk} + 1) / (d² (d + 1))`
  from Eq. (10) and its closed-form inverse `G⁻¹_{jk} = d(d + 1) δ_{jk} - 1`;
* canonical reconstruction operators `Θ_j = d(d + 1) Π_j - I` (Eq. (16)) and
  exact linear state reconstruction via `Concepts.DualFrameTomography`;
* Kronecker product factorization of bipartite product SIC-POVM overlap
  matrices, inverses, and dual-frame reconstruction (Sec. IV, Eq. (40)) via
  `Concepts.DualFrameTomography`;
* exact mean squared error (MSE) formulas for joint (Eqs. (15), (17), (35)) and
  product (Eq. (41)) SIC POMs, the Cauchy–Schwarz optimality bound on the frame
  superoperator (Eqs. (14)–(15)), the exact bipartite MSE gap
  `(d₁ - 1)(d₂ - 1)(d₁ + d₂ + 2) / N`, the maximal two-qutrit ratio `34/25 = 1.36`
  (Fig. 3), and the exponential multipartite scaling advantage `(5/4)^n`.
-/

namespace QatlibQuantumMeasurement.Papers.JointSIC11

open Matrix
open QatlibQuantumMeasurement.Concepts.DualFrameTomography

/-! ## 1. SIC-POVM overlap matrix, inverse, and canonical dual frame -/

/-- SIC-POVM Gram/overlap matrix `G_{jk} = (d δ_{jk} + 1) / (d² (d + 1))` for
outcomes `Π_j = |ψ_j⟩⟨ψ_j| / d` satisfying `|⟨ψ_j|ψ_k⟩|² = (d δ_{jk} + 1) / (d + 1)`
(1105.4561v1, Eq. (10)). -/
public noncomputable def sicOverlapMatrix (d : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix ι ι ℂ :=
  Matrix.of fun j k =>
    ((d : ℂ) * (if j = k then (1 : ℂ) else 0) + 1) / ((d : ℂ) ^ 2 * ((d : ℂ) + 1))

/-- Closed-form inverse of the SIC-POVM overlap matrix:
`G⁻¹_{jk} = d (d + 1) δ_{jk} - 1` (1105.4561v1, Eqs. (10) and (16)). -/
public def sicInverseMatrix (d : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix ι ι ℂ :=
  Matrix.of fun j k =>
    (d : ℂ) * ((d : ℂ) + 1) * (if j = k then (1 : ℂ) else 0) - 1

/-- Predicate that a finite operator family `P` on `ℂ^d` has the SIC-POVM overlap
matrix of Eq. (10) and sums to the identity (completeness). -/
public def IsSICPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  overlapMatrix P = sicOverlapMatrix d ι ∧ (∑ j, P j) = 1

/-- Exact right-inverse identity `G * G⁻¹ = I` for the `d² × d²` SIC-POVM overlap
matrix (1105.4561v1, Eqs. (10) and (16)). -/
public theorem sicOverlapMatrix_mul_sicInverseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d ≠ 0) (hcard : Fintype.card ι = d ^ 2) :
    sicOverlapMatrix d ι * sicInverseMatrix d ι = 1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hd1C : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hcardC : (Fintype.card ι : ℂ) = (d : ℂ) ^ 2 := by exact_mod_cast hcard
  ext i j
  simp only [Matrix.mul_apply, sicOverlapMatrix, sicInverseMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hsplit :
      (∑ k : ι,
        ((d : ℂ) * (if i = k then (1 : ℂ) else 0) + 1) / ((d : ℂ) ^ 2 * ((d : ℂ) + 1)) *
          ((d : ℂ) * ((d : ℂ) + 1) * (if k = j then (1 : ℂ) else 0) - 1)) =
      (1 / ((d : ℂ) ^ 2 * ((d : ℂ) + 1))) *
        ((d : ℂ) ^ 2 * ((d : ℂ) + 1) * (if i = j then (1 : ℂ) else 0) +
         (d : ℂ) * ((d : ℂ) + 1) - (d : ℂ) - (Fintype.card ι : ℂ)) := by
    have hfactor : ∀ k : ι,
        ((d : ℂ) * (if i = k then (1 : ℂ) else 0) + 1) / ((d : ℂ) ^ 2 * ((d : ℂ) + 1)) *
          ((d : ℂ) * ((d : ℂ) + 1) * (if k = j then (1 : ℂ) else 0) - 1) =
        (1 / ((d : ℂ) ^ 2 * ((d : ℂ) + 1))) *
          ((d : ℂ) ^ 2 * ((d : ℂ) + 1) * (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) +
           (d : ℂ) * ((d : ℂ) + 1) * (if k = j then (1 : ℂ) else 0) -
           (d : ℂ) * (if i = k then (1 : ℂ) else 0) - 1) := by
      intro k
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have h1 : (∑ k : ι, (d : ℂ) ^ 2 * ((d : ℂ) + 1) * (if i = k then (1 : ℂ) else 0) *
        (if k = j then (1 : ℂ) else 0)) =
        (d : ℂ) ^ 2 * ((d : ℂ) + 1) * (if i = j then (1 : ℂ) else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        simp at hi
    have h2 : (∑ k : ι, (d : ℂ) * ((d : ℂ) + 1) * (if k = j then (1 : ℂ) else 0)) =
        (d : ℂ) * ((d : ℂ) + 1) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        simp at hj
    have h3 : (∑ k : ι, (d : ℂ) * (if i = k then (1 : ℂ) else 0)) = (d : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        simp at hi
    rw [h1, h2, h3]
  rw [hsplit, hcardC]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [hdC, hd1C]
    ring
  · simp only [hij, ↓reduceIte]
    field_simp [hdC, hd1C]
    ring

/-- Exact left-inverse identity `G⁻¹ * G = I` for the `d² × d²` SIC-POVM overlap
matrix (1105.4561v1, Eqs. (10) and (16)). -/
public theorem sicInverseMatrix_mul_sicOverlapMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d ≠ 0) (hcard : Fintype.card ι = d ^ 2) :
    sicInverseMatrix d ι * sicOverlapMatrix d ι = 1 := by
  have hsymG : (sicOverlapMatrix d ι)ᵀ = sicOverlapMatrix d ι := by
    ext i j
    simp only [Matrix.transpose_apply, sicOverlapMatrix, Matrix.of_apply, eq_comm]
  have hsymI : (sicInverseMatrix d ι)ᵀ = sicInverseMatrix d ι := by
    ext i j
    simp only [Matrix.transpose_apply, sicInverseMatrix, Matrix.of_apply, eq_comm]
  have hr := sicOverlapMatrix_mul_sicInverseMatrix (ι := ι) hd hcard
  have ht := congrArg Matrix.transpose hr
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymG, hsymI] at ht
  exact ht

/-- Canonical SIC-POVM reconstruction operators `Θ_j = d(d + 1) P_j - I`
(equivalent to `Θ_j = (d + 1)|ψ_j⟩⟨ψ_j| - I` when `P_j = |ψ_j⟩⟨ψ_j| / d`;
1105.4561v1, Eq. (16)). -/
public def sicDual {ι : Type*} {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (j : ι) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) * ((d : ℂ) + 1)) • P j - 1

/-- Eq. (16): the Gram-inverse dual frame `dualFromInverse (sicInverseMatrix d ι) P`
coincides with the canonical SIC-POVM reconstruction operators
`Θ_j = d(d + 1) P_j - I`. -/
public theorem dualFromInverse_sic_eq_sicDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {P : ι → Matrix (Fin d) (Fin d) ℂ} (hsum : ∑ k, P k = 1) (j : ι) :
    dualFromInverse (sicInverseMatrix d ι) P j = sicDual P j := by
  unfold dualFromInverse sicInverseMatrix sicDual
  simp only [Matrix.of_apply, sub_smul, Finset.sum_sub_distrib, one_smul, hsum]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    simp at hj

/-- Exact linear state reconstruction `∑_j Tr(P_j ρ) Θ_j = ρ` on the operator span
of any SIC-POVM, deduced directly via `Concepts.DualFrameTomography`
(1105.4561v1, Sec. II A and Eq. (16)). -/
public theorem sic_reconstruct_on_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {P : ι → Matrix (Fin d) (Fin d) ℂ}
    (hd : d ≠ 0) (hcard : Fintype.card ι = d ^ 2) (hsic : IsSICPOVM P)
    (c : ι → ℂ) :
    reconstruct (sicDual P) (bornProb P (∑ k, c k • P k)) = ∑ k, c k • P k := by
  have hinv : overlapMatrix P * sicInverseMatrix d ι = 1 := by
    rw [hsic.1]
    exact sicOverlapMatrix_mul_sicInverseMatrix hd hcard
  have hdual : dualFromInverse (sicInverseMatrix d ι) P = sicDual P :=
    funext fun j => dualFromInverse_sic_eq_sicDual hsic.2 j
  simpa [hdual] using gram_dual_reconstruct_on_span hinv c

/-- Informational completeness of a spanning SIC-POVM: `(P, sicDual P)` is a dual
tomographic frame in the sense of `Concepts.DualFrameTomography`
(1105.4561v1, Sec. II A–C and Eq. (16)). -/
public theorem sic_isDualFrame_of_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {P : ι → Matrix (Fin d) (Fin d) ℂ}
    (hd : d ≠ 0) (hcard : Fintype.card ι = d ^ 2) (hsic : IsSICPOVM P)
    (hspan : ∀ A : Matrix (Fin d) (Fin d) ℂ, ∃ c : ι → ℂ, A = ∑ k, c k • P k) :
    IsDualFrame P (sicDual P) := by
  have hinv : overlapMatrix P * sicInverseMatrix d ι = 1 := by
    rw [hsic.1]
    exact sicOverlapMatrix_mul_sicInverseMatrix hd hcard
  have hdual : dualFromInverse (sicInverseMatrix d ι) P = sicDual P :=
    funext fun j => dualFromInverse_sic_eq_sicDual hsic.2 j
  simpa [hdual] using gram_dual_isDualFrame_of_span hinv hspan

/-! ## 2. Product SIC-POVM Kronecker factorization -/

/-- Sec. IV: the overlap matrix of a bipartite product SIC-POVM factorizes as the
Kronecker product `G₁ ⊗ G₂` of the local SIC-POVM overlap matrices
(1105.4561v1, Sec. IV and Eq. (40)). -/
public theorem productSIC_overlap_eq_kron {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {d₁ d₂ : ℕ}
    {P₁ : ι₁ → Matrix (Fin d₁) (Fin d₁) ℂ}
    {P₂ : ι₂ → Matrix (Fin d₂) (Fin d₂) ℂ}
    (h₁ : IsSICPOVM P₁) (h₂ : IsSICPOVM P₂) (a b : ι₁ × ι₂) :
    (kron (P₁ a.1) (P₂ a.2) * kron (P₁ b.1) (P₂ b.2)).trace =
      kron (sicOverlapMatrix d₁ ι₁) (sicOverlapMatrix d₂ ι₂) a b := by
  rw [overlapMatrix_kron P₁ P₂ a b, h₁.1, h₂.1]

/-- Sec. IV: the inverse of a bipartite product SIC-POVM overlap matrix is the
Kronecker product `G₁⁻¹ ⊗ G₂⁻¹` of the local SIC-POVM inverses, deduced directly
from `Concepts.DualFrameTomography.kron_left_inv` (1105.4561v1, Eq. (40)). -/
public theorem productSIC_inverse_left_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {d₁ d₂ : ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hc₁ : Fintype.card ι₁ = d₁ ^ 2) (hc₂ : Fintype.card ι₂ = d₂ ^ 2) :
    kron (sicInverseMatrix d₁ ι₁) (sicInverseMatrix d₂ ι₂) *
      kron (sicOverlapMatrix d₁ ι₁) (sicOverlapMatrix d₂ ι₂) = 1 :=
  kron_left_inv
    (sicInverseMatrix_mul_sicOverlapMatrix hd₁ hc₁)
    (sicInverseMatrix_mul_sicOverlapMatrix hd₂ hc₂)

/-- Sec. IV: product reconstruction operators `Θ_{j₁,j₂} = Θ_{j₁} ⊗ Θ_{j₂}`
reconstruct any product operator `ρ₁ ⊗ ρ₂` from local product Born probabilities
`Tr((P_{j₁} ⊗ P_{j₂})(ρ₁ ⊗ ρ₂))` (1105.4561v1, Sec. IV, before Eq. (40)). -/
public theorem product_reconstruct_kron {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {d₁ d₂ : ℕ}
    {P₁ Θ₁ : ι₁ → Matrix (Fin d₁) (Fin d₁) ℂ}
    {P₂ Θ₂ : ι₂ → Matrix (Fin d₂) (Fin d₂) ℂ}
    (h₁ : IsDualFrame P₁ Θ₁) (h₂ : IsDualFrame P₂ Θ₂)
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (∑ p : ι₁ × ι₂,
      (kron (P₁ p.1) (P₂ p.2) * kron ρ₁ ρ₂).trace • kron (Θ₁ p.1) (Θ₂ p.2)) =
    kron ρ₁ ρ₂ := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron, Matrix.of_apply,
    Fintype.sum_prod_type]
  have h1 := congrFun (congrFun (h₁ ρ₁) r₁) c₁
  have h2 := congrFun (congrFun (h₂ ρ₂) r₂) c₂
  simp only [reconstruct, bornProb, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
  calc
    (∑ a : ι₁, ∑ b : ι₂,
        (kron (P₁ a) (P₂ b) * kron ρ₁ ρ₂).trace * (Θ₁ a r₁ c₁ * Θ₂ b r₂ c₂))
      = ∑ a : ι₁, ∑ b : ι₂,
          ((P₁ a * ρ₁).trace * Θ₁ a r₁ c₁) * ((P₂ b * ρ₂).trace * Θ₂ b r₂ c₂) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [trace_kron_mul]
        ring
    _ = (∑ a : ι₁, (P₁ a * ρ₁).trace * Θ₁ a r₁ c₁) *
        (∑ b : ι₂, (P₂ b * ρ₂).trace * Θ₂ b r₂ c₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ρ₁ r₁ c₁ * ρ₂ r₂ c₂ := by rw [h1, h2]

/-! ## 3. Frame superoperator optimality and exact MSE formulas -/

/-- Eqs. (14)–(15): Cauchy–Schwarz lower bound on `Tr(F₀⁻¹) = ∑_k λ_k⁻¹` over the
`(d² - 1)`-dimensional traceless Hermitian subspace when the positive eigenvalues
`λ_k` satisfy `Tr(F₀) = ∑_k λ_k ≤ d - 1`, giving `Tr(F₀⁻¹) ≥ (d + 1)(d² - 1)`. -/
public theorem frameSuperop_inv_trace_lower_bound {κ : Type*} [Fintype κ]
    {d : ℕ} (hd : 2 ≤ d) (hdim : Fintype.card κ = d ^ 2 - 1)
    {lam : κ → ℝ} (hpos : ∀ k, 0 < lam k) (htr : (∑ k, lam k) ≤ (d : ℝ) - 1) :
    ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1) ≤ ∑ k, (lam k)⁻¹ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have htr_pos : 0 < ∑ k, lam k := by
    have hcard_pos : 0 < Fintype.card κ := by
      rw [hdim]
      have : 4 ≤ d ^ 2 := by nlinarith
      omega
    have hne : Nonempty κ := Fintype.card_pos_iff.mp hcard_pos
    exact Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty
  have hcs : ((Fintype.card κ : ℝ)) ^ 2 ≤ (∑ k, lam k) * (∑ k, (lam k)⁻¹) := by
    have h1 : (∑ k : κ, (1 : ℝ)) ^ 2 ≤
        (∑ k : κ, (Real.sqrt (lam k)) ^ 2) * (∑ k : κ, (Real.sqrt (lam k)⁻¹) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : κ => Real.sqrt (lam k)) (fun k : κ => Real.sqrt (lam k)⁻¹)
      have hlhs : (∑ k : κ, Real.sqrt (lam k) * Real.sqrt (lam k)⁻¹) = ∑ k : κ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Real.sqrt_mul (le_of_lt (hpos k)), mul_inv_cancel₀ (ne_of_gt (hpos k)), Real.sqrt_one]
      rwa [hlhs] at hsq
    have hleft : (∑ k : κ, (1 : ℝ)) = (Fintype.card κ : ℝ) := by simp
    have hr1 : (∑ k : κ, (Real.sqrt (lam k)) ^ 2) = ∑ k, lam k := by
      refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (le_of_lt (hpos k))
    have hr2 : (∑ k : κ, (Real.sqrt (lam k)⁻¹) ^ 2) = ∑ k, (lam k)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (inv_nonneg.mpr (le_of_lt (hpos k)))
    rwa [hleft, hr1, hr2] at h1
  have hcardR : (Fintype.card κ : ℝ) = (d : ℝ) ^ 2 - 1 := by
    have hle1 : 1 ≤ d ^ 2 := by nlinarith
    rw [hdim, Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_one]
  rw [hcardR] at hcs
  have hmul : ((d : ℝ) ^ 2 - 1) ^ 2 ≤ ((d : ℝ) - 1) * (∑ k, (lam k)⁻¹) := by
    calc ((d : ℝ) ^ 2 - 1) ^ 2
        ≤ (∑ k, lam k) * (∑ k, (lam k)⁻¹) := hcs
      _ ≤ ((d : ℝ) - 1) * (∑ k, (lam k)⁻¹) :=
          mul_le_mul_of_nonneg_right htr
            (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (le_of_lt (hpos k)))
  have hfac : ((d : ℝ) ^ 2 - 1) ^ 2 = ((d : ℝ) - 1) * (((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1)) := by
    ring
  rw [hfac] at hmul
  exact le_of_mul_le_mul_left hmul hd1

/-- Exact MSE of a `d`-dimensional joint SIC-POVM (or any rank-one tight IC
measurement) with `N` copies and state purity `p = Tr(ρ²)` (1105.4561v1, Eq. (17)). -/
public noncomputable def jointSICMSE (d : ℕ) (N purity : ℝ) : ℝ :=
  (1 / N) * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - purity)

/-- Exact MSE of a bipartite `(d₁ × d₂)` product SIC-POVM with `N` copies and global
state purity `p = Tr(ρ²)` (1105.4561v1, Eq. (41)). -/
public noncomputable def productSICMSE (d₁ d₂ : ℕ) (N purity : ℝ) : ℝ :=
  (1 / N) * (((d₁ : ℝ) ^ 2 + (d₁ : ℝ) - 1) * ((d₂ : ℝ) ^ 2 + (d₂ : ℝ) - 1) - purity)

/-- Eq. (15) saturation: at the completely mixed state `ρ = I / d` (purity `1 / d`),
the joint SIC-POVM MSE equals `(d + 1)(d² - 1) / (d N)`. -/
public theorem jointSICMSE_maximally_mixed {d : ℕ} (hd : d ≠ 0) {N : ℝ} (hN : N ≠ 0) :
    jointSICMSE d N (1 / (d : ℝ)) = ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * N) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold jointSICMSE
  field_simp [hdR, hN]
  ring

/-- Eq. (35): for the qubit SIC-POVM (`d = 2`) and a state with Bloch-vector length
`s` (purity `(1 + s²) / 2`), the Bloch-vector MSE `E(|Δs|²) = 2 E_M(ρ)` equals
`(9 - s²) / N`. -/
public theorem qubit_bloch_mse_eq (N s : ℝ) (hN : N ≠ 0) :
    2 * jointSICMSE 2 N ((1 + s ^ 2) / 2) = (9 - s ^ 2) / N := by
  unfold jointSICMSE
  field_simp [hN]
  norm_num
  ring

/-- Exact bipartite MSE gap between product and joint SIC-POVMs (comparing Eq. (41)
against Eq. (17) at dimension `d = d₁ d₂`):
`productSICMSE d₁ d₂ N p - jointSICMSE (d₁ * d₂) N p = (d₁ - 1)(d₂ - 1)(d₁ + d₂ + 2) / N`. -/
public theorem productSICMSE_sub_jointSICMSE (d₁ d₂ : ℕ) (N purity : ℝ) :
    productSICMSE d₁ d₂ N purity - jointSICMSE (d₁ * d₂) N purity =
      (1 / N) * (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) * ((d₁ : ℝ) + (d₂ : ℝ) + 2)) := by
  unfold productSICMSE jointSICMSE
  push_cast
  ring

/-- Sec. IV: for every bipartite system (`d₁, d₂ ≥ 2`) and `N > 0`, the joint
SIC-POVM strictly outperforms the product SIC-POVM in MSE, independent of the
true state's purity (1105.4561v1, Eqs. (17) and (41)). -/
public theorem jointSICMSE_lt_productSICMSE {d₁ d₂ : ℕ} (h₁ : 2 ≤ d₁) (h₂ : 2 ≤ d₂)
    {N : ℝ} (hN : 0 < N) (purity : ℝ) :
    jointSICMSE (d₁ * d₂) N purity < productSICMSE d₁ d₂ N purity := by
  have hd₁ : (0 : ℝ) < (d₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d₁ := by exact_mod_cast h₁
    linarith
  have hd₂ : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d₂ := by exact_mod_cast h₂
    linarith
  have hsum : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 2 := by positivity
  have hgap := productSICMSE_sub_jointSICMSE d₁ d₂ N purity
  have hpos : 0 < (1 / N) * (((d₁ : ℝ) - 1) * ((d₂ : ℝ) - 1) * ((d₁ : ℝ) + (d₂ : ℝ) + 2)) := by
    positivity
  linarith

/-- Fig. 3 (Sec. IV): for a two-qutrit maximally mixed state (`d₁ = d₂ = 3`,
purity `1/9`), the MSE ratio `E_M^prod / E_M^joint` equals `34 / 25 = 1.36`. -/
public theorem twoQutrit_mse_ratio_eq {N : ℝ} (hN : N ≠ 0) :
    productSICMSE 3 3 N (1 / 9) / jointSICMSE 9 N (1 / 9) = 34 / 25 := by
  unfold productSICMSE jointSICMSE
  field_simp [hN]
  norm_num

/-- Sec. IV B: for `n`-qubit systems (`d = 2^n`), the product SIC-POVM scaled
purity-independent MSE factor `5^n` grows exponentially faster than the joint
SIC-POVM leading factor `4^n`: `(5 / 4)^n * (4^n) = 5^n`, and for `n ≥ 1`,
`4^n + 2^n - 1 < 5^n` (for `n ≥ 2`) with `5^n / 4^n = (5 / 4)^n`. -/
public theorem nQubit_product_over_joint_leading_ratio (n : ℕ) :
    ((5 : ℝ) ^ n) / ((4 : ℝ) ^ n) = ((5 : ℝ) / 4) ^ n := by
  rw [div_pow]

/-- Sec. IV B: for every `n ≥ 2` qubits, the product SIC-POVM factor `5^n` strictly
exceeds the joint SIC-POVM factor `4^n + 2^n - 1`. -/
public theorem nQubit_joint_factor_lt_product_factor {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ^ n + (2 : ℝ) ^ n - 1 < (5 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4ge4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := by rw [pow_succ]; ring
    have h4s : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    have h2s : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    nlinarith

end QatlibQuantumMeasurement.Papers.JointSIC11

end
