module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumMeasurement.Papers.PureEntEst07.PureEntanglementEst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SDP Duality, Concrete PPT Symmetric Extensions, Bell-State Dual, and LOCC Optimality

Concrete matrix-level formalization of the analytic results in

  M. Navascués, *Pure state estimation and the characterization of entanglement*,
  arXiv:0707.4398v1.

We establish:
1. **SDP Weak Duality (Eqs. (8)–(9), p. 3)**: `tr(A B).re ≥ 0` for complex PSD matrices `A, B`,
   yielding `-(F₀ * Z).trace.re ≤ ∑ i, c i * x i` for any primal feasible `x` and dual feasible `Z`.
2. **Concrete `n`-Copy PPT Symmetric Extensions (Eq. (7), Footnote [9], and p. 3)**:
   explicit definitions of partial trace, copy-permutation symmetry, and subset partial transposes
   on `(Fin n → Fin dA) × Fin dB`; proof that every finite separable mixture admits an `n`-copy PPT
   symmetric extension (`S ⊆ S^{(n)}`); and proof that `(I_A / d_A)^{⊗n} ⊗ (I_B / d_B)` is strictly
   positive definite (`Matrix.PosDef`) and strictly primal feasible for Eq. (7).
3. **Bell-State Local Estimation SDP Dual & Confirmed Erratum (Eqs. (12)–(16), p. 4)**:
   concrete 4×4 complex Bell projectors `ψ₁, …, ψ₄`; exact partial transpose identity
   `ψ_i^{T_A} = (1 / 2) I - ψ_{5-i}` together with explicit disproof of the printed equation
   `ψ_1^{T_A} = I - 2 ψ_4` (off by a factor of `2`); tripartite weak duality for Eqs. (13)–(14);
   and matrix-level proof via the corrected dual ansatz that `tr(ρ_ABC Λ_ABC).re ≤ p_a + p_b` for
   every Eq. (13)-feasible `Λ_ABC`.
4. **Explicit LOCC Attainability for All 6 Bell-State Pairs (p. 4)**:
   local `Z ⊗ Z` and `X ⊗ X` projective strategies attaining `f_L = p_a + p_b` for every pair
   `a ≠ b`, closing `F_L = F_S = F_S^{(1)} = p_a + p_b`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PureEntEst07

open scoped Matrix ComplexOrder

/-! ## Helper Lemmas on PSD Matrices, Kronecker Products, and Traces -/

private lemma posSemidef_finset_sum {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ofReal_nonnegC {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  RCLike.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private lemma ofReal_posC {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) := by
  rw [Complex.lt_def]
  exact ⟨by simpa using hr, by simp⟩

private lemma posSemidef_rankOne {n : Type*} [Fintype n] (v : n → ℂ) :
    Matrix.PosSemidef (fun i j : n => v i * star (v j)) := by
  let C : Matrix Unit n ℂ := fun _ j => star (v j)
  have h : (fun i j : n => v i * star (v j)) = Cᴴ * C := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp [C]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self C

private lemma posSemidef_exists_factor {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ M : Matrix n n ℂ, Mᴴ * M = A := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)
  refine ⟨D * Uᴴ, ?_⟩
  have hD : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      simp only [↓reduceIte, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : i = k
      · subst hki; simp [hij]
      · simp [hki]
  calc (D * Uᴴ)ᴴ * (D * Uᴴ)
      = U * (Dᴴ * D) * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by rw [hD, hDD]
    _ = A := by
        have hspec := hA.isHermitian.spectral_theorem
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec.symm

/-- For any two complex positive semidefinite matrices `A, B`, the trace `tr(A B)` has nonnegative
real part. -/
theorem posSemidef_mul_trace_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨M, hM⟩ := posSemidef_exists_factor hA
  rw [← hM]
  have hcyc : (Mᴴ * M * B).trace = (M * B * Mᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hcyc]
  have hMBM : (M * B * Mᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same M
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : (M * B * Mᴴ) i i = star (Pi.single i (1 : ℂ)) ⬝ᵥ (M * B * Mᴴ).mulVec (Pi.single i 1) := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdiag]
  exact (RCLike.nonneg_iff.mp (hMBM.dotProduct_mulVec_nonneg (Pi.single i 1))).1

/-- Entrywise transpose of a complex matrix preserves `PosSemidef`. -/
theorem posSemidef_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  obtain ⟨M, hM⟩ := posSemidef_exists_factor hA
  let N : Matrix n n ℂ := fun i j => star (M i j)
  have hN : Nᴴ * N = Aᵀ := by
    ext i j
    have hij := congrFun (congrFun hM j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [N, star_star]
    exact mul_comm _ _
  rw [← hN]
  exact Matrix.posSemidef_conjTranspose_mul_self N

/-- Mixed-product rule for `kron`: `(A ⊗ B)(C ⊗ D) = (A C) ⊗ (B D)`. -/
theorem kron_mul_kron {m n : Type*} [Fintype m] [Fintype n]
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Conjugate transpose distributes over `kron`: `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
theorem kron_conjTranspose {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [kron, Matrix.conjTranspose_apply]

/-- Kronecker product of two complex PSD matrices is PSD. -/
theorem posSemidef_kron {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kron A B).PosSemidef := by
  obtain ⟨MA, hMA⟩ := posSemidef_exists_factor hA
  obtain ⟨MB, hMB⟩ := posSemidef_exists_factor hB
  have hfact : kron A B = (kron MA MB)ᴴ * kron MA MB := by
    rw [kron_conjTranspose, kron_mul_kron, hMA, hMB]
  rw [hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self (kron MA MB)

/-! ## Section 1: SDP Weak Duality (Eqs. (8)–(9), PDF p. 3) -/

/-- General SDP weak duality for Eqs. (8)–(9) of arXiv:0707.4398v1:
if `x` is primal feasible (`F₀ + ∑ i, x_i F_i ≥ 0`) and `Z` is dual feasible
(`Z ≥ 0` and `Re tr(F_i Z) = c_i`), then `-Re tr(F₀ Z) ≤ ∑ i, c_i x_i`. -/
theorem sdp_weak_duality {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (F0 : Matrix N N ℂ) (F : m → Matrix N N ℂ) (c x : m → ℝ) (Z : Matrix N N ℂ)
    (hprimal : (F0 + ∑ i : m, (x i : ℂ) • F i).PosSemidef)
    (hZ : Z.PosSemidef)
    (hdual : ∀ i : m, (F i * Z).trace.re = c i) :
    -(F0 * Z).trace.re ≤ ∑ i : m, c i * x i := by
  have hnn : 0 ≤ ((F0 + ∑ i : m, (x i : ℂ) • F i) * Z).trace.re :=
    posSemidef_mul_trace_re_nonneg hprimal hZ
  have hexp : ((F0 + ∑ i : m, (x i : ℂ) • F i) * Z).trace.re =
      (F0 * Z).trace.re + ∑ i : m, c i * x i := by
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdual i]
    ring
  linarith

/-! ## Section 2: Concrete `n`-Copy PPT Symmetric Extensions & Strict Feasibility (Eq. (7), Footnote [9]) -/

/-- Partial trace over party `B` of a bipartite matrix on `α × β`. -/
def partialTraceB {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ b : β, M (i, b) (j, b)

/-- Partial trace over the last `n` copies (all copies except copy `0`) of `A` in an `(n + 1)`-copy
extension on `(Fin (n + 1) → α) × β`, returning a bipartite matrix on `α × β`. -/
def partialTraceCopies {n : ℕ} {α β : Type*} [Fintype α]
    (M : Matrix ((Fin (n + 1) → α) × β) ((Fin (n + 1) → α) × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q =>
    ∑ rest : Fin n → α,
      M (Fin.cons p.1 rest, p.2) (Fin.cons q.1 rest, q.2)

/-- Partial transpose on a subset `S` of the `n` copies of `A` (and optionally on `B` if `tB`). -/
def partialTransposeSubset {n : ℕ} {α β : Type*}
    (S : Finset (Fin n)) (tB : Bool)
    (M : Matrix ((Fin n → α) × β) ((Fin n → α) × β) ℂ) :
    Matrix ((Fin n → α) × β) ((Fin n → α) × β) ℂ :=
  fun p q =>
    M (fun k => if k ∈ S then q.1 k else p.1 k, if tB then q.2 else p.2)
      (fun k => if k ∈ S then p.1 k else q.1 k, if tB then p.2 else q.2)

/-- Copy-permutation action on the `n` copies of party `A`. -/
def permuteCopies {n : ℕ} {α β : Type*} (σ : Equiv.Perm (Fin n))
    (M : Matrix ((Fin n → α) × β) ((Fin n → α) × β) ℂ) :
    Matrix ((Fin n → α) × β) ((Fin n → α) × β) ℂ :=
  fun p q => M (p.1 ∘ σ, p.2) (q.1 ∘ σ, q.2)

/-- `n`-fold tensor power of a single matrix `A` on `Fin n → α`. -/
def tensorPow {n : ℕ} {α : Type*} (A : Matrix α α ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  fun f g => ∏ k : Fin n, A (f k) (g k)

/-- Concrete predicate: `E` is an `(n + 1)`-copy PPT symmetric extension of `Λ` on `α × β`
(Definition on PDF p. 2, items 1–3). -/
def IsConcretePPTSymExt {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (Λ : Matrix (α × β) (α × β) ℂ)
    (E : Matrix ((Fin (n + 1) → α) × β) ((Fin (n + 1) → α) × β) ℂ) : Prop :=
  E.PosSemidef ∧
  (∀ σ : Equiv.Perm (Fin (n + 1)), permuteCopies σ E = E) ∧
  partialTraceCopies E = Λ ∧
  (∀ (S : Finset (Fin (n + 1))) (tB : Bool), (partialTransposeSubset S tB E).PosSemidef)

/-- Generalized `n`-fold Kronecker product of possibly distinct PSD matrices is PSD. -/
theorem posSemidef_piKron {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : Fin n → Matrix α α ℂ) (hM : ∀ k, (M k).PosSemidef) :
    Matrix.PosSemidef (fun f g : Fin n → α => ∏ k : Fin n, M k (f k) (g k)) := by
  induction n with
  | zero =>
    have hconst : (fun f g : Fin 0 → α => ∏ k : Fin 0, M k (f k) (g k)) =
        fun _ _ => (1 : ℂ) * star (1 : ℂ) := by
      ext f g; simp
    rw [hconst]
    exact posSemidef_rankOne (fun _ : Fin 0 → α => (1 : ℂ))
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun f => (f 0, fun k => f k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext k; refine Fin.cases ?_ ?_ k <;> simp
        right_inv := fun ⟨a, g⟩ => by ext <;> simp }
    have htail := ih (fun k => M k.succ) (fun k => hM k.succ)
    have hkron := posSemidef_kron (hM 0) htail
    have hreidx : (fun f g : Fin (n + 1) → α => ∏ k : Fin (n + 1), M k (f k) (g k)) =
        (kron (M 0) (fun f g : Fin n → α => ∏ k : Fin n, M k.succ (f k) (g k))).submatrix e e := by
      ext f g
      simp [kron, e, Fin.prod_univ_succ]
    rw [hreidx]
    exact hkron.submatrix e

/-- The `n`-fold tensor power of a PSD matrix is PSD. -/
theorem posSemidef_tensorPow {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) : (tensorPow (n := n) A).PosSemidef :=
  posSemidef_piKron (fun _ : Fin n => A) (fun _ => hA)

/-- General partial transpose of a product `tensorPow A ⊗ B` simply transposes the factors in `S`
(and `B` if `tB`). -/
theorem partialTransposeSubset_tensorPow_kron {n : ℕ} {α β : Type*}
    (S : Finset (Fin n)) (tB : Bool) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    partialTransposeSubset S tB (kron (tensorPow (n := n) A) B) =
      fun p q => (∏ k : Fin n, (if k ∈ S then Aᵀ else A) (p.1 k) (q.1 k)) *
        (if tB then Bᵀ else B) p.2 q.2 := by
  ext p q
  simp only [partialTransposeSubset, kron, tensorPow]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> simp [hk, Matrix.transpose_apply]
  · cases tB <;> simp [Matrix.transpose_apply]

/-- Footnote [9] of arXiv:0707.4398v1: every finite separable mixture
`Λ = ∑ j, p j • (A j ⊗ B j)` with `p j ≥ 0`, `A j ≥ 0`, `tr(A j) = 1`, `B j ≥ 0` admits the
explicit `(n + 1)`-copy PPT symmetric extension `∑ j, p j • (A j^{⊗(n+1)} ⊗ B j)`. -/
theorem separable_has_concretePPTSymExt {n : ℕ} {ι α β : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : ι → ℝ) (A : ι → Matrix α α ℂ) (B : ι → Matrix β β ℂ)
    (hp : ∀ j, 0 ≤ p j) (hA : ∀ j, (A j).PosSemidef) (hAtr : ∀ j, (A j).trace = 1)
    (hB : ∀ j, (B j).PosSemidef) :
    IsConcretePPTSymExt (n := n)
      (∑ j : ι, (p j : ℂ) • kron (A j) (B j))
      (∑ j : ι, (p j : ℂ) • kron (tensorPow (n := n + 1) (A j)) (B j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
    exact (posSemidef_kron (posSemidef_tensorPow (hA j)) (hB j)).smul (ofReal_nonnegC (hp j))
  · intro σ
    ext p' q'
    simp only [permuteCopies, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron, tensorPow]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    exact Fintype.prod_equiv σ _ _ fun k => rfl
  · ext p' q'
    simp only [partialTraceCopies, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron,
      tensorPow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ rest : Fin n → α,
        (p j : ℂ) * ((∏ k : Fin (n + 1),
            A j (Fin.cons (α := fun _ => α) p'.1 rest k) (Fin.cons (α := fun _ => α) q'.1 rest k)) *
          B j p'.2 q'.2) =
        ((p j : ℂ) * (A j p'.1 q'.1 * B j p'.2 q'.2)) *
          (∏ k : Fin n, A j (rest k) (rest k)) := by
      intro rest
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have htrpow : (∑ rest : Fin n → α, ∏ k : Fin n, A j (rest k) (rest k)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => A j a a)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (∑ a : α, A j a a) = 1 from hAtr j, one_pow]
    rw [htrpow, mul_one]
  · intro S tB
    have hpt :
        partialTransposeSubset S tB
          (∑ j : ι, (p j : ℂ) • kron (tensorPow (n := n + 1) (A j)) (B j)) =
        ∑ j : ι, (p j : ℂ) •
          kron (fun f g : Fin (n + 1) → α =>
              ∏ k : Fin (n + 1), (if k ∈ S then (A j)ᵀ else A j) (f k) (g k))
            (if tB then (B j)ᵀ else B j) := by
      ext p' q'
      simp only [partialTransposeSubset, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron,
        tensorPow]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have h := congrFun (congrFun (partialTransposeSubset_tensorPow_kron S tB (A j) (B j)) p') q'
      simpa [partialTransposeSubset, kron, tensorPow] using h
    rw [hpt]
    refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
    have hM : ∀ k : Fin (n + 1), (if k ∈ S then (A j)ᵀ else A j).PosSemidef := fun k => by
      by_cases hk : k ∈ S
      · simp [hk, posSemidef_transpose (hA j)]
      · simp [hk, hA j]
    have hBt : (if tB then (B j)ᵀ else B j).PosSemidef := by
      cases tB
      · simp [hB j]
      · simp [posSemidef_transpose (hB j)]
    exact (posSemidef_kron (posSemidef_piKron _ hM) hBt).smul (ofReal_nonnegC (hp j))

/-- Strict primal feasibility for Eq. (7) (PDF p. 3): for `dA ≥ 1`, `dB ≥ 1`, the maximally mixed
operator `((I_A / dA)^{⊗(n+1)} ⊗ (I_B / dB))` is strictly positive definite (`Matrix.PosDef`),
is an `(n + 1)`-copy PPT symmetric extension of `(I_A / dA) ⊗ (I_B / dB)`, and scaling by `dA`
satisfies `tr_B(dA • ((I_A / dA) ⊗ (I_B / dB))) = I_A`. -/
theorem maximallyMixed_strict_pptSymExt (n dA dB : ℕ) (hdA : 0 < dA) (hdB : 0 < dB) :
    let rhoA : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)
    let rhoB : Matrix (Fin dB) (Fin dB) ℂ := ((1 / (dB : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ)
    let E := kron (tensorPow (n := n + 1) rhoA) rhoB
    E.PosDef ∧
      IsConcretePPTSymExt (n := n) (kron rhoA rhoB) E ∧
      partialTraceB ((dA : ℂ) • kron rhoA rhoB) = (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
  intro rhoA rhoB E
  have hdA_pos : (0 : ℝ) < dA := Nat.cast_pos.mpr hdA
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  have hA_ne : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdA.ne'
  have hB_ne : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdB.ne'
  have hrhoA_psd : rhoA.PosSemidef :=
    Matrix.PosSemidef.one.smul (ofReal_nonnegC (by positivity : (0 : ℝ) ≤ 1 / (dA : ℝ)))
  have hrhoB_psd : rhoB.PosSemidef :=
    Matrix.PosSemidef.one.smul (ofReal_nonnegC (by positivity : (0 : ℝ) ≤ 1 / (dB : ℝ)))
  have hrhoA_tr : rhoA.trace = 1 := by
    simp [rhoA, Matrix.trace_smul, Matrix.trace_one, hA_ne]
  have hE_eq : E = (((1 / (dA : ℝ)) ^ (n + 1) * (1 / (dB : ℝ)) : ℝ) : ℂ) •
      (1 : Matrix ((Fin (n + 1) → Fin dA) × Fin dB) ((Fin (n + 1) → Fin dA) × Fin dB) ℂ) := by
    ext ⟨f, b⟩ ⟨g, b'⟩
    simp only [E, kron, tensorPow, rhoA, rhoB, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hfg : f = g
    · subst hfg
      by_cases hbb : b = b'
      · subst hbb
        simp [Finset.prod_const, Fintype.card_fin]
      · simp [hbb]
    · have hex : ∃ k : Fin (n + 1), f k ≠ g k := Function.ne_iff.mp hfg
      obtain ⟨k, hk⟩ := hex
      have hprod0 : (∏ j : Fin (n + 1), ((1 / (dA : ℝ) : ℝ) : ℂ) * if f j = g j then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [hprod0, zero_mul, ite_eq_right_iff.mpr (fun h => absurd h.1 hfg), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hE_eq]
    have hc : (0 : ℝ) < (1 / (dA : ℝ)) ^ (n + 1) * (1 / (dB : ℝ)) := by positivity
    exact Matrix.PosDef.one.smul (ofReal_posC hc)
  · have hsep := separable_has_concretePPTSymExt (n := n) (ι := Unit)
      (fun _ => 1) (fun _ => rhoA) (fun _ => rhoB)
      (fun _ => by norm_num) (fun _ => hrhoA_psd) (fun _ => hrhoA_tr) (fun _ => hrhoB_psd)
    simpa [E] using hsep
  · ext i j
    simp only [partialTraceB, Matrix.smul_apply, kron, rhoA, rhoB, smul_eq_mul, Matrix.one_apply]
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      field_simp [hA_ne, hB_ne]
    · simp [hij]

/-! ## Section 3: Bell-State Projectors, Partial Transpose Erratum, and Tripartite Dual (Eqs. (12)–(16)) -/

/-- The four normalized two-qubit Bell state kets `|ψ₁⟩, |ψ₂⟩, |ψ₃⟩, |ψ₄⟩` (Eq. (12)):
`0 ↦ (|00⟩ + |11⟩)/√2`, `1 ↦ (|00⟩ - |11⟩)/√2`,
`2 ↦ (|01⟩ + |10⟩)/√2`, `3 ↦ (|01⟩ - |10⟩)/√2`. -/
noncomputable def bellKet (k : Fin 4) : (Fin 2 × Fin 2) → ℂ :=
  fun p =>
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    match k.val with
    | 0 => if p = (0, 0) ∨ p = (1, 1) then s else 0
    | 1 => if p = (0, 0) then s else if p = (1, 1) then -s else 0
    | 2 => if p = (0, 1) ∨ p = (1, 0) then s else 0
    | _ => if p = (0, 1) then s else if p = (1, 0) then -s else 0

/-- The four two-qubit Bell state density matrices `ψ_k = |ψ_k⟩⟨ψ_k|` (Eq. (12)). -/
noncomputable def bellProj (k : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => bellKet k p * star (bellKet k q)

/-- Partial transpose with respect to Alice's qubit `A` on a two-qubit operator `M`. -/
def partialTransposeA (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => M (q.1, p.2) (p.1, q.2)

private lemma inv_sqrt2_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  simpa [sq] using h2.symm

theorem bellProj_posSemidef (k : Fin 4) : (bellProj k).PosSemidef :=
  posSemidef_rankOne (bellKet k)

private lemma bellKet_dot (i j : Fin 4) :
    ∑ p : Fin 2 × Fin 2, star (bellKet i p) * bellKet j p = if i = j then 1 else 0 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [bellKet, hst, h2] <;> norm_num

theorem bellProj_mul (i j : Fin 4) :
    bellProj i * bellProj j = if i = j then bellProj i else 0 := by
  ext p q
  have hdot := bellKet_dot i j
  have hmul : (bellProj i * bellProj j) p q =
      bellKet i p * (∑ r : Fin 2 × Fin 2, star (bellKet i r) * bellKet j r) * star (bellKet j q) := by
    simp only [Matrix.mul_apply, bellProj, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hmul, hdot]
  by_cases hij : i = j
  · subst hij; simp [bellProj]
  · simp [hij]

theorem bellProj_sum_eq_one : (∑ k : Fin 4, bellProj k) = 1 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.sum_apply, Fin.sum_univ_four, bellProj, Matrix.one_apply, Prod.mk.injEq]
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [bellKet, hst, h2] <;> norm_num

theorem bellProj_trace (k : Fin 4) : (bellProj k).trace = 1 := by
  have h : (bellProj k).trace = ∑ p : Fin 2 × Fin 2, star (bellKet k p) * bellKet k p := by
    simp only [Matrix.trace, Matrix.diag, bellProj]
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [h, bellKet_dot]
  simp

/-- **Exact partial transpose identity for all four Bell projectors (PDF p. 4, corrected)**:
`ψ_k^{T_A} = (1 / 2) I - ψ_{3 - k}` (where `Fin.rev` maps `0 ↔ 3, 1 ↔ 2`, i.e., `i ↔ 5 - i` in
1-based indexing). -/
theorem partialTransposeA_bellProj (k : Fin 4) :
    partialTransposeA (bellProj k) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellProj (Fin.rev k) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [partialTransposeA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, bellProj,
    smul_eq_mul, Prod.mk.injEq]
  fin_cases k <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [bellKet, Fin.rev, hst, h2]

/-- **Confirmed Erratum `e001` (PDF p. 4, before Eq. (15))**: the printed formula
`ψ₁^{T_A} = I - 2 ψ₄` is false (missing a factor of `1 / 2` on the right-hand side). -/
theorem partialTransposeA_bellProj_ne_printed :
    partialTransposeA (bellProj 0) ≠
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - (2 : ℂ) • bellProj 3 := by
  intro h
  have h00 := congrFun (congrFun h (0, 0)) (0, 0)
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  simp [partialTransposeA, bellProj, bellKet, h2] at h00

/-! ### Tripartite Bell State Estimation Primal & Dual SDP (Eqs. (13)–(16)) -/

/-- Tripartite state space `(A, B) × C` where `A, B` are two qubits and `C` is two qubits. -/
abbrev TriBellIdx := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- Partial transpose on qubit `A` of a tripartite operator on `(A × B) × C`. -/
def triPTA (M : Matrix TriBellIdx TriBellIdx ℂ) : Matrix TriBellIdx TriBellIdx ℂ :=
  fun p q => M ((q.1.1, p.1.2), p.2) ((p.1.1, q.1.2), q.2)

/-- Partial transpose on qubit `B` of a tripartite operator on `(A × B) × C`. -/
def triPTB (M : Matrix TriBellIdx TriBellIdx ℂ) : Matrix TriBellIdx TriBellIdx ℂ :=
  fun p q => M ((p.1.1, q.1.2), p.2) ((q.1.1, p.1.2), q.2)

/-- Partial transpose on system `C` of a tripartite operator on `(A × B) × C`. -/
def triPTC (M : Matrix TriBellIdx TriBellIdx ℂ) : Matrix TriBellIdx TriBellIdx ℂ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

private lemma trace_triPTA_mul (A Λ : Matrix TriBellIdx TriBellIdx ℂ) :
    (triPTA A * Λ).trace = (A * triPTA Λ).trace := by
  let e : TriBellIdx × TriBellIdx ≃ TriBellIdx × TriBellIdx :=
    { toFun := fun pq => (((pq.2.1.1, pq.1.1.2), pq.1.2), ((pq.1.1.1, pq.2.1.2), pq.2.2))
      invFun := fun pq => (((pq.2.1.1, pq.1.1.2), pq.1.2), ((pq.1.1.1, pq.2.1.2), pq.2.2))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  have h1 : (triPTA A * Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, triPTA A pq.1 pq.2 * Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  have h2 : (A * triPTA Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, A pq.1 pq.2 * triPTA Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun pq => rfl

private lemma trace_triPTB_mul (B Λ : Matrix TriBellIdx TriBellIdx ℂ) :
    (triPTB B * Λ).trace = (B * triPTB Λ).trace := by
  let e : TriBellIdx × TriBellIdx ≃ TriBellIdx × TriBellIdx :=
    { toFun := fun pq => (((pq.1.1.1, pq.2.1.2), pq.1.2), ((pq.2.1.1, pq.1.1.2), pq.2.2))
      invFun := fun pq => (((pq.1.1.1, pq.2.1.2), pq.1.2), ((pq.2.1.1, pq.1.1.2), pq.2.2))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  have h1 : (triPTB B * Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, triPTB B pq.1 pq.2 * Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  have h2 : (B * triPTB Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, B pq.1 pq.2 * triPTB Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun pq => rfl

private lemma trace_triPTC_mul (C Λ : Matrix TriBellIdx TriBellIdx ℂ) :
    (triPTC C * Λ).trace = (C * triPTC Λ).trace := by
  let e : TriBellIdx × TriBellIdx ≃ TriBellIdx × TriBellIdx :=
    { toFun := fun pq => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))
      invFun := fun pq => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have h1 : (triPTC C * Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, triPTC C pq.1 pq.2 * Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  have h2 : (C * triPTC Λ).trace = ∑ pq : TriBellIdx × TriBellIdx, C pq.1 pq.2 * triPTC Λ pq.2 pq.1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun pq => rfl

private lemma trace_kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    (kron X (1 : Matrix β β ℂ) * Y).trace = (X * partialTraceB Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, partialTraceB, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  have hinner : ∀ c1 : β,
      ∑ q : α × β, X a1 q.1 * (if c1 = q.2 then (1 : ℂ) else 0) * Y q (a1, c1) =
        ∑ a2 : α, X a1 a2 * Y (a2, c1) (a1, c1) := fun c1 => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single c1 (fun c2 _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => (Finset.mul_sum _ _ _).symm

/-- Tripartite weak duality for Eqs. (13)–(14) of arXiv:0707.4398v1:
any dual feasible `(ρ̃, A, B, C)` with `A, B, C ≥ 0` and
`ρ̃ ⊗ I_C - A^{T_A} - B^{T_B} - C^{T_C} - ρ_ABC ≥ 0` upper-bounds `tr(ρ_ABC Λ_ABC).re` by
`tr(ρ̃).re` for every primal feasible `Λ_ABC` satisfying Eq. (13). -/
theorem tripartite_bell_weak_duality
    (ρABC ΛABC A B C : Matrix TriBellIdx TriBellIdx ℂ)
    (ρtilde : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hΛ : ΛABC.PosSemidef) (hΛA : (triPTA ΛABC).PosSemidef)
    (hΛB : (triPTB ΛABC).PosSemidef) (hΛC : (triPTC ΛABC).PosSemidef)
    (hΛtr : partialTraceB ΛABC = 1)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hdual : (kron ρtilde (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      triPTA A - triPTB B - triPTC C - ρABC).PosSemidef) :
    (ρABC * ΛABC).trace.re ≤ ρtilde.trace.re := by
  have h1 : 0 ≤ ((kron ρtilde 1 - triPTA A - triPTB B - triPTC C - ρABC) * ΛABC).trace.re :=
    posSemidef_mul_trace_re_nonneg hdual hΛ
  have h2 : 0 ≤ (triPTA A * ΛABC).trace.re := by
    rw [trace_triPTA_mul]; exact posSemidef_mul_trace_re_nonneg hA hΛA
  have h3 : 0 ≤ (triPTB B * ΛABC).trace.re := by
    rw [trace_triPTB_mul]; exact posSemidef_mul_trace_re_nonneg hB hΛB
  have h4 : 0 ≤ (triPTC C * ΛABC).trace.re := by
    rw [trace_triPTC_mul]; exact posSemidef_mul_trace_re_nonneg hC hΛC
  have hkron : (kron ρtilde (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * ΛABC).trace =
      ρtilde.trace := by
    rw [trace_kron_one_mul, hΛtr, mul_one]
  have hexp : ((kron ρtilde 1 - triPTA A - triPTB B - triPTC C - ρABC) * ΛABC).trace.re =
      ρtilde.trace.re - (triPTA A * ΛABC).trace.re - (triPTB B * ΛABC).trace.re -
        (triPTC C * ΛABC).trace.re - (ρABC * ΛABC).trace.re := by
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hkron]
  linarith

/-- Tripartite Bell state estimation ensemble `ρ_ABC = ∑ k, p_k (ψ_k ⊗ ψ_k)` (Eq. (13)). -/
noncomputable def bellEnsemble (p : Fin 4 → ℝ) : Matrix TriBellIdx TriBellIdx ℂ :=
  ∑ k : Fin 4, (p k : ℂ) • kron (bellProj k) (bellProj k)

/-- Corrected Eq. (15) dual ansatz `A(λ) = ∑ k, λ_k (ψ_{3-k} ⊗ ψ_k)` (compensating for the
factor-of-2 typo in the printed `ψ_i^{T_A}` identity on p. 4) and `ρ̃(μ) = ∑ k, μ_k ψ_k`. -/
noncomputable def bellDualA (lam : Fin 4 → ℝ) : Matrix TriBellIdx TriBellIdx ℂ :=
  ∑ k : Fin 4, (lam k : ℂ) • kron (bellProj (Fin.rev k)) (bellProj k)

noncomputable def bellDualRho (mu : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k : Fin 4, (mu k : ℂ) • bellProj k

theorem bellDualA_posSemidef (lam : Fin 4 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    (bellDualA lam).PosSemidef :=
  posSemidef_finset_sum Finset.univ _ fun k _ =>
    (posSemidef_kron (bellProj_posSemidef (Fin.rev k)) (bellProj_posSemidef k)).smul
      (ofReal_nonnegC (hlam k))

/-- Exact Bell-basis spectral decomposition of the Eq. (14) dual slack operator
`ρ̃(μ) ⊗ I_C - A(λ)^{T_A} - ρ_ABC(p)`, yielding the exact Eq. (16) constraints
`μ_i ≥ p_i - λ_i / 2` and `μ_i ≥ λ_j / 2` (`j ≠ i`). -/
theorem bellDual_slack_decomposition (p lam mu : Fin 4 → ℝ) :
    kron (bellDualRho mu) (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        triPTA (bellDualA lam) - bellEnsemble p =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (((if i = j then mu i - p i + lam i / 2 else mu i - lam j / 2 : ℝ) : ℂ) •
          kron (bellProj i) (bellProj j)) := by
  have h1 : kron (bellDualRho mu) (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      ∑ i : Fin 4, ∑ j : Fin 4, (mu i : ℂ) • kron (bellProj i) (bellProj j) := by
    rw [← bellProj_sum_eq_one]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [bellDualRho, kron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : triPTA (bellDualA lam) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (((if i = j then -lam j / 2 else lam j / 2 : ℝ) : ℂ) •
          kron (bellProj i) (bellProj j)) := by
    have hpt : ∀ k : Fin 4,
        triPTA (kron (bellProj (Fin.rev k)) (bellProj k)) =
          kron (partialTransposeA (bellProj (Fin.rev k))) (bellProj k) := fun k => by
      ext ⟨a, c⟩ ⟨b, d⟩; rfl
    have hsum : triPTA (bellDualA lam) =
        ∑ j : Fin 4, (lam j : ℂ) •
          kron ((1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellProj j)
            (bellProj j) := by
      ext p' q'
      simp only [triPTA, bellDualA, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub := congrFun (congrFun (hpt j) p') q'
      have hrev := partialTransposeA_bellProj (Fin.rev j)
      rw [Fin.rev_rev] at hrev
      rw [hrev] at hsub
      simpa [triPTA] using congrArg ((lam j : ℂ) * ·) hsub
    rw [hsum, ← bellProj_sum_eq_one]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, kron, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : (1 / 2 : ℂ) * (∑ i : Fin 4, bellProj i a b) - bellProj j a b =
        ∑ i : Fin 4, (if i = j then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * bellProj i a b := by
      have hsing : bellProj j a b = ∑ i : Fin 4, if i = j then bellProj i a b else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ j (fun i => bellProj i a b)]
        simp
      rw [Finset.mul_sum, hsing, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    rw [hsplit, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]; ring
  have h3 : bellEnsemble p =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (((if i = j then p i else 0 : ℝ) : ℂ) • kron (bellProj i) (bellProj j)) := by
    ext p' q'
    simp only [bellEnsemble, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (by simp)]
    simp
  rw [h1, h2, h3]
  ext p' q'
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- **Matrix-level proof of `F_S^{(1)} ≤ p_a + p_b` (Eqs. (13)–(16), PDF p. 4)**:
for ANY nonnegative probability distribution `p : Fin 4 → ℝ` whose two largest entries are
`p a, p b` (`a ≠ b`), EVERY Eq. (13)-feasible tripartite operator `Λ_ABC` satisfies
`tr(ρ_ABC Λ_ABC).re ≤ p a + p b`. -/
theorem bell_ppt_bound_le_top_two (p : Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b)
    (hp_nn : ∀ k, 0 ≤ p k)
    (htop : ∀ k, k ≠ a → k ≠ b → p k ≤ p a ∧ p k ≤ p b)
    (ΛABC : Matrix TriBellIdx TriBellIdx ℂ)
    (hΛ : ΛABC.PosSemidef) (hΛA : (triPTA ΛABC).PosSemidef)
    (hΛB : (triPTB ΛABC).PosSemidef) (hΛC : (triPTC ΛABC).PosSemidef)
    (hΛtr : partialTraceB ΛABC = 1) :
    (bellEnsemble p * ΛABC).trace.re ≤ p a + p b := by
  let others := (Finset.univ.erase a).erase b
  have hothers_ne : others.Nonempty := by
    have hcard : 2 ≤ others.card := by
      have ha : a ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ a
      have hb : b ∈ (Finset.univ : Finset (Fin 4)).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_univ,
        Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  let cMax : ℝ := others.sup' hothers_ne p
  have hcMax_nn : 0 ≤ cMax := by
    obtain ⟨k0, hk0⟩ := hothers_ne
    exact le_trans (hp_nn k0) (Finset.le_sup' p hk0)
  have hcMax_le_a : cMax ≤ p a := by
    refine Finset.sup'_le hothers_ne p fun k hk => ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (htop k hka hkb).1
  have hcMax_le_b : cMax ≤ p b := by
    refine Finset.sup'_le hothers_ne p fun k hk => ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (htop k hka hkb).2
  let lam : Fin 4 → ℝ := fun _ => cMax
  let mu : Fin 4 → ℝ := fun k => if k = a ∨ k = b then p k - cMax / 2 else cMax / 2
  have hslack : (kron (bellDualRho mu) (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      triPTA (bellDualA lam) - triPTB 0 - triPTC 0 - bellEnsemble p).PosSemidef := by
    have hzeroB : triPTB 0 = 0 := by ext p' q'; rfl
    have hzeroC : triPTC 0 = 0 := by ext p' q'; rfl
    rw [hzeroB, hzeroC, sub_zero, sub_zero, bellDual_slack_decomposition]
    refine posSemidef_finset_sum Finset.univ _ fun i _ =>
      posSemidef_finset_sum Finset.univ _ fun j _ => ?_
    refine (posSemidef_kron (bellProj_posSemidef i) (bellProj_posSemidef j)).smul
      (ofReal_nonnegC ?_)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, lam, mu]
      by_cases hi : i = a ∨ i = b
      · simp only [hi, ↓reduceIte]; linarith
      · simp only [hi, ↓reduceIte]
        have hi_mem : i ∈ others := by
          simp only [others, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hi (Or.inr h), fun h => hi (Or.inl h)⟩
        have hpi : p i ≤ cMax := Finset.le_sup' p hi_mem
        linarith
    · simp only [hij, ↓reduceIte, lam, mu]
      by_cases hi : i = a ∨ i = b
      · simp only [hi, ↓reduceIte]
        rcases hi with rfl | rfl <;> linarith
      · simp only [hi, ↓reduceIte]; linarith
  have hweak := tripartite_bell_weak_duality (bellEnsemble p) ΛABC (bellDualA lam) 0 0
    (bellDualRho mu) hΛ hΛA hΛB hΛC hΛtr
    (bellDualA_posSemidef lam fun _ => hcMax_nn) Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    hslack
  have htr : (bellDualRho mu).trace.re = p a + p b := by
    have htrC : (bellDualRho mu).trace = ∑ k : Fin 4, (mu k : ℂ) := by
      simp [bellDualRho, Matrix.trace_sum, Matrix.trace_smul, bellProj_trace]
    rw [htrC, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [← Finset.add_sum_erase Finset.univ mu (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) mu
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ k ∈ others, mu k = cMax := by
      have hval : ∀ k ∈ others, mu k = cMax / 2 := fun k hk => by
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [mu, hka, hkb]
      rw [Finset.sum_congr rfl hval, Finset.sum_const]
      have hcard : others.card = 2 := by
        have ha : a ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ a
        have hb : b ∈ (Finset.univ : Finset (Fin 4)).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_univ,
          Fintype.card_fin]
      rw [hcard, nsmul_eq_mul]
      ring
    have hma : mu a = p a - cMax / 2 := by simp [mu]
    have hmb : mu b = p b - cMax / 2 := by simp [mu]
    change mu a + (mu b + ∑ k ∈ others, mu k) = p a + p b
    rw [hma, hmb, hrest]
    ring
  linarith

/-! ## Section 4: Explicit Local X/Z Basis LOCC Strategies Attaining `f_L = p_a + p_b` (PDF p. 4) -/

/-- Single-qubit Z-basis projective POVM effects `|0⟩⟨0|` and `|1⟩⟨1|`. -/
def zProj (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = b ∧ j = b then 1 else 0

/-- Single-qubit X-basis projective POVM effects `|+⟩⟨+|` and `|-⟩⟨-|`. -/
noncomputable def xProj (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if b = 0 then (1 / 2 : ℂ) else if i = j then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

theorem zProj_posSemidef (b : Fin 2) : (zProj b).PosSemidef := by
  have h : zProj b = fun i j => (if i = b then (1 : ℂ) else 0) * star (if j = b then (1 : ℂ) else 0) := by
    ext i j; by_cases hi : i = b <;> by_cases hj : j = b <;> simp [zProj, hi, hj]
  rw [h]
  exact posSemidef_rankOne (fun i : Fin 2 => if i = b then (1 : ℂ) else 0)

theorem xProj_posSemidef (b : Fin 2) : (xProj b).PosSemidef := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  let v : Fin 2 → ℂ := fun i =>
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    if b = 0 then s else if i = 0 then s else -s
  have h : xProj b = fun i j => v i * star (v j) := by
    ext i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [xProj, v, hst, h2]
  rw [h]
  exact posSemidef_rankOne v

theorem zProj_sum_eq_one : (∑ b : Fin 2, zProj b) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zProj, Fin.sum_univ_two]

theorem xProj_sum_eq_one : (∑ b : Fin 2, xProj b) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xProj, Fin.sum_univ_two] <;> norm_num

/-- A local single-round LOCC measure-and-prepare strategy: Alice measures `E`, Bob measures `F`,
and on classical outcomes `(x, y)` they prepare `bellProj (guess (x, y))`. -/
noncomputable def localBellStrategy (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (guess : Fin 2 × Fin 2 → Fin 4) : Matrix TriBellIdx TriBellIdx ℂ :=
  ∑ x : Fin 2, ∑ y : Fin 2, kron (kron (E x) (F y)) (bellProj (guess (x, y)))

/-- Every local projective strategy built from single-qubit PSD POVMs `E, F` (summing to `I₂`)
satisfies all Eq. (13) primal constraints (`Λ ≥ 0`, `Λ^{T_A} ≥ 0`, `Λ^{T_B} ≥ 0`, `Λ^{T_C} ≥ 0`,
`tr_C(Λ) = I₄`). -/
theorem localBellStrategy_primal_feasible (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE_psd : ∀ x, (E x).PosSemidef) (hF_psd : ∀ y, (F y).PosSemidef)
    (hE_sum : ∑ x : Fin 2, E x = 1) (hF_sum : ∑ y : Fin 2, F y = 1)
    (guess : Fin 2 × Fin 2 → Fin 4) :
    let Λ := localBellStrategy E F guess
    Λ.PosSemidef ∧ (triPTA Λ).PosSemidef ∧ (triPTB Λ).PosSemidef ∧
      (triPTC Λ).PosSemidef ∧ partialTraceB Λ = 1 := by
  intro Λ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine posSemidef_finset_sum Finset.univ _ fun x _ =>
      posSemidef_finset_sum Finset.univ _ fun y _ => ?_
    exact posSemidef_kron (posSemidef_kron (hE_psd x) (hF_psd y)) (bellProj_posSemidef _)
  · have hpt : triPTA Λ = ∑ x : Fin 2, ∑ y : Fin 2,
        kron (kron (E x)ᵀ (F y)) (bellProj (guess (x, y))) := by
      ext p q; simp [Λ, localBellStrategy, triPTA, kron, Matrix.transpose_apply]
    rw [hpt]
    refine posSemidef_finset_sum Finset.univ _ fun x _ =>
      posSemidef_finset_sum Finset.univ _ fun y _ => ?_
    exact posSemidef_kron (posSemidef_kron (posSemidef_transpose (hE_psd x)) (hF_psd y))
      (bellProj_posSemidef _)
  · have hpt : triPTB Λ = ∑ x : Fin 2, ∑ y : Fin 2,
        kron (kron (E x) (F y)ᵀ) (bellProj (guess (x, y))) := by
      ext p q; simp [Λ, localBellStrategy, triPTB, kron, Matrix.transpose_apply]
    rw [hpt]
    refine posSemidef_finset_sum Finset.univ _ fun x _ =>
      posSemidef_finset_sum Finset.univ _ fun y _ => ?_
    exact posSemidef_kron (posSemidef_kron (hE_psd x) (posSemidef_transpose (hF_psd y)))
      (bellProj_posSemidef _)
  · have hpt : triPTC Λ = ∑ x : Fin 2, ∑ y : Fin 2,
        kron (kron (E x) (F y)) (bellProj (guess (x, y)))ᵀ := by
      ext p q; simp [Λ, localBellStrategy, triPTC, kron, Matrix.transpose_apply]
    rw [hpt]
    refine posSemidef_finset_sum Finset.univ _ fun x _ =>
      posSemidef_finset_sum Finset.univ _ fun y _ => ?_
    exact posSemidef_kron (posSemidef_kron (hE_psd x) (hF_psd y))
      (posSemidef_transpose (bellProj_posSemidef _))
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceB, Λ, localBellStrategy, Matrix.sum_apply, kron]
    rw [Finset.sum_comm]
    have htr : ∀ x y : Fin 2,
        ∑ c : Fin 2 × Fin 2, E x a1 a2 * F y b1 b2 * bellProj (guess (x, y)) c c =
          E x a1 a2 * F y b1 b2 := fun x y => by
      rw [← Finset.mul_sum]
      have h1 : ∑ c : Fin 2 × Fin 2, bellProj (guess (x, y)) c c = 1 := bellProj_trace _
      rw [h1, mul_one]
    have hinner : ∑ x : Fin 2, ∑ c : Fin 2 × Fin 2, ∑ y : Fin 2,
        E x a1 a2 * F y b1 b2 * bellProj (guess (x, y)) c c =
        ∑ x : Fin 2, ∑ y : Fin 2, E x a1 a2 * F y b1 b2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => htr x y
    rw [hinner]
    have hfact : ∑ x : Fin 2, ∑ y : Fin 2, E x a1 a2 * F y b1 b2 =
        (∑ x : Fin 2, E x a1 a2) * (∑ y : Fin 2, F y b1 b2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hfact]
    have hE' := congrFun (congrFun hE_sum a1) a2
    have hF' := congrFun (congrFun hF_sum b1) b2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hE' hF'
    rw [hE', hF']
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb, Matrix.one_apply]

/-- Exact fidelity of a local Bell strategy on `bellEnsemble p`. -/
theorem bellEnsemble_localStrategy_fidelity (p : Fin 4 → ℝ)
    (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (guess : Fin 2 × Fin 2 → Fin 4) :
    (bellEnsemble p * localBellStrategy E F guess).trace =
      ∑ k : Fin 4, (p k : ℂ) *
        ∑ x : Fin 2, ∑ y : Fin 2,
          if guess (x, y) = k then (bellProj k * kron (E x) (F y)).trace else 0 := by
  unfold bellEnsemble localBellStrategy
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [trace_kron_mul, bellProj_mul]
  by_cases h : k = guess (x, y)
  · subst h; simp [bellProj_trace]
  · simp [h, Ne.symm h]

private lemma bellProj_zProj_trace (k : Fin 4) (x y : Fin 2) :
    (bellProj k * kron (zProj x) (zProj y)).trace =
      if (k = 0 ∨ k = 1) then (if x = y then (1 / 2 : ℂ) else 0)
      else (if x ≠ y then (1 / 2 : ℂ) else 0) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    bellProj, kron, zProj]
  fin_cases k <;> fin_cases x <;> fin_cases y <;> simp [bellKet, hst, h2]

private lemma bellProj_xProj_trace (k : Fin 4) (x y : Fin 2) :
    (bellProj k * kron (xProj x) (xProj y)).trace =
      if (k = 0 ∨ k = 2) then (if x = y then (1 / 2 : ℂ) else 0)
      else (if x ≠ y then (1 / 2 : ℂ) else 0) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := inv_sqrt2_sq
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    bellProj, kron, xProj]
  fin_cases k <;> fin_cases x <;> fin_cases y <;>
    (simp [bellKet, hst, h2]; try ring_nf)

/-- **Exact LOCC attainability for all 6 pairs of Bell states (PDF p. 4)**:
for EVERY pair of distinct Bell states `a ≠ b`, either Alice and Bob measure in the local `Z` basis
or in the local `X` basis (preparing `a` on one parity outcome and `b` on the opposite parity),
yielding an explicit separable LOCC strategy `Λ_LOCC` satisfying all Eq. (13) constraints with
exact average fidelity `tr(ρ_ABC Λ_LOCC).re = p a + p b`! -/
theorem bell_locc_achieves_pair (p : Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    ∃ (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (guess : Fin 2 × Fin 2 → Fin 4),
      (∀ x, (E x).PosSemidef) ∧ (∀ y, (F y).PosSemidef) ∧
      (∑ x : Fin 2, E x = 1) ∧ (∑ y : Fin 2, F y = 1) ∧
      (bellEnsemble p * localBellStrategy E F guess).trace.re = p a + p b := by
  by_cases hsameZ : (a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1)
  · let guess : Fin 2 × Fin 2 → Fin 4 := fun xy =>
      if (a = 0 ∨ a = 2) then (if xy.1 = xy.2 then a else b)
      else (if xy.1 = xy.2 then b else a)
    refine ⟨xProj, xProj, guess, xProj_posSemidef, xProj_posSemidef,
      xProj_sum_eq_one, xProj_sum_eq_one, ?_⟩
    rw [bellEnsemble_localStrategy_fidelity]
    have hC : (∑ k : Fin 4, (p k : ℂ) *
        ∑ x : Fin 2, ∑ y : Fin 2,
          if guess (x, y) = k then (bellProj k * kron (xProj x) (xProj y)).trace else 0) =
        (p a : ℂ) + (p b : ℂ) := by
      simp_rw [bellProj_xProj_trace]
      fin_cases a <;> fin_cases b <;>
        (try exact absurd rfl hab) <;>
        (try (simp at hsameZ)) <;>
        (simp [guess, Fin.sum_univ_four, Fin.sum_univ_two]; ring)
    rw [hC]
    simp
  · let guess : Fin 2 × Fin 2 → Fin 4 := fun xy =>
      if (a = 0 ∨ a = 1) then (if xy.1 = xy.2 then a else b)
      else (if xy.1 = xy.2 then b else a)
    refine ⟨zProj, zProj, guess, zProj_posSemidef, zProj_posSemidef,
      zProj_sum_eq_one, zProj_sum_eq_one, ?_⟩
    rw [bellEnsemble_localStrategy_fidelity]
    have hC : (∑ k : Fin 4, (p k : ℂ) *
        ∑ x : Fin 2, ∑ y : Fin 2,
          if guess (x, y) = k then (bellProj k * kron (zProj x) (zProj y)).trace else 0) =
        (p a : ℂ) + (p b : ℂ) := by
      simp_rw [bellProj_zProj_trace]
      fin_cases a <;> fin_cases b <;>
        (try exact absurd rfl hab) <;>
        (try (simp at hsameZ)) <;>
        (simp [guess, Fin.sum_univ_four, Fin.sum_univ_two]; ring)
    rw [hC]
    simp

end QatlibQuantumMeasurement.Papers.PureEntEst07
