module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.Toth10.PauliCounts

/-!
# Permutationally Invariant Quantum Tomography

Complete formalization of all theoretical results in:
G. Tóth, W. Wieczorek, D. Gross, R. Krischek, C. Schwemmer, and H. Weinfurter,
*Permutationally Invariant Quantum Tomography*,
Phys. Rev. Lett. 105, 250403 (2010), arXiv:1005.3313v4 (main text and Supplemental Material).

## Contents
1. **Permutational Symmetrization (`Eq. 1`, p. 1)**: `symmetrizePI` on `N` qubits, proving
   idempotency, permutation invariance, positivity/trace preservation, exact expectation equality on
   all symmetric observables (and fidelity to symmetric states), and separability preservation
   (so if `ρ_PI` is entangled, so is `ρ`).
2. **Multi-Qubit Pauli Tensor Basis & Symmetrized Operators (`Eqs. S19–S20`)**:
   Hilbert–Schmidt orthonormality of `pauliWord`, exact orbit-size multinomial formulas, pairwise
   orthogonality and completeness of `symPauliOp` for the PI subspace (`Eq. S19`), exact sector
   dimensions `D_{N-n} = (N - n + 2).choose 2` (`Eq. 2`) and total dimension `(N + 3).choose 3`
   (`34` nontrivial correlations for `N = 4`, p. 4), and multinomial expansion `Eq. (S20)`.
3. **Observation 1 (`Eqs. 2–4`, pp. 1–2 & SM p. 5)**:
   - Setting lower bound `D_N = (N + 2).choose 2 = (N² + 3N + 2) / 2` (necessity against any
     `< D_N` local or nonlocal measurement observables);
   - SM p. 5 same-basis necessity: any `D_N` product settings that linearly reconstruct all full
     `N`-qubit symmetric correlations for arbitrary states must measure the same local basis on
     every qubit;
   - Constructive sufficiency for **all** `N`: explicit `D_N` unit Bloch directions yielding exact
     real reconstruction coefficients `c_j^{(k,l,m)}` (`Eq. 4`) for every sector `n = 0, …, N`.
4. **Error Minimization & Variance Formulas (`Eqs. 5–7`, `Eqs. S1–S9`)**:
   - Exact closed-form weighted least-squares optimum `c* = E⁻² Vᵀ (V E⁻² Vᵀ)⁻¹ v` (`Eqs. S5–S9`)
     with global uniqueness via exact Pythagorean identity;
   - Exact white-noise variance `[Δ (A^{⊗(N-n)} ⊗ I^{⊗n})_PI]²_{I/2^N} = (N choose n)⁻¹`
     (`Eq. S4`, p. 2) independent of direction `a ∈ S²`, general-state variance bound `≤ 1` (p. 7),
     and `Eqs. (5)–(6)` variance propagation.

(Observation 2, `Eqs. S10–S13`, `Eqs. S24–S26`, and the 4-qubit three-setting witnesses
p. 3 / `Eqs. S15–S18` are formalized in `FidelityAndWitnesses.lean`.)
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumMeasurement.Papers.Toth10

/-! ## Section 1: Permutationally Invariant Symmetrization (Eq. 1, p. 1) -/

/-- Computational basis indices for an `N`-qubit Hilbert space `(ℂ²)^{⊗ N}` of dimension `2^N`. -/
abbrev QubitBasis (N : ℕ) := Fin N → Fin 2

/-- Permutation unitary matrix `Π_σ` on `N` qubits acting by `(Π_σ |x⟩) = |x ∘ σ⁻¹⟩`,
i.e., `(Π_σ)_{x, y} = δ_{x ∘ σ, y}`. -/
def permMatrix (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  Matrix.of fun x y => if x ∘ σ = y then 1 else 0

lemma permMatrix_conjTranspose (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permMatrix N σ)ᴴ = permMatrix N σ⁻¹ := by
  ext x y
  simp only [permMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (y ∘ σ = x) ↔ (x ∘ Equiv.symm σ = y) := by
    constructor
    · intro h; funext k; rw [← h]; simp
    · intro h; funext k; rw [← h]; simp
  by_cases h : y ∘ σ = x
  · have h2 : x ∘ Equiv.symm σ = y := hiff.mp h
    simp [h, h2]
  · have h2 : ¬ x ∘ Equiv.symm σ = y := fun h0 => h (hiff.mpr h0)
    simp [h, h2]

lemma permMatrix_mul (N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    permMatrix N σ * permMatrix N τ = permMatrix N (σ * τ) := by
  ext x y
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · have hcomp : (x ∘ σ) ∘ τ = x ∘ (σ * τ : Equiv.Perm (Fin N)) := by
      funext k; rfl
    rw [hcomp]; simp
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_one (N : ℕ) : permMatrix N (1 : Equiv.Perm (Fin N)) = 1 := by
  ext x y
  simp only [permMatrix, Matrix.of_apply, Matrix.one_apply]
  simp

lemma permMatrix_mul_conjTranspose (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    permMatrix N σ * (permMatrix N σ)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel, permMatrix_one]

lemma permMatrix_conjTranspose_mul (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permMatrix N σ)ᴴ * permMatrix N σ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Permutationally invariant part `ρ_PI` of an `N`-qubit operator `ρ` (Eq. 1, p. 1):
`ρ_PI = (1 / N!) ∑_{σ ∈ S_N} Π_σ ρ Π_σ†`. -/
noncomputable def symmetrizePI (N : ℕ) (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  ((Nat.factorial N : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin N), permMatrix N σ * ρ * (permMatrix N σ)ᴴ

/-- `N`-qubit tensor product of single-qubit operators `A 0 ⊗ A 1 ⊗ ⋯ ⊗ A (N-1)`. -/
def tensorOp {N : ℕ} (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  Matrix.of fun x y => ∏ k : Fin N, A k (x k) (y k)

lemma tensorOp_conjTranspose {N : ℕ} (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun k => (A k)ᴴ) := by
  ext x y
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

lemma tensorOp_mul {N : ℕ} (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun k => A k * B k) := by
  ext x y
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  have hprod : ∏ k : Fin N, ∑ z : Fin 2, A k (x k) z * B k z (y k) =
      ∑ f : Fin N → Fin 2, ∏ k : Fin N, (A k (x k) (f k) * B k (f k) (y k)) :=
    Fintype.prod_sum (fun k z => A k (x k) z * B k z (y k))
  rw [hprod]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_trace {N : ℕ} (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A).trace = ∏ k : Fin N, (A k).trace := by
  simp only [tensorOp, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum (fun k z => A k z z)).symm

lemma permMatrix_conj_tensorOp {N : ℕ} (σ : Equiv.Perm (Fin N))
    (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    permMatrix N σ * tensorOp A * (permMatrix N σ)ᴴ = tensorOp (fun k => A (σ⁻¹ k)) := by
  ext x y
  rw [Matrix.mul_assoc, permMatrix_conjTranspose]
  simp only [permMatrix, tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (y ∘ σ)]
    · have hy : (y ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin N)) = y := by funext k; simp
      rw [ite_eq_left_iff.mpr (fun h => absurd hy h), mul_one]
      have heq : ∏ k : Fin N, A k (x (σ k)) (y (σ k)) =
          ∏ k : Fin N, A (σ⁻¹ k) (x k) (y k) := by
        simpa [Equiv.apply_symm_apply] using
          (Equiv.prod_comp σ⁻¹ (fun k => A k (x (σ k)) (y (σ k)))).symm
      exact heq
    · intro z _ hz
      have hne : z ∘ (σ⁻¹ : Equiv.Perm (Fin N)) ≠ y := by
        intro h; apply hz; funext k; rw [← h]; simp
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_conj_symmetrizePI (N : ℕ) (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ)
    (τ : Equiv.Perm (Fin N)) :
    permMatrix N τ * symmetrizePI N ρ * (permMatrix N τ)ᴴ = symmetrizePI N ρ := by
  unfold symmetrizePI
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      permMatrix N τ * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ) * (permMatrix N τ)ᴴ =
        permMatrix N (τ * σ) * ρ * (permMatrix N (τ * σ))ᴴ := by
    intro σ
    calc permMatrix N τ * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ) * (permMatrix N τ)ᴴ
        = (permMatrix N τ * permMatrix N σ) * ρ * ((permMatrix N σ)ᴴ * (permMatrix N τ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = permMatrix N (τ * σ) * ρ * (permMatrix N (τ * σ))ᴴ := by
          rw [permMatrix_mul, permMatrix_conjTranspose, permMatrix_conjTranspose,
            permMatrix_conjTranspose, permMatrix_mul, mul_inv_rev]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permMatrix N σ * ρ * (permMatrix N σ)ᴴ)

/-- An `N`-qubit state is fully separable if it is a finite convex combination of product states
`⊗_{k=1}^N ρ_{i,k}` with `ρ_{i,k} ≥ 0`, `Tr(ρ_{i,k}) = 1`. -/
def IsFullySeparable (N : ℕ) (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (f : Fin m → Fin N → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i k, (f i k).PosSemidef ∧ (f i k).trace = 1) ∧
    ρ = ∑ i, (p i : ℂ) • tensorOp (f i)

/-- **Eq. (1) & Section 1 Properties (p. 1 of arXiv:1005.3313v4)**:
The permutational symmetrization map `ρ ↦ ρ_PI = (1/N!) ∑_{σ ∈ S_N} Π_σ ρ Π_σ†` satisfies:
1. Permutation invariance `Π_τ ρ_PI Π_τ† = ρ_PI`;
2. Idempotency `(ρ_PI)_PI = ρ_PI`;
3. Positivity preservation (`ρ ≥ 0 → ρ_PI ≥ 0`) and trace preservation (`Tr ρ_PI = Tr ρ`);
4. Exact expectation value preservation `Tr(O ρ_PI) = Tr(O ρ)` for every PI observable `O`
   (including symmetric witnesses and fidelities with respect to symmetric states);
5. Separability preservation: if `ρ` is fully separable then `ρ_PI` is fully separable
   (equivalently, if `ρ_PI` is entangled then `ρ` is entangled). -/
theorem symmetrizePI_properties (N : ℕ) (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    (∀ τ : Equiv.Perm (Fin N),
      permMatrix N τ * symmetrizePI N ρ * (permMatrix N τ)ᴴ = symmetrizePI N ρ) ∧
    (symmetrizePI N (symmetrizePI N ρ) = symmetrizePI N ρ) ∧
    (ρ.PosSemidef → (symmetrizePI N ρ).PosSemidef) ∧
    ((symmetrizePI N ρ).trace = ρ.trace) ∧
    (∀ O : Matrix (QubitBasis N) (QubitBasis N) ℂ,
      (∀ τ : Equiv.Perm (Fin N), permMatrix N τ * O * (permMatrix N τ)ᴴ = O) →
      (O * symmetrizePI N ρ).trace = (O * ρ).trace) ∧
    (IsFullySeparable N ρ → IsFullySeparable N (symmetrizePI N ρ)) := by
  have hfac_ne : (Nat.factorial N : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero N
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) = (Nat.factorial N : ℂ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  refine ⟨permMatrix_conj_symmetrizePI N ρ, ?_, ?_, ?_, ?_, ?_⟩
  · unfold symmetrizePI
    conv_lhs =>
      arg 2; arg 2; ext σ
      rw [show permMatrix N σ * ((Nat.factorial N : ℂ)⁻¹ •
            ∑ τ : Equiv.Perm (Fin N), permMatrix N τ * ρ * (permMatrix N τ)ᴴ) *
            (permMatrix N σ)ᴴ = symmetrizePI N ρ from permMatrix_conj_symmetrizePI N ρ σ]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hcard, smul_smul,
      inv_mul_cancel₀ hfac_ne, one_smul]
    rfl
  · intro hρ
    unfold symmetrizePI
    have hsum : (∑ σ : Equiv.Perm (Fin N), permMatrix N σ * ρ * (permMatrix N σ)ᴴ).PosSemidef := by
      refine Finset.sum_induction _ (fun (M : Matrix (QubitBasis N) (QubitBasis N) ℂ) => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun σ _ => ?_)
      simpa only [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same (permMatrix N σ)
    have hpos : (0 : ℂ) ≤ ((Nat.factorial N : ℂ)⁻¹) := by
      have hR : (0 : ℝ) ≤ ((Nat.factorial N : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
      have heq : ((Nat.factorial N : ℂ)⁻¹) = (((Nat.factorial N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [heq]; exact Complex.le_def.mpr ⟨hR, rfl⟩
    exact hsum.smul hpos
  · unfold symmetrizePI
    rw [Matrix.trace_smul, Matrix.trace_sum]
    have htr : ∀ σ : Equiv.Perm (Fin N),
        (permMatrix N σ * ρ * (permMatrix N σ)ᴴ).trace = ρ.trace := fun σ => by
      rw [Matrix.trace_mul_cycle, permMatrix_conjTranspose_mul, Matrix.one_mul]
    simp_rw [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, smul_eq_mul]
    field_simp [hfac_ne]
  · intro O hO
    unfold symmetrizePI
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        (O * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ)).trace = (O * ρ).trace := by
      intro σ
      calc (O * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ)).trace
          = ((permMatrix N σ)ᴴ * O * permMatrix N σ * ρ).trace := by
            rw [← Matrix.mul_assoc O, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = (O * ρ).trace := by
            have hinv := hO σ⁻¹
            rw [← permMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose] at hinv
            have h' : (permMatrix N σ)ᴴ * O * permMatrix N σ = O := by
              simpa [permMatrix_conjTranspose] using hO σ⁻¹
            rw [h']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, smul_eq_mul]
    field_simp [hfac_ne]
  · rintro ⟨m, p, f, hp, hpsum, hf, rfl⟩
    let e := Fintype.equivFin (Fin m × Equiv.Perm (Fin N))
    refine ⟨Fintype.card (Fin m × Equiv.Perm (Fin N)),
      fun r => p (e.symm r).1 / (Nat.factorial N : ℝ),
      fun r k => f (e.symm r).1 ((e.symm r).2⁻¹ k), ?_, ?_, ?_, ?_⟩
    · intro r; exact div_nonneg (hp _) (Nat.cast_nonneg _)
    · rw [Equiv.sum_comp e.symm (fun x : Fin m × Equiv.Perm (Fin N) => p x.1 / (Nat.factorial N : ℝ))]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
      have hfacR : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      simp_rw [mul_div_cancel₀ _ hfacR]
      exact hpsum
    · intro r k; exact hf _ _
    · unfold symmetrizePI
      rw [Equiv.sum_comp e.symm (fun x : Fin m × Equiv.Perm (Fin N) =>
        ((p x.1 / (Nat.factorial N : ℝ) : ℝ) : ℂ) • tensorOp (fun k => f x.1 (x.2⁻¹ k)))]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, permMatrix_conj_tensorOp, smul_smul]
      congr 1
      push_cast; ring

/-! ## Section 2: Multi-Qubit Pauli Tensor Basis & Symmetrized Operators (Eqs. S19–S20) -/

/-- Single-qubit Pauli basis: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 1], ![1, 0]]
  | 2 => ![![0, -Complex.I], ![Complex.I, 0]]
  | 3 => ![![1, 0], ![0, -1]]

lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli1]

lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli1]

lemma pauli1_trace_mul (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [pauli1] <;> norm_num

/-- `N`-qubit Pauli word `P_w = ⊗_{k=0}^{N-1} σ_{w(k)}`. -/
def pauliWord {N : ℕ} (w : Fin N → Fin 4) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  tensorOp (fun k => pauli1 (w k))

/-- Orthonormality, Hermiticity, involution, and permutation covariance of `N`-qubit Pauli words. -/
theorem pauliWord_orthonormal {N : ℕ} (u v : Fin N → Fin 4) (σ : Equiv.Perm (Fin N)) :
    (pauliWord u)ᴴ = pauliWord u ∧
    pauliWord u * pauliWord u = 1 ∧
    (pauliWord u * pauliWord v).trace = (if u = v then (2 : ℂ) ^ N else 0) ∧
    permMatrix N σ * pauliWord u * (permMatrix N σ)ᴴ = pauliWord (u ∘ (σ⁻¹ : Equiv.Perm (Fin N))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pauliWord; rw [tensorOp_conjTranspose]
    congr 1; funext k; exact pauli1_herm (u k)
  · unfold pauliWord; rw [tensorOp_mul]
    ext x y
    simp only [tensorOp, Matrix.of_apply, Matrix.one_apply, pauli1_sq]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hex : ∃ k : Fin N, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨k, hk⟩ := hex
      simp only [hxy, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  · unfold pauliWord; rw [tensorOp_mul, tensorOp_trace]
    simp_rw [pauli1_trace_mul]
    by_cases huv : u = v
    · subst huv; simp
    · have hex : ∃ k : Fin N, u k ≠ v k := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      obtain ⟨k, hk⟩ := hex
      simp only [huv, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  · unfold pauliWord; rw [permMatrix_conj_tensorOp]; rfl

/-- Completeness of the `4^N` Pauli words on `M_{2^N}(ℂ)`: every matrix `M` equals
`2^{-N} ∑_w Tr(P_w M) P_w`. -/
theorem pauliWord_expansion {N : ℕ} (M : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    M = ((2 : ℂ) ^ N)⁻¹ • ∑ w : Fin N → Fin 4, (pauliWord w * M).trace • pauliWord w := by
  -- Check the 1-qubit Pauli completeness identity `∑_a (σ_a)_{ij} (σ_a)_{kl} = 2 δ_{il} δ_{jk}`:
  have h1 : ∀ i j k l : Fin 2,
      ∑ a : Fin 4, pauli1 a k l * pauli1 a i j = if i = l ∧ j = k then (2 : ℂ) else 0 := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [pauli1, Fin.sum_univ_four] <;> norm_num
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have htr : ∀ w : Fin N → Fin 4,
      (pauliWord w * M).trace = ∑ a : QubitBasis N, ∑ b : QubitBasis N, pauliWord w a b * M b a := by
    intro w; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [htr, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : QubitBasis N,
      ∑ w : Fin N → Fin 4, ∑ b : QubitBasis N, pauliWord w a b * M b a * pauliWord w x y =
        if a = y then (2 : ℂ) ^ N * M x y else 0 := by
    intro a
    rw [Finset.sum_comm]
    have hb : ∀ b : QubitBasis N,
        ∑ w : Fin N → Fin 4, pauliWord w a b * M b a * pauliWord w x y =
          if x = b ∧ y = a then (2 : ℂ) ^ N * M b a else 0 := by
      intro b
      have hfac : ∀ w : Fin N → Fin 4,
          pauliWord w a b * M b a * pauliWord w x y =
            M b a * ∏ k : Fin N, (pauli1 (w k) (a k) (b k) * pauli1 (w k) (x k) (y k)) := by
        intro w
        simp only [pauliWord, tensorOp, Matrix.of_apply]
        rw [Finset.prod_mul_distrib]
        ring
      simp_rw [hfac, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun k (c : Fin 4) => pauli1 c (a k) (b k) * pauli1 c (x k) (y k))]
      simp_rw [h1]
      by_cases hxy : x = b ∧ y = a
      · rcases hxy with ⟨rfl, rfl⟩
        simp [mul_comm]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin N, ¬ (x k = b k ∧ y k = a k) := by
          by_contra hall; push Not at hall
          exact hxy ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
        obtain ⟨k, hk⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
    simp_rw [hb]
    by_cases hay : a = y
    · subst hay
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [Ne.symm hbx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hay, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      exact ite_eq_right_iff.mpr (fun h => absurd h.2.symm hay)
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    have h2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [h2]
  · intro a _ hay; exact ite_eq_right_iff.mpr (fun h => absurd h hay)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplicity tuple `(n, k, l, m)` for an `N`-qubit Pauli word: `c 0 = n` (`I` count),
`c 1 = k` (`X` count), `c 2 = l` (`Y` count), `c 3 = m` (`Z` count), summing to `N`. -/
abbrev CountTuple4 (N : ℕ) := { c : Fin 4 → ℕ // ∑ a : Fin 4, c a = N }

/-- 3-label multiplicity tuple `(k, l, m)` summing to `d` (size `D_d = (d + 2).choose 2`). -/
abbrev FullBodyIndex (d : ℕ) := { c : Fin 3 → ℕ // ∑ a : Fin 3, c a = d }

/-- Equivalence `Sym (Fin 4) N ≃ CountTuple4 N`. -/
def sym4EquivCountTuple4 (N : ℕ) : Sym (Fin 4) N ≃ CountTuple4 N where
  toFun s := ⟨fun a => s.1.count a, by
    have hsum : ∑ a : Fin 4, Multiset.count a s.1 = Multiset.card s.1 := by
      have := Multiset.toFinset_sum_count_eq s.1
      rw [← this]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      exact Multiset.count_eq_zero.mpr (by simpa using ha)
    rw [hsum, s.2]⟩
  invFun c :=
    ⟨Multiset.replicate (c.1 0) (0 : Fin 4) + Multiset.replicate (c.1 1) (1 : Fin 4) +
      Multiset.replicate (c.1 2) (2 : Fin 4) + Multiset.replicate (c.1 3) (3 : Fin 4), by
      have h := c.2
      simp only [Fin.sum_univ_four] at h
      simp [h]⟩
  left_inv s := by
    apply Subtype.ext; ext a
    fin_cases a <;> simp [Multiset.count_replicate]
  right_inv c := by
    apply Subtype.ext; funext a
    fin_cases a <;> simp [Multiset.count_replicate]

/-- Equivalence `Sym (Fin 3) d ≃ FullBodyIndex d`. -/
def sym3EquivFullBodyIndex (d : ℕ) : Sym (Fin 3) d ≃ FullBodyIndex d where
  toFun s := ⟨fun a => s.1.count a, by
    have hsum : ∑ a : Fin 3, Multiset.count a s.1 = Multiset.card s.1 := by
      have := Multiset.toFinset_sum_count_eq s.1
      rw [← this]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      exact Multiset.count_eq_zero.mpr (by simpa using ha)
    rw [hsum, s.2]⟩
  invFun c :=
    ⟨Multiset.replicate (c.1 0) (0 : Fin 3) + Multiset.replicate (c.1 1) (1 : Fin 3) +
      Multiset.replicate (c.1 2) (2 : Fin 3), by
      have h := c.2
      simp only [Fin.sum_univ_three] at h
      simp [h]⟩
  left_inv s := by
    apply Subtype.ext; ext a
    fin_cases a <;> simp [Multiset.count_replicate]
  right_inv c := by
    apply Subtype.ext; funext a
    fin_cases a <;> simp [Multiset.count_replicate]

noncomputable instance fintypeCountTuple4 (N : ℕ) : Fintype (CountTuple4 N) :=
  Fintype.ofEquiv (Sym (Fin 4) N) (sym4EquivCountTuple4 N)

noncomputable instance fintypeFullBodyIndex (d : ℕ) : Fintype (FullBodyIndex d) :=
  Fintype.ofEquiv (Sym (Fin 3) d) (sym3EquivFullBodyIndex d)

/-- Count how many sites carry each Pauli label `a ∈ Fin 4` in word `w : Fin N → Fin 4`. -/
def wordCounts {N : ℕ} (w : Fin N → Fin 4) : CountTuple4 N :=
  ⟨fun a => (Finset.univ.filter (fun k : Fin N => w k = a)).card, by
    have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_univ] using h.symm⟩

/-- Set of all `N`-qubit Pauli words with multiplicity tuple `c`. -/
def countFiber {N : ℕ} (c : CountTuple4 N) : Finset (Fin N → Fin 4) :=
  Finset.univ.filter (fun w => wordCounts w = c)

lemma wordCounts_comp_perm {N : ℕ} (w : Fin N → Fin 4) (σ : Equiv.Perm (Fin N)) :
    wordCounts (w ∘ σ) = wordCounts w := by
  ext a
  simp only [wordCounts]
  refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ⁻¹ j, by simp [hj], σ.apply_symm_apply j⟩

lemma exists_perm_of_wordCounts_eq {N : ℕ} {u v : Fin N → Fin 4}
    (h : wordCounts u = wordCounts v) :
    ∃ σ : Equiv.Perm (Fin N), u ∘ σ = v := by
  have hcard : ∀ a : Fin 4,
      Fintype.card {k : Fin N // v k = a} = Fintype.card {k : Fin N // u k = a} := by
    intro a
    have ha := congrArg (fun x : CountTuple4 N => x.1 a) h
    simp only [wordCounts, Fintype.card_subtype] at ha ⊢
    exact ha.symm
  have hequiv : ∀ a : Fin 4, {k : Fin N // v k = a} ≃ {k : Fin N // u k = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let e1 : Fin N ≃ Σ a : Fin 4, {k : Fin N // v k = a} :=
    { toFun := fun k => ⟨v k, ⟨k, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨k, hk⟩⟩ => by subst hk; rfl }
  let e2 : (Σ a : Fin 4, {k : Fin N // u k = a}) ≃ Fin N :=
    { toFun := fun p => p.2.1
      invFun := fun k => ⟨u k, ⟨k, rfl⟩⟩
      left_inv := fun ⟨a, ⟨k, hk⟩⟩ => by subst hk; rfl
      right_inv := fun _ => rfl }
  let σ : Equiv.Perm (Fin N) := (e1.trans (Equiv.sigmaCongrRight hequiv)).trans e2
  refine ⟨σ, funext fun k => ?_⟩
  change u (hequiv (v k) ⟨k, rfl⟩).1 = v k
  exact (hequiv (v k) ⟨k, rfl⟩).2

lemma exists_word_of_countTuple {N : ℕ} (c : CountTuple4 N) :
    ∃ w : Fin N → Fin 4, wordCounts w = c := by
  let f : (Σ a : Fin 4, Fin (c.1 a)) → Fin 4 := fun p => p.1
  have hcard : Fintype.card (Fin N) = Fintype.card (Σ a : Fin 4, Fin (c.1 a)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp [c.2]
  let e : Fin N ≃ Σ a : Fin 4, Fin (c.1 a) := Fintype.equivOfCardEq hcard
  refine ⟨f ∘ e, ?_⟩
  ext a
  simp only [wordCounts]
  have h1 : (Finset.univ.filter (fun k : Fin N => (f ∘ e) k = a)).card =
      (Finset.univ.filter (fun p : Σ b : Fin 4, Fin (c.1 b) => p.1 = a)).card := by
    refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, f] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e.symm p, by simp [f, hp], e.apply_symm_apply p⟩
  have h2 : (Finset.univ.filter (fun p : Σ b : Fin 4, Fin (c.1 b) => p.1 = a)).card =
      (Finset.univ : Finset (Fin (c.1 a))).card := by
    refine (Finset.card_bij (fun (i : Fin (c.1 a)) _ => (⟨a, i⟩ : Σ b : Fin 4, Fin (c.1 b)))
      ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact eq_of_heq (Sigma.mk.inj h).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases p with ⟨b, i⟩; dsimp only at hp; subst hp
      exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [h1, h2, Finset.card_univ, Fintype.card_fin]

/-- Exact multinomial cardinality of `countFiber c`:
`∏_{a ∈ Fin 4} (c a)! * |countFiber c| = N!`. -/
theorem card_countFiber_mul_factorials {N : ℕ} (c : CountTuple4 N) :
    (∏ a : Fin 4, Nat.factorial (c.1 a)) * (countFiber c).card = Nat.factorial N := by
  obtain ⟨w₀, hw₀⟩ := exists_word_of_countTuple c
  have hpart : Fintype.card (Equiv.Perm (Fin N)) =
      ∑ w ∈ countFiber c, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w₀ ∘ σ = w)).card := by
    have hmap : ∀ σ : Equiv.Perm (Fin N), w₀ ∘ σ ∈ countFiber c := fun σ => by
      simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [wordCounts_comp_perm, hw₀]
    simpa [Finset.card_univ] using
      Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin N) => w₀ ∘ σ)
        (s := Finset.univ) (t := countFiber c) (fun σ _ => hmap σ)
  have hstab : ∀ w ∈ countFiber c,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w₀ ∘ σ = w)).card =
        ∏ a : Fin 4, Nat.factorial (c.1 a) := by
    intro w hw
    simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_wordCounts_eq (hw₀.trans hw.symm)
    have hbij1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w₀ ∘ σ = w)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => w₀ ∘ τ = w₀)).card := by
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext k
        have h1 : w₀ (σ (σ₀⁻¹ k)) = w (σ₀⁻¹ k) := congrFun hσ (σ₀⁻¹ k)
        have h2 : w₀ (σ₀ (σ₀⁻¹ k)) = w (σ₀⁻¹ k) := congrFun hσ₀ (σ₀⁻¹ k)
        simp only [Function.comp_apply, Equiv.Perm.mul_apply]
        rw [h1, ← h2]
        simp
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext k
        have h1 : w₀ (τ (σ₀ k)) = w₀ (σ₀ k) := congrFun hτ (σ₀ k)
        have h2 : w₀ (σ₀ k) = w k := congrFun hσ₀ k
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, h1, h2]
    rw [hbij1]
    let Stab := {τ : Equiv.Perm (Fin N) // w₀ ∘ τ = w₀}
    let ProdP := ∀ a : Fin 4, Equiv.Perm {k : Fin N // w₀ k = a}
    -- Build `toFun : Stab → ProdP` and prove bijectivity via fiberwise equivalence `Fin N ≃ Σ a, {k | w₀ k = a}`:
    let eSig : Fin N ≃ Σ a : Fin 4, {k : Fin N // w₀ k = a} :=
      { toFun := fun k => ⟨w₀ k, ⟨k, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨a, ⟨k, hk⟩⟩ => by subst hk; rfl }
    let φ : Stab ≃ ProdP :=
      { toFun := fun ⟨τ, hτ⟩ a =>
          { toFun := fun ⟨k, hk⟩ => ⟨τ k, by rw [← hk]; exact congrFun hτ k⟩
            invFun := fun ⟨k, hk⟩ => ⟨τ⁻¹ k, by
              have h1 : w₀ (τ (τ⁻¹ k)) = w₀ (τ⁻¹ k) := congrFun hτ (τ⁻¹ k)
              have h2 : τ (τ⁻¹ k) = k := τ.apply_symm_apply k
              rw [h2] at h1
              rw [← h1, hk]⟩
            left_inv := fun ⟨k, _⟩ => Subtype.ext (τ.symm_apply_apply k)
            right_inv := fun ⟨k, _⟩ => Subtype.ext (τ.apply_symm_apply k) }
        invFun := fun g =>
          ⟨(eSig.trans (Equiv.sigmaCongrRight g)).trans eSig.symm,
            funext fun k => (g (w₀ k) ⟨k, rfl⟩).2⟩
        left_inv := fun ⟨τ, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
        right_inv := fun g => funext fun a => Equiv.ext fun ⟨k, hk⟩ => by
          subst hk; rfl }
    have hcard_eq : (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => w₀ ∘ τ = w₀)).card =
        Fintype.card ProdP := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr φ
    rw [hcard_eq]
    simp only [ProdP, Fintype.card_pi, Fintype.card_perm, Fintype.card_subtype]
    refine Finset.prod_congr rfl fun a _ => ?_
    have ha := congrArg (fun x : CountTuple4 N => x.1 a) hw₀
    simp only [wordCounts] at ha
    rw [ha]
  rw [Finset.sum_congr rfl hstab, Finset.sum_const, smul_eq_mul, mul_comm] at hpart
  rw [Fintype.card_perm, Fintype.card_fin] at hpart
  exact hpart.symm

lemma card_countFiber_pos {N : ℕ} (c : CountTuple4 N) : 0 < (countFiber c).card := by
  obtain ⟨w, hw⟩ := exists_word_of_countTuple c
  exact Finset.card_pos.mpr ⟨w, by simp [countFiber, hw]⟩

/-- Symmetrized Pauli operator `B_c = (X^{⊗k} ⊗ Y^{⊗l} ⊗ Z^{⊗m} ⊗ I^{⊗n})_PI`, defined as the
average over all distinct Pauli words with multiplicity tuple `c`. -/
noncomputable def symPauliOp (N : ℕ) (c : CountTuple4 N) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  (((countFiber c).card : ℂ)⁻¹) • ∑ w ∈ countFiber c, pauliWord w

lemma symmetrizePI_pauliWord {N : ℕ} (w : Fin N → Fin 4) :
    symmetrizePI N (pauliWord w) = symPauliOp N (wordCounts w) := by
  let c := wordCounts w
  unfold symmetrizePI symPauliOp
  have hconj : ∀ σ : Equiv.Perm (Fin N),
      permMatrix N σ * pauliWord w * (permMatrix N σ)ᴴ = pauliWord (w ∘ (σ⁻¹ : Equiv.Perm (Fin N))) :=
    fun σ => (pauliWord_orthonormal w w σ).2.2.2
  simp_rw [hconj]
  have hinv_sum : ∑ σ : Equiv.Perm (Fin N), pauliWord (w ∘ (σ⁻¹ : Equiv.Perm (Fin N))) =
      ∑ σ : Equiv.Perm (Fin N), pauliWord (w ∘ σ) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun σ => pauliWord (w ∘ σ))
  rw [hinv_sum]
  -- Partition `S_N` by `σ ↦ w ∘ σ` over `countFiber c`:
  have hfib_sum : ∑ σ : Equiv.Perm (Fin N), pauliWord (w ∘ σ) =
      ∑ u ∈ countFiber c,
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = u)).card : ℂ) • pauliWord u := by
    have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), w ∘ σ ∈ countFiber c := by
      intro σ _
      simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact wordCounts_comp_perm w σ
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = u), pauliWord (w ∘ σ) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = u), pauliWord u :=
      Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hfib_sum]
  have hstab_eq : ∀ u ∈ countFiber c,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = u)).card =
        ∏ a : Fin 4, Nat.factorial (c.1 a) := by
    intro u hu
    have hpart := card_countFiber_mul_factorials c
    simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_wordCounts_eq hu.symm
    have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = u)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => w ∘ τ = w)).card := by
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext k
        have h1 : w (σ (σ₀⁻¹ k)) = u (σ₀⁻¹ k) := congrFun hσ (σ₀⁻¹ k)
        have h2 : w (σ₀ (σ₀⁻¹ k)) = u (σ₀⁻¹ k) := congrFun hσ₀ (σ₀⁻¹ k)
        simp only [Function.comp_apply, Equiv.Perm.mul_apply]
        rw [h1, ← h2]
        simp
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext k
        have h1 : w (τ (σ₀ k)) = w (σ₀ k) := congrFun hτ (σ₀ k)
        have h2 : w (σ₀ k) = u k := congrFun hσ₀ k
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, h1, h2]
    have hall_eq : ∑ v ∈ countFiber c,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = v)).card = Nat.factorial N := by
      have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), w ∘ σ ∈ countFiber c := fun σ _ => by
        simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact wordCounts_comp_perm w σ
      have hs := Finset.card_eq_sum_card_fiberwise hmap
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hs
      exact hs.symm
    have hconst : ∀ v ∈ countFiber c,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => w ∘ σ = v)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => w ∘ τ = w)).card := by
      intro v hv
      simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨σ₁, hσ₁⟩ := exists_perm_of_wordCounts_eq hv.symm
      refine Finset.card_bij (fun σ _ => σ * σ₁⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext k
        have h1 : w (σ (σ₁⁻¹ k)) = v (σ₁⁻¹ k) := congrFun hσ (σ₁⁻¹ k)
        have h2 : w (σ₁ (σ₁⁻¹ k)) = v (σ₁⁻¹ k) := congrFun hσ₁ (σ₁⁻¹ k)
        simp only [Function.comp_apply, Equiv.Perm.mul_apply]
        rw [h1, ← h2]
        simp
      · intro σ₁' _ σ₂' _ h; exact mul_right_cancel h
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ * σ₁, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext k
        have h1 : w (τ (σ₁ k)) = w (σ₁ k) := congrFun hτ (σ₁ k)
        have h2 : w (σ₁ k) = v k := congrFun hσ₁ k
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hall_eq
    have hpos : 0 < (countFiber c).card := card_countFiber_pos c
    have heq_stab : (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => w ∘ τ = w)).card =
        ∏ a : Fin 4, Nat.factorial (c.1 a) :=
      Nat.eq_of_mul_eq_mul_right hpos (hall_eq.trans hpart.symm)
    exact hbij.trans heq_stab
  rw [Finset.sum_congr rfl (fun u hu => by rw [hstab_eq u hu]), ← Finset.smul_sum, smul_smul]
  congr 1
  have hmul : ((∏ a : Fin 4, Nat.factorial (c.1 a) : ℕ) : ℂ) * ((countFiber c).card : ℂ) =
      (Nat.factorial N : ℂ) := by exact_mod_cast card_countFiber_mul_factorials c
  have hcard_ne : ((countFiber c).card : ℂ) ≠ 0 := by exact_mod_cast (card_countFiber_pos c).ne'
  change (Nat.factorial N : ℂ)⁻¹ * ((∏ a : Fin 4, Nat.factorial (c.1 a) : ℕ) : ℂ) =
    ((countFiber c).card : ℂ)⁻¹
  rw [← hmul]
  field_simp [hcard_ne]

/-- Single-qubit Bloch observable `A(a) = a_x X + a_y Y + a_z Z`. -/
def blochOp (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a 0 : ℂ) • pauli1 1 + (a 1 : ℂ) • pauli1 2 + (a 2 : ℂ) • pauli1 3

/-- Same-basis `d`-body product observable `(A^{⊗ d} ⊗ I^{⊗ (N - d)})` placed on the first `d` sites. -/
def sameBasisProdOp (N d : ℕ) (a : Fin 3 → ℝ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  tensorOp (fun k : Fin N => if k.val < d then blochOp a else pauli1 0)

/-- Symmetrized `d`-body same-basis observable `(A^{⊗ d} ⊗ I^{⊗ (N - d)})_PI` (Eq. 3). -/
noncomputable def sameBasisSymOp (N d : ℕ) (a : Fin 3 → ℝ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  symmetrizePI N (sameBasisProdOp N d a)

/-- Helper: map a 3-label multiplicity tuple `(k, l, m)` with `k + l + m = d ≤ N` into
`CountTuple4 N` with `c 0 = N - d, c 1 = k, c 2 = l, c 3 = m`. -/
def liftCount3 {N d : ℕ} (hd : d ≤ N) (t : FullBodyIndex d) :
    CountTuple4 N :=
  ⟨fun | 0 => N - d | 1 => t.1 0 | 2 => t.1 1 | 3 => t.1 2, by
    have h := t.2
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at h ⊢
    omega⟩

lemma card_countTuple3 (d : ℕ) :
    Fintype.card (FullBodyIndex d) = (d + 2).choose 2 := by
  rw [← Fintype.card_congr (sym3EquivFullBodyIndex d)]
  exact card_pauli_multiplicities d

lemma card_countTuple4 (N : ℕ) :
    Fintype.card (CountTuple4 N) = (N + 3).choose 3 := by
  rw [← Fintype.card_congr (sym4EquivCountTuple4 N), Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show 4 + N - 1 = N + 3 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Exact closed form of Eq. (2): `(N + 2).choose 2 = (N² + 3N + 2) / 2`. -/
theorem setting_count_formula_eq2 (N : ℕ) :
    2 * (N + 2).choose 2 = N ^ 2 + 3 * N + 2 := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ (N + 2) * (N + 1) := Nat.even_mul_pred_self (N + 2) |>.two_dvd
  have hmul : 2 * ((N + 2) * (N + 1) / 2) = (N + 2) * (N + 1) := Nat.mul_div_cancel' heven
  have h1 : N + 2 - 1 = N + 1 := by omega
  rw [h1, hmul]
  ring

/-- **Basis Orthogonality, Eq. (S19), Dimension Formulae, and Eq. (S20) (pp. 2, 4, 6–7)**:
1. Pairwise Hilbert–Schmidt orthogonality of symmetrized Pauli operators `symPauliOp N c`:
   `Tr(B_c B_{c'}) = δ_{c,c'} * 2^N / |countFiber c|`;
2. **Eq. (S19)**: Every PI operator `O` admits a unique expansion `O = ∑_c α_c B_c` with
   `α_c = (|countFiber c| / 2^N) Tr(B_c O)`;
3. Sector dimension `D_{N-n} = (N - n + 2).choose 2` (`Eq. 2`), total PI dimension
   `(N + 3).choose 3` (giving `34` nontrivial symmetric correlations for `N = 4`, p. 4);
4. **Eq. (S20)**: For any single-qubit direction `a = (a_x, a_y, a_z)` and `d = N - n ≤ N`,
   `(A^{⊗ d} ⊗ I^{⊗ (N - d)})_PI = ∑_{k+l+m=d} a_x^k a_y^l a_z^m (d! / (k! l! m!)) B_{k,l,m,N-d}`. -/
theorem symPauliOp_basis_and_eqS19_S20 (N : ℕ) :
    (∀ c c' : CountTuple4 N,
      (symPauliOp N c * symPauliOp N c').trace =
        if c = c' then (2 : ℂ) ^ N / ((countFiber c).card : ℂ) else 0) ∧
    (∀ O : Matrix (QubitBasis N) (QubitBasis N) ℂ,
      (∀ τ : Equiv.Perm (Fin N), permMatrix N τ * O * (permMatrix N τ)ᴴ = O) →
      O = ∑ c : CountTuple4 N,
        (((countFiber c).card : ℂ) / (2 : ℂ) ^ N * (symPauliOp N c * O).trace) •
          symPauliOp N c) ∧
    (Fintype.card (CountTuple4 N) = (N + 3).choose 3 ∧
      (∀ d : ℕ, Fintype.card { c : Fin 3 → ℕ // ∑ a : Fin 3, c a = d } = (d + 2).choose 2) ∧
      Fintype.card (CountTuple4 4) - 1 = 34) ∧
    (∀ (d : ℕ) (hd : d ≤ N) (a : Fin 3 → ℝ),
      sameBasisSymOp N d a =
        ∑ t : { c : Fin 3 → ℕ // ∑ b : Fin 3, c b = d },
          (((a 0) ^ (t.1 0) * (a 1) ^ (t.1 1) * (a 2) ^ (t.1 2) *
            ((Nat.factorial d : ℝ) /
              ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℝ)) : ℝ) : ℂ) •
            symPauliOp N (liftCount3 hd t)) := by
  refine ⟨?_, ?_, ⟨card_countTuple4 N, card_countTuple3, by rw [card_countTuple4]; rfl⟩, ?_⟩
  · intro c c'
    unfold symPauliOp
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.sum_mul, Matrix.trace_sum]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, (pauliWord_orthonormal _ _ 1).2.2.1]
    by_cases hcc' : c = c'
    · subst hcc'
      simp only [↓reduceIte]
      have hrow : ∀ u ∈ countFiber c,
          ∑ v ∈ countFiber c, (if u = v then (2 : ℂ) ^ N else 0) = (2 : ℂ) ^ N := fun u hu => by
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro h; exact absurd hu h
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcne : ((countFiber c).card : ℂ) ≠ 0 := by exact_mod_cast (card_countFiber_pos c).ne'
      field_simp [hcne]
    · simp only [hcc', ↓reduceIte]
      have hzero : ∀ u ∈ countFiber c,
          ∑ v ∈ countFiber c', (if u = v then (2 : ℂ) ^ N else 0) = 0 := fun u hu => by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hne : u ≠ v := by
          intro heq; subst heq
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          exact hcc' (hu'.symm.trans hv')
        simp [hne]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, smul_zero, smul_zero]
  · intro O hO
    have hexp := pauliWord_expansion O
    -- Partition `∑ w, Tr(P_w O) P_w` by `wordCounts w`:
    have hmap : ∀ w ∈ (Finset.univ : Finset (Fin N → Fin 4)), wordCounts w ∈ (Finset.univ : Finset (CountTuple4 N)) :=
      fun _ _ => Finset.mem_univ _
    have hconst : ∀ (c : CountTuple4 N) (w : Fin N → Fin 4), w ∈ countFiber c →
        (pauliWord w * O).trace = (symPauliOp N c * O).trace := by
      intro c w hw
      have hwc : wordCounts w = c := (Finset.mem_filter.mp hw).2
      have hpi_tr : (pauliWord w * O).trace = (symmetrizePI N (pauliWord w) * O).trace := by
        unfold symmetrizePI
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
        have ht : ∀ σ : Equiv.Perm (Fin N),
            (permMatrix N σ * pauliWord w * (permMatrix N σ)ᴴ * O).trace = (pauliWord w * O).trace := by
          intro σ
          calc (permMatrix N σ * pauliWord w * (permMatrix N σ)ᴴ * O).trace
              = (pauliWord w * ((permMatrix N σ)ᴴ * O * permMatrix N σ)).trace := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (permMatrix N σ)]
                simp only [Matrix.mul_assoc]
            _ = (pauliWord w * O).trace := by
                have hinv : (permMatrix N σ)ᴴ * O * permMatrix N σ = O := by
                  simpa [permMatrix_conjTranspose] using hO σ⁻¹
                rw [hinv]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
          Fintype.card_fin, smul_eq_mul]
        have hfac : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
        field_simp [hfac]
      rw [hpi_tr, symmetrizePI_pauliWord, hwc]
    conv_lhs => rw [hexp]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ((2 : ℂ) ^ N)⁻¹ • ∑ w ∈ countFiber c, (pauliWord w * O).trace • pauliWord w = _
    rw [Finset.sum_congr rfl (fun w hw => by rw [hconst c w hw]), ← Finset.smul_sum]
    unfold symPauliOp
    rw [smul_smul, smul_smul]
    congr 1
    have hcard_ne : ((countFiber c).card : ℂ) ≠ 0 := by exact_mod_cast (card_countFiber_pos c).ne'
    have h2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have heq_coef : ((2 : ℂ) ^ N)⁻¹ * (symPauliOp N c * O).trace =
        (((countFiber c).card : ℂ) / (2 : ℂ) ^ N * (symPauliOp N c * O).trace) *
          ((countFiber c).card : ℂ)⁻¹ := by
      field_simp [hcard_ne, h2]
    exact heq_coef
  · intro d hd a
    -- Expand `sameBasisProdOp N d a` into a linear combination of `pauliWord`s supported on `< d`:
    let extWord : (Fin d → Fin 3) → (Fin N → Fin 4) := fun u k =>
      if hk : k.val < d then (u ⟨k.val, hk⟩).succ else 0
    have hprod_exp : sameBasisProdOp N d a =
        ∑ u : Fin d → Fin 3, (∏ i : Fin d, (a (u i) : ℂ)) • pauliWord (extWord u) := by
      ext x y
      simp only [sameBasisProdOp, tensorOp, pauliWord, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      -- Split `∏ k : Fin N` into `k.val < d` and `d ≤ k.val`:
      let Slt : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < d)
      let Sge : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => ¬ k.val < d)
      have hsplit : ∀ f : Fin N → ℂ, ∏ k : Fin N, f k = (∏ k ∈ Slt, f k) * ∏ k ∈ Sge, f k :=
        fun f => (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => k.val < d) f).symm
      rw [hsplit]
      have hlt_eq : ∏ k ∈ Slt, (if k.val < d then blochOp a else pauli1 0) (x k) (y k) =
          ∏ i : Fin d, blochOp a (x ⟨i.val, lt_of_lt_of_le i.isLt hd⟩)
            (y ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) := by
        refine (Finset.prod_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
          ?_ ?_ ?_ ?_).symm
        · intro i _; simp [Slt, i.isLt]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
        · intro k hk
          have hkd : k.val < d := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.val, hkd⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp [i.isLt]
      have hge_eq : ∏ k ∈ Sge, (if k.val < d then blochOp a else pauli1 0) (x k) (y k) =
          ∏ k ∈ Sge, pauli1 0 (x k) (y k) :=
        Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [hlt_eq, hge_eq]
      have hbloch_sum : ∀ i : Fin d,
          blochOp a (x ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) (y ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) =
            ∑ b : Fin 3, (a b : ℂ) *
              pauli1 b.succ (x ⟨i.val, lt_of_lt_of_le i.isLt hd⟩)
                (y ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) := fun i => by
        simp [blochOp, Fin.sum_univ_three]
      simp_rw [hbloch_sum, Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
      congr 1
      rw [hsplit (fun k => pauli1 (extWord u k) (x k) (y k))]
      congr 1
      · refine Finset.prod_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
          ?_ ?_ ?_ ?_
        · intro i _; simp [Slt, i.isLt]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
        · intro k hk
          have hkd : k.val < d := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.val, hkd⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp [extWord, i.isLt]
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hnot : ¬ k.val < d := (Finset.mem_filter.mp hk).2
        simp [extWord, hnot]
    -- Apply `symmetrizePI N` linearly and group `u : Fin d → Fin 3` by its 3-label counts `t`:
    unfold sameBasisSymOp
    rw [hprod_exp]
    have hsym_lin : symmetrizePI N (∑ u : Fin d → Fin 3, (∏ i : Fin d, (a (u i) : ℂ)) • pauliWord (extWord u)) =
        ∑ u : Fin d → Fin 3, (∏ i : Fin d, (a (u i) : ℂ)) • symmetrizePI N (pauliWord (extWord u)) := by
      unfold symmetrizePI
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.smul_sum, smul_comm]
    rw [hsym_lin]
    simp_rw [symmetrizePI_pauliWord]
    let counts3 : (Fin d → Fin 3) → { c : Fin 3 → ℕ // ∑ b : Fin 3, c b = d } := fun u =>
      ⟨fun b => (Finset.univ.filter (fun i : Fin d => u i = b)).card, by
        have h := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
        simpa [Finset.card_univ] using h.symm⟩
    have hwc_eq : ∀ u : Fin d → Fin 3, wordCounts (extWord u) = liftCount3 hd (counts3 u) := by
      intro u
      ext b
      fin_cases b
      · -- `b = 0` (`I` count equals `N - d`):
        change (Finset.univ.filter (fun k : Fin N => extWord u k = 0)).card = N - d
        have hfilt : Finset.univ.filter (fun k : Fin N => extWord u k = 0) =
            Finset.univ.filter (fun k : Fin N => ¬ k.val < d) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, extWord]
          split_ifs with hk
          · simp [Fin.succ_ne_zero, hk]
          · simp [hk]
        rw [hfilt]
        have hlt_card : (Finset.univ.filter (fun k : Fin N => k.val < d)).card = d := by
          have h1 : (Finset.univ : Finset (Fin d)).card =
              (Finset.univ.filter (fun k : Fin N => k.val < d)).card := by
            refine Finset.card_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
              ?_ ?_ ?_
            · intro i _; simp [i.isLt]
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
            · intro k hk
              have hkd : k.val < d := (Finset.mem_filter.mp hk).2
              exact ⟨⟨k.val, hkd⟩, Finset.mem_univ _, Fin.ext rfl⟩
          rw [← h1, Finset.card_univ, Fintype.card_fin]
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin N))) (p := fun k : Fin N => k.val < d)
        rw [hlt_card, Finset.card_univ, Fintype.card_fin] at htot
        omega
      · -- `b = 1` (`X`):
        change (Finset.univ.filter (fun k : Fin N => extWord u k = 1)).card =
          (Finset.univ.filter (fun i : Fin d => u i = 0)).card
        refine (Finset.card_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
          ?_ ?_ ?_).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp [extWord, i.isLt, hi]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, extWord] at hk
          split_ifs at hk with hkd
          · refine ⟨⟨k.val, hkd⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.succ_injective _ hk
          · exact absurd hk (by decide)
      · -- `b = 2` (`Y`):
        change (Finset.univ.filter (fun k : Fin N => extWord u k = 2)).card =
          (Finset.univ.filter (fun i : Fin d => u i = 1)).card
        refine (Finset.card_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
          ?_ ?_ ?_).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp [extWord, i.isLt, hi]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, extWord] at hk
          split_ifs at hk with hkd
          · refine ⟨⟨k.val, hkd⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.succ_injective _ hk
          · exact absurd hk (by decide)
      · -- `b = 3` (`Z`):
        change (Finset.univ.filter (fun k : Fin N => extWord u k = 3)).card =
          (Finset.univ.filter (fun i : Fin d => u i = 2)).card
        refine (Finset.card_bij (fun (i : Fin d) _ => (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin N))
          ?_ ?_ ?_).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp [extWord, i.isLt, hi]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, extWord] at hk
          split_ifs at hk with hkd
          · refine ⟨⟨k.val, hkd⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.succ_injective _ hk
          · exact absurd hk (by decide)
    -- Group `∑ u` by `counts3 u`:
    rw [← Finset.sum_fiberwise_of_maps_to (g := counts3)
      (t := (Finset.univ : Finset (FullBodyIndex d)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod_val : ∀ u ∈ Finset.univ.filter (fun u => counts3 u = t),
        ∏ i : Fin d, (a (u i) : ℂ) =
          (((a 0) ^ (t.1 0) * (a 1) ^ (t.1 1) * (a 2) ^ (t.1 2) : ℝ) : ℂ) := by
      intro u hu
      have hut : counts3 u = t := (Finset.mem_filter.mp hu).2
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin 3))) (g := u) (fun _ _ => Finset.mem_univ _)
        (fun i => (a (u i) : ℂ))
      rw [← hfib]
      have hconst_b : ∀ b : Fin 3,
          ∏ i ∈ Finset.univ.filter (fun i : Fin d => u i = b), (a (u i) : ℂ) =
            (a b : ℂ) ^ (t.1 b) := by
        intro b
        have hb : (Finset.univ.filter (fun i : Fin d => u i = b)).card = t.1 b := by
          simpa [counts3] using congrArg (fun x : { c : Fin 3 → ℕ // ∑ b : Fin 3, c b = d } => x.1 b) hut
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => u i = b), (a (u i) : ℂ)
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => u i = b), (a b : ℂ) :=
              Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = (a b : ℂ) ^ (t.1 b) := by rw [Finset.prod_const, hb]
      simp_rw [hconst_b, Fin.prod_univ_three]
      push_cast; ring
    have hterm_eq : ∀ u ∈ Finset.univ.filter (fun u => counts3 u = t),
        (∏ i : Fin d, (a (u i) : ℂ)) • symPauliOp N (wordCounts (extWord u)) =
          (((a 0) ^ (t.1 0) * (a 1) ^ (t.1 1) * (a 2) ^ (t.1 2) : ℝ) : ℂ) •
            symPauliOp N (liftCount3 hd t) := by
      intro u hu
      rw [hprod_val u hu, hwc_eq u, (Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    -- Fiber size `|{u : Fin d → Fin 3 | counts3 u = t}| = d! / (t0! t1! t2!)` via `card_countFiber_mul_factorials` at `N = d`:
    let t4 : CountTuple4 d := liftCount3 le_rfl t
    have hfib_card_eq : (Finset.univ.filter (fun u : Fin d → Fin 3 => counts3 u = t)).card =
        (countFiber t4).card := by
      refine Finset.card_bij (fun (u : Fin d → Fin 3) _ => fun i : Fin d => (u i).succ) ?_ ?_ ?_
      · intro u hu
        simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        ext b
        fin_cases b
        · simp [wordCounts, t4, liftCount3, Fin.succ_ne_zero]
        · have hb := congrArg (fun x : FullBodyIndex d => x.1 0) hu
          change (Finset.univ.filter (fun i : Fin d => (u i).succ = (0 : Fin 3).succ)).card = t.1 0
          simp only [Fin.succ_inj]; exact hb
        · have hb := congrArg (fun x : FullBodyIndex d => x.1 1) hu
          change (Finset.univ.filter (fun i : Fin d => (u i).succ = (1 : Fin 3).succ)).card = t.1 1
          simp only [Fin.succ_inj]; exact hb
        · have hb := congrArg (fun x : FullBodyIndex d => x.1 2) hu
          change (Finset.univ.filter (fun i : Fin d => (u i).succ = (2 : Fin 3).succ)).card = t.1 2
          simp only [Fin.succ_inj]; exact hb
      · intro u₁ _ u₂ _ h; funext i; exact Fin.succ_injective _ (congrFun h i)
      · intro w hw
        simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hno0 : ∀ i : Fin d, w i ≠ 0 := by
          intro i hi
          have h0 := congrArg (fun x : CountTuple4 d => x.1 0) hw
          simp only [wordCounts, t4, liftCount3, Nat.sub_self] at h0
          have hmem : i ∈ Finset.univ.filter (fun k : Fin d => w k = 0) := by simp [hi]
          exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
        refine ⟨fun i => (w i).pred (hno0 i), ?_, funext fun i => Fin.succ_pred (w i) (hno0 i)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext b
        have hb := congrArg (fun x : CountTuple4 d => x.1 b.succ) hw
        have hfilt : Finset.univ.filter (fun i : Fin d => (w i).pred (hno0 i) = b) =
            Finset.univ.filter (fun i : Fin d => w i = b.succ) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← h, Fin.succ_pred]
          · intro h; exact Fin.succ_injective _ (by rw [Fin.succ_pred, h])
        simp only [counts3, hfilt]
        fin_cases b <;> simpa [wordCounts, t4, liftCount3] using hb
    have hmult := card_countFiber_mul_factorials t4
    have hprod4 : ∏ b : Fin 4, Nat.factorial (t4.1 b) =
        Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) := by
      simp [t4, liftCount3, Fin.prod_univ_four, mul_assoc]
    rw [hprod4, ← hfib_card_eq] at hmult
    congr 1
    have hden_ne : ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _))
    have hmultC : (Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) *
        (Nat.factorial (t.1 2) : ℂ) *
        ((Finset.univ.filter (fun u : Fin d → Fin 3 => counts3 u = t)).card : ℂ) = (Nat.factorial d : ℂ) := by
      exact_mod_cast hmult
    push_cast
    have hden_ne' : (Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) *
        (Nat.factorial (t.1 2) : ℂ) ≠ 0 := by simpa using hden_ne
    field_simp [hden_ne']
    rw [← hmultC]
    ring

/-! ## Section 3: Observation 1 — Necessity, SM p. 5 Same-Basis Necessity & Constructive Sufficiency -/

/-- Helper: Vandermonde polynomial-vanishing on `{0, 1, …, d}` over `ℝ`. -/
private lemma real_poly_zero_of_nat_eval_zero {d : ℕ} (c : Fin (d + 1) → ℝ)
    (h : ∀ p : Fin (d + 1), ∑ i : Fin (d + 1), c i * (p.val : ℝ) ^ i.val = 0) :
    ∀ i : Fin (d + 1), c i = 0 := by
  let x : Fin (d + 1) → ℝ := fun p => (p.val : ℝ)
  have hx_inj : Function.Injective x := fun p q hpq =>
    Fin.ext (Nat.cast_injective hpq)
  have hdet : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj
  have hVmul : Matrix.vandermonde x *ᵥ c = 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, x]
    simpa [mul_comm] using h p
  have hunit : IsUnit (Matrix.vandermonde x).det := isUnit_iff_ne_zero.mpr hdet
  have hinv := congrArg (fun v => (Matrix.vandermonde x)⁻¹ *ᵥ v) hVmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  intro i
  exact congrFun hinv i

/-- Triangular-grid uniqueness lemma: if a real polynomial `∑_{i+j ≤ d} c(i, j) x^i y^j`
vanishes on the shifted integer triangle `{(p, q₀ + q) : p + q ≤ d}` (for any `q₀ : ℝ`),
then every coefficient `c(i, j) = 0` (`i + j ≤ d`). -/
private lemma triangular_grid_poly_zero :
    ∀ (d : ℕ) (q₀ : ℝ) (c : ℕ → ℕ → ℝ),
      (∀ p q : ℕ, p + q ≤ d →
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
          c i j * (p : ℝ) ^ i * (q₀ + (q : ℝ)) ^ j = 0) →
      ∀ i j : ℕ, i + j ≤ d → c i j = 0 := by
  intro d
  induction d with
  | zero =>
    intro q₀ c h i j hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    have h0 := h 0 0 (by omega)
    simpa using h0
  | succ d ih =>
    intro q₀ c h
    -- Re-expand `(q₀ + q)^j = ∑_{r ≤ j} (j choose r) q₀^{j-r} q^r` to get coefficients `g i r`:
    let g : ℕ → ℕ → ℝ := fun i r =>
      ∑ j ∈ Finset.Ico r (d + 2 - i),
        c i j * ((j.choose r : ℕ) : ℝ) * q₀ ^ (j - r)
    have hreexp : ∀ p q : ℕ, p + q ≤ d + 1 →
        ∑ i ∈ Finset.range (d + 2), ∑ r ∈ Finset.range (d + 2 - i),
          g i r * (p : ℝ) ^ i * (q : ℝ) ^ r = 0 := by
      intro p q hpq
      have heq : ∑ i ∈ Finset.range (d + 2), ∑ r ∈ Finset.range (d + 2 - i),
          g i r * (p : ℝ) ^ i * (q : ℝ) ^ r =
          ∑ i ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (d + 2 - i),
            c i j * (p : ℝ) ^ i * (q₀ + (q : ℝ)) ^ j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        -- Expand `(q₀ + q)^j` on RHS using binomial theorem `add_pow`:
        have hterm : ∀ j ∈ Finset.range (d + 2 - i),
            c i j * (p : ℝ) ^ i * (q₀ + (q : ℝ)) ^ j =
              ∑ r ∈ Finset.range (d + 2 - i),
                (if r ≤ j then c i j * ((j.choose r : ℕ) : ℝ) * q₀ ^ (j - r) * (p : ℝ) ^ i * (q : ℝ) ^ r else 0) := by
          intro j hj
          have hj_lt : j < d + 2 - i := Finset.mem_range.mp hj
          rw [add_comm q₀ (q : ℝ), add_pow, Finset.mul_sum]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (d + 2 - i)).filter (fun r => r ≤ j) = Finset.range (j + 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [g]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
        have hico : (Finset.range (d + 2 - i)).filter (fun j => r ≤ j) = Finset.Ico r (d + 2 - i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hico]
      rw [heq]
      exact h p q hpq
    -- Step 1: Set `q = 0` to deduce `g i 0 = 0` for all `i ≤ d + 1` via 1D Vandermonde:
    have hg0 : ∀ i : Fin (d + 2), g i.val 0 = 0 := by
      refine real_poly_zero_of_nat_eval_zero (fun i : Fin (d + 2) => g i.val 0) ?_
      intro p
      have hp0 := hreexp p.val 0 (by omega)
      rw [Fin.sum_univ_eq_sum_range (fun i => g i 0 * (p.val : ℝ) ^ i)]
      rw [← hp0]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_pos : 0 < d + 2 - i := by have := Finset.mem_range.mp hi; omega
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have : ((0 : ℕ) : ℝ) ^ r = 0 := by simp [zero_pow hr0]
        rw [this, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr hi_pos) h0
    -- Step 2: Factor out `q = q' + 1 > 0` for `p + q' ≤ d` and apply IH at `q₀' = 1`:
    let g' : ℕ → ℕ → ℝ := fun i r => g i (r + 1)
    have hg'_zero : ∀ i r : ℕ, i + r ≤ d → g' i r = 0 := by
      refine ih 1 g' ?_
      intro p q' hpq'
      have hval := hreexp p (q' + 1) (by omega)
      have hpos : (0 : ℝ) < (1 + (q' : ℝ)) := by positivity
      have hmul : (1 + (q' : ℝ)) * (∑ i ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1 - i),
          g' i r * (p : ℝ) ^ i * (1 + (q' : ℝ)) ^ r) = 0 := by
        rw [← hval, Finset.mul_sum]
        rw [Finset.sum_range_succ (fun i => ∑ r ∈ Finset.range (d + 2 - i),
          g i r * (p : ℝ) ^ i * ((q' + 1 : ℕ) : ℝ) ^ r) (d + 1)]
        have hlast : ∑ r ∈ Finset.range (d + 2 - (d + 1)),
            g (d + 1) r * (p : ℝ) ^ (d + 1) * ((q' + 1 : ℕ) : ℝ) ^ r = 0 := by
          rw [show d + 2 - (d + 1) = 1 by omega, Finset.sum_range_one]
          have h0 := hg0 ⟨d + 1, by omega⟩
          simp [h0]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        rw [show d + 2 - i = (d + 1 - i) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
        have hi0 := hg0 ⟨i, by omega⟩
        simp only [hi0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [g']
        have hcast : ((q' + 1 : ℕ) : ℝ) = 1 + (q' : ℝ) := by push_cast; ring
        rw [hcast, pow_succ]
        ring
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)
    have hg_all : ∀ i r : ℕ, i + r ≤ d + 1 → g i r = 0 := by
      intro i r hir
      cases r with
      | zero => exact hg0 ⟨i, by omega⟩
      | succ r' => exact hg'_zero i r' (by omega)
    -- Step 3: Recover `c i j = 0` for all `i + j ≤ d + 1` by downward induction on `j`:
    intro i j hij
    have hdown : ∀ m : ℕ, m ≤ d + 1 - i → c i (d + 1 - i - m) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro hm
        let r := d + 1 - i - m
        have hgr : g i r = 0 := hg_all i r (by omega)
        dsimp only [g] at hgr
        have hsplit : ∑ k ∈ Finset.Ico r (d + 2 - i),
            c i k * ((k.choose r : ℕ) : ℝ) * q₀ ^ (k - r) =
            c i r * ((r.choose r : ℕ) : ℝ) * q₀ ^ (r - r) := by
          rw [Finset.sum_eq_single r]
          · intro k hk hkr
            have hk_gt : r < k := lt_of_le_of_ne (Finset.mem_Ico.mp hk).1 (Ne.symm hkr)
            have hk_le : k ≤ d + 1 - i := by have := (Finset.mem_Ico.mp hk).2; omega
            have hck : c i k = 0 := by
              have hlt : d + 1 - i - k < m := by omega
              have heq : d + 1 - i - (d + 1 - i - k) = k := by omega
              simpa [heq] using ihm (d + 1 - i - k) hlt (by omega)
            rw [hck, zero_mul, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hmem
        rw [hsplit] at hgr
        simpa [Nat.choose_self] using hgr
    have hm : d + 1 - i - j ≤ d + 1 - i := by omega
    have heq : d + 1 - i - (d + 1 - i - j) = j := by omega
    simpa [heq] using hdown (d + 1 - i - j) hm

/-- **Observation 1 — Necessity and SM p. 5 Same-Basis Requirement (pp. 1–2 & SM p. 5)**:
1. **Setting lower bound (`D_N = (N + 2).choose 2`)**: Given ANY `M < (N + 2).choose 2`
   Hermitian measurement observables `O_1, …, O_M` (local or nonlocal), there exists a nonzero
   traceless Hermitian full-body PI operator `Δ ≠ 0` in the `n = 0` symmetric sector `V_0`
   orthogonal to every `O_j` (and hence two distinct PI density matrices `ρ₁ ≠ ρ₂` with identical
   expectations `Tr(O_j ρ₁) = Tr(O_j ρ₂)` for all `j`);
2. **SM p. 5 Same-Basis Necessity**: If `D_N = (N + 2).choose 2` product observables
   `M_j = ⊗_{k=1}^N (a_{j,k} · σ)` (`‖a_{j,k}‖ = 1`) have `V_0 ⊆ span_ℂ {M_1, …, M_{D_N}}`
   (the necessary condition to reconstruct all full `N`-body PI correlations linearly for arbitrary
   unknown states `ρ`), then EVERY `M_j` is permutationally invariant, and for every setting `j`
   and every pair of qubits `k₁, k₂`, `a_{j,k₁} = a_{j,k₂}` or `a_{j,k₁} = -a_{j,k₂}` (the same
   local basis must be measured on all qubits). -/
theorem observation1_necessity_and_same_basis_sm (N : ℕ) (hN : 1 ≤ N) :
    (∀ (M : ℕ), M < (N + 2).choose 2 →
      ∀ (obs : Fin M → Matrix (QubitBasis N) (QubitBasis N) ℂ),
      (∀ j : Fin M, (obs j)ᴴ = obs j) →
      ∃ (Δ : Matrix (QubitBasis N) (QubitBasis N) ℂ),
        Δ ≠ 0 ∧ Δᴴ = Δ ∧ Δ.trace = 0 ∧
        (∀ τ : Equiv.Perm (Fin N), permMatrix N τ * Δ * (permMatrix N τ)ᴴ = Δ) ∧
        (∀ j : Fin M, (obs j * Δ).trace = 0) ∧
        (∃ (ρ₁ ρ₂ : Matrix (QubitBasis N) (QubitBasis N) ℂ),
          ρ₁.PosSemidef ∧ ρ₁.trace = 1 ∧ ρ₂.PosSemidef ∧ ρ₂.trace = 1 ∧
          symmetrizePI N ρ₁ = ρ₁ ∧ symmetrizePI N ρ₂ = ρ₂ ∧ ρ₁ ≠ ρ₂ ∧
          ∀ j : Fin M, (obs j * ρ₁).trace = (obs j * ρ₂).trace)) ∧
    (∀ (dirs : Fin ((N + 2).choose 2) → Fin N → Fin 3 → ℝ),
      (∀ j k, (dirs j k 0) ^ 2 + (dirs j k 1) ^ 2 + (dirs j k 2) ^ 2 = 1) →
      (∀ t : FullBodyIndex N, ∃ coeff : Fin ((N + 2).choose 2) → ℂ,
        symPauliOp N (liftCount3 le_rfl t) =
          ∑ j, coeff j • tensorOp (fun k => blochOp (dirs j k))) →
      ∀ (j : Fin ((N + 2).choose 2)) (k₁ k₂ : Fin N),
        dirs j k₁ = dirs j k₂ ∨ dirs j k₁ = fun b => -(dirs j k₂ b)) := by
  have hbasis := symPauliOp_basis_and_eqS19_S20 N
  have hD_card : Fintype.card (FullBodyIndex N) = (N + 2).choose 2 := card_countTuple3 N
  have hB_herm : ∀ c : CountTuple4 N, (symPauliOp N c)ᴴ = symPauliOp N c := by
    intro c
    unfold symPauliOp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstar : star (((countFiber c).card : ℂ)⁻¹) = ((countFiber c).card : ℂ)⁻¹ := by simp
    rw [hstar]
    congr 1
    refine Finset.sum_congr rfl fun w _ => (pauliWord_orthonormal w w 1).1
  have hB_pi : ∀ (c : CountTuple4 N) (τ : Equiv.Perm (Fin N)),
      permMatrix N τ * symPauliOp N c * (permMatrix N τ)ᴴ = symPauliOp N c := by
    intro c τ
    obtain ⟨w, hw⟩ := exists_word_of_countTuple c
    have hsym := symmetrizePI_pauliWord w
    rw [hw] at hsym
    rw [← hsym]
    exact permMatrix_conj_symmetrizePI N (pauliWord w) τ
  have hB_full_tr0 : ∀ t : FullBodyIndex N, (symPauliOp N (liftCount3 le_rfl t)).trace = 0 := by
    intro t
    have htr1 : (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ) = pauliWord (fun _ => 0) := by
      have hp0 : pauli1 0 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
      ext x y
      simp only [pauliWord, tensorOp, hp0, Matrix.of_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin N, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
    have hpi1 : symPauliOp N (wordCounts (fun _ : Fin N => (0 : Fin 4))) = 1 := by
      rw [← symmetrizePI_pauliWord, ← htr1]
      unfold symmetrizePI
      have hterm : ∀ σ : Equiv.Perm (Fin N),
          permMatrix N σ * (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ) * (permMatrix N σ)ᴴ = 1 :=
        fun σ => by rw [Matrix.mul_one, permMatrix_mul_conjTranspose]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        Fintype.card_perm, Fintype.card_fin]
      have hfac : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
    have hne : liftCount3 le_rfl t ≠ wordCounts (fun _ : Fin N => (0 : Fin 4)) := by
      intro heq
      have h0 := congrArg (fun x : CountTuple4 N => x.1 0) heq
      simp only [liftCount3, Nat.sub_self, wordCounts, Finset.filter_true,
        Finset.card_univ, Fintype.card_fin] at h0
      omega
    have horth := hbasis.1 (liftCount3 le_rfl t) (wordCounts (fun _ : Fin N => (0 : Fin 4)))
    simp only [hpi1, Matrix.mul_one, hne, ↓reduceIte] at horth
    exact horth
  constructor
  · -- Part 1: Setting lower bound `< D_N` via real linear map kernel dimension:
    intro M hM obs hobs
    let eD : FullBodyIndex N ≃ Fin ((N + 2).choose 2) := Fintype.equivOfCardEq (by simpa using hD_card)
    let A : Matrix (Fin M) (Fin ((N + 2).choose 2)) ℝ := Matrix.of fun j i =>
      (obs j * symPauliOp N (liftCount3 le_rfl (eD.symm i))).trace.re
    have htr_real : ∀ (j : Fin M) (c : CountTuple4 N),
        (obs j * symPauliOp N c).trace.im = 0 := by
      intro j c
      have hconj : star (obs j * symPauliOp N c).trace = (obs j * symPauliOp N c).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB_herm c, hobs j,
          Matrix.trace_mul_comm]
      have hst := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at hst
      linarith
    -- Since `M < D_N`, `A.mulVecLin` has a nonzero kernel vector `v`:
    have hker : ∃ v : Fin ((N + 2).choose 2) → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
      have hlt : Module.finrank ℝ (Fin M → ℝ) < Module.finrank ℝ (Fin ((N + 2).choose 2) → ℝ) := by
        simp [hM]
      have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin A) := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
      push Not at hnot_inj
      obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
      exact ⟨v, hv_ne, hv_ker⟩
    obtain ⟨v, hv_ne, hv_ker⟩ := hker
    let Δ : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
      ∑ i : Fin ((N + 2).choose 2), (v i : ℂ) • symPauliOp N (liftCount3 le_rfl (eD.symm i))
    have hΔ_ne : Δ ≠ 0 := by
      have hex : ∃ i, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      intro hΔ0
      have htr0 : (symPauliOp N (liftCount3 le_rfl (eD.symm i₀)) * Δ).trace = 0 := by
        rw [hΔ0, Matrix.mul_zero, Matrix.trace_zero]
      have htr_calc : (symPauliOp N (liftCount3 le_rfl (eD.symm i₀)) * Δ).trace =
          (v i₀ : ℂ) * ((2 : ℂ) ^ N / ((countFiber (liftCount3 le_rfl (eD.symm i₀))).card : ℂ)) := by
        dsimp only [Δ]
        rw [Matrix.mul_sum, Matrix.trace_sum]
        rw [Finset.sum_eq_single i₀]
        · rw [Matrix.mul_smul, Matrix.trace_smul, hbasis.1]; simp [smul_eq_mul]
        · intro i _ hi
          rw [Matrix.mul_smul, Matrix.trace_smul, hbasis.1]
          have hne_c : liftCount3 le_rfl (eD.symm i₀) ≠ liftCount3 le_rfl (eD.symm i) := by
            intro heq
            apply hi
            apply eD.symm.injective
            apply Subtype.ext; funext b
            have hb := congrArg (fun x : CountTuple4 N => x.1 b.succ) heq
            fin_cases b <;> exact hb.symm
          simp [hne_c]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr_calc] at htr0
      have hvC : (v i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀
      have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      have hcne : ((countFiber (liftCount3 le_rfl (eD.symm i₀))).card : ℂ) ≠ 0 := by
        exact_mod_cast (card_countFiber_pos _).ne'
      exact mul_ne_zero hvC (div_ne_zero h2ne hcne) htr0
    have hΔ_herm : Δᴴ = Δ := by
      dsimp only [Δ]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, hB_herm]
      simp
    have hΔ_tr : Δ.trace = 0 := by
      dsimp only [Δ]
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.trace_smul, hB_full_tr0, smul_zero]
    have hΔ_pi : ∀ τ : Equiv.Perm (Fin N), permMatrix N τ * Δ * (permMatrix N τ)ᴴ = Δ := by
      intro τ
      dsimp only [Δ]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hB_pi]
    have hΔ_orth : ∀ j : Fin M, (obs j * Δ).trace = 0 := by
      intro j
      dsimp only [Δ]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      have hre : (∑ i : Fin ((N + 2).choose 2),
          (obs j * (v i : ℂ) • symPauliOp N (liftCount3 le_rfl (eD.symm i))).trace).re = 0 := by
        have hkerj := congrFun hv_ker j
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hkerj
        rw [Complex.re_sum, ← hkerj]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      have him : (∑ i : Fin ((N + 2).choose 2),
          (obs j * (v i : ℂ) • symPauliOp N (liftCount3 le_rfl (eD.symm i))).trace).im = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, htr_real j _, mul_zero]
      exact Complex.ext hre him
    -- Construct two distinct PI density matrices `ρ₁ = 2^{-N} I` and `ρ₂ = 2^{-N} I + ε Δ`:
    let S : ℝ := 1 + ∑ i : Fin ((N + 2).choose 2), |v i|
    have hS_pos : 0 < S := by
      dsimp only [S]
      have : 0 ≤ ∑ i : Fin ((N + 2).choose 2), |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    let ε : ℝ := 1 / ((2 : ℝ) ^ N * S)
    have hε_pos : 0 < ε := by positivity
    let ρ₁ : Matrix (QubitBasis N) (QubitBasis N) ℂ := (((2 : ℝ) ^ N)⁻¹ : ℂ) • 1
    let ρ₂ : Matrix (QubitBasis N) (QubitBasis N) ℂ := ρ₁ + (ε : ℂ) • Δ
    have hρ₁_tr : ρ₁.trace = 1 := by
      dsimp only [ρ₁]
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
      have h2 : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
      push_cast; field_simp [h2]
    have hρ₁_psd : ρ₁.PosSemidef := by
      have hR : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹ := inv_nonneg.mpr (by positivity)
      have hpos : (0 : ℂ) ≤ (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
        have h1 : (0 : ℂ) ≤ ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := Complex.le_def.mpr ⟨hR, rfl⟩
        have heq : ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ N)⁻¹ : ℂ) := by push_cast; rfl
        rwa [heq] at h1
      exact (Matrix.PosSemidef.one).smul hpos
    have hρ₁_pi : symmetrizePI N ρ₁ = ρ₁ := by
      dsimp only [ρ₁]; unfold symmetrizePI
      have hterm : ∀ σ : Equiv.Perm (Fin N),
          permMatrix N σ * ((((2 : ℝ) ^ N)⁻¹ : ℂ) • (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ)) *
            (permMatrix N σ)ᴴ = (((2 : ℝ) ^ N)⁻¹ : ℂ) • 1 := fun σ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, permMatrix_mul_conjTranspose]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        Fintype.card_perm, Fintype.card_fin]
      have hfac : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
    -- Bound quadratic form of every `pauliWord w` (`|⟨x, P_w x⟩| ≤ ‖x‖²` since `P_w² = 1`):
    have hpw_quad : ∀ (w : Fin N → Fin 4) (x : QubitBasis N → ℂ),
        -(∑ k : QubitBasis N, Complex.normSq (x k)) ≤ (star x ⬝ᵥ (pauliWord w *ᵥ x)).re := by
      intro w x
      let y : QubitBasis N → ℂ := pauliWord w *ᵥ x
      have hy_norm : ∑ k : QubitBasis N, Complex.normSq (y k) =
          ∑ k : QubitBasis N, Complex.normSq (x k) := by
        have h1 : star y ⬝ᵥ y = star x ⬝ᵥ x := by
          dsimp only [y]
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            (pauliWord_orthonormal w w 1).1, (pauliWord_orthonormal w w 1).2.1, Matrix.vecMul_one]
        have hre := congrArg Complex.re h1
        have hnorm_eq : ∀ z : QubitBasis N → ℂ,
            (star z ⬝ᵥ z).re = ∑ k : QubitBasis N, Complex.normSq (z k) := fun z => by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        rwa [hnorm_eq y, hnorm_eq x] at hre
      have hnonneg : 0 ≤ ∑ k : QubitBasis N, Complex.normSq (x k + y k) :=
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      have hexp : ∑ k : QubitBasis N, Complex.normSq (x k + y k) =
          (∑ k : QubitBasis N, Complex.normSq (x k)) +
          (∑ k : QubitBasis N, Complex.normSq (y k)) +
          2 * (star x ⬝ᵥ y).re := by
        have hpt : ∀ k : QubitBasis N,
            Complex.normSq (x k + y k) =
              Complex.normSq (x k) + Complex.normSq (y k) + 2 * (star (x k) * y k).re := fun k => by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      linarith
    have hpw_quad_upper : ∀ (w : Fin N → Fin 4) (x : QubitBasis N → ℂ),
        (star x ⬝ᵥ (pauliWord w *ᵥ x)).re ≤ ∑ k : QubitBasis N, Complex.normSq (x k) := by
      intro w x
      let y : QubitBasis N → ℂ := pauliWord w *ᵥ x
      have hy_norm : ∑ k : QubitBasis N, Complex.normSq (y k) =
          ∑ k : QubitBasis N, Complex.normSq (x k) := by
        have h1 : star y ⬝ᵥ y = star x ⬝ᵥ x := by
          dsimp only [y]
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            (pauliWord_orthonormal w w 1).1, (pauliWord_orthonormal w w 1).2.1, Matrix.vecMul_one]
        have hre := congrArg Complex.re h1
        have hnorm_eq : ∀ z : QubitBasis N → ℂ,
            (star z ⬝ᵥ z).re = ∑ k : QubitBasis N, Complex.normSq (z k) := fun z => by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        rwa [hnorm_eq y, hnorm_eq x] at hre
      have hnonneg : 0 ≤ ∑ k : QubitBasis N, Complex.normSq (x k - y k) :=
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      have hexp : ∑ k : QubitBasis N, Complex.normSq (x k - y k) =
          (∑ k : QubitBasis N, Complex.normSq (x k)) +
          (∑ k : QubitBasis N, Complex.normSq (y k)) -
          2 * (star x ⬝ᵥ y).re := by
        have hpt : ∀ k : QubitBasis N,
            Complex.normSq (x k - y k) =
              Complex.normSq (x k) + Complex.normSq (y k) - 2 * (star (x k) * y k).re := fun k => by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      linarith
    have hρ₂_psd : ρ₂.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hρ₂_herm : ρ₂.IsHermitian := by
        change ρ₂ᴴ = ρ₂
        dsimp only [ρ₂, ρ₁]
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hΔ_herm]
        simp
      refine ⟨hρ₂_herm, fun x => ?_⟩
      have him0 : (star x ⬝ᵥ (ρ₂ *ᵥ x)).im = 0 := by
        have hconj : star (star x ⬝ᵥ (ρ₂ *ᵥ x)) = star x ⬝ᵥ (ρ₂ *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
          conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
          conv_rhs => arg 2; ext i; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (ρ₂ j i) = ρ₂ i j := congrFun (congrFun hρ₂_herm.eq i) j
          rw [hij]; ring
        have hst := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at hst
        linarith
      apply Complex.le_def.mpr
      refine ⟨?_, him0.symm⟩
      -- Compute `(star x ⬝ᵥ (ρ₂ *ᵥ x)).re`:
      let nx : ℝ := ∑ k : QubitBasis N, Complex.normSq (x k)
      have hnx_nn : 0 ≤ nx := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      have hterm_bd : ∀ i : Fin ((N + 2).choose 2),
          -(|v i| * nx) ≤
            (star x ⬝ᵥ (((v i : ℂ) • symPauliOp N (liftCount3 le_rfl (eD.symm i))) *ᵥ x)).re := by
        intro i
        let c := liftCount3 le_rfl (eD.symm i)
        have hqB : |((star x ⬝ᵥ (symPauliOp N c *ᵥ x)).re)| ≤ nx := by
          unfold symPauliOp
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
            dotProduct_sum]
          have hcard_pos : (0 : ℝ) < ((countFiber c).card : ℝ) := by
            exact_mod_cast card_countFiber_pos c
          have hre_eq : (((countFiber c).card : ℂ)⁻¹ *
              ∑ w ∈ countFiber c, star x ⬝ᵥ (pauliWord w *ᵥ x)).re =
              ((countFiber c).card : ℝ)⁻¹ *
                ∑ w ∈ countFiber c, (star x ⬝ᵥ (pauliWord w *ᵥ x)).re := by
            have hinv : (((countFiber c).card : ℂ)⁻¹) = ((((countFiber c).card : ℝ)⁻¹ : ℝ) : ℂ) := by
              push_cast; rfl
            rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.re_sum]
          rw [hre_eq, abs_le]
          have hlo : -(((countFiber c).card : ℝ) * nx) ≤
              ∑ w ∈ countFiber c, (star x ⬝ᵥ (pauliWord w *ᵥ x)).re := by
            calc -(((countFiber c).card : ℝ) * nx)
                = ∑ _w ∈ countFiber c, (-nx) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ w ∈ countFiber c, (star x ⬝ᵥ (pauliWord w *ᵥ x)).re :=
                Finset.sum_le_sum fun w _ => hpw_quad w x
          have hhi : ∑ w ∈ countFiber c, (star x ⬝ᵥ (pauliWord w *ᵥ x)).re ≤
              ((countFiber c).card : ℝ) * nx := by
            calc ∑ w ∈ countFiber c, (star x ⬝ᵥ (pauliWord w *ᵥ x)).re
                ≤ ∑ _w ∈ countFiber c, nx := Finset.sum_le_sum fun w _ => hpw_quad_upper w x
              _ = ((countFiber c).card : ℝ) * nx := by rw [Finset.sum_const, nsmul_eq_mul]
          constructor
          · have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt hcard_pos))
            rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul] at this
            exact this
          · have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt hcard_pos))
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul] at this
            exact this
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have habs : |v i * (star x ⬝ᵥ (symPauliOp N c *ᵥ x)).re| ≤ |v i| * nx := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hqB (abs_nonneg _)
        linarith [(abs_le.mp habs).1]
      have hΔ_bd : -((∑ i : Fin ((N + 2).choose 2), |v i|) * nx) ≤ (star x ⬝ᵥ (Δ *ᵥ x)).re := by
        dsimp only [Δ]
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        calc -((∑ i, |v i|) * nx)
            = ∑ i, -(|v i| * nx) := by rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          _ ≤ ∑ i, (star x ⬝ᵥ (((v i : ℂ) • symPauliOp N (liftCount3 le_rfl (eD.symm i))) *ᵥ x)).re :=
            Finset.sum_le_sum fun i _ => hterm_bd i
      have hρ₂_re : (star x ⬝ᵥ (ρ₂ *ᵥ x)).re = ((2 : ℝ) ^ N)⁻¹ * nx + ε * (star x ⬝ᵥ (Δ *ᵥ x)).re := by
        dsimp only [ρ₂, ρ₁]
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : ((((2 : ℝ) ^ N)⁻¹ : ℂ) * (star x ⬝ᵥ x)).re = ((2 : ℝ) ^ N)⁻¹ * nx := by
          have heq : (((2 : ℝ) ^ N)⁻¹ : ℂ) = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, nx]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have h2 : ((ε : ℂ) * (star x ⬝ᵥ (Δ *ᵥ x))).re = ε * (star x ⬝ᵥ (Δ *ᵥ x)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [h1, h2]
      rw [hρ₂_re]
      have h1 : ε * -((∑ i, |v i|) * nx) ≤ ε * (star x ⬝ᵥ (Δ *ᵥ x)).re :=
        mul_le_mul_of_nonneg_left hΔ_bd (le_of_lt hε_pos)
      have h2 : ε * (∑ i, |v i|) ≤ ((2 : ℝ) ^ N)⁻¹ := by
        dsimp only [ε, S]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos h2p hS_pos)]
        have : ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (1 + ∑ i, |v i|)) = 1 + ∑ i, |v i| := by
          field_simp [ne_of_gt h2p]
        linarith
      have h3 : ε * (∑ i, |v i|) * nx ≤ ((2 : ℝ) ^ N)⁻¹ * nx :=
        mul_le_mul_of_nonneg_right h2 hnx_nn
      simp only [Complex.zero_re]
      linarith
    have hρ₂_tr : ρ₂.trace = 1 := by
      dsimp only [ρ₂]
      rw [Matrix.trace_add, hρ₁_tr, Matrix.trace_smul, hΔ_tr, smul_zero, add_zero]
    have hρ₂_pi : symmetrizePI N ρ₂ = ρ₂ := by
      have hΔ_sym : symmetrizePI N ((ε : ℂ) • Δ) = (ε : ℂ) • Δ := by
        unfold symmetrizePI
        simp_rw [Matrix.mul_smul, Matrix.smul_mul, hΔ_pi, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ, Fintype.card_perm, Fintype.card_fin]
        have hfac : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
        rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
      dsimp only [ρ₂]; unfold symmetrizePI
      simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
      exact congrArg₂ (· + ·) hρ₁_pi hΔ_sym
    have hρ_ne : ρ₁ ≠ ρ₂ := by
      intro heq
      have h0 : (ε : ℂ) • Δ = 0 := by
        have : ρ₁ + 0 = ρ₁ + (ε : ℂ) • Δ := by simpa [ρ₂] using heq
        exact (add_left_cancel this).symm
      rcases smul_eq_zero.mp h0 with hε0 | hΔ0
      · exact (Complex.ofReal_ne_zero.mpr (ne_of_gt hε_pos)) hε0
      · exact hΔ_ne hΔ0
    refine ⟨Δ, hΔ_ne, hΔ_herm, hΔ_tr, hΔ_pi, hΔ_orth,
      ρ₁, ρ₂, hρ₁_psd, hρ₁_tr, hρ₂_psd, hρ₂_tr, hρ₁_pi, hρ₂_pi, hρ_ne, fun j => ?_⟩
    dsimp only [ρ₂]
    have hterm0 : (obs j * (ε : ℂ) • Δ).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, hΔ_orth j, smul_zero]
    rw [Matrix.mul_add, Matrix.trace_add, hterm0, add_zero]
  · -- Part 2 (SM p. 5): `D_N` product settings spanning `V_0` must all be PI, hence same basis!
    intro dirs hunit hspan
    let M : Fin ((N + 2).choose 2) → Matrix (QubitBasis N) (QubitBasis N) ℂ :=
      fun j => tensorOp (fun k => blochOp (dirs j k))
    let eD : FullBodyIndex N ≃ Fin ((N + 2).choose 2) := Fintype.equivOfCardEq (by simpa using hD_card)
    choose coeff hcoeff using hspan
    let C : Matrix (Fin ((N + 2).choose 2)) (Fin ((N + 2).choose 2)) ℂ :=
      Matrix.of fun i j => coeff (eD.symm i) j
    let G : Matrix (Fin ((N + 2).choose 2)) (Fin ((N + 2).choose 2)) ℂ :=
      Matrix.of fun j i' => (M j * symPauliOp N (liftCount3 le_rfl (eD.symm i'))).trace
    let Dmat : Matrix (Fin ((N + 2).choose 2)) (Fin ((N + 2).choose 2)) ℂ :=
      Matrix.diagonal fun i =>
        (2 : ℂ) ^ N / ((countFiber (liftCount3 le_rfl (eD.symm i))).card : ℂ)
    have hCG : C * G = Dmat := by
      ext i i'
      simp only [Matrix.mul_apply, C, G, Dmat, Matrix.of_apply, Matrix.diagonal_apply]
      have h1 : (symPauliOp N (liftCount3 le_rfl (eD.symm i)) *
          symPauliOp N (liftCount3 le_rfl (eD.symm i'))).trace =
          ∑ j : Fin ((N + 2).choose 2),
            coeff (eD.symm i) j * (M j * symPauliOp N (liftCount3 le_rfl (eD.symm i'))).trace := by
        rw [hcoeff (eD.symm i), Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← h1, hbasis.1]
      have hiff : liftCount3 le_rfl (eD.symm i) = liftCount3 le_rfl (eD.symm i') ↔ i = i' := by
        constructor
        · intro heq
          apply eD.symm.injective
          apply Subtype.ext; funext b
          have hb := congrArg (fun x : CountTuple4 N => x.1 b.succ) heq
          fin_cases b <;> exact hb
        · rintro rfl; rfl
      by_cases hii' : i = i'
      · simp [hii']
      · have hne' : liftCount3 le_rfl (eD.symm i) ≠ liftCount3 le_rfl (eD.symm i') :=
          fun h => hii' (hiff.mp h)
        simp [hii', hne']
    have hD_det : Dmat.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      exact div_ne_zero (pow_ne_zero N (by norm_num))
        (by exact_mod_cast (card_countFiber_pos _).ne')
    have hC_det : C.det ≠ 0 := by
      intro h0
      have hmul := congrArg Matrix.det hCG
      rw [Matrix.det_mul, h0, zero_mul] at hmul
      exact hD_det hmul.symm
    have hC_unit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
    -- Express every `M j` as a linear combination of `symPauliOp`:
    have hM_pi : ∀ (j : Fin ((N + 2).choose 2)) (τ : Equiv.Perm (Fin N)),
        permMatrix N τ * M j * (permMatrix N τ)ᴴ = M j := by
      intro j τ
      have hMj_eq : M j = ∑ i : Fin ((N + 2).choose 2),
          C⁻¹ j i • symPauliOp N (liftCount3 le_rfl (eD.symm i)) := by
        have hsum : ∑ i : Fin ((N + 2).choose 2),
            C⁻¹ j i • symPauliOp N (liftCount3 le_rfl (eD.symm i)) =
            ∑ l : Fin ((N + 2).choose 2), (∑ i, C⁻¹ j i * C i l) • M l := by
          simp_rw [hcoeff, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_smul]
          rfl
        rw [hsum]
        have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_unit
        have hcoef : ∀ l : Fin ((N + 2).choose 2), (∑ i, C⁻¹ j i * C i l) = if j = l then 1 else 0 := by
          intro l
          have := congrFun (congrFun hinv j) l
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp_rw [hcoef]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMj_eq, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hB_pi]
    -- Now apply `τ = Equiv.swap k₁ k₂` to `M j` and extract `a b * a' c = a' b * a c`:
    intro j k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk; exact Or.inl rfl
    · have hswap := hM_pi j (Equiv.swap k₁ k₂)
      dsimp only [M] at hswap
      rw [permMatrix_conj_tensorOp] at hswap
      have hsw_inv : (Equiv.swap k₁ k₂)⁻¹ = Equiv.swap k₁ k₂ := Equiv.symm_swap k₁ k₂
      rw [hsw_inv] at hswap
      have hbloch_tr : ∀ (u : Fin 3 → ℝ) (b : Fin 3),
          (blochOp u * pauli1 b.succ).trace = 2 * (u b : ℂ) := by
        intro u b
        simp only [blochOp, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, pauli1_trace_mul]
        fin_cases b <;> simp <;> ring
      have hbloch_sq_tr : ∀ (u : Fin 3 → ℝ),
          (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 → (blochOp u * blochOp u).trace = 2 := by
        intro u hu
        have htr : (blochOp u * blochOp u).trace =
            2 * (((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 : ℝ) : ℂ) := by
          simp only [blochOp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, pauli1_trace_mul]
          push_cast; simp; ring
        rw [htr, hu]; norm_num
      have hcross : ∀ b c : Fin 3,
          dirs j k₁ b * dirs j k₂ c = dirs j k₂ b * dirs j k₁ c := by
        intro b c
        let probe : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          if k = k₁ then pauli1 b.succ
          else if k = k₂ then pauli1 c.succ
          else blochOp (dirs j k)
        have htr_eq := congrArg (fun X => (X * tensorOp probe).trace) hswap
        rw [tensorOp_mul, tensorOp_mul, tensorOp_trace, tensorOp_trace] at htr_eq
        -- Factor out sites `k₁` and `k₂` from both products:
        have hk2_mem : k₂ ∈ (Finset.univ : Finset (Fin N)).erase k₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k₂⟩
        have hrest_eq : ∀ k ∈ ((Finset.univ : Finset (Fin N)).erase k₁).erase k₂,
            (blochOp (dirs j (Equiv.swap k₁ k₂ k)) * probe k).trace = 2 ∧
            (blochOp (dirs j k) * probe k).trace = 2 := by
          intro k hmem
          have hk2' : k ≠ k₂ := (Finset.mem_erase.mp hmem).1
          have hk1' : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          have hsw : Equiv.swap k₁ k₂ k = k := Equiv.swap_apply_of_ne_of_ne hk1' hk2'
          have hpr : probe k = blochOp (dirs j k) := by simp [probe, hk1', hk2']
          rw [hsw, hpr]
          exact ⟨hbloch_sq_tr _ (hunit j k), hbloch_sq_tr _ (hunit j k)⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
          ← Finset.mul_prod_erase (Finset.univ.erase k₁) _ hk2_mem] at htr_eq
        conv_rhs at htr_eq =>
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
            ← Finset.mul_prod_erase (Finset.univ.erase k₁) _ hk2_mem]
        have hprod_l : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
            (blochOp (dirs j (Equiv.swap k₁ k₂ k)) * probe k).trace =
            ∏ _k ∈ (Finset.univ.erase k₁).erase k₂, (2 : ℂ) :=
          Finset.prod_congr rfl fun k hmem => (hrest_eq k hmem).1
        have hprod_r : ∏ k ∈ (Finset.univ.erase k₁).erase k₂,
            (blochOp (dirs j k) * probe k).trace =
            ∏ _k ∈ (Finset.univ.erase k₁).erase k₂, (2 : ℂ) :=
          Finset.prod_congr rfl fun k hmem => (hrest_eq k hmem).2
        rw [hprod_l, hprod_r, Equiv.swap_apply_left, Equiv.swap_apply_right] at htr_eq
        have hp1 : probe k₁ = pauli1 b.succ := by simp [probe]
        have hp2 : probe k₂ = pauli1 c.succ := by simp [probe, Ne.symm hk]
        rw [hp1, hp2, hbloch_tr, hbloch_tr, hbloch_tr, hbloch_tr] at htr_eq
        have hprod_ne : (∏ _k ∈ (Finset.univ.erase k₁).erase k₂, (2 : ℂ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num
        have hmul_eq : (2 * (dirs j k₂ b : ℂ)) * (2 * (dirs j k₁ c : ℂ)) =
            (2 * (dirs j k₁ b : ℂ)) * (2 * (dirs j k₂ c : ℂ)) := by
          have htr' : ((2 * (dirs j k₂ b : ℂ)) * (2 * (dirs j k₁ c : ℂ))) *
              ∏ _k ∈ (Finset.univ.erase k₁).erase k₂, (2 : ℂ) =
              ((2 * (dirs j k₁ b : ℂ)) * (2 * (dirs j k₂ c : ℂ))) *
              ∏ _k ∈ (Finset.univ.erase k₁).erase k₂, (2 : ℂ) := by
            linear_combination htr_eq
          exact mul_right_cancel₀ hprod_ne htr'
        have hC_eq : ((4 * (dirs j k₂ b * dirs j k₁ c) : ℝ) : ℂ) =
            ((4 * (dirs j k₁ b * dirs j k₂ c) : ℝ) : ℂ) := by
          push_cast; linear_combination hmul_eq
        have hR_eq : 4 * (dirs j k₂ b * dirs j k₁ c) = 4 * (dirs j k₁ b * dirs j k₂ c) :=
          Complex.ofReal_injective hC_eq
        linarith only [hR_eq]
      let u := dirs j k₁
      let v := dirs j k₂
      let lam : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      have hprop : ∀ b : Fin 3, u b = lam * v b := by
        intro b
        have hv1 := hunit j k₂
        have hc0 := hcross b 0
        have hc1 := hcross b 1
        have hc2 := hcross b 2
        dsimp only [u, v, lam] at *
        linear_combination -(dirs j k₁ b) * hv1 + dirs j k₂ 0 * hc0 +
          dirs j k₂ 1 * hc1 + dirs j k₂ 2 * hc2
      have hlam_sq : lam ^ 2 = 1 := by
        have hu1 := hunit j k₁
        have hv1 := hunit j k₂
        have h0 := hprop 0; have h1 := hprop 1; have h2 := hprop 2
        dsimp only [u, v] at h0 h1 h2
        nlinarith only [hu1, hv1, h0, h1, h2]
      have hlam_pm : lam = 1 ∨ lam = -1 := by
        have : (lam - 1) * (lam + 1) = 0 := by linarith only [hlam_sq]
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (by linarith only [h1])
        · exact Or.inr (by linarith only [h2])
      rcases hlam_pm with h1 | hm1
      · left; funext b; simpa [h1] using hprop b
      · right; funext b; simpa [hm1] using hprop b

/-- Explicit triangular-grid unit Bloch direction for index `(p, q)` with `p + q ≤ N`:
`a(p, q) = (p, q, 1) / √(p² + q² + 1) ∈ S²`. -/
noncomputable def gridUnitBloch {N : ℕ} (t : FullBodyIndex N) : Fin 3 → ℝ :=
  let p : ℝ := (t.1 0 : ℝ)
  let q : ℝ := (t.1 1 : ℝ)
  let r : ℝ := Real.sqrt (p ^ 2 + q ^ 2 + 1)
  fun | 0 => p / r | 1 => q / r | 2 => 1 / r

lemma gridUnitBloch_unit {N : ℕ} (t : FullBodyIndex N) :
    (gridUnitBloch t 0) ^ 2 + (gridUnitBloch t 1) ^ 2 + (gridUnitBloch t 2) ^ 2 = 1 := by
  dsimp only [gridUnitBloch]
  have hpos : 0 < (t.1 0 : ℝ) ^ 2 + (t.1 1 : ℝ) ^ 2 + 1 := by positivity
  have hr_sq : Real.sqrt ((t.1 0 : ℝ) ^ 2 + (t.1 1 : ℝ) ^ 2 + 1) ^ 2 =
      (t.1 0 : ℝ) ^ 2 + (t.1 1 : ℝ) ^ 2 + 1 := Real.sq_sqrt (le_of_lt hpos)
  have hr_ne : Real.sqrt ((t.1 0 : ℝ) ^ 2 + (t.1 1 : ℝ) ^ 2 + 1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hr_ne]
  linarith [hr_sq]

/-- **Observation 1 — Constructive Sufficiency & Eq. (4) for All `N` (pp. 1–2 of arXiv:1005.3313v4)**:
For EVERY qubit count `N`, the explicit set of `D_N = (N + 2).choose 2` unit Bloch directions
`a_j = gridUnitBloch j` (`j : FullBodyIndex N`) simultaneously reconstructs ALL sectors
`n = 0, …, N` (`d = N - n`): for every `d ≤ N` and every `(k, l, m)` with `k + l + m = d`,
there exist real coefficients `c : FullBodyIndex N → ℝ` such that
`symPauliOp N (k, l, m, N - d) = ∑ j, c_j • (A(a_j)^{⊗ d} ⊗ I^{⊗ (N - d)})_PI`,
and hence for every `N`-qubit density matrix `ρ`, **Eq. (4)** holds identically:
`⟨(X^{⊗k} ⊗ Y^{⊗l} ⊗ Z^{⊗m} ⊗ I^{⊗(N-d)})_PI⟩_ρ = ∑_j c_j ⟨(A(a_j)^{⊗ d} ⊗ I^{⊗(N-d)})_PI⟩_ρ`. -/
theorem observation1_constructive_sufficiency (N : ℕ) :
    Fintype.card (FullBodyIndex N) = (N + 2).choose 2 ∧
    (∀ j : FullBodyIndex N,
      (gridUnitBloch j 0) ^ 2 + (gridUnitBloch j 1) ^ 2 + (gridUnitBloch j 2) ^ 2 = 1) ∧
    (∀ (d : ℕ) (hd : d ≤ N) (t : FullBodyIndex d),
      ∃ coeff : FullBodyIndex N → ℝ,
        symPauliOp N (liftCount3 hd t) =
          ∑ j : FullBodyIndex N, (coeff j : ℂ) • sameBasisSymOp N d (gridUnitBloch j) ∧
        ∀ ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ,
          (symPauliOp N (liftCount3 hd t) * ρ).trace =
            ∑ j : FullBodyIndex N,
              (coeff j : ℂ) * (sameBasisSymOp N d (gridUnitBloch j) * ρ).trace) := by
  refine ⟨card_countTuple3 N, gridUnitBloch_unit, ?_⟩
  intro d hd t₀
  -- Define the real expansion matrix `S : Matrix (FullBodyIndex d) (FullBodyIndex N) ℝ` from Eq. (S20):
  let multC : FullBodyIndex d → ℝ := fun t =>
    (Nat.factorial d : ℝ) /
      ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℝ)
  have hmultC_pos : ∀ t : FullBodyIndex d, 0 < multC t := fun t => by
    dsimp only [multC]
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos d))
      (Nat.cast_pos.mpr (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.factorial_pos _)))
  let S : Matrix (FullBodyIndex d) (FullBodyIndex N) ℝ := Matrix.of fun t j =>
    (gridUnitBloch j 0) ^ (t.1 0) * (gridUnitBloch j 1) ^ (t.1 1) *
      (gridUnitBloch j 2) ^ (t.1 2) * multC t
  -- Show `Sᵀ` is injective (`Sᵀ *ᵥ w = 0 → w = 0`) using `triangular_grid_poly_zero`:
  have hST_inj : ∀ w : FullBodyIndex d → ℝ, Sᵀ *ᵥ w = 0 → w = 0 := by
    intro w hw
    -- Define `c : ℕ → ℕ → ℝ` by `c i j = w(i, j, d - i - j) * multC(i, j, d - i - j)` for `i + j ≤ d`:
    let c : ℕ → ℕ → ℝ := fun i j =>
      if h : i + j ≤ d then
        w ⟨![i, j, d - i - j], by simp [Fin.sum_univ_three]; omega⟩ *
          multC ⟨![i, j, d - i - j], by simp [Fin.sum_univ_three]; omega⟩
      else 0
    have hc_vanish : ∀ p q : ℕ, p + q ≤ d →
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
          c i j * (p : ℝ) ^ i * ((0 : ℝ) + (q : ℝ)) ^ j = 0 := by
      intro p q hpq
      let jN : FullBodyIndex N := ⟨![p, q, N - p - q], by simp [Fin.sum_univ_three]; omega⟩
      have hj := congrFun hw jN
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, S, Matrix.of_apply,
        Pi.zero_apply] at hj
      let r : ℝ := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + 1)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hscale : r ^ d * ∑ t : FullBodyIndex d,
          ((gridUnitBloch jN 0) ^ (t.1 0) * (gridUnitBloch jN 1) ^ (t.1 1) *
            (gridUnitBloch jN 2) ^ (t.1 2) * multC t) * w t = 0 := by
        rw [hj, mul_zero]
      rw [Finset.mul_sum] at hscale
      have hterm_eq : ∀ t : FullBodyIndex d,
          r ^ d * (((gridUnitBloch jN 0) ^ (t.1 0) * (gridUnitBloch jN 1) ^ (t.1 1) *
            (gridUnitBloch jN 2) ^ (t.1 2) * multC t) * w t) =
            (w t * multC t) * (p : ℝ) ^ (t.1 0) * (q : ℝ) ^ (t.1 1) := by
        intro t
        have hsum_t : t.1 0 + t.1 1 + t.1 2 = d := by
          simpa [Fin.sum_univ_three, add_assoc] using t.2
        have hpow_r : r ^ d = r ^ (t.1 0) * r ^ (t.1 1) * r ^ (t.1 2) := by
          rw [← pow_add, ← pow_add, hsum_t]
        have h0 : gridUnitBloch jN 0 = (p : ℝ) / r := by simp [gridUnitBloch, jN, r]
        have h1 : gridUnitBloch jN 1 = (q : ℝ) / r := by simp [gridUnitBloch, jN, r]
        have h2 : gridUnitBloch jN 2 = 1 / r := by simp [gridUnitBloch, jN, r]
        rw [h0, h1, h2, hpow_r, div_pow, div_pow, div_pow, one_pow]
        have hr0 : r ^ (t.1 0) ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
        have hr1 : r ^ (t.1 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
        have hr2 : r ^ (t.1 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
        field_simp [hr0, hr1, hr2]
      rw [Finset.sum_congr rfl (fun t _ => hterm_eq t)] at hscale
      -- Reindex `FullBodyIndex d` as `Σ i ∈ range (d + 1), range (d + 1 - i)`:
      have h0add : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
          c i j * (p : ℝ) ^ i * ((0 : ℝ) + (q : ℝ)) ^ j =
          ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
          c i j * (p : ℝ) ^ i * (q : ℝ) ^ j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [zero_add]
      rw [h0add, ← hscale]
      rw [← Finset.sum_sigma (Finset.range (d + 1)) (fun i => Finset.range (d + 1 - i))
        (fun ij => c ij.1 ij.2 * (p : ℝ) ^ ij.1 * (q : ℝ) ^ ij.2)]
      refine Finset.sum_bij (fun (ij : Σ i : ℕ, ℕ) hij =>
        (⟨![ij.1, ij.2, d - ij.1 - ij.2], by
          simp only [Finset.mem_sigma, Finset.mem_range] at hij
          simp [Fin.sum_univ_three]; omega⟩ : FullBodyIndex d)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        have h1 := congrArg (fun x : FullBodyIndex d => x.1 0) heq
        have h2 := congrArg (fun x : FullBodyIndex d => x.1 1) heq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro t _
        have hsum_t : t.1 0 + t.1 1 + t.1 2 = d := by
          simpa [Fin.sum_univ_three, add_assoc] using t.2
        refine ⟨⟨t.1 0, t.1 1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · apply Subtype.ext; funext b
          fin_cases b <;> simp
          omega
      · intro ij hij
        simp only [Finset.mem_sigma, Finset.mem_range] at hij
        have hle : ij.1 + ij.2 ≤ d := by omega
        simp [c, hle]
    have hc_zero := triangular_grid_poly_zero d 0 c hc_vanish
    funext t
    have hsum_t : t.1 0 + t.1 1 + t.1 2 = d := by
      simpa [Fin.sum_univ_three, add_assoc] using t.2
    have h0 := hc_zero (t.1 0) (t.1 1) (by omega)
    have hle : t.1 0 + t.1 1 ≤ d := by omega
    have hteq : (⟨![t.1 0, t.1 1, d - t.1 0 - t.1 1], by simp [Fin.sum_univ_three]; omega⟩ : FullBodyIndex d) = t := by
      apply Subtype.ext; funext b
      fin_cases b <;> simp
      omega
    simp only [c, hle, ↓reduceDIte, hteq] at h0
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hmultC_pos t))
  -- Therefore `M = S * Sᵀ` is positive definite, hence invertible, giving `coeff = Sᵀ *ᵥ (M⁻¹ *ᵥ e_{t₀})`:
  let M : Matrix (FullBodyIndex d) (FullBodyIndex d) ℝ := S * Sᵀ
  have hM_inj : Function.Injective M.mulVec := by
    intro w₁ w₂ h12
    have h0 : M *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    have hdot : dotProduct (Sᵀ *ᵥ (w₁ - w₂)) (Sᵀ *ᵥ (w₁ - w₂)) = 0 := by
      have h1 : dotProduct (w₁ - w₂) (M *ᵥ (w₁ - w₂)) = 0 := by rw [h0, dotProduct_zero]
      have h2 : dotProduct (Sᵀ *ᵥ (w₁ - w₂)) (Sᵀ *ᵥ (w₁ - w₂)) =
          dotProduct (w₁ - w₂) (M *ᵥ (w₁ - w₂)) := by
        dsimp only [M]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      rw [h2, h1]
    have hST0 : Sᵀ *ᵥ (w₁ - w₂) = 0 := by
      funext j
      have hsq : ∑ k, (Sᵀ *ᵥ (w₁ - w₂)) k ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hkj : (Sᵀ *ᵥ (w₁ - w₂)) j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsq j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hkj
    exact sub_eq_zero.mp (hST_inj (w₁ - w₂) hST0)
  have hM_unit : IsUnit M.det :=
    Matrix.isUnit_iff_isUnit_det M |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hM_inj)
  let e_t0 : FullBodyIndex d → ℝ := fun t => if t = t₀ then 1 else 0
  let coeff : FullBodyIndex N → ℝ := Sᵀ *ᵥ (M⁻¹ *ᵥ e_t0)
  have hS_coeff : S *ᵥ coeff = e_t0 := by
    dsimp only [coeff]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (M * M⁻¹) *ᵥ e_t0 = e_t0
    rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  -- Plug `coeff` into Eq. (S20) from `symPauliOp_basis_and_eqS19_S20`:
  have hS20 := (symPauliOp_basis_and_eqS19_S20 N).2.2.2 d hd
  have hop_eq : symPauliOp N (liftCount3 hd t₀) =
      ∑ j : FullBodyIndex N, (coeff j : ℂ) • sameBasisSymOp N d (gridUnitBloch j) := by
    have hrhs : ∑ j : FullBodyIndex N, (coeff j : ℂ) • sameBasisSymOp N d (gridUnitBloch j) =
        ∑ t : FullBodyIndex d, ((S *ᵥ coeff) t : ℂ) • symPauliOp N (liftCount3 hd t) := by
      simp_rw [hS20, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, multC, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hrhs, hS_coeff]
    rw [Finset.sum_eq_single t₀]
    · simp [e_t0]
    · intro t _ ht; simp [e_t0, ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨coeff, hop_eq, fun ρ => ?_⟩
  rw [hop_eq, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ## Section 4: Error Minimization, Weighted Least Squares & White-Noise Variance (Eqs. 5–7, S1–S9) -/

/-- **Eqs. (S5)–(S9) & p. 2 Right Column (arXiv:1005.3313v4)**:
Weighted least-squares optimal reconstruction coefficients `c* = E⁻² Vᵀ (V E⁻² Vᵀ)⁻¹ v` minimizing
`‖E c‖² = ∑_j e_j² c_j²` subject to the unbiasedness constraint `V c = v`:
1. If `V : Matrix (Fin s) (Fin l) ℝ` has full row rank (`Vᵀ` injective) and `e_j > 0`, then
   `M = V E⁻² Vᵀ` is positive definite and invertible;
2. `c* = E⁻² Vᵀ M⁻¹ v` satisfies `V c* = v` (`Eq. S9`);
3. For every `c` with `V c = v`, the exact Pythagorean identity
   `∑_j (e_j c_j)² = ∑_j (e_j c*_j)² + ∑_j (e_j (c_j - c*_j))²` holds, so `c*` is the **unique
   global minimizer** of `Eq. (6)` / `Eq. (S5)`. -/
theorem weighted_least_squares_optimal_eqS5_S9 {s l : ℕ}
    (V : Matrix (Fin s) (Fin l) ℝ) (hV : ∀ w : Fin s → ℝ, Vᵀ *ᵥ w = 0 → w = 0)
    (e : Fin l → ℝ) (he : ∀ j : Fin l, 0 < e j) (v : Fin s → ℝ) :
    let Einv2 : Matrix (Fin l) (Fin l) ℝ := Matrix.diagonal fun j => (e j ^ 2)⁻¹
    let M : Matrix (Fin s) (Fin s) ℝ := V * Einv2 * Vᵀ
    let cStar : Fin l → ℝ := Einv2 *ᵥ (Vᵀ *ᵥ (M⁻¹ *ᵥ v))
    M.PosDef ∧ IsUnit M.det ∧ V *ᵥ cStar = v ∧
    ∀ c : Fin l → ℝ, V *ᵥ c = v →
      (∑ j : Fin l, (e j * c j) ^ 2 =
        (∑ j : Fin l, (e j * cStar j) ^ 2) + ∑ j : Fin l, (e j * (c j - cStar j)) ^ 2) ∧
      (∑ j : Fin l, (e j * cStar j) ^ 2 ≤ ∑ j : Fin l, (e j * c j) ^ 2) ∧
      (∑ j : Fin l, (e j * c j) ^ 2 = ∑ j : Fin l, (e j * cStar j) ^ 2 ↔ c = cStar) := by
  intro Einv2 M cStar
  have hM_sym : M.IsHermitian := by
    change Mᵀ = M
    dsimp only [M, Einv2]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hM_quad : ∀ w : Fin s → ℝ,
      dotProduct w (M *ᵥ w) = ∑ j : Fin l, ((Vᵀ *ᵥ w) j) ^ 2 / (e j) ^ 2 := by
    intro w
    dsimp only [M, Einv2]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_sym, fun w hw => ?_⟩
    have hVTw_ne : Vᵀ *ᵥ w ≠ 0 := fun h0 => hw (hV w h0)
    have hex : ∃ j, (Vᵀ *ᵥ w) j ≠ 0 := by
      by_contra hall; push Not at hall; exact hVTw_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    simpa only [star_trivial, hM_quad] using
      Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        ⟨j₀, Finset.mem_univ j₀, div_pos (sq_pos_of_ne_zero hj₀) (sq_pos_of_pos (he j₀))⟩
  have hM_unit : IsUnit M.det := by
    have hinj : Function.Injective M.mulVec := by
      intro w₁ w₂ h12
      by_contra hne
      have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < dotProduct (w₁ - w₂) (M *ᵥ (w₁ - w₂)) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd).2 hsub
      rw [Matrix.mulVec_sub, h12, sub_self, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hVc : V *ᵥ cStar = v := by
    dsimp only [cStar]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (M * M⁻¹) *ᵥ v = v
    rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  refine ⟨hM_pd, hM_unit, hVc, ?_⟩
  intro c hc
  -- Cross term `∑_j e_j² cStar_j (c_j - cStar_j) = ⟨M⁻¹ v, V (c - cStar)⟩ = 0`!
  have hcross : ∑ j : Fin l, (e j) ^ 2 * cStar j * (c j - cStar j) = 0 := by
    let lam : Fin s → ℝ := M⁻¹ *ᵥ v
    have hcStar_j : ∀ j : Fin l, (e j) ^ 2 * cStar j = (Vᵀ *ᵥ lam) j := by
      intro j
      dsimp only [cStar, Einv2, lam]
      rw [Matrix.mulVec_diagonal]
      have hne : e j ≠ 0 := ne_of_gt (he j)
      field_simp [hne]
    calc ∑ j : Fin l, (e j) ^ 2 * cStar j * (c j - cStar j)
        = ∑ j : Fin l, (Vᵀ *ᵥ lam) j * (c j - cStar j) :=
          Finset.sum_congr rfl fun j _ => by rw [hcStar_j j]
      _ = dotProduct (Vᵀ *ᵥ lam) (c - cStar) := rfl
      _ = dotProduct lam (V *ᵥ (c - cStar)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = 0 := by rw [Matrix.mulVec_sub, hc, hVc, sub_self, dotProduct_zero]
  have hpyth : ∑ j : Fin l, (e j * c j) ^ 2 =
      (∑ j : Fin l, (e j * cStar j) ^ 2) + ∑ j : Fin l, (e j * (c j - cStar j)) ^ 2 := by
    have hpt : ∀ j : Fin l,
        (e j * c j) ^ 2 = (e j * cStar j) ^ 2 + (e j * (c j - cStar j)) ^ 2 +
          2 * ((e j) ^ 2 * cStar j * (c j - cStar j)) := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hdiff_nn : 0 ≤ ∑ j : Fin l, (e j * (c j - cStar j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨hpyth, by linarith, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ j : Fin l, (e j * (c j - cStar j)) ^ 2 = 0 := by linarith
    funext j
    have hj0 : (e j * (c j - cStar j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
    have hmul0 := sq_eq_zero_iff.mp hj0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (he j)))
  · rintro rfl; rfl

/-- **Eq. (S4), Eq. (5)–(6) & p. 2/p. 7 Variance Formulas (arXiv:1005.3313v4)**:
For every `N ≥ 1`, every `n < N`, and every unit Bloch direction `a ∈ S²` (`‖a‖ = 1`):
1. **White-noise expectation & variance (`Eq. S4` & p. 2 right column)**: For `ρ₀ = 2^{-N} I` and
   `O = (A(a)^{⊗(N-n)} ⊗ I^{⊗n})_PI`, we have `Tr(O ρ₀) = 0` and
   `[Δ O]²_{ρ₀} = Tr(O² ρ₀) - Tr(O ρ₀)² = (N.choose n : ℝ)⁻¹` (independent of `a`!);
2. **General-state variance bound (p. 7)**: For EVERY `N`-qubit density matrix `ρ`
   (`ρ.PosSemidef`, `ρ.trace = 1`), `[Δ O]²_ρ ≤ 1` (with equality `= 1` at `n = 0`, `ρ = 2^{-N} I`);
3. **Multinomial Bloch weight totals (`Eq. 5`)**:
   `∑_{c : CountTuple4 N} |countFiber c| = 4^N` and `∑_{t : FullBodyIndex N} |countFiber t| = 3^N`. -/
theorem white_noise_variance_eqS4_and_eq5_6 (N : ℕ) :
    (∀ (n : ℕ), n < N → ∀ (a : Fin 3 → ℝ),
      (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 1 →
      let O := sameBasisSymOp N (N - n) a
      let ρ₀ : Matrix (QubitBasis N) (QubitBasis N) ℂ := (((2 : ℝ) ^ N)⁻¹ : ℂ) • 1
      (O * ρ₀).trace = 0 ∧
      ((O * O * ρ₀).trace - (O * ρ₀).trace ^ 2) = (((N.choose n : ℝ)⁻¹ : ℝ) : ℂ)) ∧
    (∀ (n : ℕ), n ≤ N → ∀ (a : Fin 3 → ℝ),
      (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 1 →
      ∀ (ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      let O := sameBasisSymOp N (N - n) a
      (O * O * ρ).trace.re - ((O * ρ).trace.re) ^ 2 ≤ 1) ∧
    ((∑ c : CountTuple4 N, (countFiber c).card) = 4 ^ N ∧
      (∑ t : FullBodyIndex N, (countFiber (liftCount3 le_rfl t)).card) = 3 ^ N) := by
  have hbasis := symPauliOp_basis_and_eqS19_S20 N
  have hbloch_herm : ∀ a : Fin 3 → ℝ, (blochOp a)ᴴ = blochOp a := fun a => by
    simp only [blochOp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pauli1_herm]
    simp
  have hbloch_sq : ∀ a : Fin 3 → ℝ, (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 1 →
      blochOp a * blochOp a = 1 := by
    intro a ha
    have hcalc : blochOp a * blochOp a = (((a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 : ℝ) : ℂ) • 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp only [blochOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [pauli1]
      · linear_combination -((a 1 : ℂ) ^ 2) * Complex.I_sq
      · ring
      · ring
      · linear_combination -((a 1 : ℂ) ^ 2) * Complex.I_sq
    rw [hcalc, ha]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro n hn a ha O ρ₀
    let d := N - n
    have hd : d ≤ N := Nat.sub_le N n
    have hd_pos : 1 ≤ d := by omega
    have hS20 := hbasis.2.2.2 d hd a
    -- First show `Tr(O) = 0`:
    have hO_tr : O.trace = 0 := by
      dsimp only [O]
      rw [hS20, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Matrix.trace_smul]
      -- Each `symPauliOp N (liftCount3 hd t)` has `c 0 = N - d = n < N`, hence is orthogonal to `1`:
      have h1_tr : (symPauliOp N (liftCount3 hd t)).trace = 0 := by
        unfold symPauliOp
        rw [Matrix.trace_smul, Matrix.trace_sum]
        have hw0 : ∀ w ∈ countFiber (liftCount3 hd t), (pauliWord w).trace = 0 := by
          intro w hw
          have hwc := (Finset.mem_filter.mp hw).2
          have hex : ∃ k : Fin N, w k ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 := congrArg (fun x : CountTuple4 N => x.1 0) hwc
            simp only [wordCounts, liftCount3] at h0
            have hall0 : Finset.univ.filter (fun k : Fin N => w k = 0) = Finset.univ := by
              ext k; simp [hall k]
            rw [hall0, Finset.card_univ, Fintype.card_fin] at h0
            omega
          obtain ⟨k, hk⟩ := hex
          unfold pauliWord
          rw [tensorOp_trace]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          have hpauli_tr0 : ∀ b : Fin 4, b ≠ 0 → (pauli1 b).trace = 0 := by
            intro b hb
            rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
            fin_cases b
            · exact absurd rfl hb
            · simp [pauli1]
            · simp [pauli1]
            · simp [pauli1]
          exact hpauli_tr0 (w k) hk
        rw [Finset.sum_eq_zero hw0, smul_zero]
      rw [h1_tr, smul_zero]
    have hOρ : (O * ρ₀).trace = 0 := by
      dsimp only [ρ₀]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hO_tr, smul_zero]
    refine ⟨hOρ, ?_⟩
    rw [hOρ, zero_pow (by norm_num), sub_zero]
    -- Compute `Tr(O * O * ρ₀) = 2^{-N} Tr(O * O)` via Eq. (S20) and orthogonality `hbasis.1`:
    have hO2_tr : (O * O).trace =
        (2 : ℂ) ^ N * (((N.choose n : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp only [O]
      rw [hS20, Matrix.sum_mul, Matrix.trace_sum]
      have hdiag : ∀ t : FullBodyIndex d,
          (((((a 0) ^ (t.1 0) * (a 1) ^ (t.1 1) * (a 2) ^ (t.1 2) *
            ((Nat.factorial d : ℝ) /
              ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℝ)) : ℝ) : ℂ) •
            symPauliOp N (liftCount3 hd t)) *
          ∑ t' : FullBodyIndex d,
            (((a 0) ^ (t'.1 0) * (a 1) ^ (t'.1 1) * (a 2) ^ (t'.1 2) *
              ((Nat.factorial d : ℝ) /
                ((Nat.factorial (t'.1 0) * Nat.factorial (t'.1 1) * Nat.factorial (t'.1 2) : ℕ) : ℝ)) : ℝ) : ℂ) •
              symPauliOp N (liftCount3 hd t')).trace =
          (2 : ℂ) ^ N * (((N.choose n : ℝ)⁻¹ : ℝ) : ℂ) *
            (((a 0 ^ 2) ^ (t.1 0) * (a 1 ^ 2) ^ (t.1 1) * (a 2 ^ 2) ^ (t.1 2) *
              ((Nat.factorial d : ℝ) /
                ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℝ)) : ℝ) : ℂ) := by
        intro t
        rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single t]
        · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hbasis.1]
          simp only [↓reduceIte, smul_eq_mul]
          have hmult := card_countFiber_mul_factorials (liftCount3 hd t)
          have hprod4 : ∏ b : Fin 4, Nat.factorial ((liftCount3 hd t).1 b) =
              Nat.factorial n * (Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2)) := by
            simp only [liftCount3, Fin.prod_univ_four]
            have hsub : N - d = n := by omega
            rw [hsub]; ring
          rw [hprod4] at hmult
          have hch := Nat.choose_mul_factorial_mul_factorial (le_of_lt hn)
          have hrel_nat : (countFiber (liftCount3 hd t)).card *
              (Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2)) =
              N.choose n * Nat.factorial d := by
            have h1 : Nat.factorial n * ((countFiber (liftCount3 hd t)).card *
                (Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2))) =
                Nat.factorial n * (N.choose n * Nat.factorial d) := by
              have hl : Nat.factorial n * ((countFiber (liftCount3 hd t)).card *
                  (Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2))) =
                  Nat.factorial N := by linarith [hmult]
              have hr : Nat.factorial n * (N.choose n * Nat.factorial d) = Nat.factorial N := by
                dsimp only [d]; linarith [hch]
              rw [hl, hr]
            exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h1
          have hrelC : ((countFiber (liftCount3 hd t)).card : ℂ) *
              ((Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) * (Nat.factorial (t.1 2) : ℂ)) =
              (N.choose n : ℂ) * (Nat.factorial d : ℂ) := by exact_mod_cast hrel_nat
          have hcne : ((countFiber (liftCount3 hd t)).card : ℂ) ≠ 0 := by
            exact_mod_cast (card_countFiber_pos _).ne'
          have hch_ne : (N.choose n : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (le_of_lt hn)).ne'
          have hd_ne : (Nat.factorial d : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
          have hden_ne : (Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) *
              (Nat.factorial (t.1 2) : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
              (by exact_mod_cast Nat.factorial_ne_zero _))
              (by exact_mod_cast Nat.factorial_ne_zero _)
          push_cast
          field_simp [hcne, hch_ne, hd_ne, hden_ne]
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm (t.1 0) 2, mul_comm (t.1 1) 2,
            mul_comm (t.1 2) 2, pow_mul, pow_mul, pow_mul]
          linear_combination ((a 0 : ℂ) ^ 2) ^ t.1 0 * ((a 1 : ℂ) ^ 2) ^ t.1 1 *
            ((a 2 : ℂ) ^ 2) ^ t.1 2 * hrelC.symm
        · intro t' _ ht'
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hbasis.1]
          have hne_c : liftCount3 hd t ≠ liftCount3 hd t' := by
            intro heq; apply ht'; apply Subtype.ext; funext b
            have hb := congrArg (fun x : CountTuple4 N => x.1 b.succ) heq
            fin_cases b <;> exact hb.symm
          simp [hne_c]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl (fun t _ => hdiag t), ← Finset.mul_sum]
      have hmult_sum : ∑ t : FullBodyIndex d,
          (((a 0 ^ 2) ^ (t.1 0) * (a 1 ^ 2) ^ (t.1 1) * (a 2 ^ 2) ^ (t.1 2) *
            ((Nat.factorial d : ℝ) /
              ((Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
        have htot : (∑ u : Fin d → Fin 3, ∏ i : Fin d, ((a (u i) ^ 2 : ℝ) : ℂ)) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Fin 3) => ((a b ^ 2 : ℝ) : ℂ))]
          have hsum3 : ∑ b : Fin 3, ((a b ^ 2 : ℝ) : ℂ) = 1 := by
            simp only [Fin.sum_univ_three]
            exact_mod_cast ha
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum3, one_pow]
        rw [← htot]
        let counts3 : (Fin d → Fin 3) → FullBodyIndex d := fun u =>
          ⟨fun b => (Finset.univ.filter (fun i : Fin d => u i = b)).card, by
            have h := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ)
              (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
            simpa [Finset.card_univ] using h.symm⟩
        conv_rhs =>
          rw [← Finset.sum_fiberwise_of_maps_to (g := counts3)
            (t := (Finset.univ : Finset (FullBodyIndex d))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hval : ∀ u ∈ Finset.univ.filter (fun u : Fin d → Fin 3 => counts3 u = t),
            (∏ i : Fin d, ((a (u i) ^ 2 : ℝ) : ℂ)) =
              (((a 0 ^ 2) ^ (t.1 0) * (a 1 ^ 2) ^ (t.1 1) * (a 2 ^ 2) ^ (t.1 2) : ℝ) : ℂ) := by
          intro u hu
          have hut := (Finset.mem_filter.mp hu).2
          rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
            (t := (Finset.univ : Finset (Fin 3))) (g := u) (fun _ _ => Finset.mem_univ _)]
          have hconst_b : ∀ b : Fin 3,
              ∏ i ∈ Finset.univ.filter (fun i : Fin d => u i = b), ((a (u i) ^ 2 : ℝ) : ℂ) =
                ((a b ^ 2 : ℝ) : ℂ) ^ (t.1 b) := by
            intro b
            have hb : (Finset.univ.filter (fun i : Fin d => u i = b)).card = t.1 b := by
              simpa [counts3] using congrArg (fun x : FullBodyIndex d => x.1 b) hut
            calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => u i = b), ((a (u i) ^ 2 : ℝ) : ℂ)
                = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => u i = b), ((a b ^ 2 : ℝ) : ℂ) :=
                  Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
              _ = ((a b ^ 2 : ℝ) : ℂ) ^ (t.1 b) := by rw [Finset.prod_const, hb]
          simp_rw [hconst_b, Fin.prod_univ_three]
          push_cast; ring
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        -- Fiber cardinality equals `d! / (t0! t1! t2!)`:
        let t4 : CountTuple4 d := liftCount3 le_rfl t
        have hfib_card : (Finset.univ.filter (fun u : Fin d → Fin 3 => counts3 u = t)).card =
            (countFiber t4).card := by
          refine Finset.card_bij (fun (u : Fin d → Fin 3) _ => fun i : Fin d => (u i).succ) ?_ ?_ ?_
          · intro u hu
            simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            ext b; fin_cases b
            · simp [wordCounts, t4, liftCount3, Fin.succ_ne_zero]
            · have hb := congrArg (fun x : FullBodyIndex d => x.1 0) hu
              change (Finset.univ.filter (fun i : Fin d => (u i).succ = (0 : Fin 3).succ)).card = t.1 0
              simp only [Fin.succ_inj]; exact hb
            · have hb := congrArg (fun x : FullBodyIndex d => x.1 1) hu
              change (Finset.univ.filter (fun i : Fin d => (u i).succ = (1 : Fin 3).succ)).card = t.1 1
              simp only [Fin.succ_inj]; exact hb
            · have hb := congrArg (fun x : FullBodyIndex d => x.1 2) hu
              change (Finset.univ.filter (fun i : Fin d => (u i).succ = (2 : Fin 3).succ)).card = t.1 2
              simp only [Fin.succ_inj]; exact hb
          · intro u₁ _ u₂ _ h; funext i; exact Fin.succ_injective _ (congrFun h i)
          · intro w hw
            simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            have hno0 : ∀ i : Fin d, w i ≠ 0 := by
              intro i hi
              have h0 := congrArg (fun x : CountTuple4 d => x.1 0) hw
              simp only [wordCounts, t4, liftCount3, Nat.sub_self] at h0
              have hmem : i ∈ Finset.univ.filter (fun k : Fin d => w k = 0) := by simp [hi]
              exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
            refine ⟨fun i => (w i).pred (hno0 i), ?_, funext fun i => Fin.succ_pred (w i) (hno0 i)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext b
            have hb := congrArg (fun x : CountTuple4 d => x.1 b.succ) hw
            have hfilt : Finset.univ.filter (fun i : Fin d => (w i).pred (hno0 i) = b) =
                Finset.univ.filter (fun i : Fin d => w i = b.succ) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => by rw [← h, Fin.succ_pred], fun h => Fin.succ_injective _ (by rw [Fin.succ_pred, h])⟩
            simp only [counts3, hfilt]
            fin_cases b <;> simpa [wordCounts, t4, liftCount3] using hb
        have hmult := card_countFiber_mul_factorials t4
        have hprod4 : ∏ b : Fin 4, Nat.factorial (t4.1 b) =
            Nat.factorial (t.1 0) * Nat.factorial (t.1 1) * Nat.factorial (t.1 2) := by
          simp [t4, liftCount3, Fin.prod_univ_four, mul_assoc]
        rw [hprod4, ← hfib_card] at hmult
        have hmultC : (Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) *
            (Nat.factorial (t.1 2) : ℂ) *
            ((Finset.univ.filter (fun u : Fin d → Fin 3 => counts3 u = t)).card : ℂ) = (Nat.factorial d : ℂ) := by
          exact_mod_cast hmult
        have hden_ne : (Nat.factorial (t.1 0) : ℂ) * (Nat.factorial (t.1 1) : ℂ) *
            (Nat.factorial (t.1 2) : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
            (by exact_mod_cast Nat.factorial_ne_zero _))
            (by exact_mod_cast Nat.factorial_ne_zero _)
        push_cast
        field_simp [hden_ne]
        rw [← hmultC]; ring
      rw [hmult_sum, mul_one]
    dsimp only [ρ₀]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hO2_tr, smul_eq_mul]
    have h2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    push_cast; field_simp [h2]
  · -- Part 2: General-state upper bound `[Δ O]²_ρ ≤ 1` (since `O` is an average of Hermitian involutions `U_σ`, `I - O² ≥ 0`):
    intro n _hn a ha ρ hρ hρtr O
    have hprod_herm : (sameBasisProdOp N (N - n) a)ᴴ = sameBasisProdOp N (N - n) a := by
      unfold sameBasisProdOp; rw [tensorOp_conjTranspose]
      congr 1; funext k; split_ifs
      · exact hbloch_herm a
      · exact pauli1_herm 0
    have hprod_sq : sameBasisProdOp N (N - n) a * sameBasisProdOp N (N - n) a = 1 := by
      unfold sameBasisProdOp; rw [tensorOp_mul]
      ext x y; simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
      have h1 : ∀ k : Fin N,
          ((if k.val < N - n then blochOp a else pauli1 0) *
            (if k.val < N - n then blochOp a else pauli1 0)) = 1 := fun k => by
        split_ifs
        · exact hbloch_sq a ha
        · exact pauli1_sq 0
      simp_rw [h1]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ k : Fin N, x k ≠ y k := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨k, hk⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    -- Operator convexity: `(1 / N!) ∑_σ (U_σ - O)² ≥ 0` ⇒ `O² ≤ (1 / N!) ∑_σ U_σ² = 1`!
    let U : Equiv.Perm (Fin N) → Matrix (QubitBasis N) (QubitBasis N) ℂ :=
      fun σ => permMatrix N σ * sameBasisProdOp N (N - n) a * (permMatrix N σ)ᴴ
    have hU_herm : ∀ σ, (U σ)ᴴ = U σ := fun σ => by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hprod_herm, Matrix.mul_assoc]
    have hU_sq : ∀ σ, U σ * U σ = 1 := fun σ => by
      dsimp only [U]
      calc (permMatrix N σ * sameBasisProdOp N (N - n) a * (permMatrix N σ)ᴴ) *
            (permMatrix N σ * sameBasisProdOp N (N - n) a * (permMatrix N σ)ᴴ)
          = permMatrix N σ * sameBasisProdOp N (N - n) a *
              ((permMatrix N σ)ᴴ * permMatrix N σ) * sameBasisProdOp N (N - n) a * (permMatrix N σ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = permMatrix N σ * (sameBasisProdOp N (N - n) a * sameBasisProdOp N (N - n) a) * (permMatrix N σ)ᴴ := by
            rw [permMatrix_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hprod_sq, Matrix.mul_one, permMatrix_mul_conjTranspose]
    have hO_avg : O = ((Nat.factorial N : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), U σ := rfl
    have hO_herm : Oᴴ = O := by
      rw [hO_avg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
      simp_rw [hU_herm]; simp
    have h1_sub_O2_psd : (1 - O * O).PosSemidef := by
      have hid : (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ) - O * O =
          ((Nat.factorial N : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), (U σ - O)ᴴ * (U σ - O) := by
        have hfac : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
        have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) = (Nat.factorial N : ℂ) := by
          rw [Fintype.card_perm, Fintype.card_fin]
        have hexp : ∀ σ : Equiv.Perm (Fin N),
            (U σ - O)ᴴ * (U σ - O) = 1 - U σ * O - O * U σ + O * O := fun σ => by
          rw [Matrix.conjTranspose_sub, hU_herm σ, hO_herm, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, hU_sq σ]
          abel
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
          ← Matrix.mul_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hcard]
        have hsumU : ∑ σ : Equiv.Perm (Fin N), U σ = (Nat.factorial N : ℂ) • O := by
          rw [hO_avg, smul_smul, mul_inv_cancel₀ hfac, one_smul]
        rw [hsumU, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_sub]
        simp_rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
        abel
      rw [hid]
      have hsum_psd : (∑ σ : Equiv.Perm (Fin N), (U σ - O)ᴴ * (U σ - O)).PosSemidef :=
        Finset.sum_induction _ (fun (M : Matrix (QubitBasis N) (QubitBasis N) ℂ) => M.PosSemidef)
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
          (fun σ _ => Matrix.posSemidef_conjTranspose_mul_self (U σ - O))
      have hpos : (0 : ℂ) ≤ ((Nat.factorial N : ℂ)⁻¹) := by
        have heq : ((Nat.factorial N : ℂ)⁻¹) = (((Nat.factorial N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [heq]; exact Complex.le_def.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _), rfl⟩
      exact hsum_psd.smul hpos
    -- `Tr((1 - O²) ρ) ≥ 0` because both `1 - O²` and `ρ` are PSD:
    have htr_nn : 0 ≤ ((1 - O * O) * ρ).trace.re := by
      let V := (hρ.isHermitian.eigenvectorUnitary : Matrix (QubitBasis N) (QubitBasis N) ℂ)
      let ev := hρ.isHermitian.eigenvalues
      have hev_nn : ∀ i, 0 ≤ ev i := hρ.eigenvalues_nonneg
      have hρ_spec : ρ = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
        simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hρ.isHermitian.spectral_theorem
      let C : Matrix (QubitBasis N) (QubitBasis N) ℂ := Vᴴ * (1 - O * O) * V
      have hC_psd : C.PosSemidef := h1_sub_O2_psd.conjTranspose_mul_mul_same V
      have htr_eq : ((1 - O * O) * ρ).trace = ∑ i : QubitBasis N, C i i * (ev i : ℂ) := by
        calc ((1 - O * O) * ρ).trace
            = ((1 - O * O) * (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ)).trace := by rw [hρ_spec]
          _ = (Vᴴ * (1 - O * O) * V * Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
              rw [← Matrix.mul_assoc (1 - O * O), Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
          _ = (C * Matrix.diagonal (fun i => (ev i : ℂ))).trace := rfl
          _ = ∑ i : QubitBasis N, C i i * (ev i : ℂ) := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      rw [htr_eq, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hdiag : (0 : ℂ) ≤ C i i := by
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single i 1)
        have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single i 1) = C i i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rwa [hval] at hq
      have hCii_re : 0 ≤ (C i i).re := (Complex.le_def.mp hdiag).1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg hCii_re (hev_nn i)
    have htr_re : ((1 - O * O) * ρ).trace.re = 1 - (O * O * ρ).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρtr, Complex.sub_re, Complex.one_re]
    nlinarith only [htr_nn, htr_re, sq_nonneg (O * ρ).trace.re]
  · -- Part 3: Multinomial totals `∑ |countFiber c| = 4^N` and `∑_{n=0} |countFiber| = 3^N`:
    constructor
    · have h := Finset.card_eq_sum_card_fiberwise (f := @wordCounts N)
        (s := (Finset.univ : Finset (Fin N → Fin 4)))
        (t := (Finset.univ : Finset (CountTuple4 N))) (fun _ _ => Finset.mem_univ _)
      simpa [countFiber, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h.symm
    · have h3 : Fintype.card (Fin N → Fin 3) = 3 ^ N := by simp
      rw [← h3]
      let counts3 : (Fin N → Fin 3) → FullBodyIndex N := fun u =>
        ⟨fun b => (Finset.univ.filter (fun i : Fin N => u i = b)).card, by
          have h := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ)
            (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)
          simpa [Finset.card_univ] using h.symm⟩
      have h := Finset.card_eq_sum_card_fiberwise (f := counts3)
        (s := (Finset.univ : Finset (Fin N → Fin 3)))
        (t := (Finset.univ : Finset (FullBodyIndex N))) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h
      rw [h]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine (Finset.card_bij (fun (u : Fin N → Fin 3) _ => fun i : Fin N => (u i).succ) ?_ ?_ ?_).symm
      · intro u hu
        simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        ext b; fin_cases b
        · simp [wordCounts, liftCount3, Fin.succ_ne_zero]
        · have hb := congrArg (fun x : FullBodyIndex N => x.1 0) hu
          change (Finset.univ.filter (fun i : Fin N => (u i).succ = (0 : Fin 3).succ)).card = t.1 0
          simp only [Fin.succ_inj]; exact hb
        · have hb := congrArg (fun x : FullBodyIndex N => x.1 1) hu
          change (Finset.univ.filter (fun i : Fin N => (u i).succ = (1 : Fin 3).succ)).card = t.1 1
          simp only [Fin.succ_inj]; exact hb
        · have hb := congrArg (fun x : FullBodyIndex N => x.1 2) hu
          change (Finset.univ.filter (fun i : Fin N => (u i).succ = (2 : Fin 3).succ)).card = t.1 2
          simp only [Fin.succ_inj]; exact hb
      · intro u₁ _ u₂ _ heq; funext i; exact Fin.succ_injective _ (congrFun heq i)
      · intro w hw
        simp only [countFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hno0 : ∀ i : Fin N, w i ≠ 0 := by
          intro i hi
          have h0 := congrArg (fun x : CountTuple4 N => x.1 0) hw
          simp only [wordCounts, liftCount3, Nat.sub_self] at h0
          have hmem : i ∈ Finset.univ.filter (fun k : Fin N => w k = 0) := by simp [hi]
          exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
        refine ⟨fun i => (w i).pred (hno0 i), ?_, funext fun i => Fin.succ_pred (w i) (hno0 i)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext b
        have hb := congrArg (fun x : CountTuple4 N => x.1 b.succ) hw
        have hfilt : Finset.univ.filter (fun i : Fin N => (w i).pred (hno0 i) = b) =
            Finset.univ.filter (fun i : Fin N => w i = b.succ) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by rw [← h, Fin.succ_pred], fun h => Fin.succ_injective _ (by rw [Fin.succ_pred, h])⟩
        simp only [counts3, hfilt]
        fin_cases b <;> simpa [wordCounts, liftCount3] using hb

end QatlibQuantumMeasurement.Papers.Toth10
