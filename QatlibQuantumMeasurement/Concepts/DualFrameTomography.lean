module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dual-Frame Linear Inversion for Quantum State Tomography

Shared finite-dimensional algebraic framework for informationally complete operator frames
`{M_i}_{i ∈ ι}` on `Matrix (Fin d) (Fin d) ℂ`, covering:

* Born-pairing maps `p_i(ρ) = Tr(M_i ρ)` and linear reconstruction `∑_i p_i(ρ) N_i`;
* unbiased observable estimation and informational completeness (injectivity);
* Gram / overlap matrix inversion `G_{ij} = Tr(M_i M_j)` and induced dual frames
  `N_i = ∑_j (G⁻¹)_{ij} M_j`;
* unitary / group-tomographic twirl frames (`κ⁻¹ ∑_g Tr(T(g)† A) T(g) = A`);
* Kronecker product factorization of overlap matrices and their inverses for local
  product measurements on composite systems.
-/

namespace QatlibQuantumMeasurement.Concepts.DualFrameTomography

open Matrix

section FrameCore

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Linear Born pairing `p_i(ρ) = Tr(M_i ρ)` of an operator family `M` with a matrix `ρ`. -/
public def bornProb (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i : ι) : ℂ :=
  (M i * ρ).trace

/-- Linear synthesis / state reconstruction `∑_i p_i N_i` from data `p` and dual operators `N`. -/
public def reconstruct (N : ι → Matrix (Fin d) (Fin d) ℂ) (p : ι → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, p i • N i

/-- Overlap (Gram) matrix `G_{ij} = Tr(M_i M_j)` of a finite operator family `M`. -/
public def overlapMatrix (M : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (M i * M j).trace

/-- Dual frame `N_i = ∑_j (Ginv)_{ij} M_j` induced by a left inverse `Ginv` of the overlap matrix. -/
public def dualFromInverse (Ginv : Matrix ι ι ℂ)
    (M : ι → Matrix (Fin d) (Fin d) ℂ) (i : ι) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ j, Ginv i j • M j

/-- `(M, N)` is a dual tomographic frame when every `d × d` complex matrix `A` is reconstructed
exactly from its Born pairings `Tr(M_i A)` via `∑_i Tr(M_i A) N_i = A`. -/
public def IsDualFrame (M N : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℂ, reconstruct N (bornProb M A) = A

omit [Fintype ι] in
/-- Linearity of the Born pairing in the state argument: `p_i(A + B) = p_i(A) + p_i(B)`. -/
public theorem bornProb_add (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (i : ι) :
    bornProb M (A + B) i = bornProb M A i + bornProb M B i := by
  simp [bornProb, mul_add, Matrix.trace_add]

omit [Fintype ι] in
/-- Homogeneity of the Born pairing in the state argument: `p_i(c • A) = c * p_i(A)`. -/
public theorem bornProb_smul (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (i : ι) :
    bornProb M (c • A) i = c * bornProb M A i := by
  simp [bornProb, Matrix.trace_smul, smul_eq_mul]

/-- Exact state reconstruction for any dual tomographic frame: `∑_i Tr(M_i ρ) N_i = ρ`. -/
public theorem reconstruct_bornProb {M N : ι → Matrix (Fin d) (Fin d) ℂ}
    (h : IsDualFrame M N) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    reconstruct N (bornProb M ρ) = ρ :=
  h ρ

/-- Unbiased linear estimator for any observable `O`: `Tr(O ρ) = ∑_i Tr(M_i ρ) Tr(O N_i)`. -/
public theorem expectation_eq_sum_bornProb {M N : ι → Matrix (Fin d) (Fin d) ℂ}
    (h : IsDualFrame M N) (O ρ : Matrix (Fin d) (Fin d) ℂ) :
    (O * ρ).trace = ∑ i, bornProb M ρ i * (O * N i).trace := by
  conv_lhs => rw [← h ρ]
  simp only [reconstruct, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- Informational completeness: if `(M, N)` is a dual tomographic frame, then two matrices with
identical Born pairings are equal. -/
public theorem bornProb_injective {M N : ι → Matrix (Fin d) (Fin d) ℂ}
    (h : IsDualFrame M N) {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (heq : bornProb M ρ = bornProb M σ) : ρ = σ := by
  rw [← h ρ, ← h σ, heq]

omit [Fintype ι] in
/-- Symmetry of the Hilbert–Schmidt overlap matrix: `(Tr(M_i M_j))ᵀ = (Tr(M_i M_j))`. -/
public theorem overlapMatrix_transpose (M : ι → Matrix (Fin d) (Fin d) ℂ) :
    (overlapMatrix M)ᵀ = overlapMatrix M := by
  ext i j
  simp only [Matrix.transpose_apply, overlapMatrix, Matrix.of_apply]
  exact Matrix.trace_mul_comm (M j) (M i)

/-- Dual-frame reconstruction on the span of `M`: if `overlapMatrix M * Ginv = 1`, then any
linear combination `A = ∑_k c_k M_k` is recovered identically by
`∑_i Tr(M_i A) (∑_j Ginv_{ij} M_j) = A`. -/
public theorem gram_dual_reconstruct_on_span [DecidableEq ι]
    {M : ι → Matrix (Fin d) (Fin d) ℂ} {Ginv : Matrix ι ι ℂ}
    (hinv : overlapMatrix M * Ginv = 1) (c : ι → ℂ) :
    reconstruct (dualFromInverse Ginv M) (bornProb M (∑ k, c k • M k)) = ∑ k, c k • M k := by
  have hborn : ∀ i, bornProb M (∑ k, c k • M k) i = ∑ k, c k * overlapMatrix M i k := by
    intro i
    simp only [bornProb, overlapMatrix, Matrix.of_apply, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  unfold reconstruct dualFromInverse
  calc ∑ i, bornProb M (∑ k, c k • M k) i • ∑ j, Ginv i j • M j
      = ∑ i, ∑ j, (bornProb M (∑ k, c k • M k) i * Ginv i j) • M j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
    _ = ∑ j, (∑ i, bornProb M (∑ k, c k • M k) i * Ginv i j) • M j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ j, c j • M j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        calc ∑ i, bornProb M (∑ k, c k • M k) i * Ginv i j
            = ∑ i, (∑ k, c k * overlapMatrix M i k) * Ginv i j := by
              refine Finset.sum_congr rfl fun i _ => by rw [hborn i]
          _ = ∑ i, ∑ k, c k * (overlapMatrix M i k * Ginv i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k, c k * ∑ i, overlapMatrix M k i * Ginv i j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have htr : overlapMatrix M i k = overlapMatrix M k i := by
                simp only [overlapMatrix, Matrix.of_apply]
                exact Matrix.trace_mul_comm (M i) (M k)
              rw [htr]
          _ = ∑ k, c k * (if k = j then (1 : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hentry : (∑ i, overlapMatrix M k i * Ginv i j) =
                  (if k = j then (1 : ℂ) else 0) := by
                have h := congrFun (congrFun hinv k) j
                simpa [Matrix.mul_apply, Matrix.one_apply] using h
              rw [hentry]
          _ = c j := by simp

/-- If `M` spans `Matrix (Fin d) (Fin d) ℂ` and `overlapMatrix M * Ginv = 1`,
then `(M, dualFromInverse Ginv M)` is a dual tomographic frame. -/
public theorem gram_dual_isDualFrame_of_span [DecidableEq ι]
    {M : ι → Matrix (Fin d) (Fin d) ℂ} {Ginv : Matrix ι ι ℂ}
    (hinv : overlapMatrix M * Ginv = 1)
    (hspan : ∀ A : Matrix (Fin d) (Fin d) ℂ, ∃ c : ι → ℂ, A = ∑ k, c k • M k) :
    IsDualFrame M (dualFromInverse Ginv M) := by
  intro A
  obtain ⟨c, rfl⟩ := hspan A
  exact gram_dual_reconstruct_on_span hinv c

/-- Group-tomographic / Schur-orthogonality dual frame: if a finite operator family `T` satisfies
the entrywise Schur orthogonality relation
`∑_g T(g)_{ij} conj(T(g)_{kl}) = κ δ_{ik} δ_{jl}` with `κ ≠ 0`, then
`M_g = T(g)†` and `N_g = κ⁻¹ T(g)` form a dual tomographic frame (`A = κ⁻¹ ∑_g Tr(T(g)† A) T(g)`). -/
public theorem schur_orthogonality_isDualFrame
    (T : ι → Matrix (Fin d) (Fin d) ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (horth : ∀ i j k l : Fin d,
      (∑ g : ι, T g i j * star (T g k l)) =
        κ * (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) :
    IsDualFrame (fun g => (T g)ᴴ) (fun g => κ⁻¹ • T g) := by
  intro A
  ext i j
  simp only [reconstruct, bornProb, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : (∑ g : ι, (∑ l : Fin d, ∑ k : Fin d, star (T g k l) * A k l) * (κ⁻¹ * T g i j)) =
      κ⁻¹ * ∑ l : Fin d, ∑ k : Fin d, A k l * ∑ g : ι, T g i j * star (T g k l) := by
    calc ∑ g : ι, (∑ l : Fin d, ∑ k : Fin d, star (T g k l) * A k l) * (κ⁻¹ * T g i j)
        = ∑ g : ι, ∑ l : Fin d, ∑ k : Fin d,
            κ⁻¹ * (A k l * (T g i j * star (T g k l))) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ l : Fin d, ∑ k : Fin d, ∑ g : ι,
            κ⁻¹ * (A k l * (T g i j * star (T g k l))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = κ⁻¹ * ∑ l : Fin d, ∑ k : Fin d, A k l * ∑ g : ι, T g i j * star (T g k l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]
  have h2 : (∑ l : Fin d, ∑ k : Fin d, A k l * ∑ g : ι, T g i j * star (T g k l)) =
      κ * A i j := by
    calc ∑ l : Fin d, ∑ k : Fin d, A k l * ∑ g : ι, T g i j * star (T g k l)
        = ∑ l : Fin d, ∑ k : Fin d,
            A k l * (κ * (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [horth i j k l]
      _ = ∑ l : Fin d, A i l * (κ * (if j = l then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          trans A i l * (κ * (if i = i then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0))
          · exact Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
              (fun h => by simp at h)
          · simp
      _ = A i j * κ := by
          trans A i j * (κ * (if j = j then (1 : ℂ) else 0))
          · exact Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
              (fun h => by simp at h)
          · simp
      _ = κ * A i j := mul_comm _ _
  rw [h2]
  field_simp

end FrameCore

section KroneckerFactorization

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d₁ d₂ : ℕ}

/-- Explicit Kronecker product `(A ⊗ B)_{(i₁,i₂),(j₁,j₂)} = A_{i₁,j₁} * B_{i₂,j₂}`. -/
public def kron {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) : Matrix (m₁ × m₂) (n₁ × n₂) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Mixed-product property of the Kronecker product:
`(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`. -/
public theorem kron_mul_kron {m₁ k₁ n₁ m₂ k₂ n₂ : Type*} [Fintype k₁] [Fintype k₂]
    (A : Matrix m₁ k₁ ℂ) (B : Matrix m₂ k₂ ℂ)
    (C : Matrix k₁ n₁ ℂ) (D : Matrix k₂ n₂ ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext i j
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

omit [Fintype ι₁] [Fintype ι₂] in
/-- Kronecker product of identity matrices is the identity matrix: `1 ⊗ 1 = 1`. -/
public theorem kron_one_one [DecidableEq ι₁] [DecidableEq ι₂] :
    kron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- Trace multiplicativity for Kronecker products:
`Tr((A ⊗ B)(C ⊗ D)) = Tr(A C) * Tr(B D)`. -/
public theorem trace_kron_mul
    (A C : Matrix (Fin d₁) (Fin d₁) ℂ) (B D : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (kron A B * kron C D).trace = (A * C).trace * (B * D).trace := by
  rw [kron_mul_kron]
  simp only [Matrix.trace, Matrix.diag, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

omit [Fintype ι₁] [Fintype ι₂] in
/-- Overlap matrix of a two-system product measurement factorizes as the Kronecker product
of the single-system overlap matrices. -/
public theorem overlapMatrix_kron
    (M₁ : ι₁ → Matrix (Fin d₁) (Fin d₁) ℂ)
    (M₂ : ι₂ → Matrix (Fin d₂) (Fin d₂) ℂ)
    (a b : ι₁ × ι₂) :
    (kron (M₁ a.1) (M₂ a.2) * kron (M₁ b.1) (M₂ b.2)).trace =
      kron (overlapMatrix M₁) (overlapMatrix M₂) a b := by
  rw [trace_kron_mul]
  rfl

/-- Kronecker product of inverses is an inverse of the Kronecker product:
`(G₁⁻¹ ⊗ G₂⁻¹) (G₁ ⊗ G₂) = I`. -/
public theorem kron_left_inv [DecidableEq ι₁] [DecidableEq ι₂]
    {G₁ G₁inv : Matrix ι₁ ι₁ ℂ} {G₂ G₂inv : Matrix ι₂ ι₂ ℂ}
    (h₁ : G₁inv * G₁ = 1) (h₂ : G₂inv * G₂ = 1) :
    kron G₁inv G₂inv * kron G₁ G₂ = 1 := by
  rw [kron_mul_kron, h₁, h₂, kron_one_one]

end KroneckerFactorization

end QatlibQuantumMeasurement.Concepts.DualFrameTomography

end
