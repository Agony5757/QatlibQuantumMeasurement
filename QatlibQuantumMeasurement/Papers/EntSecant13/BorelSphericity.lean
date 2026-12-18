module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import QatlibQuantumMeasurement.Papers.EntSecant13.SubsystemReduction
public import QatlibQuantumMeasurement.Papers.EntSecant13.TwoParticleRank

@[expose] public section

/-!
# Borel group actions and sphericity classification (`EntSecant13`)

Section 6 and Theorem 6.1 of Sawicki–Tsanov (arXiv:1302.4459v1, PDF pp. 9–11) classify which of
the three coherent-state configurations carry a spherical action of the complex reductive group
`G` on `ℙ(H)` — that is, admit a dense projective orbit of a Borel subgroup `B ⊂ G`:

- **Distinguishable particles (`H₁ ⊗ ... ⊗ H_L`, `n_j ≥ 2`)**: spherical iff `L ≤ 2`.
- **Bosons (`S^L ℂⁿ`, `n ≥ 2`)**: spherical iff `L ≤ 2`.
- **Fermions (`Λ^L ℂⁿ`, `1 ≤ L ≤ n`)**: spherical for `L ≤ 2` (and `n - L ≤ 2` via Hodge duality,
  proved in `HodgeDuality.lean`) and non-spherical whenever `L ≥ 3` and `n - L ≥ 3`.

We formalize the standard upper-triangular Borel subgroup `BorelMatrix n ⊂ GL_n(ℂ)`, prove the
positive sphericity results for `L = 1` and `L = 2` via explicit trailing-minor Schur-complement
factorizations (general, complex symmetric, and complex skew-symmetric), and prove non-sphericity
for all `L ≥ 3` (and `L ≥ 3, n - L ≥ 3` for fermions) via explicit pairs of same-weight
homogeneous `B`-semi-invariants:
- `(E², D₁₂ D₁₃ D₂₃)` on 3-tensors (covering both distinguishable and bosonic `L ≥ 3`), and
- `(ω₃₄₅² tr(H(ω)²), det(H(ω)_{{3,4,5},{0,1,2}}))` built from the `GL₆`-covariant Hitchin matrix
  `H(ω)` on `Λ³ ℂ⁶` (covering all fermionic `L ≥ 3, n - L ≥ 3`).
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix Topology

/-!
### Standard upper-triangular Borel subgroup `B_n ⊂ GL_n(ℂ)`
-/

/-- Case split for `Fin 2`. -/
private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- The standard upper-triangular Borel subgroup `B_n ⊂ GL_n(ℂ)`: upper-triangular complex `n × n`
matrices with nonzero diagonal entries. -/
public abbrev BorelMatrix (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℂ // (∀ i j : Fin n, j < i → M i j = 0) ∧ (∀ i : Fin n, M i i ≠ 0)}

/-- Determinant of an upper-triangular complex matrix equals the product of its diagonal entries. -/
public theorem det_of_upperTriangular_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i j : Fin n, j < i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  exact Matrix.det_of_isUpperTriangular (fun {i j} hij => hU i j hij)

/-- Every matrix in `BorelMatrix n` has nonzero determinant. -/
public theorem borelMatrix_det_ne_zero {n : ℕ} (A : BorelMatrix n) : A.val.det ≠ 0 := by
  rw [det_of_upperTriangular_entries A.val A.property.1]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => A.property.2 i

/-- The identity matrix in `BorelMatrix n`. -/
public def borelOne (n : ℕ) : BorelMatrix n :=
  ⟨1, by
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp [ne_of_gt hij]
    · intro i
      simp⟩

/-- Product of two upper-triangular invertible matrices in `BorelMatrix n`. -/
public def borelMul {n : ℕ} (A B : BorelMatrix n) : BorelMatrix n :=
  ⟨A.val * B.val, by
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · rw [A.property.1 i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
        rw [B.property.1 k j hjk, mul_zero]
    · intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · exact mul_ne_zero (A.property.2 i) (B.property.2 i)
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [A.property.1 i k hlt, zero_mul]
        · rw [B.property.1 k i hgt, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h⟩

/-- Inverse of an upper-triangular invertible matrix stays in `BorelMatrix n`, with diagonal
entries `(A i i)⁻¹`. -/
public noncomputable def borelInv {n : ℕ} (A : BorelMatrix n) : BorelMatrix n :=
  ⟨A.val⁻¹, by
    have hunit : IsUnit A.val.det := isUnit_iff_ne_zero.mpr (borelMatrix_det_ne_zero A)
    have hmul : A.val * A.val⁻¹ = 1 := Matrix.mul_nonsing_inv A.val hunit
    have hlow : ∀ (d : ℕ) (i j : Fin n), n - 1 - i.val = d → j < i → A.val⁻¹ i j = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hd hij
        have heq := congr_fun (congr_fun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hij)] at heq
        have hsum : ∑ k : Fin n, A.val i k * A.val⁻¹ k j = A.val i i * A.val⁻¹ i j := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [A.property.1 i k hlt, zero_mul]
            · have hklt : n - 1 - k.val < d := by omega
              have hjk : j < k := lt_trans hij hgt
              rw [ih (n - 1 - k.val) hklt k j rfl hjk, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ i) h
        rw [hsum] at heq
        exact (mul_eq_zero.mp heq).resolve_left (A.property.2 i)
    have hzero : ∀ i j : Fin n, j < i → A.val⁻¹ i j = 0 := fun i j hij =>
      hlow (n - 1 - i.val) i j rfl hij
    refine ⟨hzero, ?_⟩
    intro i
    have heq := congr_fun (congr_fun hmul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at heq
    have hsum : ∑ k : Fin n, A.val i k * A.val⁻¹ k i = A.val i i * A.val⁻¹ i i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [A.property.1 i k hlt, zero_mul]
        · rw [hzero k i hgt, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [hsum] at heq
    intro h0
    rw [h0, mul_zero] at heq
    exact zero_ne_one heq⟩

/-- Diagonal entries of `A⁻¹` for `A ∈ BorelMatrix n`. -/
public theorem borelInv_diag {n : ℕ} (A : BorelMatrix n) (i : Fin n) :
    (borelInv A).val i i = (A.val i i)⁻¹ := by
  have hunit : IsUnit A.val.det := isUnit_iff_ne_zero.mpr (borelMatrix_det_ne_zero A)
  have hmul : A.val * A.val⁻¹ = 1 := Matrix.mul_nonsing_inv A.val hunit
  have heq := congr_fun (congr_fun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at heq
  have hsum : ∑ k : Fin n, A.val i k * A.val⁻¹ k i = A.val i i * A.val⁻¹ i i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [A.property.1 i k hlt, zero_mul]
      · have h0 : A.val⁻¹ k i = 0 := (borelInv A).property.1 k i hgt
        rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hsum] at heq
  exact eq_inv_of_mul_eq_one_right heq

/-!
### Functorial actions, subspaces, and projective sphericity
-/

/-- Coordinate formula for `tensorMap (fun j => (M j).mulVecLin)`. -/
public theorem tensorMap_mulVecLin_apply {L : ℕ} {n : Fin L → ℕ}
    (M : ∀ j : Fin L, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (ψ : GeneralTensor n) (z : ∀ j : Fin L, Fin (n j)) :
    tensorMap (fun j => (M j).mulVecLin) ψ z =
      ∑ y : (∀ j : Fin L, Fin (n j)), (∏ j : Fin L, M j (z j) (y j)) * ψ y := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (M j *ᵥ basisVectorN (y j)) (z j) = M j (z j) (y j)
  simp [Matrix.mulVec, dotProduct, basisVectorN]

/-- `tensorMap` with identical single-particle linear maps preserves symmetric tensors. -/
public theorem tensorMap_isSymmetric {L n : ℕ}
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) {ψ : BosonTensor L n}
    (hψ : IsSymmetricTensor ψ) :
    IsSymmetricTensor (tensorMap (fun _ : Fin L => f) ψ) := by
  intro σ z
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk]
  let e : (Fin L → Fin n) ≃ (Fin L → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro y _
  have hprod : (∏ j : Fin L, f (basisVectorN (e y j)) (z (σ j))) =
      ∏ j : Fin L, f (basisVectorN (y j)) (z j) := by
    change (∏ j : Fin L, f (basisVectorN (y (σ j))) (z (σ j))) = _
    exact Equiv.prod_comp σ (fun j => f (basisVectorN (y j)) (z j))
  have hsym : ψ (e y) = ψ y := hψ σ y
  rw [hprod, hsym]

/-- `tensorMap` with identical single-particle linear maps preserves alternating tensors. -/
public theorem tensorMap_isAlternating {L n : ℕ}
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) {ψ : FermionTensor L n}
    (hψ : IsAlternatingTensor ψ) :
    IsAlternatingTensor (tensorMap (fun _ : Fin L => f) ψ) := by
  intro σ z
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk]
  let e : (Fin L → Fin n) ≃ (Fin L → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
  rw [Finset.mul_sum, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro y _
  have hprod : (∏ j : Fin L, f (basisVectorN (e y j)) (z (σ j))) =
      ∏ j : Fin L, f (basisVectorN (y j)) (z j) := by
    change (∏ j : Fin L, f (basisVectorN (y (σ j))) (z (σ j))) = _
    exact Equiv.prod_comp σ (fun j => f (basisVectorN (y j)) (z j))
  have halt : ψ (e y) = (Equiv.Perm.sign σ : ℂ) * ψ y := hψ σ y
  rw [hprod, halt]
  ring

/-- The submodule of symmetric bosonic tensors `S^L(ℂⁿ) ⊆ BosonTensor L n`. -/
public def symmetricSubmodule (L n : ℕ) : Submodule ℂ (BosonTensor L n) where
  carrier := {ψ | IsSymmetricTensor ψ}
  add_mem' {ψ φ} hψ hφ σ z := by
    simp only [Pi.add_apply, hψ σ z, hφ σ z]
  zero_mem' σ z := by simp
  smul_mem' c {ψ} hψ σ z := by
    simp only [Pi.smul_apply, smul_eq_mul, hψ σ z]

/-- The submodule of alternating fermionic tensors `Λ^L(ℂⁿ) ⊆ FermionTensor L n`. -/
public def alternatingSubmodule (L n : ℕ) : Submodule ℂ (FermionTensor L n) where
  carrier := {ψ | IsAlternatingTensor ψ}
  add_mem' {ψ φ} hψ hφ := hψ.add hφ
  zero_mem' σ z := by simp
  smul_mem' c {ψ} hψ := hψ.smul c

/-- Product Borel action on distinguishable-particle tensors `H₁ ⊗ ... ⊗ H_L`. -/
public def borelActGeneral {L : ℕ} {n : Fin L → ℕ}
    (g : ∀ j : Fin L, BorelMatrix (n j)) : GeneralTensor n →ₗ[ℂ] GeneralTensor n :=
  tensorMap (fun j => (g j).val.mulVecLin)

/-- Diagonal Borel action on bosonic tensors `S^L(ℂⁿ)`. -/
public def borelActBoson (L n : ℕ) (g : BorelMatrix n) :
    BosonTensor L n →ₗ[ℂ] BosonTensor L n :=
  tensorMap (fun _ : Fin L => g.val.mulVecLin)

/-- Diagonal Borel action on fermionic tensors `Λ^L(ℂⁿ)`. -/
public def borelActFermion (L n : ℕ) (g : BorelMatrix n) :
    FermionTensor L n →ₗ[ℂ] FermionTensor L n :=
  tensorMap (fun _ : Fin L => g.val.mulVecLin)

/-- Lifted projective orbit of `ψ` under a linear group action `act`: all vectors lying on the
same projective rays as `act g ψ`. -/
public def ProjectiveOrbit {G V : Type*} [AddCommMonoid V] [Module ℂ V]
    (act : G → V →ₗ[ℂ] V) (ψ : V) : Set V :=
  {φ | ∃ (c : ℂ) (g : G), c ≠ 0 ∧ act g ψ = c • φ}

/-- A linear Borel action `act` on a complex state subspace `S ⊆ V` is **projectively spherical**
if there exists a nonzero state `ψ ∈ S` whose lifted projective `B`-orbit is dense in `S`. -/
public def IsSphericalOn {B V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (S : Submodule ℂ V) (act : B → V →ₗ[ℂ] V) : Prop :=
  ∃ ψ ∈ S, ψ ≠ 0 ∧ Dense {φ : S | (φ : V) ∈ ProjectiveOrbit act ψ}

/-- Sphericity of `GL(H₁) × ... × GL(H_L)` acting on `ℙ(H₁ ⊗ ... ⊗ H_L)`. -/
public def IsSphericalDistinguishable {L : ℕ} (n : Fin L → ℕ) : Prop :=
  IsSphericalOn (⊤ : Submodule ℂ (GeneralTensor n)) (borelActGeneral (n := n))

/-- Sphericity of `GL_n(ℂ)` acting on `ℙ(S^L ℂⁿ)`. -/
public def IsSphericalBoson (L n : ℕ) : Prop :=
  IsSphericalOn (symmetricSubmodule L n) (borelActBoson L n)

/-- Sphericity of `GL_n(ℂ)` acting on `ℙ(Λ^L ℂⁿ)`. -/
public def IsSphericalFermion (L n : ℕ) : Prop :=
  IsSphericalOn (alternatingSubmodule L n) (borelActFermion L n)

/-- **Universal non-sphericity criterion:** if two continuous homogeneous `B`-semi-invariants
`P, Q : V → ℂ` of the same degree `d` and the same character `χ : B → ℂ` are non-proportional
on `S`, then no projective `B`-orbit can be dense in `S`. -/
public theorem not_isSphericalOn_of_same_weight_semiInvariants
    {B V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (S : Submodule ℂ V) (act : B → V →ₗ[ℂ] V)
    (P Q : V → ℂ) (d : ℕ) (χ : B → ℂ)
    (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hP_hom : ∀ (c : ℂ) (φ : V), P (c • φ) = c ^ d * P φ)
    (hQ_hom : ∀ (c : ℂ) (φ : V), Q (c • φ) = c ^ d * Q φ)
    (hP_semi : ∀ (b : B) (φ : V), φ ∈ S → P (act b φ) = χ b * P φ)
    (hQ_semi : ∀ (b : B) (φ : V), φ ∈ S → Q (act b φ) = χ b * Q φ)
    {u w : V} (hu : u ∈ S) (hw : w ∈ S) (hsep : P u * Q w ≠ P w * Q u) :
    ¬ IsSphericalOn S act := by
  rintro ⟨ψ, hψS, _, hdense⟩
  let O : Set S := {φ : S | (φ : V) ∈ ProjectiveOrbit act ψ}
  by_cases hPQ0 : P ψ = 0 ∧ Q ψ = 0
  · have hP0 : ∀ φ ∈ O, P (φ : V) = 0 := by
      rintro φ ⟨c, b, hc, hact⟩
      have h1 : c ^ d * P (φ : V) = 0 := by
        rw [← hP_hom c (φ : V), ← hact, hP_semi b ψ hψS, hPQ0.1, mul_zero]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hc)
    have hclosed : IsClosed {φ : S | P (φ : V) = 0} :=
      isClosed_eq (hP_cont.comp continuous_subtype_val) continuous_const
    have hall : ∀ φ : S, P (φ : V) = 0 := by
      have hsub : Set.univ ⊆ {φ : S | P (φ : V) = 0} := by
        rw [← hdense.closure_eq]
        exact hclosed.closure_subset_iff.mpr hP0
      intro φ
      exact hsub (Set.mem_univ φ)
    have hPu : P u = 0 := hall ⟨u, hu⟩
    have hPw : P w = 0 := hall ⟨w, hw⟩
    apply hsep
    rw [hPu, hPw, zero_mul, zero_mul]
  · let F : S → ℂ := fun φ => P (φ : V) * Q ψ - Q (φ : V) * P ψ
    have hF0 : ∀ φ ∈ O, F φ = 0 := by
      rintro φ ⟨c, b, hc, hact⟩
      have h1 : c ^ d * F φ = 0 := by
        have hPeq : c ^ d * P (φ : V) = χ b * P ψ := by
          rw [← hP_hom c (φ : V), ← hact, hP_semi b ψ hψS]
        have hQeq : c ^ d * Q (φ : V) = χ b * Q ψ := by
          rw [← hQ_hom c (φ : V), ← hact, hQ_semi b ψ hψS]
        calc
          c ^ d * F φ = (c ^ d * P (φ : V)) * Q ψ - (c ^ d * Q (φ : V)) * P ψ := by
            dsimp [F]; ring
          _ = (χ b * P ψ) * Q ψ - (χ b * Q ψ) * P ψ := by rw [hPeq, hQeq]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hc)
    have hF_cont : Continuous F :=
      ((hP_cont.comp continuous_subtype_val).mul continuous_const).sub
        ((hQ_cont.comp continuous_subtype_val).mul continuous_const)
    have hclosed : IsClosed {φ : S | F φ = 0} := isClosed_eq hF_cont continuous_const
    have hall : ∀ φ : S, F φ = 0 := by
      have hsub : Set.univ ⊆ {φ : S | F φ = 0} := by
        rw [← hdense.closure_eq]
        exact hclosed.closure_subset_iff.mpr hF0
      intro φ
      exact hsub (Set.mem_univ φ)
    have hFu : P u * Q ψ = Q u * P ψ := sub_eq_zero.mp (hall ⟨u, hu⟩)
    have hFw : P w * Q ψ = Q w * P ψ := sub_eq_zero.mp (hall ⟨w, hw⟩)
    have hmulQ : (P u * Q w - P w * Q u) * Q ψ = 0 := by
      calc
        (P u * Q w - P w * Q u) * Q ψ = (P u * Q ψ) * Q w - (P w * Q ψ) * Q u := by ring
        _ = (Q u * P ψ) * Q w - (Q w * P ψ) * Q u := by rw [hFu, hFw]
        _ = 0 := by ring
    have hmulP : (P u * Q w - P w * Q u) * P ψ = 0 := by
      calc
        (P u * Q w - P w * Q u) * P ψ = P u * (Q w * P ψ) - P w * (Q u * P ψ) := by ring
        _ = P u * (P w * Q ψ) - P w * (P u * Q ψ) := by rw [← hFw, ← hFu]
        _ = 0 := by ring
    apply hsep
    apply sub_eq_zero.mp
    by_cases hP : P ψ = 0
    · have hQ : Q ψ ≠ 0 := fun hQ => hPQ0 ⟨hP, hQ⟩
      exact (mul_eq_zero.mp hmulQ).resolve_right hQ
    · exact (mul_eq_zero.mp hmulP).resolve_right hP

/-!
### Universal small-perturbation lemma for density of nonvanishing-minor loci
-/

/-- If `P r, Q r` is a finite family of square complex matrices with every `det (Q r) ≠ 0`, then
there exist arbitrarily small real `t > 0` such that `det (P r + t • Q r) ≠ 0` for all `r`. -/
private theorem exists_small_real_det_add_smul_ne_zero {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (P Q : ∀ r : ι, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (hQ : ∀ r : ι, (Q r).det ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∀ r : ι, (P r + (t : ℂ) • Q r).det ≠ 0 := by
  classical
  let poly (r : ι) : Polynomial ℂ :=
    (Matrix.of fun i j : Fin (d r) =>
      Polynomial.C (P r i j) + Polynomial.X * Polynomial.C (Q r i j)).det
  have heval (r : ι) (z : ℂ) :
      (poly r).eval z = (P r + z • Q r).det := by
    change (Polynomial.evalRingHom z)
      (Matrix.of fun i j : Fin (d r) =>
        Polynomial.C (P r i j) + Polynomial.X * Polynomial.C (Q r i j)).det = _
    rw [(Polynomial.evalRingHom z).map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    ring
  have hpoly_ne (r : ι) : poly r ≠ 0 := by
    have hcont : Continuous (fun s : ℂ => (s • P r + Q r).det) := by
      have hrew : (fun s : ℂ => (s • P r + Q r).det) =
          fun s => ∑ σ : Equiv.Perm (Fin (d r)),
            (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (d r), (s * P r (σ i) i + Q r (σ i) i) := by
        funext s; rw [Matrix.det_apply']; rfl
      rw [hrew]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
      refine continuous_finsetProd _ fun i _ =>
        (continuous_id.mul continuous_const).add continuous_const
    have h0 : ((0 : ℂ) • P r + Q r).det ≠ 0 := by simpa using hQ r
    have hnhds : ∀ᶠ s in nhds (0 : ℂ), (s • P r + Q r).det ≠ 0 :=
      hcont.continuousAt.eventually_ne h0
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨δ, hδ, hball⟩
    let s0 : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hs0_ne : s0 ≠ 0 := by
      simp only [s0, ne_eq, Complex.ofReal_eq_zero]
      linarith
    have hs0_dist : dist s0 0 < δ := by
      simp only [s0, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      linarith
    have hdet_ne : (s0 • P r + Q r).det ≠ 0 := hball hs0_dist
    have hscale : (P r + s0⁻¹ • Q r).det = (s0⁻¹) ^ (d r) * (s0 • P r + Q r).det := by
      have hmat : P r + s0⁻¹ • Q r = s0⁻¹ • (s0 • P r + Q r) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hs0_ne]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
    intro hzero
    have hval := heval r s0⁻¹
    rw [hzero, Polynomial.eval_zero, hscale] at hval
    exact mul_ne_zero (pow_ne_zero (d r) (inv_ne_zero hs0_ne)) hdet_ne hval.symm
  let F : Polynomial ℂ := ∏ r : ι, poly r
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hpoly_ne r
  let pts : ℕ → ℝ := fun k => ε / ((k : ℝ) + 2)
  have hpts_inj : Function.Injective (fun k : ℕ => (pts k : ℂ)) := by
    intro a b hab
    have hreal : pts a = pts b := Complex.ofReal_injective hab
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have h1 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
      have h2 := congrArg (fun x => x * (((a : ℝ) + 2) * ((b : ℝ) + 2))) hreal
      dsimp [pts] at h2
      field_simp [ne_of_gt ha, ne_of_gt hb] at h2
      nlinarith
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  have hex : ∃ k : ℕ, (pts k : ℂ) ∉ F.roots.toFinset := by
    by_contra hall
    push Not at hall
    have hle : (Finset.range (F.roots.toFinset.card + 1)).card ≤ F.roots.toFinset.card := by
      calc
        (Finset.range (F.roots.toFinset.card + 1)).card
          = ((Finset.range (F.roots.toFinset.card + 1)).image (fun k : ℕ => (pts k : ℂ))).card :=
            (Finset.card_image_of_injective _ hpts_inj).symm
        _ ≤ F.roots.toFinset.card := Finset.card_le_card (by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
            exact hall k)
    rw [Finset.card_range] at hle
    omega
  rcases hex with ⟨k, hk⟩
  refine ⟨pts k, by dsimp [pts]; positivity, ?_, ?_⟩
  · dsimp [pts]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  · intro r hdet0
    apply hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    rw [heval r (pts k : ℂ)]
    exact hdet0

/-!
### Positive sphericity for `L = 1` (all three configurations)
-/

/-- For `n ≥ 1`, `B_n` acts transitively on `{v : Fin n → ℂ | v (Fin.last _) ≠ 0}` from the last
basis vector `e_{n-1}`. -/
private theorem borel_orbit_single_vector {m : ℕ} (v : Fin (m + 1) → ℂ)
    (hv : v (Fin.last m) ≠ 0) :
    ∃ A : BorelMatrix (m + 1), A.val *ᵥ basisVectorN (Fin.last m) = v := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j =>
    if j = Fin.last m then v i else if i = j then 1 else 0
  have hU : ∀ i j : Fin (m + 1), j < i → M i j = 0 := by
    intro i j hij
    have hj : j ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last i))
    simp [M, hj, ne_of_gt hij]
  have hD : ∀ i : Fin (m + 1), M i i ≠ 0 := by
    intro i
    by_cases hi : i = Fin.last m
    · subst hi; simp [M, hv]
    · simp [M, hi]
  refine ⟨⟨M, hU, hD⟩, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, basisVectorN, M]

/-- For `L = 1`, `GL_n(ℂ)` acts spherically on `ℙ(ℂⁿ)` whenever `n ≥ 1`. -/
public theorem isSpherical_distinguishable_one {n : Fin 1 → ℕ} (hn : 1 ≤ n 0) :
    IsSphericalDistinguishable n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n 0 ≠ 0) with ⟨m, hm⟩
  let last0 : Fin (n 0) := ⟨m, by omega⟩
  let ψ0 : GeneralTensor n := fun z => basisVectorN last0 (z 0)
  refine ⟨ψ0, Submodule.mem_top, ?_, ?_⟩
  · intro h0
    have := congr_fun h0 (fun j => Fin.cases last0 (fun i => Fin.elim0 i) j)
    simp [ψ0, basisVectorN] at this
  · rw [Metric.dense_iff]
    intro ⟨φ, _⟩ ε hε
    let lastIdx : ∀ j : Fin 1, Fin (n j) := fun j =>
      match j with | ⟨0, _⟩ => last0
    have hex : ∃ t : ℝ, 0 < t ∧ t < ε ∧ (φ lastIdx + (t : ℂ)) ≠ 0 := by
      by_cases h0 : φ lastIdx = 0
      · refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_⟩
        rw [h0, zero_add]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε))
      · by_cases hneg : φ lastIdx + ((ε / 2 : ℝ) : ℂ) = 0
        · refine ⟨ε / 4, by linarith, by linarith, ?_⟩
          intro h4
          have hsub : ((ε / 2 : ℝ) : ℂ) - ((ε / 4 : ℝ) : ℂ) = 0 := by linear_combination hneg - h4
          have hreal : ε / 2 - ε / 4 = 0 := Complex.ofReal_injective (by simpa using hsub)
          linarith
        · exact ⟨ε / 2, half_pos hε, half_lt_self hε, hneg⟩
    rcases hex with ⟨t, ht0, htε, hne⟩
    let φ' : GeneralTensor n := fun z => φ z + (t : ℂ) * ψ0 z
    refine ⟨⟨φ', Submodule.mem_top⟩, ?_, ?_⟩
    · change dist φ' φ < ε
      rw [dist_pi_lt_iff hε]
      intro z
      simp only [φ', dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
      have hψle : ‖ψ0 z‖ ≤ 1 := by
        dsimp [ψ0, basisVectorN]
        split_ifs <;> norm_num
      nlinarith
    · let e : Fin (n 0) ≃ Fin (m + 1) := finCongr hm
      let v : Fin (m + 1) → ℂ := fun i => φ' (fun j => match j with | ⟨0, _⟩ => e.symm i)
      have hv : v (Fin.last m) ≠ 0 := by
        have hval : v (Fin.last m) = φ lastIdx + (t : ℂ) := by
          have h1 : (fun j : Fin 1 => match j with | ⟨0, _⟩ => e.symm (Fin.last m)) = lastIdx := by
            funext j; fin_cases j; apply Fin.ext; simp [e, lastIdx, last0, Fin.last]
          dsimp [v]
          rw [h1]
          simp [φ', ψ0, basisVectorN, lastIdx]
        rw [hval]
        exact hne
      obtain ⟨A, hA⟩ := borel_orbit_single_vector v hv
      let M : Matrix (Fin (n 0)) (Fin (n 0)) ℂ := fun i j => A.val (e i) (e j)
      have hMU : ∀ i j : Fin (n 0), j < i → M i j = 0 := fun i j hij => A.property.1 (e i) (e j) hij
      have hMD : ∀ i : Fin (n 0), M i i ≠ 0 := fun i => A.property.2 (e i)
      let g : ∀ j : Fin 1, BorelMatrix (n j) := fun j =>
        match j with | ⟨0, _⟩ => ⟨M, hMU, hMD⟩
      refine ⟨1, g, one_ne_zero, ?_⟩
      rw [one_smul]
      funext z
      rw [borelActGeneral, tensorMap_mulVecLin_apply]
      have hsum : ∑ y : (∀ j : Fin 1, Fin (n j)), (∏ j : Fin 1, (g j).val (z j) (y j)) * ψ0 y =
          (g 0).val (z 0) last0 := by
        rw [Finset.sum_eq_single lastIdx]
        · simp [ψ0, basisVectorN, lastIdx]
        · intro y _ hne_y
          have hy0 : y 0 ≠ last0 := by
            intro h
            apply hne_y
            funext j; fin_cases j; exact h
          simp [ψ0, basisVectorN, hy0]
        · intro h
          exact absurd (Finset.mem_univ lastIdx) h
      rw [hsum]
      have hAi := congr_fun hA (e (z 0))
      have hMul : (A.val *ᵥ basisVectorN (Fin.last m)) (e (z 0)) = M (z 0) last0 := by
        simp [Matrix.mulVec, dotProduct, basisVectorN, M, e, last0, Fin.last]
      rw [hMul] at hAi
      have hgeq : (g 0).val (z 0) last0 = M (z 0) last0 := rfl
      rw [hgeq, hAi]
      dsimp [v]
      congr 1
      funext j
      fin_cases j
      simp [e]

/-- For `L = 1`, `GL_n(ℂ)` acts spherically on `ℙ(S¹ ℂⁿ)` whenever `n ≥ 1`. -/
public theorem isSpherical_boson_one {n : ℕ} (hn : 1 ≤ n) :
    IsSphericalBoson 1 n := by
  have hD := isSpherical_distinguishable_one (n := fun _ : Fin 1 => n) hn
  rcases hD with ⟨ψ0, _, hψ0, hdense⟩
  have hsym_all : ∀ φ : BosonTensor 1 n, IsSymmetricTensor φ := by
    intro φ σ z
    congr 1
    funext j
    have h0 : σ j = j := Subsingleton.elim _ _
    rw [h0]
  refine ⟨ψ0, hsym_all ψ0, hψ0, ?_⟩
  rw [Metric.dense_iff]
  intro ⟨φ, hφ⟩ ε hε
  rcases Metric.dense_iff.mp hdense ⟨φ, Submodule.mem_top⟩ ε hε with
    ⟨⟨φ', _⟩, hdist, c, g, hc, hact⟩
  refine ⟨⟨φ', hsym_all φ'⟩, hdist, c, g 0, hc, ?_⟩
  have hgeq : (fun _ : Fin 1 => (g 0).val.mulVecLin) = (fun j : Fin 1 => (g j).val.mulVecLin) := by
    funext j; fin_cases j; rfl
  change tensorMap (fun _ : Fin 1 => (g 0).val.mulVecLin) ψ0 = c • φ'
  rw [hgeq]
  exact hact

/-- For `L = 1`, `GL_n(ℂ)` acts spherically on `ℙ(Λ¹ ℂⁿ)` whenever `n ≥ 1`. -/
public theorem isSpherical_fermion_one {n : ℕ} (hn : 1 ≤ n) :
    IsSphericalFermion 1 n := by
  have hD := isSpherical_distinguishable_one (n := fun _ : Fin 1 => n) hn
  rcases hD with ⟨ψ0, _, hψ0, hdense⟩
  have halt_all : ∀ φ : FermionTensor 1 n, IsAlternatingTensor φ := by
    intro φ σ z
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp
  refine ⟨ψ0, halt_all ψ0, hψ0, ?_⟩
  rw [Metric.dense_iff]
  intro ⟨φ, hφ⟩ ε hε
  rcases Metric.dense_iff.mp hdense ⟨φ, Submodule.mem_top⟩ ε hε with
    ⟨⟨φ', _⟩, hdist, c, g, hc, hact⟩
  refine ⟨⟨φ', halt_all φ'⟩, hdist, c, g 0, hc, ?_⟩
  have hgeq : (fun _ : Fin 1 => (g 0).val.mulVecLin) = (fun j : Fin 1 => (g j).val.mulVecLin) := by
    funext j; fin_cases j; rfl
  change tensorMap (fun _ : Fin 1 => (g 0).val.mulVecLin) ψ0 = c • φ'
  rw [hgeq]
  exact hact

/-!
### Positive sphericity for `L = 2` (trailing-minor Schur complements)
-/

/-- The bottom-right `k × k` trailing submatrix of an `m × n` matrix. -/
private def trailingSub {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  M.submatrix (fun i : Fin k => ⟨m - k + i.val, by omega⟩)
    (fun j : Fin k => ⟨n - k + j.val, by omega⟩)

/-- Trailing submatrix distributes over left multiplication by an upper-triangular matrix. -/
private theorem trailingSub_mul_of_upper {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : ∀ i j : Fin m, j < i → A i j = 0)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    trailingSub hkm hkn (A * B) = trailingSub hkm hkm A * trailingSub hkm hkn B := by
  ext p q
  simp only [trailingSub, Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub : ∑ t : Fin m, A ⟨m - k + p.val, by omega⟩ t * B t ⟨n - k + q.val, by omega⟩ =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m => m - k ≤ t.val),
        A ⟨m - k + p.val, by omega⟩ t * B t ⟨n - k + q.val, by omega⟩ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    have hlt : t.val < m - k := by
      have : ¬ m - k ≤ t.val := by simpa using ht
      omega
    have hlt' : t < ⟨m - k + p.val, by omega⟩ := by
      change t.val < m - k + p.val; omega
    rw [hA _ _ hlt', zero_mul]
  rw [hsub]
  refine Finset.sum_bij (fun t ht => ⟨t.val - (m - k), by
      have := (Finset.mem_filter.mp ht).2; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Fin.ext (by omega)
  · intro s _
    refine ⟨⟨m - k + s.val, by have := s.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)
  · intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    have hidx : (⟨m - k + (t.val - (m - k)), by have := t.isLt; omega⟩ : Fin m) = t :=
      Fin.ext (by dsimp; omega)
    simp [hidx]

/-- Trailing submatrix distributes over right multiplication by the transpose of an
upper-triangular matrix. -/
private theorem trailingSub_mul_transpose_of_upper {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (X : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j : Fin n, j < i → C i j = 0) :
    trailingSub hkm hkn (X * Cᵀ) = trailingSub hkm hkn X * (trailingSub hkn hkn C)ᵀ := by
  ext p q
  simp only [trailingSub, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hsub : ∑ t : Fin n, X ⟨m - k + p.val, by omega⟩ t * C ⟨n - k + q.val, by omega⟩ t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => n - k ≤ t.val),
        X ⟨m - k + p.val, by omega⟩ t * C ⟨n - k + q.val, by omega⟩ t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    have hlt : t.val < n - k := by
      have : ¬ n - k ≤ t.val := by simpa using ht
      omega
    have hlt' : t < ⟨n - k + q.val, by omega⟩ := by
      change t.val < n - k + q.val; omega
    rw [hC _ _ hlt', mul_zero]
  rw [hsub]
  refine Finset.sum_bij (fun t ht => ⟨t.val - (n - k), by
      have := (Finset.mem_filter.mp ht).2; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Fin.ext (by omega)
  · intro s _
    refine ⟨⟨n - k + s.val, by have := s.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)
  · intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    have hidx : (⟨n - k + (t.val - (n - k)), by have := t.isLt; omega⟩ : Fin n) = t :=
      Fin.ext (by dsimp; omega)
    simp [hidx]

/-- Determinant of a `(k + 1) × (k + 1)` block-diagonal matrix with top-left block `T` and
bottom-right scalar `1` equals `T.det`. -/
private theorem det_append_one {k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ) :
    (Matrix.of fun i j : Fin (k + 1) =>
      Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => T i' j') j) i).det = T.det := by
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let B : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ := Matrix.fromBlocks T 0 0 1
  have hlast : e.symm (Fin.last k) = Sum.inr 0 := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Fin.ext
    simp [e, finSumFinEquiv, Fin.last]
  have hcast (t : Fin k) : e.symm t.castSucc = Sum.inl t := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Fin.ext
    simp [e, finSumFinEquiv]
  have hreindex : (Matrix.of fun i j : Fin (k + 1) =>
      Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => T i' j') j) i) = B.submatrix e.symm e.symm := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [B, hlast]
    · simp [B, hlast, hcast j']
    · simp [B, hlast, hcast i']
    · simp [B, hcast i', hcast j']
  rw [hreindex, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

/-- The trailing identity matrix of rank `min m n` sitting in the bottom-right corner. -/
private def trailingEye (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => if m - i.val = n - j.val then 1 else 0

/-- Trailing submatrix of `trailingEye m n` is the `k × k` identity matrix. -/
private theorem trailingSub_trailingEye {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    trailingSub hkm hkn (trailingEye m n) = 1 := by
  ext i j
  simp only [trailingSub, trailingEye, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
  have hiff : m - (m - k + i.val) = n - (n - k + j.val) ↔ i = j := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; subst h; omega
  by_cases hij : i = j
  · subst hij
    have h1 : m - (m - k + i.val) = n - (n - k + i.val) := by omega
    simp only [h1, ↓reduceIte]
  · have h1 := mt hiff.mp hij
    simp only [hij, h1, ↓reduceIte]

/-- Extending an upper-triangular invertible matrix `A' ∈ BorelMatrix m` by a top-right column `u`
and bottom-right diagonal entry `a ≠ 0`. -/
private def borelExtend {m : ℕ} (A' : BorelMatrix m) (u : Fin m → ℂ) (a : ℂ) (ha : a ≠ 0) :
    BorelMatrix (m + 1) :=
  ⟨Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases a (fun _ => 0) j)
      (fun i' => Fin.lastCases (u i') (fun j' => A'.val i' j') j) i, by
    refine ⟨?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _; simp
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (not_lt_of_ge (Fin.le_last i'.castSucc))
        · intro hij
          simp only [Matrix.of_apply, Fin.lastCases_castSucc]
          exact A'.property.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [ha]
      · simp [A'.property.2 i']⟩

/-- Schur-complement factorization for general `m × n` matrices with all trailing principal minors
nonzero: `M = A * trailingEye m n * Cᵀ` with `A ∈ BorelMatrix m`, `C ∈ BorelMatrix n`. -/
private theorem general_trailing_borel_factor :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ),
      (∀ (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n), (trailingSub hkm hkn M).det ≠ 0) →
      ∃ (A : BorelMatrix m) (C : BorelMatrix n),
        A.val * trailingEye m n * C.valᵀ = M
  | 0, n, M, _ =>
    ⟨borelOne 0, borelOne n, Matrix.ext fun i => Fin.elim0 i⟩
  | m + 1, 0, M, _ =>
    ⟨borelOne (m + 1), borelOne 0, Matrix.ext fun _ j => Fin.elim0 j⟩
  | m + 1, n + 1, M, hmin => by
    let d : ℂ := M (Fin.last m) (Fin.last n)
    have hd : d ≠ 0 := by
      have h1 := hmin 1 (by omega) (by omega)
      have heq : (trailingSub (by omega : 1 ≤ m + 1) (by omega : 1 ≤ n + 1) M).det = d := by
        rw [Matrix.det_unique]
        rfl
      rwa [heq] at h1
    let v : Fin m → ℂ := fun i => M i.castSucc (Fin.last n)
    let w : Fin n → ℂ := fun j => M (Fin.last m) j.castSucc
    let S : Matrix (Fin m) (Fin n) ℂ := fun i j => M i.castSucc j.castSucc - d⁻¹ * v i * w j
    let Astep : BorelMatrix (m + 1) := borelExtend (borelOne m) (fun i => d⁻¹ * v i) 1 one_ne_zero
    let Cstep : BorelMatrix (n + 1) := borelExtend (borelOne n) w d hd
    let Sblock : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ := fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => S i' j') j) i
    have hfactor_step : Astep.val * Sblock * Cstep.valᵀ = M := by
      ext i j
      rw [Matrix.mul_apply]
      have hmul_row (p : Fin (m + 1)) (q : Fin (n + 1)) :
          (Astep.val * Sblock) p q =
            Fin.lastCases (Fin.lastCases 1 (fun _ => 0) q)
              (fun p' => Fin.lastCases (d⁻¹ * v p') (fun q' => S p' q') q) p := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun p' => ?_) p <;>
          refine Fin.lastCases ?_ (fun q' => ?_) q
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne, Matrix.one_apply]
      simp_rw [hmul_row]
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;>
        refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [Cstep, borelExtend, borelOne, d]
      · simp [Cstep, borelExtend, borelOne, Matrix.one_apply, w]
      · simp [Cstep, borelExtend, borelOne, v]
        rw [mul_right_comm, inv_mul_cancel₀ hd, one_mul]
      · simp [Cstep, borelExtend, borelOne, Matrix.one_apply, S]
    have hSmin : ∀ (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n), (trailingSub hkm hkn S).det ≠ 0 := by
      intro k hkm hkn
      have hMdet := hmin (k + 1) (by omega) (by omega)
      have hsub_eq : trailingSub (by omega : k + 1 ≤ m + 1) (by omega : k + 1 ≤ n + 1) M =
          trailingSub (by omega : k + 1 ≤ m + 1) (by omega : k + 1 ≤ m + 1) Astep.val *
            trailingSub (by omega : k + 1 ≤ m + 1) (by omega : k + 1 ≤ n + 1) Sblock *
            (trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) Cstep.val)ᵀ := by
        rw [← hfactor_step,
          trailingSub_mul_transpose_of_upper _ _ _ Cstep.val Cstep.property.1,
          trailingSub_mul_of_upper _ _ Astep.val Astep.property.1 Sblock]
      have hSblock_sub :
          trailingSub (by omega : k + 1 ≤ m + 1) (by omega : k + 1 ≤ n + 1) Sblock =
            Matrix.of fun i j : Fin (k + 1) =>
              Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ => 0) j)
                (fun i' => Fin.lastCases 0 (fun j' => trailingSub hkm hkn S i' j') j) i := by
        ext i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last]
          have hi : (⟨m + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last]; omega)
          have hj : (⟨n + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_last]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last,
            Fin.lastCases_castSucc]
          have hi : (⟨m + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last]; omega)
          have hj : (⟨n + 1 - (k + 1) + j'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + j'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_last, Fin.lastCases_castSucc]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last,
            Fin.lastCases_castSucc]
          have hi : (⟨m + 1 - (k + 1) + i'.castSucc.val, by omega⟩ : Fin (m + 1)) =
              (⟨m - k + i'.val, by omega⟩ : Fin m).castSucc :=
            Fin.ext (by simp)
          have hj : (⟨n + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_last, Fin.lastCases_castSucc]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc]
          have hi : (⟨m + 1 - (k + 1) + i'.castSucc.val, by omega⟩ : Fin (m + 1)) =
              (⟨m - k + i'.val, by omega⟩ : Fin m).castSucc :=
            Fin.ext (by simp)
          have hj : (⟨n + 1 - (k + 1) + j'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + j'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_castSucc]
      rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, hSblock_sub, det_append_one] at hMdet
      intro h0
      rw [h0, mul_zero, zero_mul] at hMdet
      exact hMdet rfl
    obtain ⟨A', C', hSfac⟩ := general_trailing_borel_factor m n S hSmin
    refine ⟨borelMul Astep (borelExtend A' 0 1 one_ne_zero),
      borelMul Cstep (borelExtend C' 0 1 one_ne_zero), ?_⟩
    rw [← hfactor_step]
    have hSblock_eq : (borelExtend A' 0 1 one_ne_zero).val * trailingEye (m + 1) (n + 1) *
        (borelExtend C' 0 1 one_ne_zero).valᵀ = Sblock := by
      ext i j
      rw [Matrix.mul_apply]
      have h1 (p : Fin (m + 1)) (q : Fin (n + 1)) :
          ((borelExtend A' 0 1 one_ne_zero).val * trailingEye (m + 1) (n + 1)) p q =
            Fin.lastCases (Fin.lastCases 1 (fun _ => 0) q)
              (fun p' => Fin.lastCases 0 (fun q' => (A'.val * trailingEye m n) p' q') q) p := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun p' => ?_) p <;>
          refine Fin.lastCases ?_ (fun q' => ?_) q
        · simp [borelExtend, trailingEye]
        · simp [borelExtend, trailingEye]
          omega
        · simp [borelExtend, trailingEye]
          apply Finset.sum_eq_zero; intro r _; simp; omega
        · simp only [borelExtend, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            Pi.zero_apply, zero_mul, add_zero, Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro r _
          have heq : trailingEye (m + 1) (n + 1) r.castSucc q'.castSucc = trailingEye m n r q' := by
            simp only [trailingEye, Matrix.of_apply, Fin.val_castSucc]
            have hiff : m + 1 - r.val = n + 1 - q'.val ↔ m - r.val = n - q'.val := by omega
            by_cases h : m - r.val = n - q'.val
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]
          rw [heq]
      simp_rw [h1]
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;>
        refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [borelExtend, Sblock]
      · simp [borelExtend, Sblock]
      · simp [borelExtend, Sblock]
      · simp only [borelExtend, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, Pi.zero_apply, mul_zero, add_zero, Sblock]
        have heq := congr_fun (congr_fun hSfac i') j'
        simpa [Matrix.mul_apply] using heq
    calc
      (borelMul Astep (borelExtend A' 0 1 one_ne_zero)).val * trailingEye (m + 1) (n + 1) *
          (borelMul Cstep (borelExtend C' 0 1 one_ne_zero)).valᵀ
        = Astep.val * ((borelExtend A' 0 1 one_ne_zero).val * trailingEye (m + 1) (n + 1) *
            (borelExtend C' 0 1 one_ne_zero).valᵀ) * Cstep.valᵀ := by
          simp only [borelMul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Astep.val * Sblock * Cstep.valᵀ := by rw [hSblock_eq]

/-- Relating `borelActGeneral` on two-particle tensors to matrix congruence `A * M * Cᵀ`. -/
private theorem twoPartyToMatrix_borelAct {n₁ n₂ : ℕ}
    (A : BorelMatrix n₁) (C : BorelMatrix n₂) (ψ : GeneralTensor ![n₁, n₂]) :
    twoPartyToMatrix n₁ n₂
        (borelActGeneral (n := ![n₁, n₂])
          (fun j => match j with | ⟨0, _⟩ => A | ⟨1, _⟩ => C) ψ) =
      A.val * twoPartyToMatrix n₁ n₂ ψ * C.valᵀ := by
  ext p q
  change tensorMap _ ψ (fun k => match k with | ⟨0, _⟩ => p | ⟨1, _⟩ => q) = _
  rw [tensorMap_mulVecLin_apply]
  rw [Matrix.mul_apply]
  have hrhs : ∑ j : Fin n₂, (A.val * twoPartyToMatrix n₁ n₂ ψ) p j * C.val q j =
      ∑ r : Fin n₁, ∑ s : Fin n₂, (A.val p r * C.val q s) *
        ψ (fun k => match k with | ⟨0, _⟩ => r | ⟨1, _⟩ => s) := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    change A.val p r * ψ (fun k => match k with | ⟨0, _⟩ => r | ⟨1, _⟩ => s) * C.val q s = _
    ring
  simp_rw [Matrix.transpose_apply]
  rw [hrhs, ← Fintype.sum_prod_type']
  let e : (Fin n₁ × Fin n₂) ≃ (∀ j : Fin 2, Fin (![n₁, n₂] j)) :=
    { toFun := fun x k => match k with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
      invFun := fun y => (y 0, y 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by funext k; fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨r, s⟩ _
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]
  rfl

/-- **Sphericity for two distinguishable particles (`L = 2`):** `GL(H₁) × GL(H₂)` acts spherically
on `ℙ(H₁ ⊗ H₂)` whenever `n₁ ≥ 1, n₂ ≥ 1`. -/
public theorem isSpherical_distinguishable_two {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    IsSphericalDistinguishable ![n₁, n₂] := by
  let ψ0 : GeneralTensor ![n₁, n₂] := (twoPartyToMatrix n₁ n₂).symm (trailingEye n₁ n₂)
  refine ⟨ψ0, Submodule.mem_top, ?_, ?_⟩
  · intro h0
    have hM : trailingEye n₁ n₂ = 0 := by
      have := congrArg (twoPartyToMatrix n₁ n₂) h0
      simpa [ψ0] using this
    have hentry := congr_fun (congr_fun hM ⟨n₁ - 1, by omega⟩) ⟨n₂ - 1, by omega⟩
    simp [trailingEye] at hentry
    omega
  · rw [Metric.dense_iff]
    intro ⟨φ, _⟩ ε hε
    let M : Matrix (Fin n₁) (Fin n₂) ℂ := twoPartyToMatrix n₁ n₂ φ
    let E : Matrix (Fin n₁) (Fin n₂) ℂ := trailingEye n₁ n₂
    let m : ℕ := min n₁ n₂
    have hm1 : m ≤ n₁ := min_le_left n₁ n₂
    have hm2 : m ≤ n₂ := min_le_right n₁ n₂
    let d : Fin (m + 1) → ℕ := fun r => r.val
    let P : ∀ r : Fin (m + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r =>
      trailingSub (by dsimp [d]; have := r.isLt; omega) (by dsimp [d]; have := r.isLt; omega) M
    let Q : ∀ r : Fin (m + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r =>
      trailingSub (by dsimp [d]; have := r.isLt; omega) (by dsimp [d]; have := r.isLt; omega) E
    have hQ : ∀ r : Fin (m + 1), (Q r).det ≠ 0 := by
      intro r
      dsimp [Q, E]
      rw [trailingSub_trailingEye, Matrix.det_one]
      exact one_ne_zero
    obtain ⟨t, ht0, htε, hdet⟩ := exists_small_real_det_add_smul_ne_zero d P Q hQ ε hε
    let M' : Matrix (Fin n₁) (Fin n₂) ℂ := M + (t : ℂ) • E
    let φ' : GeneralTensor ![n₁, n₂] := (twoPartyToMatrix n₁ n₂).symm M'
    have hmin : ∀ (k : ℕ) (hkm : k ≤ n₁) (hkn : k ≤ n₂), (trailingSub hkm hkn M').det ≠ 0 := by
      intro k hkm hkn
      have hkm' : k < m + 1 := by omega
      have h1 := hdet ⟨k, hkm'⟩
      have heq : P ⟨k, hkm'⟩ + (t : ℂ) • Q ⟨k, hkm'⟩ = trailingSub hkm hkn M' := by
        ext i j; rfl
      rwa [heq] at h1
    obtain ⟨A, C, hAC⟩ := general_trailing_borel_factor n₁ n₂ M' hmin
    refine ⟨⟨φ', Submodule.mem_top⟩, ?_, ?_⟩
    · change dist φ' φ < ε
      rw [dist_pi_lt_iff hε]
      intro z
      have hdiff : φ' z - φ z = (t : ℂ) * E (z 0) (z 1) := by
        dsimp [φ', M', M, twoPartyToMatrix]
        have hφ : (twoPartyToMatrix n₁ n₂ φ) (z 0) (z 1) = φ z := by
          have := (twoPartyToMatrix n₁ n₂).left_inv φ
          exact congr_fun this z
        change M (z 0) (z 1) + (t : ℂ) * E (z 0) (z 1) - φ z = _
        rw [show M (z 0) (z 1) = φ z from hφ]
        ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have hEle : ‖E (z 0) (z 1)‖ ≤ 1 := by
        change ‖if n₁ - (z 0).val = n₂ - (z 1).val then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> norm_num
      nlinarith
    · refine ⟨1, fun j => match j with | ⟨0, _⟩ => A | ⟨1, _⟩ => C, one_ne_zero, ?_⟩
      rw [one_smul]
      apply (twoPartyToMatrix n₁ n₂).injective
      rw [twoPartyToMatrix_borelAct]
      simpa [ψ0, φ', E] using hAC

/-- Complex symmetric Schur-complement factorization: every complex symmetric matrix `M` with all
trailing principal minors nonzero factors as `M = A * Aᵀ` with `A ∈ BorelMatrix n`. -/
private theorem symm_trailing_borel_factor :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      M.IsSymm →
      (∀ (k : ℕ) (hkn : k ≤ n), (trailingSub hkn hkn M).det ≠ 0) →
      ∃ A : BorelMatrix n, A.val * A.valᵀ = M
  | 0, M, _, _ => ⟨borelOne 0, Matrix.ext fun i => Fin.elim0 i⟩
  | n + 1, M, hSymm, hmin => by
    let d : ℂ := M (Fin.last n) (Fin.last n)
    have hd : d ≠ 0 := by
      have h1 := hmin 1 (by omega)
      have heq : (trailingSub (by omega : 1 ≤ n + 1) (by omega : 1 ≤ n + 1) M).det = d := by
        rw [Matrix.det_unique]; rfl
      rwa [heq] at h1
    obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq d (by norm_num : 0 < 2)
    have hss : s * s = d := by simpa [sq] using hs2
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hss; exact hd hss.symm
    let v : Fin n → ℂ := fun i => M i.castSucc (Fin.last n)
    let S : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => M i.castSucc j.castSucc - d⁻¹ * v i * v j
    have hSymmS : S.IsSymm := by
      rw [Matrix.IsSymm]
      ext i j
      have hMji : M j.castSucc i.castSucc = M i.castSucc j.castSucc :=
        congr_fun (congr_fun hSymm.eq i.castSucc) j.castSucc
      simp only [Matrix.transpose_apply, S, Matrix.of_apply, hMji]
      ring
    let Astep : BorelMatrix (n + 1) := borelExtend (borelOne n) (fun i => s⁻¹ * v i) s hs0
    let Sblock : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => S i' j') j) i
    have hfactor_step : Astep.val * Sblock * Astep.valᵀ = M := by
      ext i j
      rw [Matrix.mul_apply]
      have hmul_row (p q : Fin (n + 1)) :
          (Astep.val * Sblock) p q =
            Fin.lastCases (Fin.lastCases s (fun _ => 0) q)
              (fun p' => Fin.lastCases (s⁻¹ * v p') (fun q' => S p' q') q) p := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne]
        · simp [Astep, borelExtend, Sblock, borelOne, Matrix.one_apply]
      simp_rw [hmul_row]
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [Astep, borelExtend, borelOne, hss, d]
      · have hsym : M (Fin.last n) j'.castSucc = v j' :=
          congr_fun (congr_fun hSymm.eq j'.castSucc) (Fin.last n)
        simp [Astep, borelExtend, borelOne, Matrix.one_apply, hs0, hsym]
      · simp [Astep, borelExtend, borelOne, v]
        rw [mul_right_comm, inv_mul_cancel₀ hs0, one_mul]
      · simp only [Astep, borelExtend, borelOne, Matrix.transpose_apply, Matrix.of_apply,
          Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, S]
        rw [← hss]
        field_simp [hs0]
        ring
    have hSmin : ∀ (k : ℕ) (hkn : k ≤ n), (trailingSub hkn hkn S).det ≠ 0 := by
      intro k hkn
      have hMdet := hmin (k + 1) (by omega)
      have hsub_eq : trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) M =
          trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) Astep.val *
            trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) Sblock *
            (trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) Astep.val)ᵀ := by
        rw [← hfactor_step,
          trailingSub_mul_transpose_of_upper _ _ _ Astep.val Astep.property.1,
          trailingSub_mul_of_upper _ _ Astep.val Astep.property.1 Sblock]
      have hSblock_sub :
          trailingSub (by omega : k + 1 ≤ n + 1) (by omega : k + 1 ≤ n + 1) Sblock =
            Matrix.of fun i j : Fin (k + 1) =>
              Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ => 0) j)
                (fun i' => Fin.lastCases 0 (fun j' => trailingSub hkn hkn S i' j') j) i := by
        ext i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last]
          have hi : (⟨n + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hi]
          simp only [Sblock, Fin.lastCases_last]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last,
            Fin.lastCases_castSucc]
          have hi : (⟨n + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [Fin.last]; omega)
          have hj : (⟨n + 1 - (k + 1) + j'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + j'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_last, Fin.lastCases_castSucc]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_last,
            Fin.lastCases_castSucc]
          have hi : (⟨n + 1 - (k + 1) + i'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + i'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          have hj : (⟨n + 1 - (k + 1) + (Fin.last k).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_last, Fin.lastCases_castSucc]
        · simp only [trailingSub, Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc]
          have hi : (⟨n + 1 - (k + 1) + i'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + i'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          have hj : (⟨n + 1 - (k + 1) + j'.castSucc.val, by omega⟩ : Fin (n + 1)) =
              (⟨n - k + j'.val, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp)
          rw [hi, hj]
          simp only [Sblock, Fin.lastCases_castSucc]
      rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, hSblock_sub, det_append_one] at hMdet
      intro h0
      rw [h0, mul_zero, zero_mul] at hMdet
      exact hMdet rfl
    obtain ⟨A', hSfac⟩ := symm_trailing_borel_factor n S hSymmS hSmin
    refine ⟨borelMul Astep (borelExtend A' 0 1 one_ne_zero), ?_⟩
    rw [← hfactor_step]
    have hSblock_eq : (borelExtend A' 0 1 one_ne_zero).val *
        (borelExtend A' 0 1 one_ne_zero).valᵀ = Sblock := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [borelExtend, Sblock]
      · simp [borelExtend, Sblock]
      · simp [borelExtend, Sblock]
      · simp only [borelExtend, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, Pi.zero_apply, mul_zero, add_zero, Sblock]
        have heq := congr_fun (congr_fun hSfac i') j'
        simpa [Matrix.mul_apply] using heq
    calc
      (borelMul Astep (borelExtend A' 0 1 one_ne_zero)).val *
          (borelMul Astep (borelExtend A' 0 1 one_ne_zero)).valᵀ
        = Astep.val * ((borelExtend A' 0 1 one_ne_zero).val *
            (borelExtend A' 0 1 one_ne_zero).valᵀ) * Astep.valᵀ := by
          simp only [borelMul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Astep.val * Sblock * Astep.valᵀ := by rw [hSblock_eq]

/-- Relating `borelActBoson 2 n` to matrix congruence `A * M * Aᵀ`. -/
private theorem twoBosonToMatrix_borelAct {n : ℕ} (A : BorelMatrix n) (ψ : BosonTensor 2 n) :
    twoBosonToMatrix n (borelActBoson 2 n A ψ) = A.val * twoBosonToMatrix n ψ * A.valᵀ := by
  ext p q
  change tensorMap (fun _ : Fin 2 => A.val.mulVecLin) ψ ![p, q] = _
  rw [tensorMap_mulVecLin_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  have hrhs : ∑ j : Fin n, (A.val * twoBosonToMatrix n ψ) p j * A.val q j =
      ∑ r : Fin n, ∑ s : Fin n, (A.val p r * A.val q s) * ψ ![r, s] := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    change A.val p r * ψ ![r, s] * A.val q s = _
    ring
  rw [hrhs, ← Fintype.sum_prod_type']
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun x => ![x.1, x.2]
      invFun := fun y => (y 0, y 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by funext k; fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨r, s⟩ _
  simp [e, Fin.prod_univ_two]

/-- **Sphericity for two bosons (`L = 2`):** `GL_n(ℂ)` acts spherically on `ℙ(S² ℂⁿ)` whenever
`n ≥ 1`. -/
public theorem isSpherical_boson_two {n : ℕ} (hn : 1 ≤ n) :
    IsSphericalBoson 2 n := by
  let ψ0 : BosonTensor 2 n := (twoBosonToMatrix n).symm 1
  have hψ0_sym : IsSymmetricTensor ψ0 := by
    intro σ z
    change (1 : Matrix (Fin n) (Fin n) ℂ) (z (σ 0)) (z (σ 1)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) (z 0) (z 1)
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ 0 := by
          intro h; exact absurd (σ.injective (h.trans h0.symm)) (by decide)
        exact (fin2_cases (σ 1)).resolve_left hne
      rw [h0, h1]
    · have h0' : σ 0 = 1 := (fin2_cases (σ 0)).resolve_left h0
      have h1' : σ 1 = 0 := by
        have hne : σ 1 ≠ 1 := by
          intro h; exact absurd (σ.injective (h.trans h0'.symm)) (by decide)
        exact (fin2_cases (σ 1)).resolve_right hne
      rw [h0', h1', Matrix.one_apply, Matrix.one_apply]
      by_cases hz : z 0 = z 1 <;> simp [hz, eq_comm]
  refine ⟨ψ0, hψ0_sym, ?_, ?_⟩
  · intro h0
    have h1 := congr_fun (congr_fun (congrArg (twoBosonToMatrix n) h0) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [ψ0] at h1
  · rw [Metric.dense_iff]
    intro ⟨φ, hφ_sym⟩ ε hε
    let M : Matrix (Fin n) (Fin n) ℂ := twoBosonToMatrix n φ
    have hMSymm : M.IsSymm := by
      ext i j
      change φ ![j, i] = φ ![i, j]
      have h := hφ_sym (Equiv.swap (0 : Fin 2) 1) ![i, j]
      have harg : (fun k : Fin 2 => ![i, j] (Equiv.swap 0 1 k)) = ![j, i] := by
        funext k; fin_cases k <;> rfl
      rwa [harg] at h
    let d : Fin (n + 1) → ℕ := fun r => r.val
    let P : ∀ r : Fin (n + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r =>
      trailingSub (by dsimp [d]; have := r.isLt; omega) (by dsimp [d]; have := r.isLt; omega) M
    let Q : ∀ r : Fin (n + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r => 1
    have hQ : ∀ r : Fin (n + 1), (Q r).det ≠ 0 := fun r => by simp [Q]
    obtain ⟨t, ht0, htε, hdet⟩ := exists_small_real_det_add_smul_ne_zero d P Q hQ ε hε
    let M' : Matrix (Fin n) (Fin n) ℂ := M + (t : ℂ) • 1
    let φ' : BosonTensor 2 n := (twoBosonToMatrix n).symm M'
    have hadd : φ' = φ + (t : ℂ) • ψ0 := by
      apply (twoBosonToMatrix n).injective
      simp only [map_add, map_smul, φ', ψ0, M', M, LinearEquiv.apply_symm_apply]
    have hφ'_sym : IsSymmetricTensor φ' := by
      rw [hadd]
      exact (symmetricSubmodule 2 n).add_mem hφ_sym ((symmetricSubmodule 2 n).smul_mem _ hψ0_sym)
    have hM'Symm : M'.IsSymm := by
      ext i j
      have hMji : M j i = M i j := congr_fun (congr_fun hMSymm.eq i) j
      simp [M', hMji, Matrix.one_apply, eq_comm]
    have hmin : ∀ (k : ℕ) (hkn : k ≤ n), (trailingSub hkn hkn M').det ≠ 0 := by
      intro k hkn
      let idx : Fin (n + 1) := ⟨k, by omega⟩
      have h1 := hdet idx
      have heq : P idx + (t : ℂ) • Q idx = trailingSub hkn hkn M' := by
        ext i j
        simp only [P, Q, trailingSub, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          M', Matrix.one_apply, smul_eq_mul]
        have hi_lt : n - k + i.val < n := by have := i.isLt; dsimp [d, idx] at this; omega
        have hj_lt : n - k + j.val < n := by have := j.isLt; dsimp [d, idx] at this; omega
        have hiff : (⟨n - k + i.val, hi_lt⟩ : Fin n) = ⟨n - k + j.val, hj_lt⟩ ↔ i = j := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro h; subst h; rfl
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left (hiff.mpr hij)]
        · rw [ite_eq_right hij, ite_eq_right (mt hiff.mp hij)]
      rwa [heq] at h1
    obtain ⟨A, hA⟩ := symm_trailing_borel_factor n M' hM'Symm hmin
    refine ⟨⟨φ', hφ'_sym⟩, ?_, ?_⟩
    · change dist φ' φ < ε
      rw [dist_pi_lt_iff hε]
      intro z
      have hdiff : φ' z - φ z = (t : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) (z 0) (z 1) := by
        rw [hadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change φ z + (t : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) (z 0) (z 1) - φ z = _
        ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have hle : ‖(1 : Matrix (Fin n) (Fin n) ℂ) (z 0) (z 1)‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> norm_num
      nlinarith
    · refine ⟨1, A, one_ne_zero, ?_⟩
      rw [one_smul]
      apply (twoBosonToMatrix n).injective
      rw [twoBosonToMatrix_borelAct]
      simpa [ψ0, φ'] using hA

/-- Value extraction when `finSumFinEquiv.symm i = Sum.inl i'`. -/
private theorem finSumFinEquiv_symm_eq_inl_val {a b : ℕ} {i : Fin (a + b)} {i' : Fin a}
    (h : finSumFinEquiv.symm i = Sum.inl i') : i.val = i'.val := by
  have hi : i = finSumFinEquiv (Sum.inl i') := by rw [← h, Equiv.apply_symm_apply]
  rw [hi, finSumFinEquiv_apply_left]; rfl

/-- Value extraction when `finSumFinEquiv.symm i = Sum.inr i'`. -/
private theorem finSumFinEquiv_symm_eq_inr_val {a b : ℕ} {i : Fin (a + b)} {i' : Fin b}
    (h : finSumFinEquiv.symm i = Sum.inr i') : i.val = a + i'.val := by
  have hi : i = finSumFinEquiv (Sum.inr i') := by rw [← h, Equiv.apply_symm_apply]
  rw [hi, finSumFinEquiv_apply_right]; rfl

/-- Standard trailing skew-symmetric normal-form matrix `J_n`: block diagonal of `⌊n/2⌋` copies
of `[[0, 1], [-1, 0]]` sitting in the bottom-right `2⌊n/2⌋ × 2⌊n/2⌋` block. -/
private def trailingSkew : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (Matrix.fromBlocks (trailingSkew n) 0 0 !![0, 1; -1, 0]).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

/-- `trailingSkew n` is skew-symmetric for every `n`. -/
private theorem trailingSkew_skew : ∀ n : ℕ, (trailingSkew n)ᵀ = -trailingSkew n
  | 0 => by ext i; exact Fin.elim0 i
  | 1 => by ext i j; fin_cases i; fin_cases j; simp [trailingSkew]
  | n + 2 => by
    have ih := trailingSkew_skew n
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, trailingSkew, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' =>
        have := congr_fun (congr_fun ih i') j'
        simpa using this
      | inr j' => simp
    | inr i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' => simp
      | inr j' => fin_cases i' <;> fin_cases j' <;> simp

/-- Every even trailing `2j × 2j` submatrix of `trailingSkew n` has determinant `1`. -/
private theorem det_trailingSub_trailingSkew :
    ∀ (n j : ℕ) (h : 2 * j ≤ n), (trailingSub h h (trailingSkew n)).det = 1
  | _, 0, _ => by simp [trailingSub]
  | 0, j + 1, h => by omega
  | 1, j + 1, h => by omega
  | n + 2, j + 1, h => by
    have h' : 2 * j ≤ n := by omega
    have ih := det_trailingSub_trailingSkew n j h'
    let e : Fin (2 * j) ⊕ Fin 2 ≃ Fin (2 * (j + 1)) := finSumFinEquiv
    have hsub : trailingSub h h (trailingSkew (n + 2)) =
        (Matrix.fromBlocks (trailingSub h' h' (trailingSkew n)) 0 0 !![0, 1; -1, 0]).submatrix
          e.symm e.symm := by
      ext p q
      simp only [trailingSub, Matrix.submatrix_apply, trailingSkew]
      have hidx (t : Fin (2 * (j + 1))) :
          finSumFinEquiv.symm (⟨n + 2 - 2 * (j + 1) + t.val, by omega⟩ : Fin (n + 2)) =
            Sum.map (fun s : Fin (2 * j) => (⟨n - 2 * j + s.val, by omega⟩ : Fin n)) id (e.symm t) := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        cases ht : e.symm t with
        | inl s =>
          have htval : t.val = s.val := finSumFinEquiv_symm_eq_inl_val ht
          apply Fin.ext
          rw [Sum.map_inl, finSumFinEquiv_apply_left]
          simp [htval]
          omega
        | inr s =>
          have htval : t.val = 2 * j + s.val := finSumFinEquiv_symm_eq_inr_val ht
          apply Fin.ext
          rw [Sum.map_inr, id_eq, finSumFinEquiv_apply_right]
          simp [htval]
          omega
      rw [hidx p, hidx q]
      cases e.symm p <;> cases e.symm q <;> rfl
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, ih, one_mul,
      Matrix.det_fin_two]
    norm_num

/-- Step-2 Borel extension: block upper-triangular `(n + 2) × (n + 2)` matrix from `A' ∈ B_n`,
an `n × 2` top-right block `X`, and a `2 × 2` upper-triangular invertible block `R ∈ B_2`. -/
private def borelExtend2 {n : ℕ} (A' : BorelMatrix n) (X : Matrix (Fin n) (Fin 2) ℂ)
    (R : BorelMatrix 2) : BorelMatrix (n + 2) :=
  ⟨(Matrix.fromBlocks A'.val X 0 R.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [Matrix.submatrix_apply]
      cases hi : finSumFinEquiv.symm i with
      | inl i' =>
        have hi_val := finSumFinEquiv_symm_eq_inl_val hi
        cases hj : finSumFinEquiv.symm j with
        | inl j' =>
          have hj_val := finSumFinEquiv_symm_eq_inl_val hj
          have hlt : j' < i' := by change j'.val < i'.val; change j.val < i.val at hij; omega
          simpa using A'.property.1 i' j' hlt
        | inr j' =>
          exfalso
          have hj_val := finSumFinEquiv_symm_eq_inr_val hj
          change j.val < i.val at hij
          have := i'.isLt
          omega
      | inr i' =>
        have hi_val := finSumFinEquiv_symm_eq_inr_val hi
        cases hj : finSumFinEquiv.symm j with
        | inl j' => simp
        | inr j' =>
          have hj_val := finSumFinEquiv_symm_eq_inr_val hj
          have hlt : j' < i' := by change j'.val < i'.val; change j.val < i.val at hij; omega
          simpa using R.property.1 i' j' hlt
    · intro i
      simp only [Matrix.submatrix_apply]
      cases hi : finSumFinEquiv.symm i with
      | inl i' => simpa using A'.property.2 i'
      | inr i' => simpa using R.property.2 i'⟩

/-- Skew-symmetric step-2 Borel Schur-complement factorization: every skew-symmetric complex
matrix `M` whose even trailing principal minors (`2, 4, ..., 2⌊n/2⌋`) are all nonzero factors as
`M = A * trailingSkew n * Aᵀ` with `A ∈ BorelMatrix n`. -/
private theorem skew_trailing_borel_factor :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      Mᵀ = -M →
      (∀ (j : ℕ) (h : 2 * j ≤ n), (trailingSub h h M).det ≠ 0) →
      ∃ A : BorelMatrix n, A.val * trailingSkew n * A.valᵀ = M
  | 0, M, _, _ => ⟨borelOne 0, Matrix.ext fun i => Fin.elim0 i⟩
  | 1, M, hSkew, _ => by
    refine ⟨borelOne 1, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    have h00 := congr_fun (congr_fun hSkew 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
    have h2 : (2 : ℂ) * M 0 0 = 0 := by linear_combination h00
    have hM0 : M 0 0 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [borelOne, trailingSkew, hM0]
  | n + 2, M, hSkew, hmin => by
    let e : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := finSumFinEquiv
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => M (e (Sum.inl i)) (e (Sum.inl j))
    let V : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j => M (e (Sum.inl i)) (e (Sum.inr j))
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M (e (Sum.inr i)) (e (Sum.inr j))
    have hM_blocks : M = (Matrix.fromBlocks P V (-Vᵀ) D).submatrix e.symm e.symm := by
      ext i j
      simp only [Matrix.submatrix_apply]
      have hji (p q : Fin (n + 2)) : M q p = -M p q := by
        simpa using congr_fun (congr_fun hSkew p) q
      cases hi : e.symm i with
      | inl i' =>
        have hi' : i = e (Sum.inl i') := by rw [← hi, e.apply_symm_apply]
        cases hj : e.symm j with
        | inl j' =>
          have hj' : j = e (Sum.inl j') := by rw [← hj, e.apply_symm_apply]
          simp [P, hi', hj', Matrix.fromBlocks_apply₁₁]
        | inr j' =>
          have hj' : j = e (Sum.inr j') := by rw [← hj, e.apply_symm_apply]
          simp [V, hi', hj', Matrix.fromBlocks_apply₁₂]
      | inr i' =>
        have hi' : i = e (Sum.inr i') := by rw [← hi, e.apply_symm_apply]
        cases hj : e.symm j with
        | inl j' =>
          have hj' : j = e (Sum.inl j') := by rw [← hj, e.apply_symm_apply]
          rw [hi', hj', Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]
          simp only [V, Matrix.of_apply]
          exact hji _ _
        | inr j' =>
          have hj' : j = e (Sum.inr j') := by rw [← hj, e.apply_symm_apply]
          simp [D, hi', hj', Matrix.fromBlocks_apply₂₂]
    let α : ℂ := D 0 1
    have hD_form : D = !![0, α; -α, 0] := by
      have hDskew : Dᵀ = -D := by
        ext p q
        simpa [D] using congr_fun (congr_fun hSkew (e (Sum.inr p))) (e (Sum.inr q))
      have h00 : D 0 0 = 0 := by
        have h := congr_fun (congr_fun hDskew 0) 0
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * D 0 0 = 0)).resolve_left (by norm_num)
      have h11 : D 1 1 = 0 := by
        have h := congr_fun (congr_fun hDskew 1) 1
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * D 1 1 = 0)).resolve_left (by norm_num)
      have h10 : D 1 0 = -α := by
        have h := congr_fun (congr_fun hDskew 0) 1
        simpa [α] using h
      ext p q; fin_cases p <;> fin_cases q <;> simp [h00, h11, h10, α]
    have hα : α ≠ 0 := by
      have h2 := hmin 1 (by omega)
      have hDsub : trailingSub (by omega : 2 * 1 ≤ n + 2) (by omega : 2 * 1 ≤ n + 2) M = D := by
        ext p q
        simp only [trailingSub, Matrix.submatrix_apply, D, Matrix.of_apply]
        exact congrArg₂ M
          (Fin.ext (by rw [finSumFinEquiv_apply_right]; dsimp; omega))
          (Fin.ext (by rw [finSumFinEquiv_apply_right]; dsimp; omega))
      rw [hDsub, hD_form, Matrix.det_fin_two] at h2
      intro h0
      rw [h0] at h2
      norm_num at h2
    let J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let R : BorelMatrix 2 := ⟨!![α, 0; 0, 1], by
      refine ⟨?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · intro i; fin_cases i <;> simp [hα]⟩
    have hRJR : R.val * J2 * R.valᵀ = D := by
      rw [hD_form]
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [R, J2, Matrix.mul_apply, Fin.sum_univ_two]
    let X : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j =>
      match j with | ⟨0, _⟩ => V i 1 | ⟨1, _⟩ => -α⁻¹ * V i 0
    have hXJR : X * J2 * R.valᵀ = V := by
      ext i j; fin_cases j
      · simp [X, J2, R, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_right_comm, inv_mul_cancel₀ hα, one_mul]
      · simp [X, J2, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hRJX : R.val * J2 * Xᵀ = -Vᵀ := by
      ext i j; fin_cases i
      · simp [X, J2, R, Matrix.mul_apply, Fin.sum_univ_two, hα]
      · simp [X, J2, R, Matrix.mul_apply, Fin.sum_univ_two]
    let S : Matrix (Fin n) (Fin n) ℂ := P - X * J2 * Xᵀ
    have hSkewS : Sᵀ = -S := by
      have hPskew : Pᵀ = -P := by
        ext p q
        simpa [P] using congr_fun (congr_fun hSkew (e (Sum.inl p))) (e (Sum.inl q))
      have hJ2skew : J2ᵀ = -J2 := by ext p q; fin_cases p <;> fin_cases q <;> simp [J2]
      calc
        Sᵀ = Pᵀ - (X * J2 * Xᵀ)ᵀ := Matrix.transpose_sub _ _
        _ = -P - X * J2ᵀ * Xᵀ := by
          rw [hPskew, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        _ = -P - (-(X * J2 * Xᵀ)) := by rw [hJ2skew, Matrix.mul_neg, Matrix.neg_mul]
        _ = -S := by simp [S, sub_eq_add_neg, add_comm]
    let Astep : BorelMatrix (n + 2) := borelExtend2 (borelOne n) X R
    let Sblock : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
      (Matrix.fromBlocks S 0 0 J2).submatrix e.symm e.symm
    have hmul_sub (U W : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℂ) :
        U.submatrix e.symm e.symm * W.submatrix e.symm e.symm =
          (U * W).submatrix e.symm e.symm := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun k => U (e.symm p) k * W k (e.symm q))
    have hfactor_step : Astep.val * Sblock * Astep.valᵀ = M := by
      have hAstep_sub : Astep.val = (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) X 0 R.val).submatrix
          e.symm e.symm := rfl
      have hAstepT_sub : Astep.valᵀ =
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 Xᵀ R.valᵀ).submatrix e.symm e.symm := by
        ext p q
        simp only [Matrix.transpose_apply, hAstep_sub, Matrix.submatrix_apply]
        cases e.symm p <;> cases e.symm q <;> simp [Matrix.one_apply, eq_comm]
      have hSblock_def : Sblock = (Matrix.fromBlocks S 0 0 J2).submatrix e.symm e.symm := rfl
      rw [hAstepT_sub, hAstep_sub, hSblock_def, hmul_sub, hmul_sub, hM_blocks]
      congr 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hXJR, hRJX, hRJR]
      congr 1
      simp [S, Matrix.mul_assoc]
    have hSmin : ∀ (j : ℕ) (h : 2 * j ≤ n), (trailingSub h h S).det ≠ 0 := by
      intro j hj
      have hMdet := hmin (j + 1) (by omega)
      have hsub_eq : trailingSub (by omega : 2 * (j + 1) ≤ n + 2) (by omega : 2 * (j + 1) ≤ n + 2) M =
          trailingSub (by omega : 2 * (j + 1) ≤ n + 2) (by omega : 2 * (j + 1) ≤ n + 2) Astep.val *
            trailingSub (by omega : 2 * (j + 1) ≤ n + 2) (by omega : 2 * (j + 1) ≤ n + 2) Sblock *
            (trailingSub (by omega : 2 * (j + 1) ≤ n + 2) (by omega : 2 * (j + 1) ≤ n + 2) Astep.val)ᵀ := by
        rw [← hfactor_step,
          trailingSub_mul_transpose_of_upper _ _ _ Astep.val Astep.property.1,
          trailingSub_mul_of_upper _ _ Astep.val Astep.property.1 Sblock]
      let ej : Fin (2 * j) ⊕ Fin 2 ≃ Fin (2 * (j + 1)) := finSumFinEquiv
      have hSblock_sub :
          trailingSub (by omega : 2 * (j + 1) ≤ n + 2) (by omega : 2 * (j + 1) ≤ n + 2) Sblock =
            (Matrix.fromBlocks (trailingSub hj hj S) 0 0 J2).submatrix ej.symm ej.symm := by
        ext p q
        simp only [trailingSub, Matrix.submatrix_apply, Sblock]
        have hidx (t : Fin (2 * (j + 1))) :
            e.symm (⟨n + 2 - 2 * (j + 1) + t.val, by omega⟩ : Fin (n + 2)) =
              Sum.map (fun s : Fin (2 * j) => (⟨n - 2 * j + s.val, by omega⟩ : Fin n)) id (ej.symm t) := by
          apply e.injective
          rw [e.apply_symm_apply]
          cases ht : ej.symm t with
          | inl s =>
            have htval : t.val = s.val := finSumFinEquiv_symm_eq_inl_val ht
            apply Fin.ext
            rw [Sum.map_inl, finSumFinEquiv_apply_left]
            simp [htval]; omega
          | inr s =>
            have htval : t.val = 2 * j + s.val := finSumFinEquiv_symm_eq_inr_val ht
            apply Fin.ext
            rw [Sum.map_inr, id_eq, finSumFinEquiv_apply_right]
            simp [htval]; omega
        rw [hidx p, hidx q]
        cases ej.symm p <;> cases ej.symm q <;> rfl
      rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, hSblock_sub, Matrix.det_submatrix_equiv_self,
        Matrix.det_fromBlocks_zero₂₁] at hMdet
      intro h0
      rw [h0, zero_mul, mul_zero, zero_mul] at hMdet
      exact hMdet rfl
    obtain ⟨A', hSfac⟩ := skew_trailing_borel_factor n S hSkewS hSmin
    refine ⟨borelMul Astep (borelExtend2 A' 0 (borelOne 2)), ?_⟩
    rw [← hfactor_step]
    have hSblock_eq : (borelExtend2 A' 0 (borelOne 2)).val * trailingSkew (n + 2) *
        (borelExtend2 A' 0 (borelOne 2)).valᵀ = Sblock := by
      have hB : (borelExtend2 A' 0 (borelOne 2)).val =
          (Matrix.fromBlocks A'.val 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix e.symm e.symm := rfl
      have hBT : (borelExtend2 A' 0 (borelOne 2)).valᵀ =
          (Matrix.fromBlocks A'.valᵀ 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix e.symm e.symm := by
        ext p q
        simp only [Matrix.transpose_apply, hB, Matrix.submatrix_apply]
        cases e.symm p <;> cases e.symm q <;> simp [Matrix.one_apply, eq_comm]
      have hJ : trailingSkew (n + 2) =
          (Matrix.fromBlocks (trailingSkew n) 0 0 J2).submatrix e.symm e.symm := rfl
      rw [hBT, hB, hJ, hmul_sub, hmul_sub]
      congr 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hSfac]
    calc
      (borelMul Astep (borelExtend2 A' 0 (borelOne 2))).val * trailingSkew (n + 2) *
          (borelMul Astep (borelExtend2 A' 0 (borelOne 2))).valᵀ
        = Astep.val * ((borelExtend2 A' 0 (borelOne 2)).val * trailingSkew (n + 2) *
            (borelExtend2 A' 0 (borelOne 2)).valᵀ) * Astep.valᵀ := by
          simp only [borelMul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Astep.val * Sblock * Astep.valᵀ := by rw [hSblock_eq]

/-- **Sphericity for two fermions (`L = 2`):** `GL_n(ℂ)` acts spherically on `ℙ(Λ² ℂⁿ)` whenever
`n ≥ 2`. -/
public theorem isSpherical_fermion_two {n : ℕ} (hn : 2 ≤ n) :
    IsSphericalFermion 2 n := by
  let ψ0 : FermionTensor 2 n := (twoFermionToMatrix n).symm (trailingSkew n)
  have hψ0_alt : IsAlternatingTensor ψ0 := by
    intro σ z
    change (trailingSkew n) (z (σ 0)) (z (σ 1)) = (Equiv.Perm.sign σ : ℂ) * (trailingSkew n) (z 0) (z 1)
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ 0 := by
          intro h; exact absurd (σ.injective (h.trans h0.symm)) (by decide)
        exact (fin2_cases (σ 1)).resolve_left hne
      have hσ : σ = 1 := by ext k; fin_cases k <;> simp [h0, h1]
      subst hσ; simp
    · have h0' : σ 0 = 1 := (fin2_cases (σ 0)).resolve_left h0
      have h1' : σ 1 = 0 := by
        have hne : σ 1 ≠ 1 := by
          intro h; exact absurd (σ.injective (h.trans h0'.symm)) (by decide)
        exact (fin2_cases (σ 1)).resolve_right hne
      have hσ : σ = Equiv.swap (0 : Fin 2) 1 := by ext k; fin_cases k <;> simp [h0', h1']
      subst hσ
      have hsk := congr_fun (congr_fun (trailingSkew_skew n) (z 0)) (z 1)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
      simpa using hsk
  refine ⟨ψ0, hψ0_alt, ?_, ?_⟩
  · intro h0
    have hM : trailingSkew n = 0 := by
      have := congrArg (twoFermionToMatrix n) h0
      simpa [ψ0] using this
    have hdet := det_trailingSub_trailingSkew n 1 (by omega)
    rw [hM] at hdet
    have hsub0 : trailingSub (by omega : 2 * 1 ≤ n) (by omega : 2 * 1 ≤ n) (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      ext i j; rfl
    have : Nonempty (Fin (2 * 1)) := ⟨0⟩
    rw [hsub0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  · rw [Metric.dense_iff]
    intro ⟨φ, hφ_alt⟩ ε hε
    let M : Matrix (Fin n) (Fin n) ℂ := twoFermionToMatrix n φ
    have hMSkew : Mᵀ = -M := by
      ext i j
      change φ ![j, i] = -φ ![i, j]
      have h := hφ_alt (Equiv.swap (0 : Fin 2) 1) ![i, j]
      have harg : (fun k : Fin 2 => ![i, j] (Equiv.swap 0 1 k)) = ![j, i] := by
        funext k; fin_cases k <;> rfl
      rw [harg] at h
      simpa using h
    let m : ℕ := n / 2
    let d : Fin (m + 1) → ℕ := fun r => 2 * r.val
    let P : ∀ r : Fin (m + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r =>
      trailingSub (by dsimp [d]; have := r.isLt; omega) (by dsimp [d]; have := r.isLt; omega) M
    let Q : ∀ r : Fin (m + 1), Matrix (Fin (d r)) (Fin (d r)) ℂ := fun r =>
      trailingSub (by dsimp [d]; have := r.isLt; omega) (by dsimp [d]; have := r.isLt; omega) (trailingSkew n)
    have hQ : ∀ r : Fin (m + 1), (Q r).det ≠ 0 := by
      intro r
      dsimp [Q]
      rw [det_trailingSub_trailingSkew]
      exact one_ne_zero
    obtain ⟨t, ht0, htε, hdet⟩ := exists_small_real_det_add_smul_ne_zero d P Q hQ ε hε
    let M' : Matrix (Fin n) (Fin n) ℂ := M + (t : ℂ) • trailingSkew n
    let φ' : FermionTensor 2 n := (twoFermionToMatrix n).symm M'
    have hadd : φ' = φ + (t : ℂ) • ψ0 := by
      apply (twoFermionToMatrix n).injective
      simp only [map_add, map_smul, φ', ψ0, M', M, LinearEquiv.apply_symm_apply]
    have hφ'_alt : IsAlternatingTensor φ' := by
      rw [hadd]
      exact hφ_alt.add (hψ0_alt.smul _)
    have hM'Skew : M'ᵀ = -M' := by
      ext i j
      have hMji : M j i = -M i j := by simpa using congr_fun (congr_fun hMSkew i) j
      have hJji : trailingSkew n j i = -trailingSkew n i j := by
        simpa using congr_fun (congr_fun (trailingSkew_skew n) i) j
      simp [M', hMji, hJji]
      ring
    have hmin : ∀ (j : ℕ) (h : 2 * j ≤ n), (trailingSub h h M').det ≠ 0 := by
      intro j hj
      let idx : Fin (m + 1) := ⟨j, by omega⟩
      have h1 := hdet idx
      have heq : P idx + (t : ℂ) • Q idx = trailingSub hj hj M' := by
        ext p q; rfl
      rwa [heq] at h1
    obtain ⟨A, hA⟩ := skew_trailing_borel_factor n M' hM'Skew hmin
    refine ⟨⟨φ', hφ'_alt⟩, ?_, ?_⟩
    · change dist φ' φ < ε
      rw [dist_pi_lt_iff hε]
      intro z
      have hdiff : φ' z - φ z = (t : ℂ) * trailingSkew n (z 0) (z 1) := by
        rw [hadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change φ z + (t : ℂ) * trailingSkew n (z 0) (z 1) - φ z = _
        ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have hJle : ∀ (k : ℕ) (p q : Fin k), ‖trailingSkew k p q‖ ≤ 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          match k with
          | 0 => intro p; exact Fin.elim0 p
          | 1 => intro p q; simp [trailingSkew]
          | k' + 2 =>
            intro p q
            simp only [trailingSkew, Matrix.submatrix_apply]
            cases hp : finSumFinEquiv.symm p with
            | inl p' =>
              cases hq : finSumFinEquiv.symm q with
              | inl q' => exact ih k' (by omega) p' q'
              | inr q' => simp
            | inr p' =>
              cases hq : finSumFinEquiv.symm q with
              | inl q' => simp
              | inr q' => fin_cases p' <;> fin_cases q' <;> norm_num
      have hle := hJle n (z 0) (z 1)
      nlinarith
    · refine ⟨1, A, one_ne_zero, ?_⟩
      rw [one_smul]
      apply (twoFermionToMatrix n).injective
      change twoBosonToMatrix n (borelActBoson 2 n A ψ0) = twoBosonToMatrix n φ'
      rw [twoBosonToMatrix_borelAct]
      simpa [ψ0, φ', twoFermionToMatrix] using hA

/-!
### Non-sphericity for distinguishable particles and bosons (`L ≥ 3`)
-/

/-- The cubic `B₂³`-semi-invariant `E` on `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
private def semiE3 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  ψ ![1, 1, 1] ^ 2 * ψ ![0, 0, 0]
    - ψ ![1, 1, 1] *
        (ψ ![0, 0, 1] * ψ ![1, 1, 0] + ψ ![0, 1, 0] * ψ ![1, 0, 1] + ψ ![1, 0, 0] * ψ ![0, 1, 1])
    + 2 * ψ ![0, 1, 1] * ψ ![1, 0, 1] * ψ ![1, 1, 0]

/-- First degree-2 `B₂³`-semi-invariant `D₁₂` on `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
private def semiD12 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  ψ ![0, 0, 1] * ψ ![1, 1, 1] - ψ ![0, 1, 1] * ψ ![1, 0, 1]

/-- Second degree-2 `B₂³`-semi-invariant `D₁₃` on `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
private def semiD13 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  ψ ![0, 1, 0] * ψ ![1, 1, 1] - ψ ![0, 1, 1] * ψ ![1, 1, 0]

/-- Third degree-2 `B₂³`-semi-invariant `D₂₃` on `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
private def semiD23 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  ψ ![1, 0, 0] * ψ ![1, 1, 1] - ψ ![1, 0, 1] * ψ ![1, 1, 0]

/-- Degree-6 `B₂³`-semi-invariant `P₃ = E²`. -/
private def semiP3 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ := (semiE3 ψ) ^ 2

/-- Degree-6 `B₂³`-semi-invariant `Q₃ = D₁₂ D₁₃ D₂₃`, sharing the exact same weight as `P₃`. -/
private def semiQ3 (ψ : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  semiD12 ψ * semiD13 ψ * semiD23 ψ

/-- Explicit action of `B₂³` on coordinates of `(Fin 3 → Fin 2) → ℂ`. -/
private theorem borelAct3_eval (g : Fin 3 → BorelMatrix 2) (ψ : (Fin 3 → Fin 2) → ℂ)
    (i j k : Fin 2) :
    borelActGeneral (n := fun _ : Fin 3 => 2) g ψ ![i, j, k] =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        ((g 0).val i a * (g 1).val j b * (g 2).val k c) * ψ ![a, b, c] := by
  rw [borelActGeneral, tensorMap_mulVecLin_apply]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun y => by funext t; fin_cases t <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  simp [e, Fin.prod_univ_three, mul_assoc]

/-- Exact `B₂³`-covariance of `semiP3` and `semiQ3` with the identical weight
`(a₀ b₀ c₀)² (a₁ b₁ c₁)⁴`. -/
private theorem semiP3_semiQ3_covariant (g : Fin 3 → BorelMatrix 2) (ψ : (Fin 3 → Fin 2) → ℂ) :
    semiP3 (borelActGeneral (n := fun _ : Fin 3 => 2) g ψ) =
        ((g 0).val 0 0 * (g 1).val 0 0 * (g 2).val 0 0) ^ 2 *
          ((g 0).val 1 1 * (g 1).val 1 1 * (g 2).val 1 1) ^ 4 * semiP3 ψ ∧
      semiQ3 (borelActGeneral (n := fun _ : Fin 3 => 2) g ψ) =
        ((g 0).val 0 0 * (g 1).val 0 0 * (g 2).val 0 0) ^ 2 *
          ((g 0).val 1 1 * (g 1).val 1 1 * (g 2).val 1 1) ^ 4 * semiQ3 ψ := by
  have hg0 : (g 0).val 1 0 = 0 := (g 0).property.1 1 0 (by decide)
  have hg1 : (g 1).val 1 0 = 0 := (g 1).property.1 1 0 (by decide)
  have hg2 : (g 2).val 1 0 = 0 := (g 2).property.1 1 0 (by decide)
  constructor
  · simp only [semiP3, semiE3, borelAct3_eval, Fin.sum_univ_two, hg0, hg1, hg2]
    ring
  · simp only [semiQ3, semiD12, semiD13, semiD23, borelAct3_eval, Fin.sum_univ_two, hg0, hg1, hg2]
    ring

/-- Extracting the bottom-right `2 × 2` Borel block from `A ∈ BorelMatrix m` (`2 ≤ m`). -/
private def borelBottomRight2 {m : ℕ} (hm : 2 ≤ m) (A : BorelMatrix m) : BorelMatrix 2 :=
  ⟨A.val.submatrix (fun i : Fin 2 => ⟨m - 2 + i.val, by omega⟩)
      (fun j : Fin 2 => ⟨m - 2 + j.val, by omega⟩), by
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply A.property.1
      change m - 2 + j.val < m - 2 + i.val
      change j.val < i.val at hij
      omega
    · intro i
      exact A.property.2 ⟨m - 2 + i.val, by omega⟩⟩

/-- `B`-equivariant linear projection from `GeneralTensor n` (`L = 3 + k`, `n_j ≥ 2`) to
3-qubit coordinates `(Fin 3 → Fin 2) → ℂ`, evaluating the last `k` slots at their top index
`n_j - 1` and restricting the first 3 slots to `{n_j - 2, n_j - 1}`. -/
private def projLast3General {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j) :
    GeneralTensor n →ₗ[ℂ] ((Fin 3 → Fin 2) → ℂ) where
  toFun ψ b := ψ fun j =>
    if h : j.val < 3 then ⟨n j - 2 + (b ⟨j.val, h⟩).val, by have := hn j; omega⟩
    else ⟨n j - 1, by have := hn j; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `projLast3General` intertwines `borelActGeneral` with the `B₂³` action up to the diagonal
character from the last `k` factors. -/
private theorem projLast3General_borelAct {k : ℕ} {n : Fin (3 + k) → ℕ} (hn : ∀ j, 2 ≤ n j)
    (g : ∀ j : Fin (3 + k), BorelMatrix (n j)) (ψ : GeneralTensor n) :
    projLast3General hn (borelActGeneral g ψ) =
      (∏ r : Fin k, (g (Fin.natAdd 3 r)).val
          ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩
          ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩) •
        borelActGeneral (n := fun _ : Fin 3 => 2)
          (fun i => borelBottomRight2 (hn (Fin.castAdd k i)) (g (Fin.castAdd k i)))
          (projLast3General hn ψ) := by
  funext b
  simp only [projLast3General, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [borelActGeneral, tensorMap_mulVecLin_apply, borelActGeneral, tensorMap_mulVecLin_apply,
    Finset.mul_sum]
  let lift : (Fin 3 → Fin 2) → (∀ j : Fin (3 + k), Fin (n j)) := fun c j =>
    if h : j.val < 3 then ⟨n j - 2 + (c ⟨j.val, h⟩).val, by have := hn j; omega⟩
    else ⟨n j - 1, by have := hn j; omega⟩
  have hsub : ∑ y : (∀ j : Fin (3 + k), Fin (n j)),
        (∏ j : Fin (3 + k), (g j).val (lift b j) (y j)) * ψ y =
      ∑ y ∈ Finset.univ.image lift,
        (∏ j : Fin (3 + k), (g j).val (lift b j) (y j)) * ψ y := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hnot : ¬ (∀ j : Fin (3 + k),
        if j.val < 3 then n j - 2 ≤ (y j).val else (y j).val = n j - 1) := by
      intro hall
      apply hy
      refine Finset.mem_image.mpr ⟨fun i => ⟨(y (Fin.castAdd k i)).val - (n (Fin.castAdd k i) - 2), by
          have h1 := hall (Fin.castAdd k i)
          have hlt : (Fin.castAdd k i).val < 3 := i.isLt
          simp only [hlt, ↓reduceIte] at h1
          have := (y (Fin.castAdd k i)).isLt
          have := hn (Fin.castAdd k i)
          omega⟩, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j.val < 3
      · have h1 := hall j
        simp only [hj, ↓reduceIte] at h1
        have hcast : Fin.castAdd k ⟨j.val, hj⟩ = j := Fin.ext rfl
        apply Fin.ext
        simp only [lift, hj, ↓reduceDIte, hcast]
        dsimp
        have := hn j
        omega
      · have h1 := hall j
        simp only [hj, ↓reduceIte] at h1
        apply Fin.ext
        simp only [lift, hj, ↓reduceDIte]
        exact h1.symm
    push Not at hnot
    rcases hnot with ⟨j0, hj0⟩
    have hzero : (g j0).val (lift b j0) (y j0) = 0 := by
      apply (g j0).property.1
      by_cases hlt : j0.val < 3
      · simp only [hlt, ↓reduceIte] at hj0
        change (y j0).val < (lift b j0).val
        simp only [lift, hlt, ↓reduceDIte]
        omega
      · simp only [hlt, ↓reduceIte] at hj0
        change (y j0).val < (lift b j0).val
        simp only [lift, hlt, ↓reduceDIte]
        have := (y j0).isLt
        omega
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) hzero, zero_mul]
  rw [hsub, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro c _
    have hsplit : (∏ j : Fin (3 + k), (g j).val (lift b j) (lift c j)) =
        (∏ r : Fin k, (g (Fin.natAdd 3 r)).val
            ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩
            ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩) *
          (∏ i : Fin 3, (borelBottomRight2 (hn (Fin.castAdd k i)) (g (Fin.castAdd k i))).val
            (b i) (c i)) := by
      rw [Fin.prod_univ_add, mul_comm]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun r _ => by simp [lift])
        (Finset.prod_congr rfl fun i _ => by simp [lift, borelBottomRight2])
    rw [hsplit, mul_assoc]
  · intro c₁ _ c₂ _ heq
    funext i
    have hi := congr_fun heq (Fin.castAdd k i)
    have hlt : (Fin.castAdd k i).val < 3 := i.isLt
    simp only [lift, hlt, ↓reduceDIte] at hi
    have hv := congrArg Fin.val hi
    dsimp at hv
    exact Fin.ext (by omega)

/-- Symmetric indicator tensor on `BosonTensor (3 + k) n` (`n ≥ 2`) supported on tuples in
`{n - 2, n - 1}` with exactly `m` occurrences of `n - 2`. -/
private def symLast2Monomial {k n : ℕ} (hn : 2 ≤ n) (m : ℕ) : BosonTensor (3 + k) n :=
  fun x =>
    if (∀ j : Fin (3 + k), x j = (⟨n - 2, by omega⟩ : Fin n) ∨ x j = (⟨n - 1, by omega⟩ : Fin n)) ∧
        (Finset.univ.filter (fun j : Fin (3 + k) => x j = (⟨n - 2, by omega⟩ : Fin n))).card = m
    then 1 else 0

/-- `symLast2Monomial` is invariant under every permutation of the `3 + k` particles. -/
private theorem symLast2Monomial_isSymmetric {k n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    IsSymmetricTensor (symLast2Monomial (k := k) hn m) := by
  intro σ z
  simp only [symLast2Monomial]
  have hall : (∀ j, z (σ j) = ⟨n - 2, by omega⟩ ∨ z (σ j) = ⟨n - 1, by omega⟩) ↔
      (∀ j, z j = ⟨n - 2, by omega⟩ ∨ z j = ⟨n - 1, by omega⟩) :=
    ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩
  have hcard : (Finset.univ.filter (fun j : Fin (3 + k) => z (σ j) = ⟨n - 2, by omega⟩)).card =
      (Finset.univ.filter (fun j : Fin (3 + k) => z j = ⟨n - 2, by omega⟩)).card := by
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro j hj
      exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
        by simp⟩
  simp only [hall, hcard]

/-- Evaluating `projLast3General` on `symLast2Monomial hn m` counts the zeros of `b : Fin 3 → Fin 2`. -/
private theorem projLast3_symLast2Monomial {k n : ℕ} (hn : 2 ≤ n) (m : ℕ) (b : Fin 3 → Fin 2) :
    projLast3General (n := fun _ : Fin (3 + k) => n) (fun _ => hn) (symLast2Monomial hn m) b =
      if (Finset.univ.filter (fun i : Fin 3 => b i = 0)).card = m then 1 else 0 := by
  simp only [projLast3General, LinearMap.coe_mk, AddHom.coe_mk, symLast2Monomial]
  have hall : ∀ j : Fin (3 + k),
      (if h : j.val < 3 then (⟨n - 2 + (b ⟨j.val, h⟩).val, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩) =
          ⟨n - 2, by omega⟩ ∨
      (if h : j.val < 3 then (⟨n - 2 + (b ⟨j.val, h⟩).val, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩) =
          ⟨n - 1, by omega⟩ := by
    intro j
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte]
      rcases fin2_cases (b ⟨j.val, hj⟩) with hb | hb
      · left; exact Fin.ext (by simp [hb])
      · right; exact Fin.ext (by simp [hb]; omega)
    · right; simp [hj]
  have hcard : (Finset.univ.filter (fun j : Fin (3 + k) =>
      (if h : j.val < 3 then (⟨n - 2 + (b ⟨j.val, h⟩).val, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩) =
        ⟨n - 2, by omega⟩)).card =
      (Finset.univ.filter (fun i : Fin 3 => b i = 0)).card := by
    refine Finset.card_bij (fun j hj => ⟨j.val, by
        by_contra hge
        have hmem := (Finset.mem_filter.mp hj).2
        simp only [hge, ↓reduceDIte] at hmem
        have hv := congrArg Fin.val hmem
        dsimp at hv; omega⟩) ?_ ?_ ?_
    · intro j hj
      have hlt : j.val < 3 := by
        by_contra hge
        have hmem := (Finset.mem_filter.mp hj).2
        simp only [hge, ↓reduceDIte] at hmem
        have hv := congrArg Fin.val hmem
        dsimp at hv; omega
      have hmem := (Finset.mem_filter.mp hj).2
      simp only [hlt, ↓reduceDIte] at hmem
      have hv := congrArg Fin.val hmem
      dsimp at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by omega)⟩
    · intro j₁ _ j₂ _ heq
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    · intro i hi
      have hb0 : b i = 0 := (Finset.mem_filter.mp hi).2
      refine ⟨Fin.castAdd k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      have hlt : (Fin.castAdd k i).val < 3 := i.isLt
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by simp [hb0])
  by_cases hm : (Finset.univ.filter (fun i : Fin 3 => b i = 0)).card = m
  · rw [ite_eq_left ⟨hall, hcard.trans hm⟩, ite_eq_left hm]
  · rw [ite_eq_right (fun h => hm (hcard.symm.trans h.2)), ite_eq_right hm]

/-- **Non-sphericity for bosons (`L ≥ 3`, `n ≥ 2`):** `GL_n(ℂ)` does not act spherically on
`ℙ(S^(3+k) ℂⁿ)`. -/
public theorem not_isSpherical_boson {k n : ℕ} (hn : 2 ≤ n) :
    ¬ IsSphericalBoson (3 + k) n := by
  let proj := projLast3General (k := k) (n := fun _ : Fin (3 + k) => n) (fun _ => hn)
  let P : BosonTensor (3 + k) n → ℂ := fun ψ => semiP3 (proj ψ)
  let Q : BosonTensor (3 + k) n → ℂ := fun ψ => semiQ3 (proj ψ)
  let χ : BorelMatrix n → ℂ := fun g =>
    (g.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ^ (6 * k) *
      ((g.val ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩) ^ 6 *
        (g.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ^ 12)
  have hproj_cont : Continuous proj := proj.continuous_of_finiteDimensional
  have hcoord (b : Fin 3 → Fin 2) : Continuous (fun ψ : BosonTensor (3 + k) n => proj ψ b) :=
    (continuous_apply b).comp hproj_cont
  have hP_cont : Continuous P := by
    dsimp [P, semiP3, semiE3]
    fun_prop
  have hQ_cont : Continuous Q := by
    dsimp [Q, semiQ3, semiD12, semiD13, semiD23]
    fun_prop
  have hP_hom : ∀ (c : ℂ) (φ : BosonTensor (3 + k) n), P (c • φ) = c ^ 6 * P φ := by
    intro c φ
    simp only [P, map_smul, semiP3, semiE3, Pi.smul_apply, smul_eq_mul]
    ring
  have hQ_hom : ∀ (c : ℂ) (φ : BosonTensor (3 + k) n), Q (c • φ) = c ^ 6 * Q φ := by
    intro c φ
    simp only [Q, map_smul, semiQ3, semiD12, semiD13, semiD23, Pi.smul_apply, smul_eq_mul]
    ring
  have hsemi : ∀ (g : BorelMatrix n) (φ : BosonTensor (3 + k) n),
      P (borelActBoson (3 + k) n g φ) = χ g * P φ ∧
      Q (borelActBoson (3 + k) n g φ) = χ g * Q φ := by
    intro g φ
    have hact := projLast3General_borelAct (k := k) (n := fun _ : Fin (3 + k) => n)
      (fun _ => hn) (fun _ => g) φ
    have hprod_k : (∏ _r : Fin k, g.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) =
        (g.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ^ k := by simp
    have hcov := semiP3_semiQ3_covariant (fun _ => borelBottomRight2 hn g) (proj φ)
    have hP_smul (c : ℂ) (v : (Fin 3 → Fin 2) → ℂ) : semiP3 (c • v) = c ^ 6 * semiP3 v := by
      simp only [semiP3, semiE3, Pi.smul_apply, smul_eq_mul]; ring
    have hQ_smul (c : ℂ) (v : (Fin 3 → Fin 2) → ℂ) : semiQ3 (c • v) = c ^ 6 * semiQ3 v := by
      simp only [semiQ3, semiD12, semiD13, semiD23, Pi.smul_apply, smul_eq_mul]; ring
    have hbr0 : (borelBottomRight2 hn g).val 0 0 = g.val ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ := rfl
    have hbr1 : (borelBottomRight2 hn g).val 1 1 = g.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      simp only [borelBottomRight2, Matrix.submatrix_apply]
      exact congrArg₂ g.val (Fin.ext (by change n - 2 + 1 = n - 1; omega))
        (Fin.ext (by change n - 2 + 1 = n - 1; omega))
    constructor
    · change semiP3 (proj (borelActGeneral (fun _ => g) φ)) = _
      rw [hact, hprod_k, hP_smul, hcov.1, hbr0, hbr1]
      dsimp [P, χ]; ring
    · change semiQ3 (proj (borelActGeneral (fun _ => g) φ)) = _
      rw [hact, hprod_k, hQ_smul, hcov.2, hbr0, hbr1]
      dsimp [Q, χ]; ring
  let u : BosonTensor (3 + k) n := symLast2Monomial hn 0 + symLast2Monomial hn 3
  let w : BosonTensor (3 + k) n := symLast2Monomial hn 0 + symLast2Monomial hn 2
  have hu : u ∈ symmetricSubmodule (3 + k) n :=
    (symmetricSubmodule (3 + k) n).add_mem (symLast2Monomial_isSymmetric hn 0)
      (symLast2Monomial_isSymmetric hn 3)
  have hw : w ∈ symmetricSubmodule (3 + k) n :=
    (symmetricSubmodule (3 + k) n).add_mem (symLast2Monomial_isSymmetric hn 0)
      (symLast2Monomial_isSymmetric hn 2)
  have hPu : P u = 1 := by
    simp only [P, proj, u, map_add, semiP3, semiE3, Pi.add_apply, projLast3_symLast2Monomial,
      Finset.card_filter, Fin.sum_univ_three]
    norm_num
  have hQu : Q u = 0 := by
    simp only [Q, proj, u, map_add, semiQ3, semiD12, semiD13, semiD23, Pi.add_apply,
      projLast3_symLast2Monomial, Finset.card_filter, Fin.sum_univ_three]
    norm_num
  have hPw : P w = 0 := by
    simp only [P, proj, w, map_add, semiP3, semiE3, Pi.add_apply, projLast3_symLast2Monomial,
      Finset.card_filter, Fin.sum_univ_three]
    norm_num
  have hQw : Q w = 1 := by
    simp only [Q, proj, w, map_add, semiQ3, semiD12, semiD13, semiD23, Pi.add_apply,
      projLast3_symLast2Monomial, Finset.card_filter, Fin.sum_univ_three]
    norm_num
  exact not_isSphericalOn_of_same_weight_semiInvariants (symmetricSubmodule (3 + k) n)
    (borelActBoson (3 + k) n) P Q 6 χ hP_cont hQ_cont hP_hom hQ_hom
    (fun g φ _ => (hsemi g φ).1) (fun g φ _ => (hsemi g φ).2) hu hw
    (by rw [hPu, hQu, hPw, hQw]; norm_num)

/-- **Non-sphericity for distinguishable particles (`L ≥ 3`, `n_j ≥ 2`):** `GL(H₁) × ... × GL(H_L)`
does not act spherically on `ℙ(H₁ ⊗ ... ⊗ H_L)`. -/
public theorem not_isSpherical_distinguishable {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j, 2 ≤ n j) :
    ¬ IsSphericalDistinguishable n := by
  let proj := projLast3General hn
  let P : GeneralTensor n → ℂ := fun ψ => semiP3 (proj ψ)
  let Q : GeneralTensor n → ℂ := fun ψ => semiQ3 (proj ψ)
  let χ : (∀ j : Fin (3 + k), BorelMatrix (n j)) → ℂ := fun g =>
    (∏ r : Fin k, (g (Fin.natAdd 3 r)).val
        ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩
        ⟨n (Fin.natAdd 3 r) - 1, by have := hn (Fin.natAdd 3 r); omega⟩) ^ 6 *
      (((g (Fin.castAdd k 0)).val
            ⟨n (Fin.castAdd k 0) - 2, by have := hn (Fin.castAdd k 0); omega⟩
            ⟨n (Fin.castAdd k 0) - 2, by have := hn (Fin.castAdd k 0); omega⟩ *
          (g (Fin.castAdd k 1)).val
            ⟨n (Fin.castAdd k 1) - 2, by have := hn (Fin.castAdd k 1); omega⟩
            ⟨n (Fin.castAdd k 1) - 2, by have := hn (Fin.castAdd k 1); omega⟩ *
          (g (Fin.castAdd k 2)).val
            ⟨n (Fin.castAdd k 2) - 2, by have := hn (Fin.castAdd k 2); omega⟩
            ⟨n (Fin.castAdd k 2) - 2, by have := hn (Fin.castAdd k 2); omega⟩) ^ 2 *
        ((g (Fin.castAdd k 0)).val
            ⟨n (Fin.castAdd k 0) - 1, by have := hn (Fin.castAdd k 0); omega⟩
            ⟨n (Fin.castAdd k 0) - 1, by have := hn (Fin.castAdd k 0); omega⟩ *
          (g (Fin.castAdd k 1)).val
            ⟨n (Fin.castAdd k 1) - 1, by have := hn (Fin.castAdd k 1); omega⟩
            ⟨n (Fin.castAdd k 1) - 1, by have := hn (Fin.castAdd k 1); omega⟩ *
          (g (Fin.castAdd k 2)).val
            ⟨n (Fin.castAdd k 2) - 1, by have := hn (Fin.castAdd k 2); omega⟩
            ⟨n (Fin.castAdd k 2) - 1, by have := hn (Fin.castAdd k 2); omega⟩) ^ 4)
  have hproj_cont : Continuous proj := proj.continuous_of_finiteDimensional
  have hP_cont : Continuous P := by dsimp [P, semiP3, semiE3]; fun_prop
  have hQ_cont : Continuous Q := by dsimp [Q, semiQ3, semiD12, semiD13, semiD23]; fun_prop
  have hP_hom : ∀ (c : ℂ) (φ : GeneralTensor n), P (c • φ) = c ^ 6 * P φ := by
    intro c φ; simp only [P, map_smul, semiP3, semiE3, Pi.smul_apply, smul_eq_mul]; ring
  have hQ_hom : ∀ (c : ℂ) (φ : GeneralTensor n), Q (c • φ) = c ^ 6 * Q φ := by
    intro c φ; simp only [Q, map_smul, semiQ3, semiD12, semiD13, semiD23, Pi.smul_apply, smul_eq_mul]; ring
  have hsemi : ∀ (g : ∀ j : Fin (3 + k), BorelMatrix (n j)) (φ : GeneralTensor n),
      P (borelActGeneral g φ) = χ g * P φ ∧ Q (borelActGeneral g φ) = χ g * Q φ := by
    intro g φ
    have hact := projLast3General_borelAct hn g φ
    have hcov := semiP3_semiQ3_covariant
      (fun i => borelBottomRight2 (hn (Fin.castAdd k i)) (g (Fin.castAdd k i))) (proj φ)
    have hP_smul (c : ℂ) (v : (Fin 3 → Fin 2) → ℂ) : semiP3 (c • v) = c ^ 6 * semiP3 v := by
      simp only [semiP3, semiE3, Pi.smul_apply, smul_eq_mul]; ring
    have hQ_smul (c : ℂ) (v : (Fin 3 → Fin 2) → ℂ) : semiQ3 (c • v) = c ^ 6 * semiQ3 v := by
      simp only [semiQ3, semiD12, semiD13, semiD23, Pi.smul_apply, smul_eq_mul]; ring
    have hbr1 (i : Fin 3) :
        (borelBottomRight2 (hn (Fin.castAdd k i)) (g (Fin.castAdd k i))).val 1 1 =
          (g (Fin.castAdd k i)).val
            ⟨n (Fin.castAdd k i) - 1, by have := hn (Fin.castAdd k i); omega⟩
            ⟨n (Fin.castAdd k i) - 1, by have := hn (Fin.castAdd k i); omega⟩ := by
      simp only [borelBottomRight2, Matrix.submatrix_apply]
      have hni := hn (Fin.castAdd k i)
      exact congrArg₂ (g (Fin.castAdd k i)).val
        (Fin.ext (by change n (Fin.castAdd k i) - 2 + 1 = n (Fin.castAdd k i) - 1; omega))
        (Fin.ext (by change n (Fin.castAdd k i) - 2 + 1 = n (Fin.castAdd k i) - 1; omega))
    constructor
    · change semiP3 (proj (borelActGeneral g φ)) = _
      rw [hact, hP_smul, hcov.1, hbr1 0, hbr1 1, hbr1 2]
      dsimp [P, χ, borelBottomRight2]; ring
    · change semiQ3 (proj (borelActGeneral g φ)) = _
      rw [hact, hQ_smul, hcov.2, hbr1 0, hbr1 1, hbr1 2]
      dsimp [Q, χ, borelBottomRight2]; ring
  let lift3 (b : Fin 3 → Fin 2) : GeneralTensor n := fun x =>
    if ∀ j : Fin (3 + k),
        x j = (if h : j.val < 3 then ⟨n j - 2 + (b ⟨j.val, h⟩).val, by have := hn j; omega⟩
               else ⟨n j - 1, by have := hn j; omega⟩)
    then 1 else 0
  have hproj_lift (b c : Fin 3 → Fin 2) : proj (lift3 b) c = if c = b then 1 else 0 := by
    simp only [proj, projLast3General, LinearMap.coe_mk, AddHom.coe_mk, lift3]
    have hiff : (∀ j : Fin (3 + k),
        (if h : j.val < 3 then (⟨n j - 2 + (c ⟨j.val, h⟩).val, by have := hn j; omega⟩ : Fin (n j))
         else ⟨n j - 1, by have := hn j; omega⟩) =
        (if h : j.val < 3 then ⟨n j - 2 + (b ⟨j.val, h⟩).val, by have := hn j; omega⟩
         else ⟨n j - 1, by have := hn j; omega⟩)) ↔ c = b := by
      constructor
      · intro hall
        funext i
        have hi := hall (Fin.castAdd k i)
        have hlt : (Fin.castAdd k i).val < 3 := i.isLt
        simp only [hlt, ↓reduceDIte] at hi
        have hv := congrArg Fin.val hi
        dsimp at hv
        exact Fin.ext (by omega)
      · intro h; subst h; intro _; rfl
    by_cases hcb : c = b
    · simp [hcb]
    · simp [hcb, mt hiff.mp hcb]
  let u : GeneralTensor n := lift3 ![1, 1, 1] + lift3 ![0, 0, 0]
  let w : GeneralTensor n :=
    lift3 ![1, 1, 1] + lift3 ![0, 0, 1] + lift3 ![0, 1, 0] + lift3 ![1, 0, 0]
  have hPu : P u = 1 := by
    simp only [P, u, map_add, semiP3, semiE3, Pi.add_apply, hproj_lift]
    norm_num
  have hQu : Q u = 0 := by
    simp only [Q, u, map_add, semiQ3, semiD12, semiD13, semiD23, Pi.add_apply, hproj_lift]
    norm_num
  have hPw : P w = 0 := by
    simp only [P, w, map_add, semiP3, semiE3, Pi.add_apply, hproj_lift]
    norm_num
  have hQw : Q w = 1 := by
    simp only [Q, w, map_add, semiQ3, semiD12, semiD13, semiD23, Pi.add_apply, hproj_lift]
    norm_num
  exact not_isSphericalOn_of_same_weight_semiInvariants ⊤ (borelActGeneral (n := n)) P Q 6 χ
    hP_cont hQ_cont hP_hom hQ_hom
    (fun g φ _ => (hsemi g φ).1) (fun g φ _ => (hsemi g φ).2)
    (u := u) (w := w) Submodule.mem_top Submodule.mem_top
    (by rw [hPu, hQu, hPw, hQw]; norm_num)

/-!
### Non-sphericity for fermions (`L ≥ 3`, `n - L ≥ 3`) via `GL₆`-covariant Hitchin matrix
-/

/-- The `GL₆`-covariant Hitchin matrix `H(t)` of a 3-tensor `t ∈ FermionTensor 3 6`, indexed so
that `H(A · t) * A = (det A) • (A * H(t))`. -/
public def hitchinOp (t : FermionTensor 3 6) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun q p =>
    ∑ σ : Equiv.Perm (Fin 6),
      if σ 0 = p then (Equiv.Perm.sign σ : ℂ) * t ![q, σ 1, σ 2] * t ![σ 3, σ 4, σ 5] else 0

/-- Exact `GL₆`-covariance of the Hitchin matrix: `H(A · t) * A = (det A) • (A * H(t))` for every
`6 × 6` matrix `A` and every 3-tensor `t`. -/
public theorem hitchinOp_tensorMap (A : Matrix (Fin 6) (Fin 6) ℂ) (t : FermionTensor 3 6) :
    hitchinOp (tensorMap (fun _ : Fin 3 => A.mulVecLin) t) * A = A.det • (A * hitchinOp t) := by
  ext q r
  rw [Matrix.mul_apply]
  have hsum_p : ∑ p : Fin 6, hitchinOp (tensorMap (fun _ : Fin 3 => A.mulVecLin) t) q p * A p r =
      ∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℂ) * A (σ 0) r *
        tensorMap (fun _ : Fin 3 => A.mulVecLin) t ![q, σ 1, σ 2] *
        tensorMap (fun _ : Fin 3 => A.mulVecLin) t ![σ 3, σ 4, σ 5] := by
    simp only [hitchinOp, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_ite_eq Finset.univ (σ 0)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum_p]
  let act := tensorMap (fun _ : Fin 3 => A.mulVecLin) t
  have hact (a b c : Fin 6) :
      act ![a, b, c] = ∑ y : Fin 3 → Fin 6, (A a (y 0) * A b (y 1) * A c (y 2)) * t y := by
    dsimp [act]
    rw [tensorMap_mulVecLin_apply]
    apply Finset.sum_congr rfl
    intro y _
    simp [Fin.prod_univ_three, mul_assoc]
  have hprod_expand (σ : Equiv.Perm (Fin 6)) :
      (Equiv.Perm.sign σ : ℂ) * A (σ 0) r * act ![q, σ 1, σ 2] * act ![σ 3, σ 4, σ 5] =
      ∑ y : Fin 6 → Fin 6,
        ((Equiv.Perm.sign σ : ℂ) *
          (A (σ 0) r * A (σ 1) (y 1) * A (σ 2) (y 2) * A (σ 3) (y 3) * A (σ 4) (y 4) * A (σ 5) (y 5))) *
          (A q (y 0) * t ![y 0, y 1, y 2] * t ![y 3, y 4, y 5]) := by
    rw [hact q (σ 1) (σ 2), hact (σ 3) (σ 4) (σ 5)]
    let e : ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) ≃ (Fin 6 → Fin 6) :=
      { toFun := fun ⟨u, v⟩ i => if h : i.val < 3 then u ⟨i.val, h⟩ else v ⟨i.val - 3, by omega⟩
        invFun := fun y => (fun i => y ⟨i.val, by omega⟩, fun i => y ⟨i.val + 3, by omega⟩)
        left_inv := fun ⟨u, v⟩ => by
          ext i <;> simp
        right_inv := fun y => by
          funext i
          by_cases h : i.val < 3
          · simp [h]
          · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    have hu : ![e (u, v) 0, e (u, v) 1, e (u, v) 2] = u := by funext i; fin_cases i <;> rfl
    have hv : ![e (u, v) 3, e (u, v) 4, e (u, v) 5] = v := by funext i; fin_cases i <;> rfl
    rw [hu, hv]
    have h0 : e (u, v) 0 = u 0 := rfl
    have h1 : e (u, v) 1 = u 1 := rfl
    have h2 : e (u, v) 2 = u 2 := rfl
    have h3 : e (u, v) 3 = v 0 := rfl
    have h4 : e (u, v) 4 = v 1 := rfl
    have h5 : e (u, v) 5 = v 2 := rfl
    rw [h0, h1, h2, h3, h4, h5]
    ring
  dsimp only [act] at hprod_expand
  simp_rw [hprod_expand]
  rw [Finset.sum_comm]
  have hinner (y : Fin 6 → Fin 6) :
      ∑ σ : Equiv.Perm (Fin 6),
          ((Equiv.Perm.sign σ : ℂ) *
            (A (σ 0) r * A (σ 1) (y 1) * A (σ 2) (y 2) * A (σ 3) (y 3) * A (σ 4) (y 4) * A (σ 5) (y 5))) *
          (A q (y 0) * t ![y 0, y 1, y 2] * t ![y 3, y 4, y 5]) =
        (Matrix.of fun i j : Fin 6 => A i (Function.update y 0 r j)).det *
          (A q (y 0) * t ![y 0, y 1, y 2] * t ![y 3, y 4, y 5]) := by
    rw [← Finset.sum_mul, Matrix.det_apply']
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    simp [Fin.prod_univ_six, mul_assoc]
  simp_rw [hinner]
  have hdet_y (y : Fin 6 → Fin 6) :
      (Matrix.of fun i j : Fin 6 => A i (Function.update y 0 r j)).det =
        if h : Function.Bijective (Function.update y 0 r) then
          (Equiv.Perm.sign (Equiv.ofBijective (Function.update y 0 r) h) : ℂ) * A.det
        else 0 := by
    by_cases hbij : Function.Bijective (Function.update y 0 r)
    · rw [dite_eq_left hbij]
      let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective (Function.update y 0 r) hbij
      have hmat : (Matrix.of fun i j : Fin 6 => A i (Function.update y 0 r j)) =
          (Aᵀ.submatrix τ id)ᵀ := by
        ext i j; rfl
      rw [hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
    · rw [dite_eq_right hbij]
      have hnotinj : ¬ Function.Injective (Function.update y 0 r) :=
        fun hinj => hbij (Finite.injective_iff_bijective.mp hinj)
      simp only [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨j₁, j₂, hcol, hne⟩
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hcol])
  simp_rw [hdet_y]
  -- Split y into (y 0, tail) and identify bijective updates with permutations τ with τ 0 = r
  let eSplit : (Fin 6 × (Fin 5 → Fin 6)) ≃ (Fin 6 → Fin 6) :=
    { toFun := fun ⟨y0, tail⟩ => Fin.cons y0 tail
      invFun := fun y => (y 0, Fin.tail y)
      left_inv := fun ⟨_, _⟩ => by ext <;> rfl
      right_inv := fun y => Fin.cons_self_tail y }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, Matrix.mul_apply, hitchinOp, Matrix.of_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y0 _
  have hrhs_y0 : A.det * (A q y0 *
      ∑ τ : Equiv.Perm (Fin 6), if τ 0 = r then
        (Equiv.Perm.sign τ : ℂ) * t ![y0, τ 1, τ 2] * t ![τ 3, τ 4, τ 5] else 0) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 6) => τ 0 = r),
        ((Equiv.Perm.sign τ : ℂ) * A.det) * (A q y0 * t ![y0, τ 1, τ 2] * t ![τ 3, τ 4, τ 5]) := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    split_ifs <;> ring
  rw [hrhs_y0]
  have hsub : ∑ tail : Fin 5 → Fin 6,
        (if h : Function.Bijective (Function.update (eSplit (y0, tail)) 0 r) then
          (Equiv.Perm.sign (Equiv.ofBijective (Function.update (eSplit (y0, tail)) 0 r) h) : ℂ) * A.det
        else 0) * (A q (eSplit (y0, tail) 0) *
          t ![eSplit (y0, tail) 0, eSplit (y0, tail) 1, eSplit (y0, tail) 2] *
          t ![eSplit (y0, tail) 3, eSplit (y0, tail) 4, eSplit (y0, tail) 5]) =
      ∑ tail ∈ Finset.univ.filter (fun tail : Fin 5 → Fin 6 =>
          Function.Bijective (Function.update (eSplit (y0, tail)) 0 r)),
        (if h : Function.Bijective (Function.update (eSplit (y0, tail)) 0 r) then
          (Equiv.Perm.sign (Equiv.ofBijective (Function.update (eSplit (y0, tail)) 0 r) h) : ℂ) * A.det
        else 0) * (A q (eSplit (y0, tail) 0) *
          t ![eSplit (y0, tail) 0, eSplit (y0, tail) 1, eSplit (y0, tail) 2] *
          t ![eSplit (y0, tail) 3, eSplit (y0, tail) 4, eSplit (y0, tail) 5]) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro tail _ hnot
    have hb : ¬ Function.Bijective (Function.update (eSplit (y0, tail)) 0 r) := by simpa using hnot
    rw [dite_eq_right hb, zero_mul]
  rw [hsub]
  refine Finset.sum_bij (fun tail htail =>
      Equiv.ofBijective (Function.update (eSplit (y0, tail)) 0 r) (Finset.mem_filter.mp htail).2)
    ?_ ?_ ?_ ?_
  · intro tail htail
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp
  · intro tail₁ h₁ tail₂ h₂ heq
    funext i
    have hi := congrArg (fun (τ : Equiv.Perm (Fin 6)) => τ i.succ) heq
    simpa [eSplit] using hi
  · intro τ hτ
    have hτ0 : τ 0 = r := (Finset.mem_filter.mp hτ).2
    let tail : Fin 5 → Fin 6 := fun i => τ i.succ
    have hupd : Function.update (eSplit (y0, tail)) 0 r = τ := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [hτ0]
      · simp [eSplit, tail]
    have hbij : Function.Bijective (Function.update (eSplit (y0, tail)) 0 r) := by
      rw [hupd]; exact τ.bijective
    refine ⟨tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij⟩, ?_⟩
    apply Equiv.ext; intro k
    exact congr_fun hupd k
  · intro tail htail
    have hbij := (Finset.mem_filter.mp htail).2
    rw [dite_eq_left hbij]
    have he0 : eSplit (y0, tail) 0 = y0 := rfl
    have hek (k : Fin 6) (hk : k ≠ 0) :
        eSplit (y0, tail) k =
          Equiv.ofBijective (Function.update (eSplit (y0, tail)) 0 r) hbij k := by
      change eSplit (y0, tail) k = Function.update (eSplit (y0, tail)) 0 r k
      rw [Function.update_of_ne hk]
    rw [he0, hek 1 (by decide), hek 2 (by decide), hek 3 (by decide), hek 4 (by decide),
      hek 5 (by decide)]

/-- First degree-6 `B₆`-semi-invariant on `Λ³ ℂ⁶`: `P_F(t) = t(3,4,5)² * tr(H(t)²)`. -/
private def semiPF6 (t : FermionTensor 3 6) : ℂ :=
  (t ![3, 4, 5]) ^ 2 * Matrix.trace (hitchinOp t * hitchinOp t)

/-- Second degree-6 `B₆`-semi-invariant on `Λ³ ℂ⁶`: `Q_F(t) = det(H(t)_{{3,4,5},{0,1,2}})`,
sharing the exact same `B₆`-weight as `P_F`. -/
private def semiQF6 (t : FermionTensor 3 6) : ℂ :=
  ((hitchinOp t).submatrix (fun i : Fin 3 => ⟨3 + i.val, by omega⟩)
    (fun j : Fin 3 => ⟨j.val, by omega⟩)).det

/-- Under `A ∈ B₆`, `t(3, 4, 5)` transforms by `A 3 3 * A 4 4 * A 5 5` for alternating `t`. -/
private theorem borelActFermion6_345 (A : BorelMatrix 6) {t : FermionTensor 3 6}
    (ht : IsAlternatingTensor t) :
    borelActFermion 3 6 A t ![3, 4, 5] =
      (A.val 3 3 * A.val 4 4 * A.val 5 5) * t ![3, 4, 5] := by
  rw [borelActFermion, tensorMap_mulVecLin_apply]
  rw [Finset.sum_eq_single ![3, 4, 5]]
  · simp [Fin.prod_univ_three, mul_assoc]
  · intro y _ hne
    by_cases hge : 3 ≤ (y 0).val ∧ 4 ≤ (y 1).val ∧ 5 ≤ (y 2).val
    · have hy2 : y 2 = 5 := Fin.ext (by have := (y 2).isLt; omega)
      by_cases hy1 : y 1 = 4
      · by_cases hy0 : y 0 = 3
        · exfalso; apply hne; funext k; fin_cases k <;> assumption
        · have hy0' : y 0 = 4 ∨ y 0 = 5 := by
            have := (y 0).isLt; have : (y 0).val ≠ 3 := fun h => hy0 (Fin.ext h)
            rcases (by omega : (y 0).val = 4 ∨ (y 0).val = 5) with h4 | h5
            · left; exact Fin.ext h4
            · right; exact Fin.ext h5
          rcases hy0' with h4 | h5
          · rw [ht.eq_zero_of_eq (by decide : (0 : Fin 3) ≠ 1) (by rw [h4, hy1]), mul_zero]
          · rw [ht.eq_zero_of_eq (by decide : (0 : Fin 3) ≠ 2) (by rw [h5, hy2]), mul_zero]
      · have hy1' : y 1 = 5 := Fin.ext (by have := (y 1).isLt; have : (y 1).val ≠ 4 := fun h => hy1 (Fin.ext h); omega)
        rw [ht.eq_zero_of_eq (by decide : (1 : Fin 3) ≠ 2) (by rw [hy1', hy2]), mul_zero]
    · push Not at hge
      by_cases h0 : (y 0).val < 3
      · rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (A.property.1 3 (y 0) h0), zero_mul]
      · by_cases h1 : (y 1).val < 4
        · rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) (A.property.1 4 (y 1) h1), zero_mul]
        · have h2 : (y 2).val < 5 := hge (by omega) (by omega)
          rw [Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (A.property.1 5 (y 2) h2), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact `B₆`-covariance of `semiPF6` and `semiQF6` on alternating 3-forms in `Λ³ ℂ⁶`, with the
identical weight `(det A)² * (A 3 3 * A 4 4 * A 5 5)²`. -/
private theorem semiPF6_semiQF6_covariant (A : BorelMatrix 6) {t : FermionTensor 3 6}
    (ht : IsAlternatingTensor t) :
    semiPF6 (borelActFermion 3 6 A t) =
        A.val.det ^ 2 * (A.val 3 3 * A.val 4 4 * A.val 5 5) ^ 2 * semiPF6 t ∧
      semiQF6 (borelActFermion 3 6 A t) =
        A.val.det ^ 2 * (A.val 3 3 * A.val 4 4 * A.val 5 5) ^ 2 * semiQF6 t := by
  have hunit : IsUnit A.val.det := isUnit_iff_ne_zero.mpr (borelMatrix_det_ne_zero A)
  have hAAinv : A.val * A.val⁻¹ = 1 := Matrix.mul_nonsing_inv A.val hunit
  have hAinvA : A.val⁻¹ * A.val = 1 := Matrix.nonsing_inv_mul A.val hunit
  have hHconj : hitchinOp (borelActFermion 3 6 A t) =
      A.val.det • (A.val * hitchinOp t * A.val⁻¹) := by
    have hcov := hitchinOp_tensorMap A.val t
    calc
      hitchinOp (borelActFermion 3 6 A t)
        = hitchinOp (borelActFermion 3 6 A t) * (A.val * A.val⁻¹) := by rw [hAAinv, Matrix.mul_one]
      _ = (hitchinOp (borelActFermion 3 6 A t) * A.val) * A.val⁻¹ := by rw [Matrix.mul_assoc]
      _ = (A.val.det • (A.val * hitchinOp t)) * A.val⁻¹ := by rw [borelActFermion, hcov]
      _ = A.val.det • (A.val * hitchinOp t * A.val⁻¹) := Matrix.smul_mul _ _ _
  constructor
  · simp only [semiPF6]
    rw [borelActFermion6_345 A ht, hHconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul]
    have hsq : (A.val * hitchinOp t * A.val⁻¹) * (A.val * hitchinOp t * A.val⁻¹) =
        A.val * (hitchinOp t * hitchinOp t) * A.val⁻¹ := by
      calc
        (A.val * hitchinOp t * A.val⁻¹) * (A.val * hitchinOp t * A.val⁻¹)
          = A.val * hitchinOp t * (A.val⁻¹ * A.val) * hitchinOp t * A.val⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = A.val * (hitchinOp t * hitchinOp t) * A.val⁻¹ := by
            rw [hAinvA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_cycle, hAinvA, Matrix.one_mul]
    ring
  · simp only [semiQF6]
    rw [hHconj]
    let hi : Fin 3 → Fin 6 := fun i => ⟨3 + i.val, by omega⟩
    let lo : Fin 3 → Fin 6 := fun j => ⟨j.val, by omega⟩
    have hsub : (A.val.det • (A.val * hitchinOp t * A.val⁻¹)).submatrix hi lo =
        A.val.det • ((A.val.submatrix hi hi) * ((hitchinOp t).submatrix hi lo) *
          ((borelInv A).val.submatrix lo lo)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.mul_apply]
      have hlhs : ∑ l : Fin 6, (∑ k : Fin 6, A.val (hi i) k * hitchinOp t k l) * A.val⁻¹ l (lo j) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin 6 => l.val < 3),
            (∑ k ∈ Finset.univ.filter (fun k : Fin 6 => 3 ≤ k.val),
              A.val (hi i) k * hitchinOp t k l) * A.val⁻¹ l (lo j) := by
        have houter : ∀ l : Fin 6, ¬ l.val < 3 → A.val⁻¹ l (lo j) = 0 := by
          intro l hl
          exact (borelInv A).property.1 l (lo j) (by change j.val < l.val; omega)
        have hinner (l : Fin 6) :
            ∑ k : Fin 6, A.val (hi i) k * hitchinOp t k l =
            ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => 3 ≤ k.val),
              A.val (hi i) k * hitchinOp t k l := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hk
          have hlt : k < hi i := by
            have : ¬ 3 ≤ k.val := by simpa using hk
            change k.val < 3 + i.val; omega
          rw [A.property.1 (hi i) k hlt, zero_mul]
        symm
        calc
          ∑ l ∈ Finset.univ.filter (fun l : Fin 6 => l.val < 3),
              (∑ k ∈ Finset.univ.filter (fun k : Fin 6 => 3 ≤ k.val),
                A.val (hi i) k * hitchinOp t k l) * A.val⁻¹ l (lo j)
            = ∑ l ∈ Finset.univ.filter (fun l : Fin 6 => l.val < 3),
                (∑ k : Fin 6, A.val (hi i) k * hitchinOp t k l) * A.val⁻¹ l (lo j) := by
              apply Finset.sum_congr rfl; intro l _; rw [← hinner l]
          _ = ∑ l : Fin 6, (∑ k : Fin 6, A.val (hi i) k * hitchinOp t k l) * A.val⁻¹ l (lo j) := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro l _ hl
              rw [houter l (by simpa using hl), mul_zero]
      rw [hlhs]
      symm
      refine Finset.sum_bij (fun l _ => lo l)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun l₁ _ l₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [lo] at this; exact this))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
      intro l _
      exact congrArg (· * A.val⁻¹ (lo l) (lo j)) <|
        Finset.sum_bij (fun k _ => hi k)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [hi]; omega⟩)
          (fun k₁ _ k₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [hi] at this; omega))
          (fun k hk => ⟨⟨k.val - 3, by have := (Finset.mem_filter.mp hk).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp [hi]; omega)⟩)
          (fun _ _ => rfl)
    rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
    have hdet_hi : (A.val.submatrix hi hi).det = A.val 3 3 * A.val 4 4 * A.val 5 5 := by
      rw [det_of_upperTriangular_entries]
      · simp [Fin.prod_univ_three, hi, mul_assoc]
      · intro p q hpq; exact A.property.1 (hi p) (hi q) (by change 3 + q.val < 3 + p.val; change q.val < p.val at hpq; omega)
    have hdet_lo : ((borelInv A).val.submatrix lo lo).det =
        (A.val 0 0 * A.val 1 1 * A.val 2 2)⁻¹ := by
      rw [det_of_upperTriangular_entries]
      · simp [Fin.prod_univ_three, lo, borelInv_diag, mul_assoc]
      · intro p q hpq; exact (borelInv A).property.1 (lo p) (lo q) hpq
    have hdetA : A.val.det =
        (A.val 0 0 * A.val 1 1 * A.val 2 2) * (A.val 3 3 * A.val 4 4 * A.val 5 5) := by
      rw [det_of_upperTriangular_entries A.val A.property.1, Fin.prod_univ_six]
      ring
    have h012 : A.val 0 0 * A.val 1 1 * A.val 2 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (A.property.2 0) (A.property.2 1)) (A.property.2 2)
    rw [hdet_hi, hdet_lo]
    calc
      A.val.det ^ 3 * (A.val 3 3 * A.val 4 4 * A.val 5 5 *
          ((hitchinOp t).submatrix hi lo).det * (A.val 0 0 * A.val 1 1 * A.val 2 2)⁻¹)
        = A.val.det ^ 2 * (A.val.det * (A.val 0 0 * A.val 1 1 * A.val 2 2)⁻¹) *
            (A.val 3 3 * A.val 4 4 * A.val 5 5) * ((hitchinOp t).submatrix hi lo).det := by ring
      _ = A.val.det ^ 2 * (A.val 3 3 * A.val 4 4 * A.val 5 5) ^ 2 *
            ((hitchinOp t).submatrix hi lo).det := by
          rw [hdetA]; field_simp [h012]

/-- Extracting the contiguous `6 × 6` Borel block at rows/columns `[n - 6 - k, n - k)` from
`A ∈ BorelMatrix n` (`6 + k ≤ n`). -/
private def borelBlock6 {k n : ℕ} (hn : 6 + k ≤ n) (A : BorelMatrix n) : BorelMatrix 6 :=
  ⟨A.val.submatrix (fun i : Fin 6 => ⟨n - 6 - k + i.val, by omega⟩)
      (fun j : Fin 6 => ⟨n - 6 - k + j.val, by omega⟩), by
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply A.property.1
      change n - 6 - k + j.val < n - 6 - k + i.val
      change j.val < i.val at hij
      omega
    · intro i
      exact A.property.2 ⟨n - 6 - k + i.val, by omega⟩⟩

/-- `B_n`-equivariant projection from `Λ^(3+k) ℂⁿ` (`6 + k ≤ n`) to `Λ³ ℂ⁶`, placing the last `k`
slots at the top indices `n - k, ..., n - 1` and restricting the first 3 slots to the preceding 6
indices `n - 6 - k, ..., n - 1 - k`. -/
private def projLastFermion {k n : ℕ} (hn : 6 + k ≤ n) :
    FermionTensor (3 + k) n →ₗ[ℂ] FermionTensor 3 6 where
  toFun ψ b := ψ fun j =>
    if h : j.val < 3 then ⟨n - 6 - k + (b ⟨j.val, h⟩).val, by omega⟩
    else ⟨n - k + (j.val - 3), by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `projLastFermion` intertwines `borelActFermion (3 + k) n` on alternating tensors with
`borelActFermion 3 6` via `borelBlock6`, up to the top-`k` diagonal character. -/
private theorem projLastFermion_borelAct {k n : ℕ} (hn : 6 + k ≤ n)
    (A : BorelMatrix n) {ψ : FermionTensor (3 + k) n} (hψ : IsAlternatingTensor ψ) :
    projLastFermion hn (borelActFermion (3 + k) n A ψ) =
      (∏ r : Fin k, A.val ⟨n - k + r.val, by omega⟩ ⟨n - k + r.val, by omega⟩) •
        borelActFermion 3 6 (borelBlock6 hn A) (projLastFermion hn ψ) := by
  funext b
  simp only [projLastFermion, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [borelActFermion, tensorMap_mulVecLin_apply, borelActFermion, tensorMap_mulVecLin_apply,
    Finset.mul_sum]
  let lift : (Fin 3 → Fin 6) → (Fin (3 + k) → Fin n) := fun c j =>
    if h : j.val < 3 then ⟨n - 6 - k + (c ⟨j.val, h⟩).val, by omega⟩
    else ⟨n - k + (j.val - 3), by omega⟩
  have hsub : ∑ y : Fin (3 + k) → Fin n, (∏ j : Fin (3 + k), A.val (lift b j) (y j)) * ψ y =
      ∑ y ∈ Finset.univ.image lift, (∏ j : Fin (3 + k), A.val (lift b j) (y j)) * ψ y := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    by_cases hzero_prod : ∃ j : Fin (3 + k), (y j).val < (lift b j).val
    · rcases hzero_prod with ⟨j0, hj0⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j0) (A.property.1 (lift b j0) (y j0) hj0), zero_mul]
    · push Not at hzero_prod
      by_cases hinj : Function.Injective y
      · exfalso
        have htail : ∀ (d : ℕ) (r : Fin k), k - 1 - r.val = d →
            (y (Fin.natAdd 3 r)).val = n - k + r.val := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ih =>
            intro r hd
            have hge : n - k + r.val ≤ (y (Fin.natAdd 3 r)).val := by
              have h1 := hzero_prod (Fin.natAdd 3 r)
              have hnot : ¬ (Fin.natAdd 3 r).val < 3 := by simp
              simp only [lift, hnot, ↓reduceDIte] at h1
              change n - k + ((Fin.natAdd 3 r).val - 3) ≤ _ at h1
              simp only [Fin.val_natAdd, Nat.add_sub_cancel_left] at h1
              exact h1
            have hlt : (y (Fin.natAdd 3 r)).val < n := (y _).isLt
            by_contra hne
            have hgt : n - k + r.val < (y (Fin.natAdd 3 r)).val := by omega
            let r' : Fin k := ⟨(y (Fin.natAdd 3 r)).val - (n - k), by omega⟩
            have hr'gt : r.val < r'.val := by dsimp [r']; omega
            have hd' : k - 1 - r'.val < d := by have := r'.isLt; omega
            have hprev := ih (k - 1 - r'.val) hd' r' rfl
            have heq_y : y (Fin.natAdd 3 r) = y (Fin.natAdd 3 r') := by
              apply Fin.ext
              have hr'v : r'.val = (y (Fin.natAdd 3 r)).val - (n - k) := rfl
              rw [hprev, hr'v]; omega
            have heq_idx := hinj heq_y
            have := congrArg Fin.val heq_idx
            simp only [Fin.val_natAdd] at this
            omega
        have hhead : ∀ i : Fin 3, n - 6 - k ≤ (y (Fin.castAdd k i)).val ∧
            (y (Fin.castAdd k i)).val < n - k := by
          intro i
          have hge : n - 6 - k ≤ (y (Fin.castAdd k i)).val := by
            have := hzero_prod (Fin.castAdd k i)
            have hlt : (Fin.castAdd k i).val < 3 := i.isLt
            simp only [lift, hlt, ↓reduceDIte] at this
            omega
          refine ⟨hge, ?_⟩
          by_contra hge2
          have hval_ge : n - k ≤ (y (Fin.castAdd k i)).val := by omega
          have hval_lt : (y (Fin.castAdd k i)).val < n := (y _).isLt
          let r : Fin k := ⟨(y (Fin.castAdd k i)).val - (n - k), by omega⟩
          have hr_eq := htail (k - 1 - r.val) r rfl
          have heq_y : y (Fin.castAdd k i) = y (Fin.natAdd 3 r) := by
            apply Fin.ext
            have hrv : r.val = (y (Fin.castAdd k i)).val - (n - k) := rfl
            rw [hr_eq, hrv]; omega
          have heq_idx := hinj heq_y
          have := congrArg Fin.val heq_idx
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          have := i.isLt
          omega
        apply hy
        refine Finset.mem_image.mpr ⟨fun i => ⟨(y (Fin.castAdd k i)).val - (n - 6 - k), by
            have := hhead i; omega⟩, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j.val < 3
        · have hcast : Fin.castAdd k ⟨j.val, hj⟩ = j := Fin.ext rfl
          have h1 := hhead ⟨j.val, hj⟩
          rw [hcast] at h1
          apply Fin.ext
          simp only [lift, hj, ↓reduceDIte, hcast]
          omega
        · let r : Fin k := ⟨j.val - 3, by omega⟩
          have hnat : Fin.natAdd 3 r = j := Fin.ext (by dsimp [r]; omega)
          have h2 := htail (k - 1 - r.val) r rfl
          rw [hnat] at h2
          apply Fin.ext
          simp only [lift, hj, ↓reduceDIte]
          dsimp [r] at h2
          exact h2.symm
      · simp only [Function.Injective] at hinj
        push Not at hinj
        rcases hinj with ⟨j₁, j₂, heq, hne⟩
        rw [hψ.eq_zero_of_eq hne heq, mul_zero]
  rw [hsub, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro c _
    have hsplit : (∏ j : Fin (3 + k), A.val (lift b j) (lift c j)) =
        (∏ r : Fin k, A.val ⟨n - k + r.val, by omega⟩ ⟨n - k + r.val, by omega⟩) *
          (∏ i : Fin 3, (borelBlock6 hn A).val (b i) (c i)) := by
      rw [Fin.prod_univ_add, mul_comm]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun r _ => by simp [lift])
        (Finset.prod_congr rfl fun i _ => by simp [lift, borelBlock6])
    rw [hsplit, mul_assoc]
  · intro c₁ _ c₂ _ heq
    funext i
    have hi := congr_fun heq (Fin.castAdd k i)
    have hlt : (Fin.castAdd k i).val < 3 := i.isLt
    simp only [lift, hlt, ↓reduceDIte] at hi
    have hv := congrArg Fin.val hi
    dsimp at hv
    exact Fin.ext (by omega)

/-- Lifting a 3-form `ω ∈ Λ³ ℂ⁶` into `Λ^(3+k) ℂⁿ` (`6 + k ≤ n`) supported on the last `6 + k`
basis vectors `e_{n-6-k}, ..., e_{n-1}`, wedging with `e_{n-k} ∧ ... ∧ e_{n-1}`. -/
private def liftLastFermionBasis {k n : ℕ} (hn : 6 + k ≤ n) (a b c : Fin 6) :
    FermionTensor (3 + k) n :=
  wedgeProd fun j : Fin (3 + k) =>
    if h : j.val < 3 then
      basisVectorN ⟨n - 6 - k + (![a, b, c] ⟨j.val, h⟩).val, by omega⟩
    else
      basisVectorN ⟨n - k + (j.val - 3), by omega⟩

/-- `projLastFermion` recovers `fermionBasis3 a b c` from `liftLastFermionBasis hn a b c`. -/
private theorem projLastFermion_liftLastFermionBasis {k n : ℕ} (hn : 6 + k ≤ n) (a b c : Fin 6) :
    projLastFermion hn (liftLastFermionBasis hn a b c) = fermionBasis3 a b c := by
  funext z
  simp only [projLastFermion, LinearMap.coe_mk, AddHom.coe_mk, liftLastFermionBasis,
    fermionBasis3, wedgeProd]
  let M : Matrix (Fin (3 + k)) (Fin (3 + k)) ℂ :=
    Matrix.of fun i j =>
      (if h : j.val < 3 then
          basisVectorN (⟨n - 6 - k + (![a, b, c] ⟨j.val, h⟩).val, by
            have := (![a, b, c] ⟨j.val, h⟩).isLt; omega⟩ : Fin n)
       else basisVectorN (⟨n - k + (j.val - 3), by omega⟩ : Fin n))
      (if h : i.val < 3 then
          (⟨n - 6 - k + (z ⟨i.val, h⟩).val, by have := (z ⟨i.val, h⟩).isLt; omega⟩ : Fin n)
       else (⟨n - k + (i.val - 3), by omega⟩ : Fin n))
  let e : Fin 3 ⊕ Fin k ≃ Fin (3 + k) := finSumFinEquiv
  let T : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => basisVectorN (![a, b, c] j) (z i)
  have hM : M = (Matrix.fromBlocks T 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix e.symm e.symm := by
    ext i j
    cases hi : e.symm i with
    | inl i' =>
      have hi_val : i.val = i'.val := finSumFinEquiv_symm_eq_inl_val hi
      have hi_lt : i.val < 3 := by omega
      cases hj : e.symm j with
      | inl j' =>
        have hj_val : j.val = j'.val := finSumFinEquiv_symm_eq_inl_val hj
        have hj_lt : j.val < 3 := by omega
        simp only [M, T, Matrix.of_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
          hi_lt, hj_lt, ↓reduceDIte, basisVectorN]
        have hi' : (⟨i.val, hi_lt⟩ : Fin 3) = i' := Fin.ext hi_val
        have hj' : (⟨j.val, hj_lt⟩ : Fin 3) = j' := Fin.ext hj_val
        have hif : (⟨n - 6 - k + (z ⟨i.val, hi_lt⟩).val, by have := (z ⟨i.val, hi_lt⟩).isLt; omega⟩ : Fin n) =
            ⟨n - 6 - k + (![a, b, c] ⟨j.val, hj_lt⟩).val, by have := (![a, b, c] ⟨j.val, hj_lt⟩).isLt; omega⟩ ↔
            z i' = ![a, b, c] j' := by
          rw [Fin.ext_iff]; dsimp
          constructor
          · intro h; rw [← hi', ← hj']; exact Fin.ext (by omega)
          · intro h; rw [hi', hj', h]
        by_cases hz : z i' = ![a, b, c] j'
        · rw [ite_eq_left (hif.mpr hz), ite_eq_left hz]
        · rw [ite_eq_right (mt hif.mp hz), ite_eq_right hz]
      | inr j' =>
        have hj_val : j.val = 3 + j'.val := finSumFinEquiv_symm_eq_inr_val hj
        have hj_nlt : ¬ j.val < 3 := by omega
        simp only [M, Matrix.of_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₂,
          hi_lt, hj_nlt, ↓reduceDIte, basisVectorN, Matrix.zero_apply]
        have hne : (⟨n - 6 - k + (z ⟨i.val, hi_lt⟩).val, by have := (z ⟨i.val, hi_lt⟩).isLt; omega⟩ : Fin n) ≠
            ⟨n - k + (j.val - 3), by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv
          have := (z ⟨i.val, hi_lt⟩).isLt; omega
        exact ite_eq_right hne
    | inr i' =>
      have hi_val : i.val = 3 + i'.val := finSumFinEquiv_symm_eq_inr_val hi
      have hi_nlt : ¬ i.val < 3 := by omega
      cases hj : e.symm j with
      | inl j' =>
        have hj_val : j.val = j'.val := finSumFinEquiv_symm_eq_inl_val hj
        have hj_lt : j.val < 3 := by omega
        simp only [M, Matrix.of_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₁,
          hi_nlt, hj_lt, ↓reduceDIte, basisVectorN, Matrix.zero_apply]
        have hne : (⟨n - k + (i.val - 3), by omega⟩ : Fin n) ≠
            ⟨n - 6 - k + (![a, b, c] ⟨j.val, hj_lt⟩).val, by have := (![a, b, c] ⟨j.val, hj_lt⟩).isLt; omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv
          have := (![a, b, c] ⟨j.val, hj_lt⟩).isLt; omega
        exact ite_eq_right hne
      | inr j' =>
        have hj_val : j.val = 3 + j'.val := finSumFinEquiv_symm_eq_inr_val hj
        have hj_nlt : ¬ j.val < 3 := by omega
        simp only [M, Matrix.of_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₂,
          hi_nlt, hj_nlt, ↓reduceDIte, basisVectorN, Matrix.one_apply]
        have hif : (⟨n - k + (i.val - 3), by omega⟩ : Fin n) =
            ⟨n - k + (j.val - 3), by omega⟩ ↔ i' = j' := by
          constructor
          · intro h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro h; subst h; exact Fin.ext (by dsimp; omega)
        by_cases hij : i' = j'
        · rw [ite_eq_left (hif.mpr hij), ite_eq_left hij]
        · rw [ite_eq_right (mt hif.mp hij), ite_eq_right hij]
  have hT_eq : (Matrix.of fun i j : Fin 3 =>
      (![basisVectorN a, basisVectorN b, basisVectorN c] j) (z i)) = T := by
    ext i j; fin_cases j <;> rfl
  rw [hT_eq]
  change M.det = T.det
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Evaluation of `fermionBasis3` on arbitrary triples via permutations of `Fin 3`. -/
private theorem fermionBasis3_eval_perm (A : Fin 3 → Fin 6) (hA : Function.Injective A)
    (x : Fin 3 → Fin 6) :
    fermionBasis3 (A 0) (A 1) (A 2) x =
      if h : ∃ τ : Equiv.Perm (Fin 3), x = A ∘ τ then (Equiv.Perm.sign h.choose : ℂ) else 0 := by
  simp only [fermionBasis3, wedgeProd]
  have hmat_eq : (Matrix.of fun i j : Fin 3 =>
      (![basisVectorN (A 0), basisVectorN (A 1), basisVectorN (A 2)] j) (x i)) =
      Matrix.of fun i j : Fin 3 => basisVectorN (A j) (x i) := by
    ext i j; fin_cases j <;> rfl
  rw [hmat_eq]
  by_cases hex : ∃ τ : Equiv.Perm (Fin 3), x = A ∘ τ
  · rw [dite_eq_left hex]
    have hmat : (Matrix.of fun i j : Fin 3 => basisVectorN (A j) (x i)) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix hex.choose id := by
      ext i j
      have hxi : x i = A (hex.choose i) := congr_fun hex.choose_spec i
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hxi, basisVectorN,
        Matrix.one_apply, hA.eq_iff]
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
  · rw [dite_eq_right hex]
    by_cases hsub : ∀ i : Fin 3, x i ∈ Set.range A
    · choose f hf using hsub
      have hni : ¬ Function.Injective f := by
        intro hinj; apply hex
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), funext fun i => (hf i).symm⟩
      simp only [Function.Injective] at hni; push Not at hni
      rcases hni with ⟨i₁, i₂, heq, hne⟩
      have hx_eq : x i₁ = x i₂ := by rw [← hf i₁, ← hf i₂, heq]
      exact Matrix.det_zero_of_row_eq hne (by funext j; simp [hx_eq])
    · push Not at hsub; rcases hsub with ⟨i0, hi0⟩
      exact Matrix.det_eq_zero_of_row_eq_zero i0 fun j => by
        have hne : x i0 ≠ A j := fun h => hi0 ⟨j, h.symm⟩
        simp [basisVectorN, hne]

/-- Evaluation of `fermionBasis3` on a permutation `A ∘ τ`. -/
private theorem fermionBasis3_comp_perm (A : Fin 3 → Fin 6) (hA : Function.Injective A)
    (τ : Equiv.Perm (Fin 3)) :
    fermionBasis3 (A 0) (A 1) (A 2) (A ∘ τ) = (Equiv.Perm.sign τ : ℂ) := by
  rw [fermionBasis3_eval_perm A hA (A ∘ τ), dite_eq_left ⟨τ, rfl⟩]
  have hch : (⟨τ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), A ∘ τ = A ∘ σ).choose = τ := by
    apply Equiv.ext; intro i
    have hspec := Exists.choose_spec (⟨τ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), A ∘ τ = A ∘ σ)
    exact hA (by simpa [Function.comp] using (congr_fun hspec i).symm)
  rw [hch]

/-- Bilinear pair contraction appearing in `hitchinOp`. -/
private def hitchinPair (A B : Fin 3 → Fin 6) (q p : Fin 6) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 6),
    if σ 0 = p then
      (Equiv.Perm.sign σ : ℂ) *
        fermionBasis3 (A 0) (A 1) (A 2) ![q, σ 1, σ 2] *
        fermionBasis3 (B 0) (B 1) (B 2) ![σ 3, σ 4, σ 5]
    else 0

/-- Equivalence identifying `Fin 2` with `{1, 2} ⊆ Fin 6`. -/
private def hitchinEquiv2 : Fin 2 ≃ {x : Fin 6 // x.val = 1 ∨ x.val = 2} where
  toFun i := ⟨⟨1 + i.val, by omega⟩, by fin_cases i <;> decide⟩
  invFun x := ⟨x.1.val - 1, by rcases x.2 with h | h <;> omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv x := Subtype.ext (Fin.ext (by rcases x.2 with h | h <;> dsimp <;> omega))

/-- Equivalence identifying `Fin 3` with `{3, 4, 5} ⊆ Fin 6`. -/
private def hitchinEquiv3 : Fin 3 ≃ {x : Fin 6 // 3 ≤ x.val} where
  toFun i := ⟨⟨3 + i.val, by omega⟩, by dsimp; omega⟩
  invFun x := ⟨x.1.val - 3, by have := x.1.isLt; have := x.2; omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv x := Subtype.ext (Fin.ext (by have := x.2; dsimp; omega))

/-- Pointwise values of `Equiv.Perm.extendDomain τ₂ hitchinEquiv2`. -/
private theorem hitchinEmb2_val (τ₂ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 0 = 0 ∧
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 1 = ⟨1 + (τ₂ 0).val, by omega⟩ ∧
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 2 = ⟨1 + (τ₂ 1).val, by omega⟩ ∧
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 3 = 3 ∧
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 4 = 4 ∧
    Equiv.Perm.extendDomain τ₂ hitchinEquiv2 5 = 5 := by
  refine ⟨Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide), ?_, ?_,
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide),
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide),
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide)⟩
  · exact Equiv.Perm.extendDomain_apply_image τ₂ hitchinEquiv2 0
  · exact Equiv.Perm.extendDomain_apply_image τ₂ hitchinEquiv2 1

/-- Pointwise values of `Equiv.Perm.extendDomain τ₃ hitchinEquiv3`. -/
private theorem hitchinEmb3_val (τ₃ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 0 = 0 ∧
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 1 = 1 ∧
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 2 = 2 ∧
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 3 = ⟨3 + (τ₃ 0).val, by omega⟩ ∧
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 4 = ⟨3 + (τ₃ 1).val, by omega⟩ ∧
    Equiv.Perm.extendDomain τ₃ hitchinEquiv3 5 = ⟨3 + (τ₃ 2).val, by omega⟩ := by
  refine ⟨Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide),
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide),
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide), ?_, ?_, ?_⟩
  · exact Equiv.Perm.extendDomain_apply_image τ₃ hitchinEquiv3 0
  · exact Equiv.Perm.extendDomain_apply_image τ₃ hitchinEquiv3 1
  · exact Equiv.Perm.extendDomain_apply_image τ₃ hitchinEquiv3 2

/-- `hitchinPair A B q p = 0` when `q ∉ Set.range A`. -/
private theorem hitchinPair_zero_not_mem (A B : Fin 3 → Fin 6) (hA : Function.Injective A)
    (q p : Fin 6) (hq : q ∉ Set.range A) : hitchinPair A B q p = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  split_ifs
  · have hnot : ¬ ∃ τ : Equiv.Perm (Fin 3), ![q, σ 1, σ 2] = A ∘ τ := by
      rintro ⟨τ, hτ⟩; exact hq ⟨τ 0, (congr_fun hτ 0).symm⟩
    rw [fermionBasis3_eval_perm A hA, dite_eq_right hnot, mul_zero, zero_mul]
  · rfl

/-- `hitchinPair A B q p = 0` when `q = A i0` and `![p, A (i0+1), A (i0+2), B 0, B 1, B 2]` is not
injective. -/
private theorem hitchinPair_zero_not_inj (A B : Fin 3 → Fin 6) (hA : Function.Injective A)
    (hB : Function.Injective B) (q p : Fin 6) (i0 : Fin 3) (hq : q = A i0)
    (hni : ¬ Function.Injective ![p, A (i0 + 1), A (i0 + 2), B 0, B 1, B 2]) :
    hitchinPair A B q p = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  split_ifs with h0
  · by_cases hexA : ∃ τA : Equiv.Perm (Fin 3), ![q, σ 1, σ 2] = A ∘ τA
    · by_cases hexB : ∃ τB : Equiv.Perm (Fin 3), ![σ 3, σ 4, σ 5] = B ∘ τB
      · exfalso
        rcases hexA with ⟨τA, hτA⟩
        rcases hexB with ⟨τB, hτB⟩
        have hsurj : Function.Surjective ![p, A (i0 + 1), A (i0 + 2), B 0, B 1, B 2] := by
          intro y
          generalize hk_def : σ.symm y = k
          have hk : σ k = y := by rw [← hk_def]; exact σ.apply_symm_apply y
          have hfin3_ne (a b : Fin 3) (hne : b ≠ a) : b = a + 1 ∨ b = a + 2 := by
            fin_cases a <;> fin_cases b <;> simp_all
          fin_cases k
          · exact ⟨0, by simp [← hk, h0]⟩
          · have h1 : σ 1 = A (τA 1) := congr_fun hτA 1
            have h0A : A i0 = A (τA 0) := by rw [← hq]; exact congr_fun hτA 0
            have hne : τA 1 ≠ i0 := by rw [hA h0A]; exact τA.injective.ne (by decide)
            rcases hfin3_ne i0 (τA 1) hne with hc | hc
            · exact ⟨1, by simp [← hk, h1, hc]⟩
            · exact ⟨2, by simp [← hk, h1, hc]⟩
          · have h2 : σ 2 = A (τA 2) := congr_fun hτA 2
            have h0A : A i0 = A (τA 0) := by rw [← hq]; exact congr_fun hτA 0
            have hne : τA 2 ≠ i0 := by rw [hA h0A]; exact τA.injective.ne (by decide)
            rcases hfin3_ne i0 (τA 2) hne with hc | hc
            · exact ⟨1, by simp [← hk, h2, hc]⟩
            · exact ⟨2, by simp [← hk, h2, hc]⟩
          · have h3 : σ 3 = B (τB 0) := congr_fun hτB 0
            generalize h : τB 0 = x; fin_cases x
            · exact ⟨3, by simp [← hk, h3, h]⟩
            · exact ⟨4, by simp [← hk, h3, h]⟩
            · exact ⟨5, by simp [← hk, h3, h]⟩
          · have h4 : σ 4 = B (τB 1) := congr_fun hτB 1
            generalize h : τB 1 = x; fin_cases x
            · exact ⟨3, by simp [← hk, h4, h]⟩
            · exact ⟨4, by simp [← hk, h4, h]⟩
            · exact ⟨5, by simp [← hk, h4, h]⟩
          · have h5 : σ 5 = B (τB 2) := congr_fun hτB 2
            generalize h : τB 2 = x; fin_cases x
            · exact ⟨3, by simp [← hk, h5, h]⟩
            · exact ⟨4, by simp [← hk, h5, h]⟩
            · exact ⟨5, by simp [← hk, h5, h]⟩
        exact hni (Finite.injective_iff_surjective.mpr hsurj)
      · rw [fermionBasis3_eval_perm B hB, dite_eq_right hexB, mul_zero]
    · rw [fermionBasis3_eval_perm A hA, dite_eq_right hexA, mul_zero, zero_mul]
  · rfl

/-- Exact evaluation of `hitchinPair A B q p = 12 * sign σ₀` when `q = A i0` and
`σ₀ = ![p, A (i0+1), A (i0+2), B 0, B 1, B 2]`. -/
private theorem hitchinPair_eq (A B : Fin 3 → Fin 6) (hA : Function.Injective A)
    (hB : Function.Injective B) (q p : Fin 6) (i0 : Fin 3) (hq : q = A i0)
    (σ₀ : Equiv.Perm (Fin 6))
    (hσ₀ : ∀ k : Fin 6, σ₀ k = ![p, A (i0 + 1), A (i0 + 2), B 0, B 1, B 2] k) :
    hitchinPair A B q p = 12 * (Equiv.Perm.sign σ₀ : ℂ) := by
  let gen : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 6) :=
    fun ⟨τ₂, τ₃⟩ =>
      σ₀ * (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 * Equiv.Perm.extendDomain τ₃ hitchinEquiv3)
  have hgen_val (τ₂ : Equiv.Perm (Fin 2)) (τ₃ : Equiv.Perm (Fin 3)) :
      gen (τ₂, τ₃) 0 = p ∧
      gen (τ₂, τ₃) 1 = σ₀ ⟨1 + (τ₂ 0).val, by omega⟩ ∧
      gen (τ₂, τ₃) 2 = σ₀ ⟨1 + (τ₂ 1).val, by omega⟩ ∧
      gen (τ₂, τ₃) 3 = B (τ₃ 0) ∧
      gen (τ₂, τ₃) 4 = B (τ₃ 1) ∧
      gen (τ₂, τ₃) 5 = B (τ₃ 2) := by
    have h2 := hitchinEmb2_val τ₂
    have h3 := hitchinEmb3_val τ₃
    have hσ3 (x : Fin 3) :
        σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 ⟨3 + x.val, by omega⟩) = B x := by
      fin_cases x
      · rw [show (⟨3 + 0, by omega⟩ : Fin 6) = 3 from rfl, h2.2.2.2.1, hσ₀ 3]; rfl
      · rw [show (⟨3 + 1, by omega⟩ : Fin 6) = 4 from rfl, h2.2.2.2.2.1, hσ₀ 4]; rfl
      · rw [show (⟨3 + 2, by omega⟩ : Fin 6) = 5 from rfl, h2.2.2.2.2.2, hσ₀ 5]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 0)) = p
      rw [h3.1, h2.1, hσ₀ 0]; rfl
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 1)) = _
      rw [h3.2.1, h2.2.1]
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 2)) = _
      rw [h3.2.2.1, h2.2.2.1]
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 3)) = _
      rw [h3.2.2.2.1]; exact hσ3 (τ₃ 0)
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 4)) = _
      rw [h3.2.2.2.2.1]; exact hσ3 (τ₃ 1)
    · change σ₀ (Equiv.Perm.extendDomain τ₂ hitchinEquiv2 (Equiv.Perm.extendDomain τ₃ hitchinEquiv3 5)) = _
      rw [h3.2.2.2.2.2]; exact hσ3 (τ₃ 2)
  have hgen_inj : Function.Injective gen := by
    rintro ⟨τ₂, τ₃⟩ ⟨τ₂', τ₃'⟩ heq
    have hv1 := hgen_val τ₂ τ₃
    have hv2 := hgen_val τ₂' τ₃'
    have h2 : τ₂ = τ₂' := by
      apply Equiv.ext; intro i; fin_cases i <;> dsimp
      · have h := congrArg (fun π : Equiv.Perm (Fin 6) => π 1) heq
        rw [hv1.2.1, hv2.2.1] at h
        have hi := congrArg Fin.val (σ₀.injective h)
        exact Fin.ext (by dsimp at hi; omega)
      · have h := congrArg (fun π : Equiv.Perm (Fin 6) => π 2) heq
        rw [hv1.2.2.1, hv2.2.2.1] at h
        have hi := congrArg Fin.val (σ₀.injective h)
        exact Fin.ext (by dsimp at hi; omega)
    have h3 : τ₃ = τ₃' := by
      apply Equiv.ext; intro i; fin_cases i <;> dsimp
      · have h := congrArg (fun π : Equiv.Perm (Fin 6) => π 3) heq
        rw [hv1.2.2.2.1, hv2.2.2.2.1] at h; exact hB h
      · have h := congrArg (fun π : Equiv.Perm (Fin 6) => π 4) heq
        rw [hv1.2.2.2.2.1, hv2.2.2.2.2.1] at h; exact hB h
      · have h := congrArg (fun π : Equiv.Perm (Fin 6) => π 5) heq
        rw [hv1.2.2.2.2.2, hv2.2.2.2.2.2] at h; exact hB h
    exact Prod.ext h2 h3
  have hsub : hitchinPair A B q p =
      ∑ σ ∈ Finset.univ.image gen,
        if σ 0 = p then
          (Equiv.Perm.sign σ : ℂ) *
            fermionBasis3 (A 0) (A 1) (A 2) ![q, σ 1, σ 2] *
            fermionBasis3 (B 0) (B 1) (B 2) ![σ 3, σ 4, σ 5]
        else 0 := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hnot
    split_ifs with h0
    · by_cases hexA : ∃ τA : Equiv.Perm (Fin 3), ![q, σ 1, σ 2] = A ∘ τA
      · by_cases hexB : ∃ τB : Equiv.Perm (Fin 3), ![σ 3, σ 4, σ 5] = B ∘ τB
        · exfalso; apply hnot
          rcases hexA with ⟨τA, hτA⟩
          rcases hexB with ⟨τB, hτB⟩
          have h0A : τA 0 = i0 := hA (by rw [← hq]; exact (congr_fun hτA 0).symm)
          have h12 : (τA 1 = i0 + 1 ∧ τA 2 = i0 + 2) ∨ (τA 1 = i0 + 2 ∧ τA 2 = i0 + 1) := by
            have hne1 : τA 1 ≠ i0 := by rw [← h0A]; exact τA.injective.ne (by decide)
            have hne2 : τA 2 ≠ i0 := by rw [← h0A]; exact τA.injective.ne (by decide)
            have hne12 : τA 1 ≠ τA 2 := τA.injective.ne (by decide)
            generalize hx : τA 1 = x at hne1 hne12
            generalize hy : τA 2 = y at hne2 hne12
            fin_cases i0 <;> fin_cases x <;> fin_cases y <;> simp_all
          let τ₂ : Equiv.Perm (Fin 2) := if τA 1 = i0 + 1 then 1 else Equiv.swap 0 1
          have hgv := hgen_val τ₂ τB
          refine Finset.mem_image.mpr ⟨(τ₂, τB), Finset.mem_univ _, ?_⟩
          apply Equiv.ext; intro k; fin_cases k <;> dsimp
          · exact hgv.1.trans h0.symm
          · have h1 : σ 1 = A (τA 1) := congr_fun hτA 1
            rw [hgv.2.1]
            rcases h12 with ⟨h1', _⟩ | ⟨h1', _⟩
            · have ht : τ₂ 0 = 0 := by simp [τ₂, h1']
              have hidx : (⟨1 + (τ₂ 0).val, by omega⟩ : Fin 6) = 1 := Fin.ext (by simp [ht])
              rw [hidx, hσ₀ 1]
              exact (h1.trans (congrArg A h1')).symm
            · have hne : τA 1 ≠ i0 + 1 := by rw [h1']; fin_cases i0 <;> decide
              have ht : τ₂ 0 = 1 := by simp [τ₂, hne]
              have hidx : (⟨1 + (τ₂ 0).val, by omega⟩ : Fin 6) = 2 := Fin.ext (by simp [ht])
              rw [hidx, hσ₀ 2]
              exact (h1.trans (congrArg A h1')).symm
          · have h2 : σ 2 = A (τA 2) := congr_fun hτA 2
            rw [hgv.2.2.1]
            rcases h12 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · have ht : τ₂ 1 = 1 := by simp [τ₂, h1']
              have hidx : (⟨1 + (τ₂ 1).val, by omega⟩ : Fin 6) = 2 := Fin.ext (by simp [ht])
              rw [hidx, hσ₀ 2]
              exact (h2.trans (congrArg A h2')).symm
            · have hne : τA 1 ≠ i0 + 1 := by rw [h1']; fin_cases i0 <;> decide
              have ht : τ₂ 1 = 0 := by simp [τ₂, hne]
              have hidx : (⟨1 + (τ₂ 1).val, by omega⟩ : Fin 6) = 1 := Fin.ext (by simp [ht])
              rw [hidx, hσ₀ 1]
              exact (h2.trans (congrArg A h2')).symm
          · exact hgv.2.2.2.1.trans (congr_fun hτB 0).symm
          · exact hgv.2.2.2.2.1.trans (congr_fun hτB 1).symm
          · exact hgv.2.2.2.2.2.trans (congr_fun hτB 2).symm
        · rw [fermionBasis3_eval_perm B hB, dite_eq_right hexB, mul_zero]
      · rw [fermionBasis3_eval_perm A hA, dite_eq_right hexA, mul_zero, zero_mul]
    · rfl
  rw [hsub, Finset.sum_image (fun x _ y _ h => hgen_inj h)]
  have hterm (pair : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :
      (if gen pair 0 = p then
        (Equiv.Perm.sign (gen pair) : ℂ) *
          fermionBasis3 (A 0) (A 1) (A 2) ![q, gen pair 1, gen pair 2] *
          fermionBasis3 (B 0) (B 1) (B 2) ![gen pair 3, gen pair 4, gen pair 5]
      else 0) = (Equiv.Perm.sign σ₀ : ℂ) := by
    rcases pair with ⟨τ₂, τ₃⟩
    have hgv := hgen_val τ₂ τ₃
    rw [ite_eq_left hgv.1]
    have hsign : (Equiv.Perm.sign (gen (τ₂, τ₃)) : ℂ) =
        (Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign τ₂ : ℂ) * (Equiv.Perm.sign τ₃ : ℂ) := by
      simp only [gen, map_mul, Equiv.Perm.sign_extendDomain, Units.val_mul, Int.cast_mul]
      ring
    have hBval : ![gen (τ₂, τ₃) 3, gen (τ₂, τ₃) 4, gen (τ₂, τ₃) 5] = B ∘ τ₃ := by
      funext k; fin_cases k
      · exact hgv.2.2.2.1
      · exact hgv.2.2.2.2.1
      · exact hgv.2.2.2.2.2
    have hAval : fermionBasis3 (A 0) (A 1) (A 2) ![q, gen (τ₂, τ₃) 1, gen (τ₂, τ₃) 2] =
        (Equiv.Perm.sign τ₂ : ℂ) := by
      let cyc : Equiv.Perm (Fin 3) :=
        { toFun := fun j => i0 + j, invFun := fun j => j - i0,
          left_inv := fun j => by fin_cases i0 <;> fin_cases j <;> decide,
          right_inv := fun j => by fin_cases i0 <;> fin_cases j <;> decide }
      have hcyc_sign : Equiv.Perm.sign cyc = 1 := by
        fin_cases i0
        · have h1 : cyc = 1 := by apply Equiv.ext; intro j; fin_cases j <;> rfl
          rw [h1, map_one]
        · have h1 : cyc = Equiv.swap 0 2 * Equiv.swap 0 1 := by
            apply Equiv.ext; intro j; fin_cases j <;> dsimp [cyc] <;> decide
          rw [h1, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
            Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]; decide
        · have h1 : cyc = Equiv.swap 0 1 * Equiv.swap 0 2 := by
            apply Equiv.ext; intro j; fin_cases j <;> dsimp [cyc] <;> decide
          rw [h1, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
            Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]; decide
      have hτ2_cases : τ₂ = 1 ∨ τ₂ = Equiv.swap 0 1 := by
        by_cases h : τ₂ 0 = 0
        · left; apply Equiv.ext; intro j; fin_cases j <;> dsimp
          · exact h
          · exact (fin2_cases (τ₂ 1)).resolve_left (fun h1 => absurd (τ₂.injective (h1.trans h.symm)) (by decide))
        · right; have h0' := (fin2_cases (τ₂ 0)).resolve_left h
          apply Equiv.ext; intro j; fin_cases j <;> dsimp
          · simpa using h0'
          · exact (fin2_cases (τ₂ 1)).resolve_right (fun h1 => absurd (τ₂.injective (h1.trans h0'.symm)) (by decide))
      rcases hτ2_cases with rfl | rfl
      · have harg : ![q, gen (1, τ₃) 1, gen (1, τ₃) 2] = A ∘ cyc := by
          funext j; fin_cases j <;> dsimp
          · simp [cyc, hq]
          · rw [hgv.2.1]; simpa [cyc] using hσ₀ 1
          · rw [hgv.2.2.1]; simpa [cyc] using hσ₀ 2
        rw [harg, fermionBasis3_comp_perm A hA cyc, hcyc_sign, map_one]
      · have harg : ![q, gen (Equiv.swap 0 1, τ₃) 1, gen (Equiv.swap 0 1, τ₃) 2] =
            A ∘ (cyc * Equiv.swap (1 : Fin 3) 2) := by
          funext j; fin_cases j <;> dsimp
          · simp [cyc, hq, Equiv.swap_apply_of_ne_of_ne]
          · rw [hgv.2.1]
            change σ₀ 2 = A (i0 + 2); exact hσ₀ 2
          · rw [hgv.2.2.1]
            change σ₀ 1 = A (i0 + 1); exact hσ₀ 1
        rw [harg, fermionBasis3_comp_perm A hA (cyc * Equiv.swap (1 : Fin 3) 2), map_mul, hcyc_sign,
          one_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
          Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rw [hsign, hBval, fermionBasis3_comp_perm B hB τ₃, hAval]
    have hsq2 : (Equiv.Perm.sign τ₂ : ℂ) * (Equiv.Perm.sign τ₂ : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    have hsq3 : (Equiv.Perm.sign τ₃ : ℂ) * (Equiv.Perm.sign τ₃ : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    calc
      (Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign τ₂ : ℂ) * (Equiv.Perm.sign τ₃ : ℂ) *
          (Equiv.Perm.sign τ₂ : ℂ) * (Equiv.Perm.sign τ₃ : ℂ)
        = (Equiv.Perm.sign σ₀ : ℂ) * ((Equiv.Perm.sign τ₂ : ℂ) * (Equiv.Perm.sign τ₂ : ℂ)) *
            ((Equiv.Perm.sign τ₃ : ℂ) * (Equiv.Perm.sign τ₃ : ℂ)) := by ring
      _ = (Equiv.Perm.sign σ₀ : ℂ) := by rw [hsq2, hsq3]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Evaluation of `semiPF6` and `semiQF6` on `u₆ = e₀∧e₁∧e₂ + e₃∧e₄∧e₅`: `(864, 0)`. -/
private theorem semiPF6_semiQF6_u6 :
    let u6 : FermionTensor 3 6 := fermionBasis3 0 1 2 + fermionBasis3 3 4 5
    semiPF6 u6 = 864 ∧ semiQF6 u6 = 0 := by
  intro u6
  have hHu_expand (q p : Fin 6) :
      hitchinOp u6 q p =
        hitchinPair ![0, 1, 2] ![0, 1, 2] q p + hitchinPair ![0, 1, 2] ![3, 4, 5] q p +
        hitchinPair ![3, 4, 5] ![0, 1, 2] q p + hitchinPair ![3, 4, 5] ![3, 4, 5] q p := by
    simp only [hitchinOp, Matrix.of_apply, hitchinPair, u6, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _
    by_cases h : σ 0 = p
    · simp [h]; ring
    · simp [h]
  have hHu_off (q p : Fin 6) (hqp : q ≠ p) : hitchinOp u6 q p = 0 := by
    rw [hHu_expand]
    have h00 : hitchinPair ![0, 1, 2] ![0, 1, 2] q p = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 0 p 0 rfl (fun h => absurd (@h 1 4 rfl) (by decide))
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 1 p 1 rfl (fun h => absurd (@h 1 5 rfl) (by decide))
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 2 p 2 rfl (fun h => absurd (@h 1 3 rfl) (by decide))
      · exact hitchinPair_zero_not_mem _ _ (by decide) 3 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 4 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 5 p (by decide)
    have h11 : hitchinPair ![3, 4, 5] ![3, 4, 5] q p = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_mem _ _ (by decide) 0 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 1 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 2 p (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 3 p 0 rfl (fun h => absurd (@h 1 4 rfl) (by decide))
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 4 p 1 rfl (fun h => absurd (@h 1 5 rfl) (by decide))
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 5 p 2 rfl (fun h => absurd (@h 1 3 rfl) (by decide))
    have h01 : hitchinPair ![0, 1, 2] ![3, 4, 5] q p = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 0 p 0 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 1 p 1 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 2 p 2 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 3 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 4 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 5 p (by decide)
    have h10 : hitchinPair ![3, 4, 5] ![0, 1, 2] q p = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_mem _ _ (by decide) 0 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 1 p (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 2 p (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 3 p 0 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 4 p 1 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 5 p 2 rfl (by fin_cases p <;> first | exact absurd rfl hqp | decide)
    rw [h00, h01, h10, h11]; ring
  have hHu_diag_sq (q : Fin 6) : (hitchinOp u6 q q) ^ 2 = 144 := by
    rw [hHu_expand]
    have h00 : hitchinPair ![0, 1, 2] ![0, 1, 2] q q = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 0 0 0 rfl (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 1 1 1 rfl (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 2 2 2 rfl (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 3 3 (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 4 4 (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 5 5 (by decide)
    have h11 : hitchinPair ![3, 4, 5] ![3, 4, 5] q q = 0 := by
      fin_cases q <;> dsimp
      · exact hitchinPair_zero_not_mem _ _ (by decide) 0 0 (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 1 1 (by decide)
      · exact hitchinPair_zero_not_mem _ _ (by decide) 2 2 (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 3 3 0 rfl (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 4 4 1 rfl (by decide)
      · exact hitchinPair_zero_not_inj _ _ (by decide) (by decide) 5 5 2 rfl (by decide)
    have hsign_sq (σ₀ : Equiv.Perm (Fin 6)) : (12 * (Equiv.Perm.sign σ₀ : ℂ)) ^ 2 = 144 := by
      have h1 : (Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign σ₀ : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      calc (12 * (Equiv.Perm.sign σ₀ : ℂ)) ^ 2 =
            144 * ((Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign σ₀ : ℂ)) := by ring
        _ = 144 := by rw [h1, mul_one]
    fin_cases q <;> dsimp at h00 h11 ⊢
    · have h10 := hitchinPair_zero_not_mem ![3, 4, 5] ![0, 1, 2] (by decide) 0 0 (by decide)
      have hbij : Function.Bijective (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h10, hitchinPair_eq _ _ (by decide) (by decide) 0 0 0 rfl (Equiv.ofBijective _ hbij) (fun _ => rfl)]
      simpa using hsign_sq _
    · have h10 := hitchinPair_zero_not_mem ![3, 4, 5] ![0, 1, 2] (by decide) 1 1 (by decide)
      have hbij : Function.Bijective (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h10, hitchinPair_eq _ _ (by decide) (by decide) 1 1 1 rfl (Equiv.ofBijective _ hbij) (fun k => by fin_cases k <;> rfl)]
      simpa using hsign_sq _
    · have h10 := hitchinPair_zero_not_mem ![3, 4, 5] ![0, 1, 2] (by decide) 2 2 (by decide)
      have hbij : Function.Bijective (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h10, hitchinPair_eq _ _ (by decide) (by decide) 2 2 2 rfl (Equiv.ofBijective _ hbij) (fun k => by fin_cases k <;> rfl)]
      simpa using hsign_sq _
    · have h01 := hitchinPair_zero_not_mem ![0, 1, 2] ![3, 4, 5] (by decide) 3 3 (by decide)
      have hbij : Function.Bijective (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h01, hitchinPair_eq _ _ (by decide) (by decide) 3 3 0 rfl (Equiv.ofBijective _ hbij) (fun k => by fin_cases k <;> rfl)]
      simpa using hsign_sq _
    · have h01 := hitchinPair_zero_not_mem ![0, 1, 2] ![3, 4, 5] (by decide) 4 4 (by decide)
      have hbij : Function.Bijective (![4, 5, 3, 0, 1, 2] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h01, hitchinPair_eq _ _ (by decide) (by decide) 4 4 1 rfl (Equiv.ofBijective _ hbij) (fun k => by fin_cases k <;> rfl)]
      simpa using hsign_sq _
    · have h01 := hitchinPair_zero_not_mem ![0, 1, 2] ![3, 4, 5] (by decide) 5 5 (by decide)
      have hbij : Function.Bijective (![5, 3, 4, 0, 1, 2] : Fin 6 → Fin 6) :=
        Finite.injective_iff_bijective.mp (by decide)
      rw [h00, h11, h01, hitchinPair_eq _ _ (by decide) (by decide) 5 5 2 rfl (Equiv.ofBijective _ hbij) (fun k => by fin_cases k <;> rfl)]
      simpa using hsign_sq _
  constructor
  · have hu345 : u6 ![3, 4, 5] = 1 := by
      have h1 : fermionBasis3 0 1 2 ![3, 4, 5] = 0 := by
        change fermionBasis3 (![0, 1, 2] 0) (![0, 1, 2] 1) (![0, 1, 2] 2) ![3, 4, 5] = 0
        rw [fermionBasis3_eval_perm ![0, 1, 2] (by decide), dite_eq_right]
        rintro ⟨τ, hτ⟩; have := congr_fun hτ 0
        generalize h : τ 0 = x at this; fin_cases x <;> simp_all
      have h2 : fermionBasis3 3 4 5 ![3, 4, 5] = 1 := by
        simpa using fermionBasis3_comp_perm ![3, 4, 5] (by decide) 1
      change fermionBasis3 0 1 2 ![3, 4, 5] + fermionBasis3 3 4 5 ![3, 4, 5] = 1
      rw [h1, h2, zero_add]
    have htr : Matrix.trace (hitchinOp u6 * hitchinOp u6) = 864 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hdiag (i : Fin 6) : ∑ j : Fin 6, hitchinOp u6 i j * hitchinOp u6 j i = 144 := by
        rw [Finset.sum_eq_single i]
        · rw [← sq, hHu_diag_sq i]
        · intro j _ hji; rw [hHu_off i j (Ne.symm hji), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hdiag]; norm_num
    simp [semiPF6, hu345, htr]
  · have h0 : (hitchinOp u6).submatrix (fun i : Fin 3 => ⟨3 + i.val, by omega⟩)
        (fun j : Fin 3 => ⟨j.val, by omega⟩) = 0 := by
      ext i j
      exact hHu_off ⟨3 + i.val, by omega⟩ ⟨j.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega)
    simp [semiQF6, h0]

/-- Evaluation of `semiPF6` and `semiQF6` on `w₆ = e₀∧e₄∧e₅ + e₁∧e₃∧e₅ + e₂∧e₃∧e₄`: `(0, -13824)`. -/
private theorem semiPF6_semiQF6_w6 :
    let w6 : FermionTensor 3 6 := fermionBasis3 0 4 5 + fermionBasis3 1 3 5 + fermionBasis3 2 3 4
    semiPF6 w6 = 0 ∧ semiQF6 w6 = -13824 := by
  intro w6
  constructor
  · have hw345 : w6 ![3, 4, 5] = 0 := by
      have hz (A : Fin 3 → Fin 6) (hA : Function.Injective A)
          (h0 : (3 : Fin 6) ∉ Set.range A ∨ (4 : Fin 6) ∉ Set.range A ∨ (5 : Fin 6) ∉ Set.range A) :
          fermionBasis3 (A 0) (A 1) (A 2) ![3, 4, 5] = 0 := by
        rw [fermionBasis3_eval_perm A hA, dite_eq_right]
        rintro ⟨τ, hτ⟩
        rcases h0 with h3 | h4 | h5
        · exact h3 ⟨τ 0, (congr_fun hτ 0).symm⟩
        · exact h4 ⟨τ 1, (congr_fun hτ 1).symm⟩
        · exact h5 ⟨τ 2, (congr_fun hτ 2).symm⟩
      change fermionBasis3 (![0, 4, 5] 0) (![0, 4, 5] 1) (![0, 4, 5] 2) ![3, 4, 5] +
        fermionBasis3 (![1, 3, 5] 0) (![1, 3, 5] 1) (![1, 3, 5] 2) ![3, 4, 5] +
        fermionBasis3 (![2, 3, 4] 0) (![2, 3, 4] 1) (![2, 3, 4] 2) ![3, 4, 5] = 0
      rw [hz ![0, 4, 5] (by decide) (Or.inl (by decide)),
        hz ![1, 3, 5] (by decide) (Or.inr (Or.inl (by decide))),
        hz ![2, 3, 4] (by decide) (Or.inr (Or.inr (by decide)))]
      ring
    simp [semiPF6, hw345]
  · let W : Fin 3 → Fin 3 → Fin 6 := ![![0, 4, 5], ![1, 3, 5], ![2, 3, 4]]
    have hWinj (a : Fin 3) : Function.Injective (W a) := by fin_cases a <;> decide
    have hHw_expand (q p : Fin 6) :
        hitchinOp w6 q p = ∑ a : Fin 3, ∑ b : Fin 3, hitchinPair (W a) (W b) q p := by
      simp only [hitchinOp, Matrix.of_apply, hitchinPair, w6, W, Pi.add_apply, Fin.sum_univ_three]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro σ _
      by_cases h : σ 0 = p
      · simp [h]; ring
      · simp [h]
    have hzero_pair (a b : Fin 3) (q p : Fin 6)
        (h : q ∉ Set.range (W a) ∨
          ∃ i0 : Fin 3, q = W a i0 ∧
            ¬ Function.Injective ![p, W a (i0 + 1), W a (i0 + 2), W b 0, W b 1, W b 2]) :
        hitchinPair (W a) (W b) q p = 0 := by
      rcases h with hnot | ⟨i0, hq, hni⟩
      · exact hitchinPair_zero_not_mem (W a) (W b) (hWinj a) q p hnot
      · exact hitchinPair_zero_not_inj (W a) (W b) (hWinj a) (hWinj b) q p i0 hq hni
    have hHw_sub : (hitchinOp w6).submatrix (fun i : Fin 3 => ⟨3 + i.val, by omega⟩)
        (fun j : Fin 3 => ⟨j.val, by omega⟩) = Matrix.diagonal ![24, -24, 24] := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      rw [hHw_expand]
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> dsimp
      · have h12 : hitchinPair (W 1) (W 2) 3 0 = 12 := by
          let σ₁ : Equiv.Perm (Fin 6) :=
            Equiv.swap 1 2 * (Equiv.swap 1 3 * (Equiv.swap 1 4 * Equiv.swap 1 5))
          rw [hitchinPair_eq (W 1) (W 2) (hWinj 1) (hWinj 2) 3 0 1 rfl σ₁ (fun k => by fin_cases k <;> decide)]
          simp [σ₁]
        have h21 : hitchinPair (W 2) (W 1) 3 0 = 12 := by
          let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 1 4
          rw [hitchinPair_eq (W 2) (W 1) (hWinj 2) (hWinj 1) 3 0 1 rfl σ₂ (fun k => by fin_cases k <;> decide)]
          simp [σ₂]
        rw [hzero_pair 0 0 3 0 (Or.inl (by decide)), hzero_pair 0 1 3 0 (Or.inl (by decide)),
          hzero_pair 0 2 3 0 (Or.inl (by decide)),
          hzero_pair 1 0 3 0 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 1 3 0 (Or.inr ⟨1, rfl, by decide⟩), h12,
          hzero_pair 2 0 3 0 (Or.inr ⟨1, rfl, by decide⟩), h21,
          hzero_pair 2 2 3 0 (Or.inr ⟨1, rfl, by decide⟩)]
        norm_num
      · rw [hzero_pair 0 0 3 1 (Or.inl (by decide)), hzero_pair 0 1 3 1 (Or.inl (by decide)),
          hzero_pair 0 2 3 1 (Or.inl (by decide)),
          hzero_pair 1 0 3 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 1 3 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 2 3 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 0 3 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 1 3 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 2 3 1 (Or.inr ⟨1, rfl, by decide⟩)]
        simp
      · rw [hzero_pair 0 0 3 2 (Or.inl (by decide)), hzero_pair 0 1 3 2 (Or.inl (by decide)),
          hzero_pair 0 2 3 2 (Or.inl (by decide)),
          hzero_pair 1 0 3 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 1 3 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 2 3 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 0 3 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 1 3 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 2 2 3 2 (Or.inr ⟨1, rfl, by decide⟩)]
        simp
      · rw [hzero_pair 0 0 4 0 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 0 1 4 0 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 0 2 4 0 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 0 4 0 (Or.inl (by decide)), hzero_pair 1 1 4 0 (Or.inl (by decide)),
          hzero_pair 1 2 4 0 (Or.inl (by decide)),
          hzero_pair 2 0 4 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 1 4 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 2 4 0 (Or.inr ⟨2, rfl, by decide⟩)]
        simp
      · have h02 : hitchinPair (W 0) (W 2) 4 1 = -12 := by
          let σ₁ : Equiv.Perm (Fin 6) :=
            Equiv.swap 0 2 * (Equiv.swap 0 3 * (Equiv.swap 0 4 * (Equiv.swap 0 5 * Equiv.swap 0 1)))
          rw [hitchinPair_eq (W 0) (W 2) (hWinj 0) (hWinj 2) 4 1 1 rfl σ₁ (fun k => by fin_cases k <;> decide)]
          simp [σ₁]
        have h20 : hitchinPair (W 2) (W 0) 4 1 = -12 := by
          let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * (Equiv.swap 0 2 * Equiv.swap 0 1)
          rw [hitchinPair_eq (W 2) (W 0) (hWinj 2) (hWinj 0) 4 1 2 rfl σ₂ (fun k => by fin_cases k <;> decide)]
          simp [σ₂]
        rw [hzero_pair 0 0 4 1 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 0 1 4 1 (Or.inr ⟨1, rfl, by decide⟩), h02,
          hzero_pair 1 0 4 1 (Or.inl (by decide)), hzero_pair 1 1 4 1 (Or.inl (by decide)),
          hzero_pair 1 2 4 1 (Or.inl (by decide)),
          h20, hzero_pair 2 1 4 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 2 4 1 (Or.inr ⟨2, rfl, by decide⟩)]
        norm_num
      · rw [hzero_pair 0 0 4 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 0 1 4 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 0 2 4 2 (Or.inr ⟨1, rfl, by decide⟩),
          hzero_pair 1 0 4 2 (Or.inl (by decide)), hzero_pair 1 1 4 2 (Or.inl (by decide)),
          hzero_pair 1 2 4 2 (Or.inl (by decide)),
          hzero_pair 2 0 4 2 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 1 4 2 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 2 4 2 (Or.inr ⟨2, rfl, by decide⟩)]
        simp
      · rw [hzero_pair 0 0 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 0 1 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 0 2 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 0 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 1 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 2 5 0 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 0 5 0 (Or.inl (by decide)), hzero_pair 2 1 5 0 (Or.inl (by decide)),
          hzero_pair 2 2 5 0 (Or.inl (by decide))]
        simp
      · rw [hzero_pair 0 0 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 0 1 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 0 2 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 0 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 1 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 2 5 1 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 0 5 1 (Or.inl (by decide)), hzero_pair 2 1 5 1 (Or.inl (by decide)),
          hzero_pair 2 2 5 1 (Or.inl (by decide))]
        simp
      · have h01 : hitchinPair (W 0) (W 1) 5 2 = 12 := by
          let σ₁ : Equiv.Perm (Fin 6) :=
            Equiv.swap 0 1 * (Equiv.swap 0 3 * (Equiv.swap 0 4 * Equiv.swap 0 2))
          rw [hitchinPair_eq (W 0) (W 1) (hWinj 0) (hWinj 1) 5 2 2 rfl σ₁ (fun k => by fin_cases k <;> decide)]
          simp [σ₁]
        have h10 : hitchinPair (W 1) (W 0) 5 2 = 12 := by
          let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 0 2
          rw [hitchinPair_eq (W 1) (W 0) (hWinj 1) (hWinj 0) 5 2 2 rfl σ₂ (fun k => by fin_cases k <;> decide)]
          simp [σ₂]
        rw [hzero_pair 0 0 5 2 (Or.inr ⟨2, rfl, by decide⟩), h01,
          hzero_pair 0 2 5 2 (Or.inr ⟨2, rfl, by decide⟩),
          h10, hzero_pair 1 1 5 2 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 1 2 5 2 (Or.inr ⟨2, rfl, by decide⟩),
          hzero_pair 2 0 5 2 (Or.inl (by decide)), hzero_pair 2 1 5 2 (Or.inl (by decide)),
          hzero_pair 2 2 5 2 (Or.inl (by decide))]
        norm_num
    simp only [semiQF6, hHw_sub, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num

/-- Exact evaluation of `semiPF6` and `semiQF6` on `u₆ = e₀∧e₁∧e₂ + e₃∧e₄∧e₅` and
`w₆ = e₀∧e₄∧e₅ + e₁∧e₃∧e₅ + e₂∧e₃∧e₄`, proving non-proportionality. -/
private theorem semiPF6_semiQF6_witnesses :
    let u6 : FermionTensor 3 6 := fermionBasis3 0 1 2 + fermionBasis3 3 4 5
    let w6 : FermionTensor 3 6 := fermionBasis3 0 4 5 + fermionBasis3 1 3 5 + fermionBasis3 2 3 4
    semiPF6 u6 * semiQF6 w6 ≠ semiPF6 w6 * semiQF6 u6 := by
  intro u6 w6
  rcases semiPF6_semiQF6_u6 with ⟨hPF_u, hQF_u⟩
  rcases semiPF6_semiQF6_w6 with ⟨hPF_w, hQF_w⟩
  rw [hPF_u, hQF_u, hPF_w, hQF_w]
  norm_num

/-- **Non-sphericity for fermions (`L ≥ 3`, `n - L ≥ 3`):** `GL_n(ℂ)` does not act spherically on
`ℙ(Λ^(3+k) ℂⁿ)` whenever `6 + k ≤ n`. -/
public theorem not_isSpherical_fermion {k n : ℕ} (hn : 6 + k ≤ n) :
    ¬ IsSphericalFermion (3 + k) n := by
  let proj := projLastFermion hn
  let P : FermionTensor (3 + k) n → ℂ := fun ψ => semiPF6 (proj ψ)
  let Q : FermionTensor (3 + k) n → ℂ := fun ψ => semiQF6 (proj ψ)
  let χ : BorelMatrix n → ℂ := fun A =>
    (∏ r : Fin k, A.val ⟨n - k + r.val, by omega⟩ ⟨n - k + r.val, by omega⟩) ^ 6 *
      ((borelBlock6 hn A).val.det ^ 2 *
        ((borelBlock6 hn A).val 3 3 * (borelBlock6 hn A).val 4 4 * (borelBlock6 hn A).val 5 5) ^ 2)
  have hproj_cont : Continuous proj := proj.continuous_of_finiteDimensional
  have hH_cont (q p : Fin 6) : Continuous (fun ψ : FermionTensor (3 + k) n => hitchinOp (proj ψ) q p) := by
    dsimp [hitchinOp]
    refine continuous_finsetSum _ fun σ _ => ?_
    split_ifs
    · exact (continuous_const.mul ((continuous_apply _).comp hproj_cont)).mul
        ((continuous_apply _).comp hproj_cont)
    · exact continuous_const
  have hP_cont : Continuous P := by
    dsimp [P, semiPF6, Matrix.trace, Matrix.diag]
    refine (((continuous_apply _).comp hproj_cont).pow 2).mul ?_
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ => (hH_cont i j).mul (hH_cont j i)
  have hQ_cont : Continuous Q := by
    dsimp [Q, semiQF6]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    have hc := hH_cont
    fun_prop
  have hH_smul (c : ℂ) (t : FermionTensor 3 6) : hitchinOp (c • t) = (c ^ 2) • hitchinOp t := by
    ext q p
    simp only [hitchinOp, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    split_ifs <;> ring
  have hP_hom : ∀ (c : ℂ) (φ : FermionTensor (3 + k) n), P (c • φ) = c ^ 6 * P φ := by
    intro c φ
    simp only [P, map_smul, semiPF6, Pi.smul_apply, smul_eq_mul, hH_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    ring
  have hQ_hom : ∀ (c : ℂ) (φ : FermionTensor (3 + k) n), Q (c • φ) = c ^ 6 * Q φ := by
    intro c φ
    simp only [Q, map_smul, semiQF6, hH_smul]
    have hsub : ((c ^ 2 • hitchinOp (proj φ)).submatrix
        (fun i : Fin 3 => ⟨3 + i.val, by omega⟩) (fun j : Fin 3 => ⟨j.val, by omega⟩)) =
        (c ^ 2) • ((hitchinOp (proj φ)).submatrix
          (fun i : Fin 3 => ⟨3 + i.val, by omega⟩) (fun j : Fin 3 => ⟨j.val, by omega⟩)) := rfl
    rw [hsub, Matrix.det_smul, Fintype.card_fin]
    ring
  have hproj_alt : ∀ {φ : FermionTensor (3 + k) n}, IsAlternatingTensor φ →
      IsAlternatingTensor (proj φ) := by
    intro φ hφ σ b
    let σ' : Equiv.Perm (Fin (3 + k)) :=
      { toFun := fun j => if h : j.val < 3 then Fin.castAdd k (σ ⟨j.val, h⟩) else j
        invFun := fun j => if h : j.val < 3 then Fin.castAdd k (σ.symm ⟨j.val, h⟩) else j
        left_inv := fun j => by
          by_cases h : j.val < 3
          · have hlt : (Fin.castAdd k (σ ⟨j.val, h⟩)).val < 3 := (σ _).isLt
            simp only [h, ↓reduceDIte, hlt]
            apply Fin.ext; simp
          · simp [h]
        right_inv := fun j => by
          by_cases h : j.val < 3
          · have hlt : (Fin.castAdd k (σ.symm ⟨j.val, h⟩)).val < 3 := (σ.symm _).isLt
            simp only [h, ↓reduceDIte, hlt]
            apply Fin.ext; simp
          · simp [h] }
    have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
      let eEmb : Fin 3 ≃ {x : Fin (3 + k) // x.val < 3} :=
        { toFun := fun i => ⟨Fin.castAdd k i, i.isLt⟩
          invFun := fun x => ⟨x.1.val, x.2⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
      have heq : σ' = Equiv.Perm.extendDomain σ eEmb := by
        apply Equiv.ext; intro j
        by_cases h : j.val < 3
        · have hj : j = (eEmb ⟨j.val, h⟩).1 := Fin.ext rfl
          simp only [σ', Equiv.coe_fn_mk, h, ↓reduceDIte]
          conv_rhs => rw [hj]
          exact (Equiv.Perm.extendDomain_apply_image σ eEmb ⟨j.val, h⟩).symm
        · simp only [σ', Equiv.coe_fn_mk, h, ↓reduceDIte]
          exact (Equiv.Perm.extendDomain_apply_not_subtype σ eEmb h).symm
      rw [heq]
      exact Equiv.Perm.sign_extendDomain σ eEmb
    have harg : (fun j : Fin (3 + k) =>
        if h : j.val < 3 then (⟨n - 6 - k + (b (σ ⟨j.val, h⟩)).val, by omega⟩ : Fin n)
        else ⟨n - k + (j.val - 3), by omega⟩) =
        (fun j : Fin (3 + k) =>
          (if h : (σ' j).val < 3 then (⟨n - 6 - k + (b ⟨(σ' j).val, h⟩).val, by omega⟩ : Fin n)
           else ⟨n - k + ((σ' j).val - 3), by omega⟩)) := by
      funext j
      by_cases h : j.val < 3
      · have hlt : (σ' j).val < 3 := by simp [σ', h]
        simp only [h, hlt, ↓reduceDIte]
        have hidx : (⟨(σ' j).val, hlt⟩ : Fin 3) = σ ⟨j.val, h⟩ := by
          apply Fin.ext; simp [σ', h]
        apply Fin.ext; dsimp; rw [hidx]
      · simp [σ', h]
    change φ _ = (Equiv.Perm.sign σ : ℂ) * φ _
    rw [harg, ← hsign]
    exact hφ σ' (fun j : Fin (3 + k) =>
      if h : j.val < 3 then ⟨n - 6 - k + (b ⟨j.val, h⟩).val, by omega⟩
      else ⟨n - k + (j.val - 3), by omega⟩)
  have hsemi : ∀ (A : BorelMatrix n) (φ : FermionTensor (3 + k) n),
      φ ∈ alternatingSubmodule (3 + k) n →
      P (borelActFermion (3 + k) n A φ) = χ A * P φ ∧
      Q (borelActFermion (3 + k) n A φ) = χ A * Q φ := by
    intro A φ hφ
    have hact := projLastFermion_borelAct hn A hφ
    have hcov := semiPF6_semiQF6_covariant (borelBlock6 hn A) (hproj_alt hφ)
    have hP_s (c : ℂ) (t : FermionTensor 3 6) : semiPF6 (c • t) = c ^ 6 * semiPF6 t := by
      simp only [semiPF6, Pi.smul_apply, smul_eq_mul, hH_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.trace_smul]; ring
    have hQ_s (c : ℂ) (t : FermionTensor 3 6) : semiQF6 (c • t) = c ^ 6 * semiQF6 t := by
      simp only [semiQF6, hH_smul]
      have hsub : ((c ^ 2 • hitchinOp t).submatrix
          (fun i : Fin 3 => ⟨3 + i.val, by omega⟩) (fun j : Fin 3 => ⟨j.val, by omega⟩)) =
          (c ^ 2) • ((hitchinOp t).submatrix
            (fun i : Fin 3 => ⟨3 + i.val, by omega⟩) (fun j : Fin 3 => ⟨j.val, by omega⟩)) := rfl
      rw [hsub, Matrix.det_smul, Fintype.card_fin]; ring
    constructor
    · change semiPF6 (proj (borelActFermion (3 + k) n A φ)) = _
      rw [hact, hP_s, hcov.1]; dsimp [P, χ]; ring
    · change semiQF6 (proj (borelActFermion (3 + k) n A φ)) = _
      rw [hact, hQ_s, hcov.2]; dsimp [Q, χ]; ring
  let u : FermionTensor (3 + k) n :=
    liftLastFermionBasis hn 0 1 2 + liftLastFermionBasis hn 3 4 5
  let w : FermionTensor (3 + k) n :=
    liftLastFermionBasis hn 0 4 5 + liftLastFermionBasis hn 1 3 5 + liftLastFermionBasis hn 2 3 4
  have hu : u ∈ alternatingSubmodule (3 + k) n :=
    (wedgeProd_alternating _).add (wedgeProd_alternating _)
  have hw : w ∈ alternatingSubmodule (3 + k) n :=
    ((wedgeProd_alternating _).add (wedgeProd_alternating _)).add (wedgeProd_alternating _)
  have hproj_u : proj u = fermionBasis3 0 1 2 + fermionBasis3 3 4 5 := by
    simp [u, proj, map_add, projLastFermion_liftLastFermionBasis]
  have hproj_w : proj w = fermionBasis3 0 4 5 + fermionBasis3 1 3 5 + fermionBasis3 2 3 4 := by
    simp [w, proj, map_add, projLastFermion_liftLastFermionBasis]
  exact not_isSphericalOn_of_same_weight_semiInvariants (alternatingSubmodule (3 + k) n)
    (borelActFermion (3 + k) n) P Q 6 χ hP_cont hQ_cont hP_hom hQ_hom
    (fun A φ hφ => (hsemi A φ hφ).1) (fun A φ hφ => (hsemi A φ hφ).2) hu hw
    (by dsimp [P, Q]; rw [hproj_u, hproj_w]; exact semiPF6_semiQF6_witnesses)

end QatlibQuantumMeasurement.Papers.EntSecant13
