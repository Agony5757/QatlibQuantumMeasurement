module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import QatlibQuantumMeasurement.Papers.EntSecant13.BorelSphericity

@[expose] public section

/-!
# Fermionic Hodge duality and full Theorem 6.1 sphericity equivalence (`EntSecant13`)

This module completes **Theorem 6.1** (`c001`, Sawicki–Tsanov, arXiv:1302.4459v1, PDF pp. 9–11)
across all three irreducible coherent-state configurations and all parameter ranges:

1. **Hodge duality (`hodgeStar`)**: for `L + m = n`, constructs the exact complex-linear Hodge
   duality isomorphism `Λ^L ℂⁿ ≃ₗ[ℂ] Λ^m ℂⁿ` (Remark 4.1, PDF p. 7), proving:
   - `hodgeStar_isAlternating` and signed involution `hodgeStar_hodgeStar` (`⋆⋆ψ = ±ψ`),
   - exact `GL_n(ℂ)` contragredient covariance `tensorMap Aᵀ (⋆ (tensorMap A ψ)) = det A • ⋆ψ`,
   - Plücker cone preservation `hodgeStar_mem_fermionCone`,
   - exact Borel-sphericity equivalence `isSphericalFermion_iff_compl` via order-reversing
     conjugation `W₀ (A⁻¹)ᵀ W₀ ∈ B_n`, and
   - non-exceptionality transport to `n - L ≤ 2` (`L = n`, `L = n - 1`, `L = n - 2`).
2. **Complete Theorem 6.1 (`theorem61_distinguishable`, `theorem61_bosons`, `theorem61_fermions`)**:
   combines `BorelSphericity`, `TwoParticleRank`, `WGeneralTransport`, `BosonicW`,
   `FermionicTransport`, and Hodge duality to establish `IsSpherical ↔ NoExceptional` for:
   - every distinguishable-particle system (`L ≥ 1`, `n_j ≥ 2`),
   - every bosonic system (`L ≥ 1`, `n ≥ 2`), and
   - every fermionic system (`1 ≤ L ≤ n`).
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix Topology

/-!
### Functoriality of `tensorMap` under matrix composition and identity
-/

/-- `tensorMap` with the identity matrix acts as the identity on ambient tensors. -/
public theorem tensorMap_one {L : ℕ} {n : Fin L → ℕ} (ψ : GeneralTensor n) :
    tensorMap (fun j : Fin L => (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ).mulVecLin) ψ = ψ := by
  funext z
  rw [tensorMap_mulVecLin_apply, Finset.sum_eq_single z]
  · simp
  · intro y _ hyz
    have hex : ∃ j : Fin L, z j ≠ y j := by
      by_contra hall; push Not at hall
      exact hyz (funext fun j => (hall j).symm)
    rcases hex with ⟨j0, hj0⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- `tensorMap` respects matrix multiplication factorwise. -/
public theorem tensorMap_mul {L : ℕ} {n : Fin L → ℕ}
    (A B : ∀ j : Fin L, Matrix (Fin (n j)) (Fin (n j)) ℂ) (ψ : GeneralTensor n) :
    tensorMap (fun j => (A j).mulVecLin) (tensorMap (fun j => (B j).mulVecLin) ψ) =
      tensorMap (fun j => (A j * B j).mulVecLin) ψ := by
  funext z
  rw [tensorMap_mulVecLin_apply, tensorMap_mulVecLin_apply]
  simp_rw [tensorMap_mulVecLin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have h1 : ∑ x : (∀ j : Fin L, Fin (n j)),
      (∏ j : Fin L, A j (z j) (x j)) * ((∏ j : Fin L, B j (x j) (y j)) * ψ y) =
      (∑ x : (∀ j : Fin L, Fin (n j)), ∏ j : Fin L, A j (z j) (x j) * B j (x j) (y j)) * ψ y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [h1]
  congr 1
  rw [← Fintype.prod_sum (fun j q => A j (z j) q * B j q (y j))]
  apply Finset.prod_congr rfl
  intro j _
  exact (Matrix.mul_apply (M := A j) (N := B j) (i := z j) (k := y j)).symm

/-!
### Levi-Civita symbol and exact Hodge duality `⋆ : Λ^L ℂⁿ → Λ^m ℂⁿ` (`L + m = n`)
-/

/-- The concatenation map `Fin n → Fin n` associated to `(y, z)` when `L + m = n`. -/
public def concatIdx {L m n : ℕ} (hLm : L + m = n) (y : Fin L → Fin n) (z : Fin m → Fin n) :
    Fin n → Fin n :=
  fun c => Fin.append y z (c.cast hLm.symm)

/-- The Levi-Civita determinant `ε(y, z)` of the concatenated tuple `(y, z)` of length `L + m = n`. -/
public def leviCivita {L m n : ℕ} (hLm : L + m = n) (y : Fin L → Fin n) (z : Fin m → Fin n) : ℂ :=
  (Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r).det

/-- `leviCivita` vanishes whenever the concatenated tuple `(y, z)` is not injective. -/
public theorem leviCivita_eq_zero_of_not_injective {L m n : ℕ} (hLm : L + m = n)
    {y : Fin L → Fin n} {z : Fin m → Fin n} (hni : ¬ Function.Injective (concatIdx hLm y z)) :
    leviCivita hLm y z = 0 := by
  simp only [Function.Injective] at hni
  push Not at hni
  rcases hni with ⟨c₁, c₂, heq, hne⟩
  exact Matrix.det_zero_of_column_eq hne fun r => by
    change basisVectorN (concatIdx hLm y z c₁) r = basisVectorN (concatIdx hLm y z c₂) r
    rw [heq]

/-- When `(y, z)` is a permutation `τ` of `Fin n`, `leviCivita hLm y z = Equiv.Perm.sign τ`. -/
public theorem leviCivita_eq_sign {L m n : ℕ} (hLm : L + m = n)
    {y : Fin L → Fin n} {z : Fin m → Fin n} (τ : Equiv.Perm (Fin n))
    (hτ : concatIdx hLm y z = τ) :
    leviCivita hLm y z = (Equiv.Perm.sign τ : ℂ) := by
  have hmat : (Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r) =
      ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix τ id)ᵀ := by
    ext r c
    have hrc : concatIdx hLm y z c = τ c := congr_fun hτ c
    change basisVectorN (concatIdx hLm y z c) r = (1 : Matrix (Fin n) (Fin n) ℂ) (τ c) r
    rw [hrc]
    simp [basisVectorN, Matrix.one_apply, eq_comm]
  rw [leviCivita, hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_one, mul_one]

/-- Permuting the right argument `z` of `leviCivita` multiplies by `sign σ`. -/
public theorem leviCivita_perm_right {L m n : ℕ} (hLm : L + m = n)
    (y : Fin L → Fin n) (z : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    leviCivita hLm y (z ∘ σ) = (Equiv.Perm.sign σ : ℂ) * leviCivita hLm y z := by
  let e : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
  let σ' : Equiv.Perm (Fin n) :=
    e.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin L)) σ).trans e)
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    let eR : Fin m ≃ {c : Fin n // (e.symm c).isRight} :=
      { toFun := fun j => ⟨e (Sum.inr j), by simp⟩
        invFun := fun ⟨c, hc⟩ => match h : e.symm c with
          | Sum.inl _ => False.elim (by simp [h] at hc)
          | Sum.inr j => j
        left_inv := fun j => by
          dsimp; split
          · rename_i h; rw [e.symm_apply_apply] at h; cases h
          · rename_i j' h; rw [e.symm_apply_apply] at h; cases h; rfl
        right_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext; dsimp; split
          · rename_i h; simp [h] at hc
          · rename_i j h; rw [← h, e.apply_symm_apply] }
    have h1 : σ' = σ.extendDomain eR := by
      apply Equiv.ext; intro c
      cases hc : e.symm c with
      | inl i =>
        have hnot : ¬ (e.symm c).isRight := by simp [hc]
        rw [Equiv.Perm.extendDomain_apply_not_subtype σ eR hnot]
        change e ((Equiv.refl (Fin L)).sumCongr σ (e.symm c)) = c
        rw [hc]; simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
        rw [← hc, e.apply_symm_apply]
      | inr j =>
        have hc' : c = (eR j).1 := by
          change c = e (Sum.inr j); rw [← hc, e.apply_symm_apply]
        rw [hc', Equiv.Perm.extendDomain_apply_image σ eR j]
        change e ((Equiv.refl (Fin L)).sumCongr σ (e.symm (e (Sum.inr j)))) = e (Sum.inr (σ j))
        rw [e.symm_apply_apply]; rfl
    rw [h1]
    exact Equiv.Perm.sign_extendDomain σ eR
  have hmat : (Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y (z ∘ σ) c) r) =
      ((Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r)ᵀ.submatrix
        σ' id)ᵀ := by
    ext r c
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq, concatIdx]
    congr 1
    cases hc : e.symm c with
    | inl i =>
      have hc' : c = e (Sum.inl i) := by rw [← hc, e.apply_symm_apply]
      have hcast : c.cast hLm.symm = Fin.castAdd m i := by
        rw [hc']; apply Fin.ext; simp [e, finSumFinEquiv]
      have hσc : (σ' c).cast hLm.symm = Fin.castAdd m i := by
        rw [hc']; apply Fin.ext; simp [σ', e, finSumFinEquiv]
      rw [hcast, hσc]
      simp [Fin.append_left]
    | inr j =>
      have hc' : c = e (Sum.inr j) := by rw [← hc, e.apply_symm_apply]
      have hcast : c.cast hLm.symm = Fin.natAdd L j := by
        rw [hc']; apply Fin.ext; simp [e, finSumFinEquiv]
      have hσc : (σ' c).cast hLm.symm = Fin.natAdd L (σ j) := by
        rw [hc']; apply Fin.ext; simp [σ', e, finSumFinEquiv]
      rw [hcast, hσc]
      simp [Fin.append_right]
  rw [leviCivita, hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, hsign]
  rfl

/-- Permuting the left argument `y` of `leviCivita` multiplies by `sign σ`. -/
public theorem leviCivita_perm_left {L m n : ℕ} (hLm : L + m = n)
    (y : Fin L → Fin n) (z : Fin m → Fin n) (σ : Equiv.Perm (Fin L)) :
    leviCivita hLm (y ∘ σ) z = (Equiv.Perm.sign σ : ℂ) * leviCivita hLm y z := by
  let e : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
  let σ' : Equiv.Perm (Fin n) :=
    e.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin m))).trans e)
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    let eL : Fin L ≃ {c : Fin n // (e.symm c).isLeft} :=
      { toFun := fun i => ⟨e (Sum.inl i), by simp⟩
        invFun := fun ⟨c, hc⟩ => match h : e.symm c with
          | Sum.inl i => i
          | Sum.inr _ => False.elim (by simp [h] at hc)
        left_inv := fun i => by
          dsimp; split
          · rename_i i' h; rw [e.symm_apply_apply] at h; cases h; rfl
          · rename_i h; rw [e.symm_apply_apply] at h; cases h
        right_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext; dsimp; split
          · rename_i i h; rw [← h, e.apply_symm_apply]
          · rename_i h; simp [h] at hc }
    have h1 : σ' = σ.extendDomain eL := by
      apply Equiv.ext; intro c
      cases hc : e.symm c with
      | inl i =>
        have hc' : c = (eL i).1 := by
          change c = e (Sum.inl i); rw [← hc, e.apply_symm_apply]
        rw [hc', Equiv.Perm.extendDomain_apply_image σ eL i]
        change e (Equiv.sumCongr σ (Equiv.refl (Fin m)) (e.symm (e (Sum.inl i)))) = e (Sum.inl (σ i))
        rw [e.symm_apply_apply]; rfl
      | inr j =>
        have hnot : ¬ (e.symm c).isLeft := by simp [hc]
        rw [Equiv.Perm.extendDomain_apply_not_subtype σ eL hnot]
        change e (Equiv.sumCongr σ (Equiv.refl (Fin m)) (e.symm c)) = c
        rw [hc]; simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
        rw [← hc, e.apply_symm_apply]
    rw [h1]
    exact Equiv.Perm.sign_extendDomain σ eL
  have hmat : (Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm (y ∘ σ) z c) r) =
      ((Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r)ᵀ.submatrix
        σ' id)ᵀ := by
    ext r c
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq, concatIdx]
    congr 1
    cases hc : e.symm c with
    | inl i =>
      have hc' : c = e (Sum.inl i) := by rw [← hc, e.apply_symm_apply]
      have hcast : c.cast hLm.symm = Fin.castAdd m i := by
        rw [hc']; apply Fin.ext; simp [e, finSumFinEquiv]
      have hσc : (σ' c).cast hLm.symm = Fin.castAdd m (σ i) := by
        rw [hc']; apply Fin.ext; simp [σ', e, finSumFinEquiv]
      rw [hcast, hσc]
      simp [Fin.append_left]
    | inr j =>
      have hc' : c = e (Sum.inr j) := by rw [← hc, e.apply_symm_apply]
      have hcast : c.cast hLm.symm = Fin.natAdd L j := by
        rw [hc']; apply Fin.ext; simp [e, finSumFinEquiv]
      have hσc : (σ' c).cast hLm.symm = Fin.natAdd L j := by
        rw [hc']; apply Fin.ext; simp [σ', e, finSumFinEquiv]
      rw [hcast, hσc]
      simp [Fin.append_right]
  rw [leviCivita, hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, hsign]
  rfl

/-- The block-swap sign `±1` swapping the `L` and `m` blocks in `Fin n` (`L + m = n`). -/
public def blockSwapSign {L m n : ℕ} (hLm : L + m = n) (hmL : m + L = n) : ℤˣ :=
  let e1 : Fin m ⊕ Fin L ≃ Fin n := finSumFinEquiv.trans (finCongr hmL)
  let e2 : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
  Equiv.Perm.sign (e1.symm.trans ((Equiv.sumComm (Fin m) (Fin L)).trans e2))

/-- Swapping arguments of `leviCivita` multiplies by the fixed sign `blockSwapSign hLm hmL = ±1`. -/
public theorem leviCivita_swap {L m n : ℕ} (hLm : L + m = n) (hmL : m + L = n)
    (y : Fin L → Fin n) (z : Fin m → Fin n) :
    leviCivita hmL z y = (blockSwapSign hLm hmL : ℂ) * leviCivita hLm y z := by
  let e1 : Fin m ⊕ Fin L ≃ Fin n := finSumFinEquiv.trans (finCongr hmL)
  let e2 : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
  let sw : Equiv.Perm (Fin n) := e1.symm.trans ((Equiv.sumComm (Fin m) (Fin L)).trans e2)
  have hmat : (Matrix.of fun r c : Fin n => basisVectorN (concatIdx hmL z y c) r) =
      ((Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r)ᵀ.submatrix
        sw id)ᵀ := by
    ext r c
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq, concatIdx]
    congr 1
    cases hc : e1.symm c with
    | inl j =>
      have hc' : c = e1 (Sum.inl j) := by rw [← hc, e1.apply_symm_apply]
      have h1 : c.cast hmL.symm = Fin.castAdd L j := by
        rw [hc']; apply Fin.ext; simp [e1, finSumFinEquiv]
      have h2 : (sw c).cast hLm.symm = Fin.natAdd L j := by
        rw [hc']; apply Fin.ext; simp [sw, e1, e2, finSumFinEquiv]
      rw [h1, h2]
      simp [Fin.append_left, Fin.append_right]
    | inr i =>
      have hc' : c = e1 (Sum.inr i) := by rw [← hc, e1.apply_symm_apply]
      have h1 : c.cast hmL.symm = Fin.natAdd m i := by
        rw [hc']; apply Fin.ext; simp [e1, finSumFinEquiv]
      have h2 : (sw c).cast hLm.symm = Fin.castAdd m i := by
        rw [hc']; apply Fin.ext; simp [sw, e1, e2, finSumFinEquiv]
      rw [h1, h2]
      simp [Fin.append_left, Fin.append_right]
  rw [leviCivita, hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
  rfl

/-- Complex-linear Hodge duality map `⋆ : FermionTensor L n →ₗ[ℂ] FermionTensor m n` (`L + m = n`),
representing the canonical isomorphism `Λ^L(ℂⁿ) ≃ Λ^m(ℂⁿ)* ≃ Λ^m(ℂⁿ)` from Remark 4.1. -/
public noncomputable def hodgeStar {L m n : ℕ} (hLm : L + m = n) :
    FermionTensor L n →ₗ[ℂ] FermionTensor m n where
  toFun ψ z := ((L.factorial : ℂ)⁻¹) * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y
  map_add' ψ φ := by
    funext z
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ y : Fin L → Fin n, leviCivita hLm y z * (c * ψ y) =
        c * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [h]; ring

/-- The Hodge dual of any tensor is alternating. -/
public theorem hodgeStar_isAlternating {L m n : ℕ} (hLm : L + m = n) (ψ : FermionTensor L n) :
    IsAlternatingTensor (hodgeStar hLm ψ) := by
  intro σ z
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ y : Fin L → Fin n, leviCivita hLm y (z ∘ σ) * ψ y =
      (Equiv.Perm.sign σ : ℂ) * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [leviCivita_perm_right hLm y z σ]
    ring
  change ((L.factorial : ℂ)⁻¹) * ∑ y : Fin L → Fin n, leviCivita hLm y (z ∘ σ) * ψ y = _
  rw [h1]; ring

/-- Applying `hodgeStar` twice to an alternating tensor returns `±ψ` (`blockSwapSign • ψ`). -/
public theorem hodgeStar_hodgeStar {L m n : ℕ} (hLm : L + m = n) (hmL : m + L = n)
    {ψ : FermionTensor L n} (hψ : IsAlternatingTensor ψ) :
    hodgeStar hmL (hodgeStar hLm ψ) = ((blockSwapSign hLm hmL : ℂ)) • ψ := by
  funext x
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hx_inj : Function.Injective x
  · have hinner (z : Fin m → Fin n) (hbij : Function.Bijective (concatIdx hLm x z)) :
        ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y =
          (L.factorial : ℂ) * leviCivita hLm x z * ψ x := by
      have hsub : ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y =
          ∑ y ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin L) => x ∘ σ),
            leviCivita hLm y z * ψ y := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        by_cases hbij_y : Function.Bijective (concatIdx hLm y z)
        · exfalso
          apply hy
          have hrange_eq : Set.range y = Set.range x := by
            have hcompl (w : Fin L → Fin n) (hw : Function.Bijective (concatIdx hLm w z)) :
                Set.range w = (Set.range z)ᶜ := by
              ext a
              simp only [Set.mem_range, Set.mem_compl_iff]
              constructor
              · rintro ⟨i, rfl⟩ ⟨j, hj⟩
                have hc1 : ((Fin.castAdd m i).cast hLm).cast hLm.symm = Fin.castAdd m i := Fin.ext rfl
                have hc2 : ((Fin.natAdd L j).cast hLm).cast hLm.symm = Fin.natAdd L j := Fin.ext rfl
                have heq : concatIdx hLm w z ((Fin.castAdd m i).cast hLm) =
                    concatIdx hLm w z ((Fin.natAdd L j).cast hLm) := by
                  simp only [concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
                  exact hj.symm
                have hidx := hw.1 heq
                have := congrArg Fin.val hidx
                simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
                have := i.isLt; omega
              · intro hnotz
                obtain ⟨c, hc⟩ := hw.2 a
                by_cases hlt : c.val < L
                · refine ⟨⟨c.val, hlt⟩, ?_⟩
                  have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
                  rw [concatIdx, hcc, Fin.append_left] at hc
                  exact hc
                · exfalso
                  apply hnotz
                  refine ⟨⟨c.val - L, by omega⟩, ?_⟩
                  have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [concatIdx, hcc, Fin.append_right] at hc
                  exact hc
            rw [hcompl y hbij_y, hcompl x hbij]
          have hmem (i : Fin L) : y i ∈ Set.range x := by rw [← hrange_eq]; exact ⟨i, rfl⟩
          choose f hf using hmem
          have hfinj : Function.Injective f := by
            intro i₁ i₂ heq
            have hy_inj : Function.Injective y := by
              intro a b hab
              have h1 : concatIdx hLm y z ((Fin.castAdd m a).cast hLm) =
                  concatIdx hLm y z ((Fin.castAdd m b).cast hLm) := by
                simpa [concatIdx, Fin.append_left] using hab
              have h2 := hbij_y.1 h1
              exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
            apply hy_inj
            rw [← hf i₁, ← hf i₂, heq]
          let σ : Equiv.Perm (Fin L) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
          refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
          funext i; exact hf i
        · have hni : ¬ Function.Injective (concatIdx hLm y z) :=
            fun hinj => hbij_y (Finite.injective_iff_bijective.mp hinj)
          rw [leviCivita_eq_zero_of_not_injective hLm hni, zero_mul]
      rw [hsub, Finset.sum_image]
      · have hterm (σ : Equiv.Perm (Fin L)) :
            leviCivita hLm (x ∘ σ) z * ψ (x ∘ σ) = leviCivita hLm x z * ψ x := by
          have hψ' : ψ (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * ψ x := hψ σ x
          rw [leviCivita_perm_left hLm x z σ, hψ']
          have hsq : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
          calc
            (Equiv.Perm.sign σ : ℂ) * leviCivita hLm x z * ((Equiv.Perm.sign σ : ℂ) * ψ x)
              = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * (leviCivita hLm x z * ψ x) := by ring
            _ = leviCivita hLm x z * ψ x := by rw [hsq, one_mul]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring
      · intro σ₁ _ σ₂ _ heq
        apply Equiv.ext; intro i; exact hx_inj (congr_fun heq i)
    -- Pick one complement tuple z0 completing x to a bijection
    let S : Finset (Fin n) := (Finset.univ.image x)ᶜ
    have hScard : S.card = m := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ hx_inj, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let z0 : Fin m → Fin n := fun j => (eS j).1
    have hz0_bij : Function.Bijective (concatIdx hLm x z0) := by
      refine Finite.injective_iff_bijective.mp ?_
      intro c₁ c₂ heq
      have h1 := heq
      by_cases hc1 : c₁.val < L <;> by_cases hc2 : c₂.val < L
      · have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
        simp only [concatIdx, hcc1, hcc2, Fin.append_left] at h1
        have hval : c₁.val = c₂.val := congrArg (Fin.val : Fin L → ℕ) (hx_inj h1)
        exact Fin.ext hval
      · exfalso
        have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right] at h1
        have hmemS : z0 ⟨c₂.val - L, by omega⟩ ∈ S := (eS _).2
        rw [← h1] at hmemS
        exact (Finset.mem_compl.mp hmemS) (Finset.mem_image.mpr ⟨⟨c₁.val, hc1⟩, Finset.mem_univ _, rfl⟩)
      · exfalso
        have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right] at h1
        have hmemS : z0 ⟨c₁.val - L, by omega⟩ ∈ S := (eS _).2
        rw [h1] at hmemS
        exact (Finset.mem_compl.mp hmemS) (Finset.mem_image.mpr ⟨⟨c₂.val, hc2⟩, Finset.mem_univ _, rfl⟩)
      · have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
        simp only [concatIdx, hcc1, hcc2, Fin.append_right] at h1
        have heS_eq : eS ⟨c₁.val - L, by omega⟩ = eS ⟨c₂.val - L, by omega⟩ := Subtype.ext h1
        have hidx := congrArg Fin.val (eS.injective heS_eq)
        dsimp at hidx
        exact Fin.ext (by omega)
    have houter : ∑ z : Fin m → Fin n,
          leviCivita hmL z x * ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y) =
        ∑ z ∈ Finset.univ.image (fun τ : Equiv.Perm (Fin m) => z0 ∘ τ),
          leviCivita hmL z x * ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      by_cases hbij_z : Function.Bijective (concatIdx hLm x z)
      · exfalso
        apply hz
        have hz_mem (j : Fin m) : z j ∈ S := by
          rw [Finset.mem_compl, Finset.mem_image]
          rintro ⟨i, _, hi⟩
          have h1 : concatIdx hLm x z ((Fin.castAdd m i).cast hLm) =
              concatIdx hLm x z ((Fin.natAdd L j).cast hLm) := by
            simpa [concatIdx, Fin.append_left, Fin.append_right] using hi
          have h2 := hbij_z.1 h1
          have := congrArg Fin.val h2
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
          have := i.isLt; omega
        let g : Fin m → Fin m := fun j => eS.symm ⟨z j, hz_mem j⟩
        have hginj : Function.Injective g := by
          intro j₁ j₂ heq
          have h1 : (⟨z j₁, hz_mem j₁⟩ : S) = ⟨z j₂, hz_mem j₂⟩ := eS.symm.injective heq
          have hz_eq : z j₁ = z j₂ := congrArg Subtype.val h1
          have h2 : concatIdx hLm x z ((Fin.natAdd L j₁).cast hLm) =
              concatIdx hLm x z ((Fin.natAdd L j₂).cast hLm) := by
            simpa [concatIdx, Fin.append_right] using hz_eq
          have h3 := congrArg Fin.val (hbij_z.1 h2)
          simp only [Fin.val_cast, Fin.val_natAdd] at h3
          exact Fin.ext (by omega)
        let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, ?_⟩
        funext j
        change (eS (eS.symm ⟨z j, hz_mem j⟩)).1 = z j
        simp
      · have hni : ¬ Function.Injective (concatIdx hLm x z) :=
          fun hinj => hbij_z (Finite.injective_iff_bijective.mp hinj)
        have h0 : leviCivita hLm x z = 0 := leviCivita_eq_zero_of_not_injective hLm hni
        rw [leviCivita_swap hLm hmL x z, h0, mul_zero, zero_mul]
    rw [houter, Finset.sum_image]
    · have hterm (τ : Equiv.Perm (Fin m)) :
          leviCivita hmL (z0 ∘ τ) x *
              ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y (z0 ∘ τ) * ψ y) =
            (blockSwapSign hLm hmL : ℂ) * ψ x := by
        have hbij_τ : Function.Bijective (concatIdx hLm x (z0 ∘ τ)) := by
          refine Finite.injective_iff_bijective.mp ?_
          intro c₁ c₂ heq
          have hswap : leviCivita hLm x (z0 ∘ τ) ≠ 0 := by
            rw [leviCivita_perm_right hLm x z0 τ]
            have h0 : leviCivita hLm x z0 ≠ 0 := by
              rw [leviCivita_eq_sign hLm (Equiv.ofBijective _ hz0_bij) rfl]
              exact_mod_cast Units.ne_zero _
            exact mul_ne_zero (by exact_mod_cast Units.ne_zero _) h0
          by_contra hne
          exact hswap (leviCivita_eq_zero_of_not_injective hLm fun hinj => hne (hinj heq))
        rw [hinner (z0 ∘ τ) hbij_τ, leviCivita_swap hLm hmL x (z0 ∘ τ)]
        have hfactL : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
        have hsq : leviCivita hLm x (z0 ∘ τ) * leviCivita hLm x (z0 ∘ τ) = 1 := by
          rw [leviCivita_eq_sign hLm (Equiv.ofBijective _ hbij_τ) rfl]
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
        calc
          (blockSwapSign hLm hmL : ℂ) * leviCivita hLm x (z0 ∘ τ) *
              ((L.factorial : ℂ)⁻¹ * ((L.factorial : ℂ) * leviCivita hLm x (z0 ∘ τ) * ψ x))
            = (blockSwapSign hLm hmL : ℂ) * ((L.factorial : ℂ)⁻¹ * (L.factorial : ℂ)) *
                (leviCivita hLm x (z0 ∘ τ) * leviCivita hLm x (z0 ∘ τ)) * ψ x := by ring
          _ = (blockSwapSign hLm hmL : ℂ) * ψ x := by
              rw [inv_mul_cancel₀ hfactL, hsq]; ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hfactm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [← mul_assoc, inv_mul_cancel₀ hfactm, one_mul]
    · intro τ₁ _ τ₂ _ heq
      apply Equiv.ext; intro j
      have hj : z0 (τ₁ j) = z0 (τ₂ j) := congr_fun heq j
      exact eS.injective (Subtype.ext hj)
  · simp only [Function.Injective] at hx_inj
    push Not at hx_inj
    rcases hx_inj with ⟨i₁, i₂, heq, hne⟩
    rw [hψ.eq_zero_of_eq hne heq, mul_zero]
    have hsum0 : ∑ z : Fin m → Fin n,
        leviCivita hmL z x * ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y z * ψ y) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hni : ¬ Function.Injective (concatIdx hmL z x) := by
        intro hinj
        have h1 : concatIdx hmL z x ((Fin.natAdd m i₁).cast hmL) =
            concatIdx hmL z x ((Fin.natAdd m i₂).cast hmL) := by
          simpa [concatIdx, Fin.append_right] using heq
        have h2 := congrArg Fin.val (hinj h1)
        simp only [Fin.val_cast, Fin.val_natAdd] at h2
        exact hne (Fin.ext (by omega))
      rw [leviCivita_eq_zero_of_not_injective hmL hni, zero_mul]
    rw [hsum0, mul_zero]

/-- Exact `GL_n(ℂ)` contragredient covariance of Hodge duality:
`tensorMap Aᵀ (⋆ (tensorMap A ψ)) = (det A) • (⋆ ψ)` for every `n × n` matrix `A`. -/
public theorem tensorMap_transpose_hodgeStar {L m n : ℕ} (hLm : L + m = n)
    (A : Matrix (Fin n) (Fin n) ℂ) (ψ : FermionTensor L n) :
    tensorMap (fun _ : Fin m => Aᵀ.mulVecLin)
        (hodgeStar hLm (tensorMap (fun _ : Fin L => A.mulVecLin) ψ)) =
      A.det • hodgeStar hLm ψ := by
  funext z
  rw [tensorMap_mulVecLin_apply]
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  simp_rw [tensorMap_mulVecLin_apply]
  have hlhs : ∑ z' : Fin m → Fin n,
      (∏ j : Fin m, A (z' j) (z j)) *
        ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y z' *
          ∑ y' : Fin L → Fin n, (∏ i : Fin L, A (y i) (y' i)) * ψ y') =
      (L.factorial : ℂ)⁻¹ * ∑ y' : Fin L → Fin n, ψ y' *
        ∑ w : Fin n → Fin n,
          leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
            (fun j => w ((Fin.natAdd L j).cast hLm)) *
            ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) := by
    have hpull : ∀ z' : Fin m → Fin n,
        (∏ j : Fin m, A (z' j) (z j)) *
          ((L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, leviCivita hLm y z' *
            ∑ y' : Fin L → Fin n, (∏ i : Fin L, A (y i) (y' i)) * ψ y') =
        (L.factorial : ℂ)⁻¹ * ∑ y : Fin L → Fin n, ∑ y' : Fin L → Fin n,
          ψ y' * (leviCivita hLm y z' * ((∏ i : Fin L, A (y i) (y' i)) * ∏ j : Fin m, A (z' j) (z j))) := by
      intro z'
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro y' _
      ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    congr 1
    let eW : ((Fin L → Fin n) × (Fin m → Fin n)) ≃ (Fin n → Fin n) :=
      { toFun := fun ⟨y, z'⟩ => concatIdx hLm y z'
        invFun := fun w => (fun i => w ((Fin.castAdd m i).cast hLm),
          fun j => w ((Fin.natAdd L j).cast hLm))
        left_inv := fun ⟨y, z'⟩ => by
          ext i <;> simp [concatIdx, Fin.append_left, Fin.append_right]
        right_inv := fun w => by
          funext c
          change Fin.append (fun i => w ((Fin.castAdd m i).cast hLm))
            (fun j => w ((Fin.natAdd L j).cast hLm)) (c.cast hLm.symm) = w c
          by_cases hlt : c.val < L
          · have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
            rw [hcc, Fin.append_left]; congr 1
          · have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
            rw [hcc, Fin.append_right]
            congr 1; exact Fin.ext (by simp; omega) }
    calc
      ∑ z' : Fin m → Fin n, ∑ y : Fin L → Fin n, ∑ y' : Fin L → Fin n,
          ψ y' * (leviCivita hLm y z' * ((∏ i : Fin L, A (y i) (y' i)) * ∏ j : Fin m, A (z' j) (z j)))
        = ∑ z' : Fin m → Fin n, ∑ y' : Fin L → Fin n, ∑ y : Fin L → Fin n,
            ψ y' * (leviCivita hLm y z' * ((∏ i : Fin L, A (y i) (y' i)) * ∏ j : Fin m, A (z' j) (z j))) := by
          apply Finset.sum_congr rfl; intro z' _; exact Finset.sum_comm
      _ = ∑ y' : Fin L → Fin n, ∑ z' : Fin m → Fin n, ∑ y : Fin L → Fin n,
            ψ y' * (leviCivita hLm y z' * ((∏ i : Fin L, A (y i) (y' i)) * ∏ j : Fin m, A (z' j) (z j))) :=
          Finset.sum_comm
      _ = ∑ y' : Fin L → Fin n, ψ y' *
            ∑ p : (Fin L → Fin n) × (Fin m → Fin n),
              leviCivita hLm p.1 p.2 * ((∏ i : Fin L, A (p.1 i) (y' i)) * ∏ j : Fin m, A (p.2 j) (z j)) := by
          apply Finset.sum_congr rfl; intro y' _
          rw [Finset.mul_sum, Fintype.sum_prod_type_right]
      _ = ∑ y' : Fin L → Fin n, ψ y' *
            ∑ w : Fin n → Fin n,
              leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
                (fun j => w ((Fin.natAdd L j).cast hLm)) *
                ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) := by
          apply Finset.sum_congr rfl; intro y' _
          congr 1
          rw [← Equiv.sum_comp eW]
          apply Finset.sum_congr rfl
          rintro ⟨y, z'⟩ _
          have h1 : (fun i => eW (y, z') ((Fin.castAdd m i).cast hLm)) = y := by
            funext i; simp [eW, concatIdx, Fin.append_left]
          have h2 : (fun j => eW (y, z') ((Fin.natAdd L j).cast hLm)) = z' := by
            funext j; simp [eW, concatIdx, Fin.append_right]
          rw [h1, h2]
          congr 1
          let eFin : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
          rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
          congr 1
          · apply Finset.prod_congr rfl; intro i _
            have hc : (eFin (Sum.inl i)).cast hLm.symm = Fin.castAdd m i := by
              apply Fin.ext; simp [eFin, finSumFinEquiv]
            simp [eW, concatIdx, hc, Fin.append_left]
          · apply Finset.prod_congr rfl; intro j _
            have hc : (eFin (Sum.inr j)).cast hLm.symm = Fin.natAdd L j := by
              apply Fin.ext; simp [eFin, finSumFinEquiv]
            simp [eW, concatIdx, hc, Fin.append_right]
  rw [hlhs]
  have hinner (y' : Fin L → Fin n) :
      ∑ w : Fin n → Fin n,
        leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
          (fun j => w ((Fin.natAdd L j).cast hLm)) *
          ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) =
      A.det * leviCivita hLm y' z := by
    have hsub : ∑ w : Fin n → Fin n,
          leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
            (fun j => w ((Fin.natAdd L j).cast hLm)) *
            ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) =
        ∑ w ∈ Finset.univ.filter Function.Bijective,
          leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
            (fun j => w ((Fin.natAdd L j).cast hLm)) *
            ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w _ hw
      have hnbij : ¬ Function.Bijective w := by simpa using hw
      have hni : ¬ Function.Injective w := fun h => hnbij (Finite.injective_iff_bijective.mp h)
      have hcat : concatIdx hLm (fun i => w ((Fin.castAdd m i).cast hLm))
          (fun j => w ((Fin.natAdd L j).cast hLm)) = w := by
        funext c
        by_cases hlt : c.val < L
        · have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
          rw [concatIdx, hcc, Fin.append_left]; congr 1
        · have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
          rw [concatIdx, hcc, Fin.append_right]
          congr 1; exact Fin.ext (by simp; omega)
      rw [leviCivita_eq_zero_of_not_injective hLm (by rwa [hcat]), zero_mul]
    rw [hsub]
    have hdet_eq : ∑ w ∈ Finset.univ.filter Function.Bijective,
        leviCivita hLm (fun i => w ((Fin.castAdd m i).cast hLm))
          (fun j => w ((Fin.natAdd L j).cast hLm)) *
          ∏ k : Fin n, A (w k) (concatIdx hLm y' z k) =
        (Matrix.of fun r c : Fin n => A r (concatIdx hLm y' z c)).det := by
      rw [Matrix.det_apply']
      refine Finset.sum_bij (fun w hw => Equiv.ofBijective w (Finset.mem_filter.mp hw).2)
        (fun _ _ => Finset.mem_univ _)
        (fun w₁ _ w₂ _ h => funext fun c => congrArg (fun τ : Equiv.Perm (Fin n) => τ c) h)
        (fun τ _ => ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩, by ext c; rfl⟩) ?_
      intro w hw
      have hcat : concatIdx hLm (fun i => w ((Fin.castAdd m i).cast hLm))
          (fun j => w ((Fin.natAdd L j).cast hLm)) = Equiv.ofBijective w (Finset.mem_filter.mp hw).2 := by
        funext c
        by_cases hlt : c.val < L
        · have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
          rw [concatIdx, hcc, Fin.append_left]; change w _ = w c; congr 1
        · have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
          rw [concatIdx, hcc, Fin.append_right]
          change w _ = w c
          congr 1; exact Fin.ext (by simp; omega)
      rw [leviCivita_eq_sign hLm _ hcat]
      rfl
    rw [hdet_eq]
    by_cases hbij : Function.Bijective (concatIdx hLm y' z)
    · let τ : Equiv.Perm (Fin n) := Equiv.ofBijective (concatIdx hLm y' z) hbij
      have hmat : (Matrix.of fun r c : Fin n => A r (concatIdx hLm y' z c)) =
          (Aᵀ.submatrix τ id)ᵀ := by ext r c; rfl
      rw [hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
        leviCivita_eq_sign hLm τ rfl, mul_comm]
    · have hni : ¬ Function.Injective (concatIdx hLm y' z) :=
        fun h => hbij (Finite.injective_iff_bijective.mp h)
      rw [leviCivita_eq_zero_of_not_injective hLm hni, mul_zero]
      simp only [Function.Injective] at hni
      push Not at hni
      rcases hni with ⟨c₁, c₂, heq, hne⟩
      exact Matrix.det_zero_of_column_eq hne fun r => by simp [heq]
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y' _; ring

/-- Invertible `GL_n(ℂ)` covariance of Hodge duality:
`⋆ (tensorMap A ψ) = (det A) • tensorMap ((A⁻¹)ᵀ) (⋆ ψ)` whenever `det A ≠ 0`. -/
public theorem hodgeStar_tensorMap_of_det_ne_zero {L m n : ℕ} (hLm : L + m = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.det ≠ 0) (ψ : FermionTensor L n) :
    hodgeStar hLm (tensorMap (fun _ : Fin L => A.mulVecLin) ψ) =
      A.det • tensorMap (fun _ : Fin m => (A⁻¹)ᵀ.mulVecLin) (hodgeStar hLm ψ) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAinv : (A⁻¹)ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hunit, Matrix.transpose_one]
  have h1 := congrArg (tensorMap (fun _ : Fin m => (A⁻¹)ᵀ.mulVecLin))
    (tensorMap_transpose_hodgeStar hLm A ψ)
  rw [tensorMap_mul, map_smul] at h1
  have hmul : (fun _ : Fin m => ((A⁻¹)ᵀ * Aᵀ).mulVecLin) =
      (fun _ : Fin m => (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
    funext _; rw [hAinv]
  rw [hmul, tensorMap_one] at h1
  exact h1

/-- Standard basis `L`-form `e₀ ∧ ... ∧ e_{L-1}` maps under `hodgeStar` to `e_L ∧ ... ∧ e_{n-1}`. -/
private theorem hodgeStar_stdWedge {L m n : ℕ} (hLm : L + m = n) :
    hodgeStar hLm (wedgeProd fun i : Fin L => basisVectorN ((Fin.castAdd m i).cast hLm)) =
      wedgeProd fun j : Fin m => basisVectorN ((Fin.natAdd L j).cast hLm) := by
  funext z
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, wedgeProd]
  let eL : Fin L → Fin n := fun i => (Fin.castAdd m i).cast hLm
  let eM : Fin m → Fin n := fun j => (Fin.natAdd L j).cast hLm
  have hdet_y (y : Fin L → Fin n) :
      (Matrix.of fun i j : Fin L => basisVectorN (eL j) (y i)).det =
        if h : ∃ σ : Equiv.Perm (Fin L), y = eL ∘ σ then
          (Equiv.Perm.sign h.choose : ℂ)
        else 0 := by
    by_cases hex : ∃ σ : Equiv.Perm (Fin L), y = eL ∘ σ
    · rw [dite_eq_left hex]
      have hσ : y = eL ∘ hex.choose := hex.choose_spec
      have hmat : (Matrix.of fun i j : Fin L => basisVectorN (eL j) (y i)) =
          (1 : Matrix (Fin L) (Fin L) ℂ).submatrix hex.choose id := by
        ext i j
        have hyi : y i = eL (hex.choose i) := congr_fun hσ i
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hyi, basisVectorN,
          Matrix.one_apply, eL]
        have hiff : ((Fin.castAdd m (hex.choose i)).cast hLm : Fin n) =
            (Fin.castAdd m j).cast hLm ↔ hex.choose i = j := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
          · intro h; rw [h]
        by_cases h : hex.choose i = j
        · simp [h]
        · simp [h, mt hiff.mp h]
      rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    · rw [dite_eq_right hex]
      by_cases hrange : ∀ i : Fin L, (y i).val < L
      · let f : Fin L → Fin L := fun i => ⟨(y i).val, hrange i⟩
        have hni : ¬ Function.Injective f := by
          intro hinj
          apply hex
          refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
          funext i; apply Fin.ext; simp [eL, f]
        simp only [Function.Injective] at hni; push Not at hni
        rcases hni with ⟨i₁, i₂, heq, hne⟩
        have hy_eq : y i₁ = y i₂ := Fin.ext (congrArg (Fin.val : Fin L → ℕ) heq)
        exact Matrix.det_zero_of_row_eq hne (by funext j; simp [hy_eq])
      · push Not at hrange
        rcases hrange with ⟨i0, hi0⟩
        exact Matrix.det_eq_zero_of_row_eq_zero i0 fun j => by
          have hne : y i0 ≠ eL j := by
            intro h; have := congrArg Fin.val h; simp [eL] at this; have := j.isLt; omega
          simp [basisVectorN, hne]
  change ((L.factorial : ℂ)⁻¹) * ∑ y : Fin L → Fin n,
      leviCivita hLm y z * (Matrix.of fun i j : Fin L => basisVectorN (eL j) (y i)).det = _
  simp_rw [hdet_y]
  have hsub : ∑ y : Fin L → Fin n,
        leviCivita hLm y z * (if h : ∃ σ : Equiv.Perm (Fin L), y = eL ∘ σ then (Equiv.Perm.sign h.choose : ℂ) else 0) =
      ∑ y ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin L) => eL ∘ σ),
        leviCivita hLm y z * (if h : ∃ σ : Equiv.Perm (Fin L), y = eL ∘ σ then (Equiv.Perm.sign h.choose : ℂ) else 0) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hnot : ¬ ∃ σ : Equiv.Perm (Fin L), y = eL ∘ σ := by
      rintro ⟨σ, rfl⟩; exact hy (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
    simp [dite_eq_right hnot]
  rw [hsub, Finset.sum_image]
  · have heL_inj : Function.Injective eL := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [eL] at this; exact this)
    have hterm (σ : Equiv.Perm (Fin L)) :
        leviCivita hLm (eL ∘ σ) z *
            (if h : ∃ τ : Equiv.Perm (Fin L), eL ∘ σ = eL ∘ τ then (Equiv.Perm.sign h.choose : ℂ) else 0) =
          leviCivita hLm eL z := by
      have hex : ∃ τ : Equiv.Perm (Fin L), eL ∘ σ = eL ∘ τ := ⟨σ, rfl⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = σ := by
        apply Equiv.ext; intro i; exact heL_inj (congr_fun hex.choose_spec i).symm
      rw [hch, leviCivita_perm_left hLm eL z σ]
      have hsq : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      calc
        (Equiv.Perm.sign σ : ℂ) * leviCivita hLm eL z * (Equiv.Perm.sign σ : ℂ)
          = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * leviCivita hLm eL z := by ring
        _ = leviCivita hLm eL z := by rw [hsq, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)), one_mul]
    -- Now check leviCivita hLm eL z = det (basisVectorN (eM j) (z i))!
    by_cases hrange : ∀ j : Fin m, L ≤ (z j).val
    · let f : Fin m → Fin m := fun j => ⟨(z j).val - L, by have := (z j).isLt; have := hrange j; omega⟩
      by_cases hfinj : Function.Injective f
      · let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        have hz_eq : z = eM ∘ τ := by
          funext j; apply Fin.ext; have := hrange j; simp [eM, τ, f]; omega
        rw [hz_eq, leviCivita_perm_right hLm eL eM τ]
        have hid : concatIdx hLm eL eM = (Equiv.refl (Fin n)) := by
          funext c
          by_cases hlt : c.val < L
          · have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
            rw [concatIdx, hcc, Fin.append_left]; exact Fin.ext rfl
          · have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
            rw [concatIdx, hcc, Fin.append_right]
            exact Fin.ext (by simp [eM]; omega)
        rw [leviCivita_eq_sign hLm (Equiv.refl (Fin n)) hid]
        simp only [Equiv.Perm.sign_refl, Units.val_one, Int.cast_one, mul_one]
        have hmat : (Matrix.of fun i j : Fin m => basisVectorN (eM j) ((eM ∘ τ) i)) =
            (1 : Matrix (Fin m) (Fin m) ℂ).submatrix τ id := by
          ext i j
          simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply,
            basisVectorN, Matrix.one_apply, eM]
          have hiff : ((Fin.natAdd L (τ i)).cast hLm : Fin n) = (Fin.natAdd L j).cast hLm ↔ τ i = j := by
            constructor
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
            · intro h; rw [h]
          by_cases h : τ i = j
          · simp [h]
          · simp [h, mt hiff.mp h]
        rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
      · simp only [Function.Injective] at hfinj; push Not at hfinj
        rcases hfinj with ⟨j₁, j₂, heq, hne⟩
        have hz_eq : z j₁ = z j₂ := by
          have := congrArg Fin.val heq; dsimp [f] at this
          have h1 := hrange j₁; have h2 := hrange j₂
          exact Fin.ext (by omega)
        have hni : ¬ Function.Injective (concatIdx hLm eL z) := by
          intro hinj
          have h1 : concatIdx hLm eL z ((Fin.natAdd L j₁).cast hLm) =
              concatIdx hLm eL z ((Fin.natAdd L j₂).cast hLm) := by
            simpa [concatIdx, Fin.append_right] using hz_eq
          have h2 := congrArg Fin.val (hinj h1)
          simp at h2; exact hne (Fin.ext (by omega))
        rw [leviCivita_eq_zero_of_not_injective hLm hni]
        exact (Matrix.det_zero_of_row_eq hne (by funext j; simp [hz_eq])).symm
    · push Not at hrange
      rcases hrange with ⟨j0, hj0⟩
      have hlt : (z j0).val < L := by omega
      have hni : ¬ Function.Injective (concatIdx hLm eL z) := by
        intro hinj
        have hc1 : ((Fin.castAdd m ⟨(z j0).val, hlt⟩).cast hLm).cast hLm.symm =
            Fin.castAdd m ⟨(z j0).val, hlt⟩ := Fin.ext rfl
        have hc2 : ((Fin.natAdd L j0).cast hLm).cast hLm.symm = Fin.natAdd L j0 := Fin.ext rfl
        have h1 : concatIdx hLm eL z ((Fin.castAdd m ⟨(z j0).val, hlt⟩).cast hLm) =
            concatIdx hLm eL z ((Fin.natAdd L j0).cast hLm) := by
          rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
          exact Fin.ext rfl
        have h2 := congrArg Fin.val (hinj h1)
        simp at h2; omega
      rw [leviCivita_eq_zero_of_not_injective hLm hni]
      exact (Matrix.det_eq_zero_of_row_eq_zero j0 fun j => by
        have hne : z j0 ≠ eM j := by
          intro h; have := congrArg Fin.val h; simp [eM] at this; omega
        dsimp [eM] at hne
        simp [basisVectorN, hne]).symm
  · intro σ₁ _ σ₂ _ heq
    apply Equiv.ext; intro i
    have hi := congrArg Fin.val (congr_fun heq i)
    simp [eL] at hi
    exact Fin.ext hi

/-- **Cone preservation under Hodge duality:** `hodgeStar` maps every decomposable Plücker
generator in `Λ^L ℂⁿ` to a decomposable Plücker generator in `Λ^m ℂⁿ` (`L + m = n`). -/
public theorem hodgeStar_mem_fermionCone {L m n : ℕ} (hLm : L + m = n)
    {ψ : FermionTensor L n} (hψ : ψ ∈ fermionCone L n) :
    hodgeStar hLm ψ ∈ fermionCone m n := by
  rcases hψ with ⟨c, v, rfl⟩
  rw [map_smul]
  by_cases hind : LinearIndependent ℂ v
  · -- Directly pick a complement subspace to span (range v) and take its finBasis!
    let U : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range v)
    obtain ⟨W, hUW⟩ := U.exists_isCompl
    have hUdim : Module.finrank ℂ U = L := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hWdim : Module.finrank ℂ W = m := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hUdim] at hsum
      omega
    let bW : Module.Basis (Fin m) ℂ W :=
      (Module.finBasis ℂ W).reindex (finCongr hWdim)
    let cols : Fin n → Fin n → ℂ := fun k =>
      if hk : k.val < L then v ⟨k.val, hk⟩ else (bW ⟨k.val - L, by omega⟩).1
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r k => cols k r
    have hcols_ind : LinearIndependent ℂ cols := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ k : Fin n, g k • cols k =
          (∑ i : Fin L, g ((Fin.castAdd m i).cast hLm) • v i) +
          (∑ j : Fin m, g ((Fin.natAdd L j).cast hLm) • (bW j).1) := by
        let e : Fin L ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hLm)
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl; intro i _
          have hidx : e (Sum.inl i) = (Fin.castAdd m i).cast hLm := by
            apply Fin.ext; simp [e, finSumFinEquiv]
          rw [hidx]; simp [cols]
        · apply Finset.sum_congr rfl; intro j _
          have hidx : e (Sum.inr j) = (Fin.natAdd L j).cast hLm := by
            apply Fin.ext; simp [e, finSumFinEquiv]
          rw [hidx]; simp [cols]
      rw [hsplit] at hg
      have hu_mem : (∑ i : Fin L, g ((Fin.castAdd m i).cast hLm) • v i) ∈ U :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hw_mem : (∑ j : Fin m, g ((Fin.natAdd L j).cast hLm) • (bW j).1) ∈ W :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bW j).2
      have hu0 : (∑ i : Fin L, g ((Fin.castAdd m i).cast hLm) • v i) = 0 := by
        have hneg : (∑ i : Fin L, g ((Fin.castAdd m i).cast hLm) • v i) =
            -(∑ j : Fin m, g ((Fin.natAdd L j).cast hLm) • (bW j).1) := eq_neg_of_add_eq_zero_left hg
        have hboth : (∑ i : Fin L, g ((Fin.castAdd m i).cast hLm) • v i) ∈ U ⊓ W :=
          ⟨hu_mem, by rw [hneg]; exact W.neg_mem hw_mem⟩
        rwa [hUW.inf_eq_bot, Submodule.mem_bot] at hboth
      have hw0 : (∑ j : Fin m, g ((Fin.natAdd L j).cast hLm) • (bW j).1) = 0 := by
        rw [hu0, zero_add] at hg; exact hg
      have hgL : ∀ i : Fin L, g ((Fin.castAdd m i).cast hLm) = 0 :=
        Fintype.linearIndependent_iff.mp hind _ hu0
      have hgM : ∀ j : Fin m, g ((Fin.natAdd L j).cast hLm) = 0 := by
        have hsub : ∑ j : Fin m, g ((Fin.natAdd L j).cast hLm) • bW j = 0 := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          simpa using hw0
        exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsub
      intro k
      by_cases hk : k.val < L
      · have hcast : (Fin.castAdd m ⟨k.val, hk⟩).cast hLm = k := Fin.ext rfl
        rw [← hcast]; exact hgL ⟨k.val, hk⟩
      · have hnat : (Fin.natAdd L ⟨k.val - L, by omega⟩).cast hLm = k := Fin.ext (by simp; omega)
        rw [← hnat]; exact hgM ⟨k.val - L, by omega⟩
    have hAdet : A.det ≠ 0 := by
      intro h0
      obtain ⟨g, hg0, hAg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      apply hg0
      funext k
      have hsum0 : ∑ j : Fin n, g j • cols j = 0 := by
        funext r
        have hr := congr_fun hAg r
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hr
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hr
      exact Fintype.linearIndependent_iff.mp hcols_ind g hsum0 k
    have hv_eq : wedgeProd v =
        tensorMap (fun _ : Fin L => A.mulVecLin)
          (wedgeProd fun i : Fin L => basisVectorN ((Fin.castAdd m i).cast hLm)) := by
      rw [tensorMap_wedgeProd]
      congr 1
      funext i r
      change v i r = (A *ᵥ basisVectorN ((Fin.castAdd m i).cast hLm)) r
      simp [Matrix.mulVec, dotProduct, basisVectorN, A, cols]
    rw [hv_eq, hodgeStar_tensorMap_of_det_ne_zero hLm hAdet, hodgeStar_stdWedge hLm,
      tensorMap_wedgeProd, smul_smul]
    exact ⟨c * A.det, _, rfl⟩
  · -- Linearly dependent v implies wedgeProd v = 0
    rw [Fintype.linearIndependent_iff] at hind
    push Not at hind
    rcases hind with ⟨g, hsum, j0, hj0⟩
    have hw0 : wedgeProd v = 0 := by
      funext x
      unfold wedgeProd
      have hvec : (Matrix.of fun i j => v j (x i)) *ᵥ g = 0 := by
        ext i
        have hcoord := congr_fun hsum (x i)
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using hcoord
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, fun hg => hj0 (congr_fun hg j0), hvec⟩
    rw [hw0, map_zero, smul_zero]
    exact zero_mem_fermionCone m n

/-!
### Order-reversing Borel conjugation and `IsSphericalFermion` Hodge invariance
-/

/-- The order-reversing involution matrix `W₀` on `ℂⁿ`, `(W₀)_{i,j} = δ_{i + j, n - 1}`. -/
public def revPermMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val + j.val = n - 1 then 1 else 0

/-- `revPermMat n * revPermMat n = 1`. -/
public theorem revPermMat_mul_self (n : ℕ) : revPermMat n * revPermMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k0 : Fin n := ⟨n - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single k0]
  · have h1 : i.val + k0.val = n - 1 := by dsimp [k0]; omega
    have hiff : k0.val + j.val = n - 1 ↔ i = j := by
      constructor
      · intro h; exact Fin.ext (by dsimp [k0] at h; omega)
      · intro h; subst h; dsimp [k0]; omega
    simp only [revPermMat, Matrix.of_apply, h1, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · simp [hij, hiff.mpr hij]
    · simp [hij, mt hiff.mp hij]
  · intro k _ hk
    have hne : i.val + k.val ≠ n - 1 := by
      intro h; apply hk; exact Fin.ext (by dsimp [k0]; omega)
    simp [revPermMat, hne]
  · intro h
    exact absurd (Finset.mem_univ k0) h

/-- Conjugating `(A⁻¹)ᵀ` by `revPermMat n` maps `BorelMatrix n` back into `BorelMatrix n`. -/
public noncomputable def borelRevConj {n : ℕ} (A : BorelMatrix n) : BorelMatrix n :=
  ⟨revPermMat n * (borelInv A).valᵀ * revPermMat n, by
    have hentry (i j : Fin n) :
        (revPermMat n * (borelInv A).valᵀ * revPermMat n) i j =
          (borelInv A).val ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩ := by
      rw [Matrix.mul_apply]
      let k2 : Fin n := ⟨n - 1 - j.val, by omega⟩
      rw [Finset.sum_eq_single k2]
      · rw [Matrix.mul_apply]
        let k1 : Fin n := ⟨n - 1 - i.val, by omega⟩
        rw [Finset.sum_eq_single k1]
        · have h1 : i.val + k1.val = n - 1 := by dsimp [k1]; omega
          have h2 : k2.val + j.val = n - 1 := by dsimp [k2]; omega
          simp [revPermMat, h1, h2, k1, k2]
        · intro k _ hk
          have hne : i.val + k.val ≠ n - 1 := by intro h; apply hk; exact Fin.ext (by dsimp [k1]; omega)
          simp [revPermMat, hne]
        · intro h; exact absurd (Finset.mem_univ k1) h
      · intro k _ hk
        have hne : k.val + j.val ≠ n - 1 := by intro h; apply hk; exact Fin.ext (by dsimp [k2]; omega)
        simp [revPermMat, hne]
      · intro h; exact absurd (Finset.mem_univ k2) h
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [hentry i j]
      apply (borelInv A).property.1
      change n - 1 - i.val < n - 1 - j.val
      change j.val < i.val at hij
      omega
    · intro i
      rw [hentry i i]
      exact (borelInv A).property.2 ⟨n - 1 - i.val, by omega⟩⟩

/-- **Sphericity Hodge invariance:** for `L + m = n`, `Λ^L ℂⁿ` is Borel-spherical if and only if
`Λ^m ℂⁿ` is Borel-spherical. -/
public theorem isSphericalFermion_iff_compl {L m n : ℕ} (hLm : L + m = n) :
    IsSphericalFermion L n ↔ IsSphericalFermion m n := by
  have hdir : ∀ {a b : ℕ} (hab : a + b = n), IsSphericalFermion a n → IsSphericalFermion b n := by
    intro a b hab ⟨ψ0, hψ0_alt, hψ0_ne, hdense⟩
    let Φ : FermionTensor a n →ₗ[ℂ] FermionTensor b n :=
      (tensorMap (fun _ : Fin b => (revPermMat n).mulVecLin)).comp (hodgeStar hab)
    let Ψ : FermionTensor b n →ₗ[ℂ] FermionTensor a n :=
      (hodgeStar (by omega : b + a = n)).comp (tensorMap (fun _ : Fin b => (revPermMat n).mulVecLin))
    have hΦ_alt (ψ : FermionTensor a n) : IsAlternatingTensor (Φ ψ) :=
      tensorMap_isAlternating _ (hodgeStar_isAlternating hab ψ)
    have hΨ_alt (φ : FermionTensor b n) : IsAlternatingTensor (Ψ φ) :=
      hodgeStar_isAlternating _ _
    have hΦΨ (φ : FermionTensor b n) (hφ : IsAlternatingTensor φ) :
        Φ (Ψ φ) = (blockSwapSign (by omega : b + a = n) hab : ℂ) • φ := by
      dsimp [Φ, Ψ]
      rw [hodgeStar_hodgeStar (by omega : b + a = n) hab (tensorMap_isAlternating _ hφ),
        map_smul, tensorMap_mul]
      have hsq : (fun _ : Fin b => (revPermMat n * revPermMat n).mulVecLin) =
          (fun _ : Fin b => (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
        funext _; rw [revPermMat_mul_self]
      rw [hsq, tensorMap_one]
    have hΨΦ (ψ : FermionTensor a n) (hψ : IsAlternatingTensor ψ) :
        Ψ (Φ ψ) = (blockSwapSign hab (by omega : b + a = n) : ℂ) • ψ := by
      dsimp [Φ, Ψ]
      rw [tensorMap_mul]
      have hsq : (fun _ : Fin b => (revPermMat n * revPermMat n).mulVecLin) =
          (fun _ : Fin b => (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
        funext _; rw [revPermMat_mul_self]
      rw [hsq, tensorMap_one, hodgeStar_hodgeStar hab (by omega : b + a = n) hψ]
    have hΦ_borel (A : BorelMatrix n) (ψ : FermionTensor a n) :
        Φ (borelActFermion a n A ψ) =
          A.val.det • borelActFermion b n (borelRevConj A) (Φ ψ) := by
      dsimp [Φ, borelActFermion]
      rw [hodgeStar_tensorMap_of_det_ne_zero hab (borelMatrix_det_ne_zero A) ψ, map_smul,
        tensorMap_mul, tensorMap_mul]
      congr 1
      have hmat : (fun _ : Fin b => (revPermMat n * (A.val⁻¹)ᵀ).mulVecLin) =
          (fun _ : Fin b => ((borelRevConj A).val * revPermMat n).mulVecLin) := by
        funext _
        congr 1
        dsimp [borelRevConj, borelInv]
        rw [Matrix.mul_assoc, revPermMat_mul_self, Matrix.mul_one]
      rw [hmat]
    refine ⟨Φ ψ0, hΦ_alt ψ0, ?_, ?_⟩
    · intro h0
      have h1 := congrArg Ψ h0
      rw [map_zero, hΨΦ ψ0 hψ0_alt] at h1
      have hs : (blockSwapSign hab (by omega : b + a = n) : ℂ) ≠ 0 := by
        exact_mod_cast Units.ne_zero _
      exact hψ0_ne ((smul_eq_zero.mp h1).resolve_left hs)
    · -- Continuous surjective map Φ : alternatingSubmodule a n → alternatingSubmodule b n sends
      -- dense projective orbit to dense projective orbit!
      let Φsub : alternatingSubmodule a n → alternatingSubmodule b n := fun x => ⟨Φ x.1, hΦ_alt x.1⟩
      have hΦsub_cont : Continuous Φsub :=
        (Φ.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
      have hΦsub_surj : Function.Surjective Φsub := by
        intro ⟨φ, hφ⟩
        let s : ℂ := (blockSwapSign (by omega : b + a = n) hab : ℂ)
        have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast Units.ne_zero _
        refine ⟨⟨s⁻¹ • Ψ φ, (alternatingSubmodule a n).smul_mem _ (hΨ_alt φ)⟩, ?_⟩
        apply Subtype.ext
        change Φ (s⁻¹ • Ψ φ) = φ
        rw [map_smul, hΦΨ φ hφ, smul_smul, inv_mul_cancel₀ hs, one_smul]
      have himg_dense : Dense (Φsub '' {x : alternatingSubmodule a n |
          (x : FermionTensor a n) ∈ ProjectiveOrbit (borelActFermion a n) ψ0}) := by
        intro y
        rcases hΦsub_surj y with ⟨x, rfl⟩
        exact image_closure_subset_closure_image hΦsub_cont ⟨x, hdense x, rfl⟩
      refine himg_dense.mono ?_
      rintro y ⟨x, ⟨c, A, hc, hact⟩, rfl⟩
      refine ⟨c * (A.val.det)⁻¹, borelRevConj A,
        mul_ne_zero hc (inv_ne_zero (borelMatrix_det_ne_zero A)), ?_⟩
      have h1 := congrArg Φ hact
      rw [hΦ_borel A ψ0, map_smul] at h1
      have h2 := congrArg ((A.val.det)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ (borelMatrix_det_ne_zero A), one_smul, smul_smul] at h2
      simpa [Φsub, mul_comm] using h2
  exact ⟨hdir hLm, hdir (by omega : m + L = n)⟩

/-!
### Edge cases (`L = 1` and fermionic `L = 0` / `n - L ≤ 2`) and full Theorem 6.1
-/

private theorem rankAtMost_succ_of_mem {V : Type*} [AddCommMonoid V] {X : Set V}
    (h0 : (0 : V) ∈ X) {ψ : V} (hψ : ψ ∈ X) (r' : ℕ) :
    RankAtMost X (r' + 1) ψ :=
  ⟨fun i => if i = 0 then ψ else 0,
   fun i => by by_cases h : i = 0 <;> simp [h, hψ, h0],
   by simp⟩

/-- Every vector in `ℂⁿ` lies in the `L = 1` distinguishable cone, so no exceptional states exist. -/
public theorem oneParty_no_exceptional (n : Fin 1 → ℕ) (r : ℕ) (ψ : GeneralTensor n) :
    ¬ ExceptionalAt (generalCone n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  cases r with
  | zero =>
    have hclosed : IsClosed {φ : GeneralTensor n | RankAtMost (generalCone n) 0 φ} := by
      have heq : {φ : GeneralTensor n | RankAtMost (generalCone n) 0 φ} = {0} := by
        ext φ; exact rankAtMost_zero_iff (generalCone n) φ
      rw [heq]; exact isClosed_singleton
    rw [BorderRankAtMost, hclosed.closure_eq] at hborder
    exact hnotrank hborder
  | succ r' =>
    apply hnotrank
    have h0 : (0 : GeneralTensor n) ∈ generalCone n :=
      ⟨fun _ _ => 0, by funext z; simp [generalProduct]⟩
    have hmem : ψ ∈ generalCone n := by
      refine ⟨fun j => match j with | ⟨0, _⟩ => fun i => ψ (fun k => match k with | ⟨0, _⟩ => i), ?_⟩
      funext z
      simp only [generalProduct, Fin.prod_univ_one]
      congr 1; funext k; fin_cases k; rfl
    exact rankAtMost_succ_of_mem h0 hmem r'

/-- Every vector in `S¹ ℂⁿ` lies in `bosonCone 1 n`, so no exceptional states exist. -/
public theorem oneBoson_no_exceptional (n r : ℕ) (ψ : BosonTensor 1 n) :
    ¬ ExceptionalAt (bosonCone 1 n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  cases r with
  | zero =>
    have hclosed : IsClosed {φ : BosonTensor 1 n | RankAtMost (bosonCone 1 n) 0 φ} := by
      have heq : {φ : BosonTensor 1 n | RankAtMost (bosonCone 1 n) 0 φ} = {0} := by
        ext φ; exact rankAtMost_zero_iff (bosonCone 1 n) φ
      rw [heq]; exact isClosed_singleton
    rw [BorderRankAtMost, hclosed.closure_eq] at hborder
    exact hnotrank hborder
  | succ r' =>
    apply hnotrank
    have h0 : (0 : BosonTensor 1 n) ∈ bosonCone 1 n := ⟨0, fun _ => 0, by simp⟩
    have hmem : ψ ∈ bosonCone 1 n := by
      refine ⟨1, fun i => ψ (fun _ => i), ?_⟩
      funext z; simp only [one_smul, bosonPower, Fin.prod_univ_one]
      congr 1; funext k; fin_cases k; rfl
    exact rankAtMost_succ_of_mem h0 hmem r'

/-- Every vector in `Λ¹ ℂⁿ` lies in `fermionCone 1 n`, so no exceptional states exist. -/
public theorem oneFermion_no_exceptional (n r : ℕ) (ψ : FermionTensor 1 n) :
    ¬ ExceptionalAt (fermionCone 1 n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  cases r with
  | zero =>
    have hclosed : IsClosed {φ : FermionTensor 1 n | RankAtMost (fermionCone 1 n) 0 φ} := by
      have heq : {φ : FermionTensor 1 n | RankAtMost (fermionCone 1 n) 0 φ} = {0} := by
        ext φ; exact rankAtMost_zero_iff (fermionCone 1 n) φ
      rw [heq]; exact isClosed_singleton
    rw [BorderRankAtMost, hclosed.closure_eq] at hborder
    exact hnotrank hborder
  | succ r' =>
    apply hnotrank
    have hmem : ψ ∈ fermionCone 1 n := by
      refine ⟨1, fun _ i => ψ (fun _ => i), ?_⟩
      funext z
      simp only [one_smul, wedgeProd, Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply]
      congr 1; funext k; fin_cases k; rfl
    exact rankAtMost_succ_of_mem (zero_mem_fermionCone 1 n) hmem r'

/-- `Λ⁰ ℂⁿ` is one-dimensional (spanned by the constant `1`), hence Borel-spherical and free of
exceptional states. -/
public theorem isSpherical_fermion_zero (n : ℕ) : IsSphericalFermion 0 n := by
  let ψ0 : FermionTensor 0 n := fun _ => 1
  have hψ0_alt : IsAlternatingTensor ψ0 := by
    intro σ z; have hσ : σ = 1 := Subsingleton.elim _ _; subst hσ; simp [ψ0]
  refine ⟨ψ0, hψ0_alt, fun h0 => one_ne_zero (congr_fun h0 Fin.elim0), ?_⟩
  rw [Metric.dense_iff]
  intro ⟨φ, _⟩ ε hε
  by_cases h0 : φ Fin.elim0 = 0
  · let φ' : FermionTensor 0 n := ((ε / 2 : ℝ) : ℂ) • ψ0
    have hφ'_alt : IsAlternatingTensor φ' := hψ0_alt.smul _
    refine ⟨⟨φ', hφ'_alt⟩, ?_, (((ε / 2 : ℝ) : ℂ)⁻¹), borelOne n,
      inv_ne_zero (by simp [ne_of_gt hε]), ?_⟩
    · change dist φ' φ < ε
      rw [dist_pi_lt_iff hε]
      intro z
      have hz : z = Fin.elim0 := Subsingleton.elim _ _
      subst hz
      simp only [φ', ψ0, Pi.smul_apply, smul_eq_mul, mul_one, h0, dist_zero_right,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    · rw [borelActFermion, show (borelOne n).val = 1 from rfl, tensorMap_one, smul_smul,
        inv_mul_cancel₀ (by simp [ne_of_gt hε]), one_smul]
  · refine ⟨⟨φ, by intro σ z; have hσ : σ = 1 := Subsingleton.elim _ _; subst hσ; simp⟩,
      by simp [hε], (φ Fin.elim0)⁻¹, borelOne n, inv_ne_zero h0, ?_⟩
    rw [borelActFermion, show (borelOne n).val = 1 from rfl, tensorMap_one]
    funext z
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    subst hz
    simp [ψ0, inv_mul_cancel₀ h0]

/-- Every tensor in `Λ⁰ ℂⁿ` lies in `fermionCone 0 n`, so no exceptional states exist. -/
private theorem zeroFermion_no_exceptional (n r : ℕ) (ψ : FermionTensor 0 n) :
    ¬ ExceptionalAt (fermionCone 0 n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  cases r with
  | zero =>
    have hclosed : IsClosed {φ : FermionTensor 0 n | RankAtMost (fermionCone 0 n) 0 φ} := by
      have heq : {φ : FermionTensor 0 n | RankAtMost (fermionCone 0 n) 0 φ} = {0} := by
        ext φ; exact rankAtMost_zero_iff (fermionCone 0 n) φ
      rw [heq]; exact isClosed_singleton
    rw [BorderRankAtMost, hclosed.closure_eq] at hborder
    exact hnotrank hborder
  | succ r' =>
    apply hnotrank
    have hmem : ψ ∈ fermionCone 0 n := by
      refine ⟨ψ Fin.elim0, Fin.elim0, ?_⟩
      funext z
      have hz : z = Fin.elim0 := Subsingleton.elim _ _
      subst hz
      simp [wedgeProd]
    exact rankAtMost_succ_of_mem (zero_mem_fermionCone 0 n) hmem r'

/-- Hodge duality transports absence of exceptional alternating states from `Λ^m ℂⁿ` to `Λ^L ℂⁿ`. -/
public theorem no_exceptional_fermion_of_compl {L m n : ℕ} (hLm : L + m = n)
    (hm : ∀ (r : ℕ) (φ : FermionTensor m n), IsAlternatingTensor φ →
      ¬ ExceptionalAt (fermionCone m n) r φ)
    (r : ℕ) {ψ : FermionTensor L n} (hψ : IsAlternatingTensor ψ) :
    ¬ ExceptionalAt (fermionCone L n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  apply hm r (hodgeStar hLm ψ) (hodgeStar_isAlternating hLm ψ)
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (hodgeStar hLm) := (hodgeStar hLm).continuous_of_finiteDimensional
    have hsub : hodgeStar hLm '' {φ | RankAtMost (fermionCone L n) r φ} ⊆
        {η | RankAtMost (fermionCone m n) r η} := by
      rintro _ ⟨φ, hφ, rfl⟩
      exact rankAtMost_map (hodgeStar hLm) (fun _ hx => hodgeStar_mem_fermionCone hLm hx) hφ
    have hmem := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hborder)
    exact closure_mono hsub hmem
  · intro hr
    apply hnotrank
    have hr' := rankAtMost_map (hodgeStar (by omega : m + L = n))
      (fun _ hx => hodgeStar_mem_fermionCone (by omega : m + L = n) hx) hr
    rw [hodgeStar_hodgeStar hLm (by omega : m + L = n) hψ] at hr'
    let s : ℂ := (blockSwapSign hLm (by omega : m + L = n) : ℂ)
    have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast Units.ne_zero _
    have hscale := rankAtMost_map (Y := fermionCone L n)
      (s⁻¹ • (LinearMap.id : FermionTensor L n →ₗ[ℂ] FermionTensor L n))
      (by rintro _ ⟨c, v, rfl⟩; exact ⟨s⁻¹ * c, v, by simp [smul_smul, mul_comm]⟩) hr'
    have hmul : (blockSwapSign hLm (by omega : m + L = n) : ℂ) * s⁻¹ = 1 := mul_inv_cancel₀ hs
    simpa [smul_smul, hmul] using hscale

/-- **Theorem 6.1 (Case i — Distinguishable particles):** for every `L ≥ 1` and local dimensions
`n_j ≥ 2`, the action of `GL(H₁) × ... × GL(H_L)` on `ℙ(H₁ ⊗ ... ⊗ H_L)` is spherical if and only
if there are no exceptional states with respect to the Segre variety (equivalently `L ≤ 2`). -/
public theorem theorem61_distinguishable {L : ℕ} (hL : 1 ≤ L) {n : Fin L → ℕ}
    (hn : ∀ j : Fin L, 2 ≤ n j) :
    IsSphericalDistinguishable n ↔
      ∀ (r : ℕ) (ψ : GeneralTensor n), ¬ ExceptionalAt (generalCone n) r ψ := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · refine ⟨fun _ => oneParty_no_exceptional n,
        fun _ => isSpherical_distinguishable_one (by have := hn 0; omega)⟩
    · obtain ⟨n0, n1, rfl⟩ : ∃ n0 n1, n = ![n0, n1] :=
        ⟨n 0, n 1, by funext j; fin_cases j <;> rfl⟩
      refine ⟨fun _ => twoParty_no_exceptional n0 n1,
        fun _ => isSpherical_distinguishable_two
          (by have := hn 0; dsimp at this; omega) (by have := hn 1; dsimp at this; omega)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
    refine ⟨fun h => absurd h (not_isSpherical_distinguishable hn),
      fun h => absurd (generalW_exceptionalAt_two hn) (h 2 (generalW hn))⟩

/-- **Theorem 6.1 (Case ii — Bosons):** for every `L ≥ 1` and single-particle dimension `n ≥ 2`,
the action of `GL_n(ℂ)` on `ℙ(S^L ℂⁿ)` is spherical if and only if there are no exceptional
bosonic states with respect to the Veronese variety (equivalently `L ≤ 2`). -/
public theorem theorem61_bosons {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) :
    IsSphericalBoson L n ↔
      ∀ (r : ℕ) (ψ : BosonTensor L n), IsSymmetricTensor ψ →
        ¬ ExceptionalAt (bosonCone L n) r ψ := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · refine ⟨fun _ r ψ _ => oneBoson_no_exceptional n r ψ, fun _ => isSpherical_boson_one (by omega)⟩
    · refine ⟨fun _ r ψ _ => twoBoson_no_exceptional n r ψ, fun _ => isSpherical_boson_two (by omega)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
    refine ⟨fun h => absurd h (not_isSpherical_boson hn),
      fun h => absurd (bosonW_exceptionalAt_two hn) (h 2 (bosonW hn) (bosonW_symmetric hn))⟩

/-- **Theorem 6.1 (Case iii — Fermions):** for every `1 ≤ L ≤ n`, the action of `GL_n(ℂ)` on
`ℙ(Λ^L ℂⁿ)` is spherical if and only if there are no exceptional fermionic states with respect to
the Plücker variety (equivalently `L ≤ 2 ∨ n - L ≤ 2`). -/
public theorem theorem61_fermions {L n : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    IsSphericalFermion L n ↔
      ∀ (r : ℕ) (ψ : FermionTensor L n), IsAlternatingTensor ψ →
        ¬ ExceptionalAt (fermionCone L n) r ψ := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · refine ⟨fun _ r ψ _ => oneFermion_no_exceptional n r ψ,
        fun _ => isSpherical_fermion_one (by omega)⟩
    · refine ⟨fun _ r ψ _ => twoFermion_no_exceptional n r ψ,
        fun _ => isSpherical_fermion_two (by omega)⟩
  · by_cases hcodim : n - L ≤ 2
    · have hm : n - L = 0 ∨ n - L = 1 ∨ n - L = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hEq : L + 0 = n := by omega
        refine ⟨fun _ r ψ hψ =>
          no_exceptional_fermion_of_compl hEq (fun r φ _ => zeroFermion_no_exceptional n r φ) r hψ,
          fun _ => (isSphericalFermion_iff_compl hEq).mpr (isSpherical_fermion_zero n)⟩
      · have hEq : L + 1 = n := by omega
        refine ⟨fun _ r ψ hψ =>
          no_exceptional_fermion_of_compl hEq (fun r φ _ => oneFermion_no_exceptional n r φ) r hψ,
          fun _ => (isSphericalFermion_iff_compl hEq).mpr (isSpherical_fermion_one (by omega))⟩
      · have hEq : L + 2 = n := by omega
        refine ⟨fun _ r ψ hψ =>
          no_exceptional_fermion_of_compl hEq (fun r φ _ => twoFermion_no_exceptional n r φ) r hψ,
          fun _ => (isSphericalFermion_iff_compl hEq).mpr (isSpherical_fermion_two (by omega))⟩
    · have hLge3 : 3 ≤ L := by omega
      obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
      have hn : 6 + k ≤ n := by omega
      refine ⟨fun h => absurd h (not_isSpherical_fermion hn),
        fun h => absurd (generalFermionW_exceptionalAt_two hn)
          (h 2 (generalFermionW hn) (generalFermionW_alternating hn))⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
