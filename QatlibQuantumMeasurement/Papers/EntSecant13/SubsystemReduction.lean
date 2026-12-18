module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projection
public import QatlibQuantumMeasurement.Papers.EntSecant13.FermionicW

@[expose] public section

/-!
# Full Lemma 7.3 subsystem rank reduction (`EntSecant13`)

Section 7.1.1 and Lemma 7.3 of Sawicki–Tsanov (arXiv:1302.4459v1) state that for any linear
subsystem in the three coherent-state configurations — distinguishable particles (Segre),
bosons (Veronese), and fermions (Plücker) — a state lying in the subsystem has the same secant
rank relative to the ambient coherent-state variety as relative to the subsystem coherent-state
variety.

We prove all three cases in full generality for arbitrary finite-dimensional complex subspaces
by constructing the functorial tensor-product map `tensorMap f` on ambient tensor coordinates
and applying it to linear projections onto the chosen subspaces. We also verify erratum `e004`:
Section 7.1.1 Case 3 (PDF p. 12) prints `dim U ≤ L` instead of `dim U ≥ L`; whenever `dim U < L`,
every decomposable `L`-form in `U` vanishes and the subsystem `Λ^L U` collapses to `{0}`.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix

/-- Expanding any vector in `ℂⁿ` in the computational basis `basisVectorN`. -/
private theorem eq_sum_basisVectorN {n : ℕ} (a : Fin n → ℂ) :
    a = ∑ q : Fin n, a q • basisVectorN q := by
  funext z
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single z]
  · simp [basisVectorN]
  · intro q _ hqz
    simp [basisVectorN, Ne.symm hqz]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- Functorial action of a family of local linear maps `f j : ℂ^(n j) →ₗ[ℂ] ℂ^(n j)` on ambient
tensors `GeneralTensor n`. -/
public def tensorMap {L : ℕ} {n : Fin L → ℕ}
    (f : ∀ j : Fin L, (Fin (n j) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ)) :
    GeneralTensor n →ₗ[ℂ] GeneralTensor n where
  toFun ψ z := ∑ y : (∀ j, Fin (n j)), (∏ j : Fin L, f j (basisVectorN (y j)) (z j)) * ψ y
  map_add' ψ φ := by
    funext z
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

/-- `tensorMap` acts factorwise on every completely decomposable tensor. -/
public theorem tensorMap_generalProduct {L : ℕ} {n : Fin L → ℕ}
    (f : ∀ j : Fin L, (Fin (n j) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ))
    (a : ∀ j : Fin L, Fin (n j) → ℂ) :
    tensorMap f (generalProduct a) = generalProduct (fun j => f j (a j)) := by
  funext z
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, generalProduct]
  have h1 :
      ∑ y : (∀ j, Fin (n j)), (∏ j : Fin L, f j (basisVectorN (y j)) (z j)) * (∏ j : Fin L, a j (y j)) =
      ∑ y : (∀ j, Fin (n j)), ∏ j : Fin L, a j (y j) * f j (basisVectorN (y j)) (z j) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [h1, ← Fintype.prod_sum (fun j q => a j q * f j (basisVectorN q) (z j))]
  apply Finset.prod_congr rfl
  intro j _
  have hlin : f j (a j) (z j) = ∑ q : Fin (n j), a j q * f j (basisVectorN q) (z j) := by
    conv_lhs => rw [eq_sum_basisVectorN (a j)]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact hlin.symm

/-- On equal-factor bosonic tensors, `tensorMap (fun _ => g)` maps `bosonPower a` to
`bosonPower (g a)`. -/
public theorem tensorMap_bosonPower {L n : ℕ}
    (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (a : Fin n → ℂ) :
    tensorMap (fun _ : Fin L => g) (bosonPower a) = bosonPower (g a) :=
  tensorMap_generalProduct (fun _ : Fin L => g) (fun _ : Fin L => a)

/-- On alternating fermionic tensors, `tensorMap (fun _ => g)` acts factorwise on Slater
determinants `wedgeProd v`. -/
public theorem tensorMap_wedgeProd {L n : ℕ}
    (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin L → Fin n → ℂ) :
    tensorMap (fun _ : Fin L => g) (wedgeProd v) = wedgeProd (fun j => g (v j)) := by
  funext z
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, wedgeProd]
  have hdet (y : Fin L → Fin n) :
      (Matrix.of fun i j => v j (y i)).det =
        ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin L, v (σ i) (y i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hdet_rhs :
      (Matrix.of fun i j => g (v j) (z i)).det =
        ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin L, g (v (σ i)) (z i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp_rw [hdet]
  rw [hdet_rhs]
  have hswap :
      ∑ y : Fin L → Fin n, (∏ i : Fin L, g (basisVectorN (y i)) (z i)) *
          ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin L, v (σ i) (y i) =
      ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) *
          ∑ y : Fin L → Fin n, ∏ i : Fin L, v (σ i) (y i) * g (basisVectorN (y i)) (z i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro y _
    have hp : (∏ i : Fin L, g (basisVectorN (y i)) (z i)) * (∏ i : Fin L, v (σ i) (y i)) =
        ∏ i : Fin L, v (σ i) (y i) * g (basisVectorN (y i)) (z i) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring
    calc
      (∏ i : Fin L, g (basisVectorN (y i)) (z i)) *
          ((Equiv.Perm.sign σ : ℂ) * ∏ i : Fin L, v (σ i) (y i))
        = (Equiv.Perm.sign σ : ℂ) *
            ((∏ i : Fin L, g (basisVectorN (y i)) (z i)) * ∏ i : Fin L, v (σ i) (y i)) := by ring
      _ = (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin L, v (σ i) (y i) * g (basisVectorN (y i)) (z i) := by rw [hp]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Fintype.prod_sum (fun i q => v (σ i) q * g (basisVectorN q) (z i))]
  apply Finset.prod_congr rfl
  intro i _
  have hlin : g (v (σ i)) (z i) = ∑ q : Fin n, v (σ i) q * g (basisVectorN q) (z i) := by
    conv_lhs => rw [eq_sum_basisVectorN (v (σ i))]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact hlin.symm

/-- Existence of a linear projection onto an arbitrary complex subspace `U ⊆ ℂⁿ`. -/
private theorem exists_linear_proj {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    ∃ π : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), (∀ u ∈ U, π u = u) ∧ (∀ v, π v ∈ U) := by
  obtain ⟨q, hq⟩ := U.exists_isCompl
  refine ⟨LinearMap.ofIsCompl hq U.subtype 0, ?_, ?_⟩
  · intro u hu
    exact LinearMap.ofIsCompl_apply_left hq ⟨u, hu⟩
  · intro v
    have hmem : v ∈ U ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, LinearMap.ofIsCompl_apply_left hq ⟨u, hu⟩,
      LinearMap.ofIsCompl_apply_right hq ⟨w, hw⟩]
    simpa using hu

/-!
### Case 1: Distinguishable particles (Segre subsystem rank reduction)
-/

/-- The Segre coherent-state cone restricted to a family of local subspaces `U j ⊆ ℂ^(n j)`. -/
public def segreSubspaceCone {L : ℕ} {n : Fin L → ℕ}
    (U : ∀ j : Fin L, Submodule ℂ (Fin (n j) → ℂ)) : Set (GeneralTensor n) :=
  {ψ | ∃ a, (∀ j, a j ∈ U j) ∧ ψ = generalProduct a}

/-- The tensor-product subsystem `U₁ ⊗ ... ⊗ U_L ⊆ H₁ ⊗ ... ⊗ H_L`. -/
public def segreSubspace {L : ℕ} {n : Fin L → ℕ}
    (U : ∀ j : Fin L, Submodule ℂ (Fin (n j) → ℂ)) : Submodule ℂ (GeneralTensor n) :=
  Submodule.span ℂ (segreSubspaceCone U)

/-- **Lemma 7.3 (Case 1 — Segre):** for any family of local subspaces `U j ⊆ ℂ^(n j)` and any
state `ψ ∈ U₁ ⊗ ... ⊗ U_L`, rank bounds relative to the ambient Segre variety coincide with
rank bounds relative to the subsystem Segre variety. -/
public theorem lemma73_segre {L : ℕ} {n : Fin L → ℕ}
    (U : ∀ j : Fin L, Submodule ℂ (Fin (n j) → ℂ))
    {ψ : GeneralTensor n} (hψ : ψ ∈ segreSubspace U) (r : ℕ) :
    RankAtMost (generalCone n) r ψ ↔ RankAtMost (segreSubspaceCone U) r ψ := by
  constructor
  · intro hr
    have hproj : ∀ j, ∃ π : (Fin (n j) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ),
        (∀ u ∈ U j, π u = u) ∧ (∀ v, π v ∈ U j) := fun j => exists_linear_proj (U j)
    choose π hπ_fix hπ_mem using hproj
    let P := tensorMap π
    have hPψ : P ψ = ψ := by
      refine Submodule.span_induction (p := fun x _ => P x = x) ?_ ?_ ?_ ?_ hψ
      · rintro _ ⟨a, ha, rfl⟩
        change tensorMap π (generalProduct a) = generalProduct a
        rw [tensorMap_generalProduct]
        congr 1
        funext j
        exact hπ_fix j (a j) (ha j)
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, hx]
    have hPcone : ∀ x ∈ generalCone n, P x ∈ segreSubspaceCone U := by
      rintro _ ⟨a, rfl⟩
      exact ⟨fun j => π j (a j), fun j => hπ_mem j (a j), tensorMap_generalProduct π a⟩
    rw [← hPψ]
    exact rankAtMost_map P hPcone hr
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i => let ⟨a, _, ha⟩ := hf i; ⟨a, ha⟩, hsum⟩

/-!
### Case 2: Bosons (Veronese subsystem rank reduction)
-/

/-- The Veronese coherent-state cone restricted to a single-particle subspace `U ⊆ ℂⁿ`. -/
public def veroneseSubspaceCone (L : ℕ) {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Set (BosonTensor L n) :=
  {ψ | ∃ (c : ℂ) (a : Fin n → ℂ), a ∈ U ∧ ψ = c • bosonPower a}

/-- The symmetric-power subsystem `S^L(U) ⊆ S^L(ℂⁿ)`. -/
public def veroneseSubspace (L : ℕ) {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (BosonTensor L n) :=
  Submodule.span ℂ (veroneseSubspaceCone L U)

/-- **Lemma 7.3 (Case 2 — Veronese):** for any single-particle subspace `U ⊆ ℂⁿ` and any bosonic
state `ψ ∈ S^L(U)`, rank bounds relative to the ambient Veronese variety coincide with rank
bounds relative to the subsystem Veronese variety. -/
public theorem lemma73_veronese {L n : ℕ} (U : Submodule ℂ (Fin n → ℂ))
    {ψ : BosonTensor L n} (hψ : ψ ∈ veroneseSubspace L U) (r : ℕ) :
    RankAtMost (bosonCone L n) r ψ ↔ RankAtMost (veroneseSubspaceCone L U) r ψ := by
  constructor
  · intro hr
    rcases exists_linear_proj U with ⟨π, hπ_fix, hπ_mem⟩
    let P := tensorMap (fun _ : Fin L => π)
    have hPψ : P ψ = ψ := by
      refine Submodule.span_induction (p := fun x _ => P x = x) ?_ ?_ ?_ ?_ hψ
      · rintro _ ⟨c, a, ha, rfl⟩
        change tensorMap (fun _ : Fin L => π) (c • bosonPower a) = c • bosonPower a
        rw [map_smul, tensorMap_bosonPower, hπ_fix a ha]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, hx]
    have hPcone : ∀ x ∈ bosonCone L n, P x ∈ veroneseSubspaceCone L U := by
      rintro _ ⟨c, a, rfl⟩
      refine ⟨c, π a, hπ_mem a, ?_⟩
      change tensorMap (fun _ : Fin L => π) (c • bosonPower a) = c • bosonPower (π a)
      rw [map_smul, tensorMap_bosonPower]
    rw [← hPψ]
    exact rankAtMost_map P hPcone hr
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i => let ⟨c, a, _, ha⟩ := hf i; ⟨c, a, ha⟩, hsum⟩

/-!
### Case 3: Fermions (Plücker subsystem rank reduction) and Erratum `e004`
-/

/-- The Plücker coherent-state cone restricted to a single-particle subspace `U ⊆ ℂⁿ`. -/
public def pluckerSubspaceCone (L : ℕ) {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Set (FermionTensor L n) :=
  {ψ | ∃ (c : ℂ) (v : Fin L → Fin n → ℂ), (∀ j, v j ∈ U) ∧ ψ = c • wedgeProd v}

/-- The exterior-power subsystem `Λ^L(U) ⊆ Λ^L(ℂⁿ)`. -/
public def pluckerSubspace (L : ℕ) {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (FermionTensor L n) :=
  Submodule.span ℂ (pluckerSubspaceCone L U)

/-- **Lemma 7.3 (Case 3 — Plücker):** for any single-particle subspace `U ⊆ ℂⁿ` and any fermionic
state `ψ ∈ Λ^L(U)`, rank bounds relative to the ambient Plücker variety coincide with rank bounds
relative to the subsystem Plücker variety. -/
public theorem lemma73_plucker {L n : ℕ} (U : Submodule ℂ (Fin n → ℂ))
    {ψ : FermionTensor L n} (hψ : ψ ∈ pluckerSubspace L U) (r : ℕ) :
    RankAtMost (fermionCone L n) r ψ ↔ RankAtMost (pluckerSubspaceCone L U) r ψ := by
  constructor
  · intro hr
    rcases exists_linear_proj U with ⟨π, hπ_fix, hπ_mem⟩
    let P := tensorMap (fun _ : Fin L => π)
    have hPψ : P ψ = ψ := by
      refine Submodule.span_induction (p := fun x _ => P x = x) ?_ ?_ ?_ ?_ hψ
      · rintro _ ⟨c, v, hv, rfl⟩
        change tensorMap (fun _ : Fin L => π) (c • wedgeProd v) = c • wedgeProd v
        rw [map_smul, tensorMap_wedgeProd]
        congr 2
        funext j
        exact hπ_fix (v j) (hv j)
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, hx]
    have hPcone : ∀ x ∈ fermionCone L n, P x ∈ pluckerSubspaceCone L U := by
      rintro _ ⟨c, v, rfl⟩
      refine ⟨c, fun j => π (v j), fun j => hπ_mem (v j), ?_⟩
      change tensorMap (fun _ : Fin L => π) (c • wedgeProd v) = c • wedgeProd (fun j => π (v j))
      rw [map_smul, tensorMap_wedgeProd]
    rw [← hPψ]
    exact rankAtMost_map P hPcone hr
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i => let ⟨c, v, _, hv⟩ := hf i; ⟨c, v, hv⟩, hsum⟩

/-- **Erratum `e004` evidence (Section 7.1.1 Case 3 printed `dim U ≤ L`):**
Whenever `dim U < L`, any `L` vectors in `U` are linearly dependent, so every Plücker generator
in `U` vanishes and the subsystem `Λ^L(U)` collapses to `{0}` (leaving no projective states).
The intended nontrivial hypothesis matching Theorem 7.2(iii)'s choices `dim U = L + 3` and
`dim Y = 6 > 3` is `dim U ≥ L`. -/
public theorem erratum_e004_pluckerSubspace_eq_bot_of_finrank_lt {L n : ℕ}
    (U : Submodule ℂ (Fin n → ℂ)) (hdim : Module.finrank ℂ U < L) :
    pluckerSubspace L U = ⊥ := by
  rw [pluckerSubspace, Submodule.span_eq_bot]
  rintro _ ⟨c, v, hv, rfl⟩
  have hdep : ¬ LinearIndependent ℂ (fun j : Fin L => (⟨v j, hv j⟩ : U)) := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨g, hsum, j0, hj0⟩
  have hw0 : wedgeProd v = 0 := by
    funext x
    unfold wedgeProd
    have hvec : (Matrix.of fun i j => v j (x i)) *ᵥ g = 0 := by
      ext i
      have hcoord := congr_fun (congrArg Subtype.val hsum) (x i)
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoord
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, fun hg => hj0 (congr_fun hg j0), hvec⟩
  rw [hw0, smul_zero]

end QatlibQuantumMeasurement.Papers.EntSecant13
