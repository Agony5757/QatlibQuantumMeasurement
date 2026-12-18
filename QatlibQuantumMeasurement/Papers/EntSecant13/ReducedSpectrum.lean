module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import QatlibQuantumMeasurement.Papers.EntSecant13.HodgeDuality

@[expose] public section

/-!
# One-particle reduced density matrices and Theorem 6.3 (`EntSecant13`)

Section 6 (Theorems 6.2 and 6.3, Sawicki–Tsanov, arXiv:1302.4459v1, PDF p. 10) establishes that
for the three coherent-state configurations — distinguishable particles, bosons, and fermions —
the existence of exceptional states is a physical state-type obstruction to deciding local-unitary
(LU) equivalence from the spectra of the one-particle reduced density matrices.

In this module we prove **both** Theorem 6.2 (direct reduced-spectrum criterion) and Theorem 6.3
(equivalence with absence of exceptional states) unconditionally across all three configurations:

1. **Local unitary equivalence & `SU(n)` equivalence**: defines `LUEquivGeneral`, `LUEquivBoson`,
   `LUEquivFermion` (up to nonzero projective scalar / phase) and proves projective `U(n)`-orbits
   coincide with projective `SU(n)`-orbits (`luEquiv_iff_specialUnitary`).
2. **One-particle reduced density matrices (`rdmGeneral`, `rdmBoson`, `rdmFermion`)**: Hermitian,
   scale-invariant, covariant under local unitaries `ρ_j(U · ψ) = U_j ρ_j(ψ) U_jᴴ`, equal across
   all parties for symmetric/alternating states, and linked via `SameHermitianSpectrum` to equal
   characteristic polynomials (`sameHermitianSpectrum_iff_charpoly`).
3. **Spherical cases (`L ≤ 2` and fermionic `n - L ≤ 2`)**: proves `ReducedSpectrumDeterminesLU`
   directly via unit-vector transitivity (`L = 1`), inner-product Gram isometry (`L = 2`
   distinguishable), Autonne–Takagi factorization (`L = 2` bosons), Youla normal form (`L = 2`
   fermions), and unitary Hodge duality `ρ(⋆ψ) = m⁻¹ (I - L ρ(ψ)ᵀ)` (fermionic `n - L ≤ 2`).
4. **Non-spherical cases (`L ≥ 3` and fermionic `L ≥ 3, n - L ≥ 3`)**: pairs each W-type
   exceptional state from `c003` with an explicit rank-2 GHZ-type state having the **identical**
   one-particle reduced density matrices yet strictly smaller secant rank, proving
   `¬ ReducedSpectrumDeterminesLU`.
5. **Theorem 6.2 & Theorem 6.3**: assembles `theorem62_*` and `theorem63_*` for all three families.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix ComplexOrder

/-!
### Local unitary group actions and equivalence with `SU(n)` on projective space
-/

/-- Product local unitary action on distinguishable-particle tensors `H₁ ⊗ ... ⊗ H_L`. -/
public def unitaryActGeneral {L : ℕ} {n : Fin L → ℕ}
    (U : ∀ j : Fin L, Matrix.unitaryGroup (Fin (n j)) ℂ) :
    GeneralTensor n →ₗ[ℂ] GeneralTensor n :=
  tensorMap (fun j => (U j).val.mulVecLin)

/-- Diagonal local unitary action on bosonic tensors `S^L(ℂⁿ)`. -/
public def unitaryActBoson (L n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    BosonTensor L n →ₗ[ℂ] BosonTensor L n :=
  tensorMap (fun _ : Fin L => U.val.mulVecLin)

/-- Diagonal local unitary action on fermionic tensors `Λ^L(ℂⁿ)`. -/
public def unitaryActFermion (L n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    FermionTensor L n →ₗ[ℂ] FermionTensor L n :=
  tensorMap (fun _ : Fin L => U.val.mulVecLin)

/-- Projective local-unitary equivalence for distinguishable particles: `[ψ₁]` and `[ψ₂]` lie in
the same `U(n₁) × ... × U(n_L)`-orbit in `ℙ(H_D)`. -/
public def LUEquivGeneral {L : ℕ} {n : Fin L → ℕ} (ψ₁ ψ₂ : GeneralTensor n) : Prop :=
  ∃ (c : ℂ) (U : ∀ j : Fin L, Matrix.unitaryGroup (Fin (n j)) ℂ),
    c ≠ 0 ∧ unitaryActGeneral U ψ₁ = c • ψ₂

/-- Projective local-unitary equivalence for bosons: `[ψ₁]` and `[ψ₂]` lie in the same
`U(n)`-orbit in `ℙ(S^L ℂⁿ)`. -/
public def LUEquivBoson {L n : ℕ} (ψ₁ ψ₂ : BosonTensor L n) : Prop :=
  ∃ (c : ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ),
    c ≠ 0 ∧ unitaryActBoson L n U ψ₁ = c • ψ₂

/-- Projective local-unitary equivalence for fermions: `[ψ₁]` and `[ψ₂]` lie in the same
`U(n)`-orbit in `ℙ(Λ^L ℂⁿ)`. -/
public def LUEquivFermion {L n : ℕ} (ψ₁ ψ₂ : FermionTensor L n) : Prop :=
  ∃ (c : ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ),
    c ≠ 0 ∧ unitaryActFermion L n U ψ₁ = c • ψ₂

/-- Every unitary matrix `U ∈ U(n)` (`n ≥ 1`) factors as `ζ • V` with `‖ζ‖ = 1` and
`V ∈ SU(n)` (`V ∈ U(n) ∧ V.det = 1`). -/
public theorem exists_specialUnitary_smul {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (ζ : ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ),
      ζ ≠ 0 ∧ V.val.det = 1 ∧ U.val = ζ • V.val := by
  have hdet_norm : ‖U.val.det‖ = 1 := by
    have hmul : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
    have hns : Complex.normSq U.val.det = 1 := by
      have hre := congrArg Complex.re hdet
      simpa [Complex.mul_conj] using hre
    rw [Complex.norm_def, hns, Real.sqrt_one]
  obtain ⟨ζ, hζn⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det (by omega : 0 < n)
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζn, hdet_norm]
    have hnonneg : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖ζ‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnonneg (by omega)
      simp [hpow] at this
    · have : 1 ^ n < ‖ζ‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      simp [hpow] at this
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hζ_star : star ζ * ζ = 1 := by
    have hns : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hns]; simp
  let Vmat : Matrix (Fin n) (Fin n) ℂ := ζ⁻¹ • U.val
  have hVunit : Vmat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hinv_star : ζ⁻¹ * star ζ⁻¹ = 1 := by
      have h1 : star ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left hζ_star
      rw [← h1, star_star]; exact hζ_star
    calc
      Vmat * Vmatᴴ = (ζ⁻¹ • U.val) * (star ζ⁻¹ • U.valᴴ) := by
        simp [Vmat, Matrix.conjTranspose_smul]
      _ = (ζ⁻¹ * star ζ⁻¹) • (U.val * U.valᴴ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hinv_star, hU, one_smul]
  refine ⟨ζ, ⟨Vmat, hVunit⟩, hζ0, ?_, ?_⟩
  · simp only [Vmat, Matrix.det_smul, Fintype.card_fin, inv_pow, hζn]
    exact inv_mul_cancel₀ (by rw [← hζn]; exact pow_ne_zero n hζ0)
  · simp [Vmat, smul_smul, mul_inv_cancel₀ hζ0]

/-- Projective `U(n)`-equivalence coincides with projective `SU(n)`-equivalence for bosons and
fermions (`n ≥ 1`). -/
public theorem luEquivBoson_iff_specialUnitary {L n : ℕ} (hn : 1 ≤ n) (ψ₁ ψ₂ : BosonTensor L n) :
    LUEquivBoson ψ₁ ψ₂ ↔
      ∃ (c : ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ),
        c ≠ 0 ∧ V.val.det = 1 ∧ unitaryActBoson L n V ψ₁ = c • ψ₂ := by
  constructor
  · rintro ⟨c, U, hc, hact⟩
    obtain ⟨ζ, V, hζ0, hVdet, hUV⟩ := exists_specialUnitary_smul hn U
    refine ⟨c * (ζ ^ L)⁻¹, V, mul_ne_zero hc (inv_ne_zero (pow_ne_zero L hζ0)), hVdet, ?_⟩
    have hscale : unitaryActBoson L n U ψ₁ = (ζ ^ L) • unitaryActBoson L n V ψ₁ := by
      funext z
      simp only [unitaryActBoson, Pi.smul_apply, smul_eq_mul]
      rw [tensorMap_mulVecLin_apply, tensorMap_mulVecLin_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      have hprod : (∏ j : Fin L, U.val (z j) (y j)) = ζ ^ L * ∏ j : Fin L, V.val (z j) (y j) := by
        have hfac : ∀ j : Fin L, U.val (z j) (y j) = ζ * V.val (z j) (y j) := fun j => by
          rw [hUV]; rfl
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, mul_assoc]
    rw [hscale] at hact
    have h1 := congrArg ((ζ ^ L)⁻¹ • ·) hact
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero L hζ0), one_smul, smul_smul] at h1
    simpa [mul_comm] using h1
  · rintro ⟨c, V, hc, _, hact⟩
    exact ⟨c, V, hc, hact⟩

/-!
### Euclidean norm and one-particle reduced density matrices
-/

/-- Squared Euclidean norm `‖ψ‖² = ∑_x |ψ(x)|²` of a finite-dimensional multipartite tensor. -/
public def tensorNormSq {L : ℕ} {n : Fin L → ℕ} (ψ : GeneralTensor n) : ℝ :=
  ∑ x : (∀ j : Fin L, Fin (n j)), Complex.normSq (ψ x)

/-- `tensorNormSq ψ = 0 ↔ ψ = 0`. -/
public theorem tensorNormSq_eq_zero_iff {L : ℕ} {n : Fin L → ℕ} (ψ : GeneralTensor n) :
    tensorNormSq ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h0
    funext x
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (∀ j : Fin L, Fin (n j))),
        0 ≤ Complex.normSq (ψ y) := fun y _ => Complex.normSq_nonneg _
    have hx := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 x (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp hx
  · intro h0; subst h0; simp [tensorNormSq]

/-- `tensorNormSq ψ > 0 ↔ ψ ≠ 0`. -/
public theorem tensorNormSq_pos_iff {L : ℕ} {n : Fin L → ℕ} (ψ : GeneralTensor n) :
    0 < tensorNormSq ψ ↔ ψ ≠ 0 := by
  have hge : 0 ≤ tensorNormSq ψ := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  constructor
  · intro hpos h0; rw [(tensorNormSq_eq_zero_iff ψ).mpr h0] at hpos; exact lt_irrefl 0 hpos
  · intro hne
    exact lt_of_le_of_ne hge (fun h => hne ((tensorNormSq_eq_zero_iff ψ).mp h.symm))

/-- Unnormalized one-particle reduced density matrix at party `j` of a multipartite tensor `ψ`:
`(unnormRDM j ψ)_{a,b} = ∑_{x : x j = a} ψ(x) * conj(ψ(update x j b))`. -/
public def unnormRDM {L : ℕ} {n : Fin L → ℕ} (j : Fin L) (ψ : GeneralTensor n) :
    Matrix (Fin (n j)) (Fin (n j)) ℂ :=
  Matrix.of fun a b =>
    ∑ x : (∀ k : Fin L, Fin (n k)),
      if x j = a then ψ x * star (ψ (Function.update x j b)) else 0

/-- Normalized one-particle reduced density matrix `ρ_j([ψ]) = ‖ψ‖⁻² · unnormRDM j ψ`. -/
public noncomputable def rdmGeneral {L : ℕ} {n : Fin L → ℕ} (j : Fin L) (ψ : GeneralTensor n) :
    Matrix (Fin (n j)) (Fin (n j)) ℂ :=
  ((tensorNormSq ψ : ℂ)⁻¹) • unnormRDM j ψ

/-- Single-particle reduced density matrix `ρ₁([ψ])` for a bosonic state (`L ≥ 1`). -/
public noncomputable def rdmBoson {L n : ℕ} (hL : 1 ≤ L) (ψ : BosonTensor L n) :
    Matrix (Fin n) (Fin n) ℂ :=
  rdmGeneral (n := fun _ : Fin L => n) ⟨0, hL⟩ ψ

/-- Single-particle reduced density matrix `ρ₁([ψ])` for a fermionic state (`L ≥ 1`). -/
public noncomputable def rdmFermion {L n : ℕ} (hL : 1 ≤ L) (ψ : FermionTensor L n) :
    Matrix (Fin n) (Fin n) ℂ :=
  rdmGeneral (n := fun _ : Fin L => n) ⟨0, hL⟩ ψ

/-- `unnormRDM j ψ` is Hermitian for every tensor `ψ`. -/
public theorem unnormRDM_isHermitian {L : ℕ} {n : Fin L → ℕ} (j : Fin L) (ψ : GeneralTensor n) :
    (unnormRDM j ψ).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, unnormRDM, Matrix.of_apply, star_sum]
  let f : (∀ k : Fin L, Fin (n k)) → (∀ k : Fin L, Fin (n k)) := fun x => Function.update x j a
  have h1 : ∑ x : (∀ k, Fin (n k)),
      star (if x j = b then ψ x * star (ψ (Function.update x j a)) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : ∀ k, Fin (n k) => x j = b),
        ψ (Function.update x j a) * star (ψ x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> simp [mul_comm]
  have h2 : ∑ x : (∀ k, Fin (n k)),
      (if x j = a then ψ x * star (ψ (Function.update x j b)) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : ∀ k, Fin (n k) => x j = a),
        ψ x * star (ψ (Function.update x j b)) := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun x _ => Function.update x j a) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hb1 : x₁ j = b := (Finset.mem_filter.mp hx₁).2
    have hb2 : x₂ j = b := (Finset.mem_filter.mp hx₂).2
    funext k
    by_cases hk : k = j
    · subst hk; rw [hb1, hb2]
    · have := congr_fun heq k
      simpa [Function.update_of_ne hk] using this
  · intro y hy
    have ha : y j = a := (Finset.mem_filter.mp hy).2
    refine ⟨Function.update y j b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    funext k
    by_cases hk : k = j
    · subst hk; simp [ha]
    · simp [Function.update_of_ne hk]
  · intro x hx
    have hb : x j = b := (Finset.mem_filter.mp hx).2
    have hupd : Function.update (Function.update x j a) j b = x := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hb]
      · simp [Function.update_of_ne hk]
    rw [hupd]

/-- `rdmGeneral j ψ` is Hermitian for every tensor `ψ`. -/
public theorem rdmGeneral_isHermitian {L : ℕ} {n : Fin L → ℕ} (j : Fin L) (ψ : GeneralTensor n) :
    (rdmGeneral j ψ).IsHermitian := by
  ext a b
  have hU := congr_fun (congr_fun (unnormRDM_isHermitian j ψ).eq a) b
  simp only [rdmGeneral, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hU
  rw [hU]

/-- Trace of `unnormRDM j ψ` equals `tensorNormSq ψ`. -/
public theorem trace_unnormRDM {L : ℕ} {n : Fin L → ℕ} (j : Fin L) (ψ : GeneralTensor n) :
    (unnormRDM j ψ).trace = (tensorNormSq ψ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, unnormRDM, Matrix.of_apply, tensorNormSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x j)]
  · simp only [↓reduceIte, Function.update_eq_self]
    rw [Complex.star_def, Complex.mul_conj]
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `rdmGeneral` is invariant under nonzero scalar multiplication (`c ≠ 0`). -/
public theorem rdmGeneral_smul {L : ℕ} {n : Fin L → ℕ} (j : Fin L) {c : ℂ} (hc : c ≠ 0)
    (ψ : GeneralTensor n) :
    rdmGeneral j (c • ψ) = rdmGeneral j ψ := by
  have hnorm : tensorNormSq (c • ψ) = Complex.normSq c * tensorNormSq ψ := by
    simp only [tensorNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  have hun : unnormRDM j (c • ψ) = (Complex.normSq c : ℂ) • unnormRDM j ψ := by
    ext a b
    simp only [unnormRDM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    split_ifs
    · rw [star_mul', Complex.star_def]
      calc
        c * ψ x * (starRingEnd ℂ c * starRingEnd ℂ (ψ (Function.update x j b)))
          = (c * starRingEnd ℂ c) * (ψ x * starRingEnd ℂ (ψ (Function.update x j b))) := by ring
        _ = (Complex.normSq c : ℂ) * (ψ x * starRingEnd ℂ (ψ (Function.update x j b))) := by
            rw [Complex.mul_conj]
    · ring
  have hcns : (Complex.normSq c : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, Complex.normSq_eq_zero]; exact hc
  simp only [rdmGeneral, hnorm, hun, Complex.ofReal_mul, mul_inv, smul_smul]
  congr 1
  field_simp [hcns]

/-- Local unitary covariance of `unnormRDM`:
`unnormRDM j (unitaryActGeneral U ψ) = (U j) * unnormRDM j ψ * (U j)ᴴ`. -/
public theorem unnormRDM_unitaryAct {L : ℕ} {n : Fin L → ℕ} (j : Fin L)
    (U : ∀ k : Fin L, Matrix.unitaryGroup (Fin (n k)) ℂ) (ψ : GeneralTensor n) :
    unnormRDM j (unitaryActGeneral U ψ) = (U j).val * unnormRDM j ψ * (U j).valᴴ := by
  ext a b
  -- Split indices into coordinate j and complement {k // k ≠ j}
  let e : (Fin (n j) × (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1))) ≃ (∀ k : Fin L, Fin (n k)) :=
    { toFun := fun ⟨v, rest⟩ k => if h : k = j then h ▸ v else rest ⟨k, h⟩
      invFun := fun x => (x j, fun k => x k.1)
      left_inv := fun ⟨v, rest⟩ => by
        ext
        · simp
        · rename_i k; simp [k.2]
      right_inv := fun x => by
        funext k
        by_cases h : k = j
        · subst h; simp
        · simp [h] }
  have hact (v : Fin (n j)) (rest : ∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)) :
      unitaryActGeneral U ψ (e (v, rest)) =
        ∑ v' : Fin (n j), ∑ rest' : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
          (U j).val v v' * (∏ k : {k : Fin L // k ≠ j}, (U k.1).val (rest k) (rest' k)) *
            ψ (e (v', rest')) := by
    rw [unitaryActGeneral, tensorMap_mulVecLin_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro v' _
    apply Finset.sum_congr rfl; intro rest' _
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩) ?_
      intro k hk
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [e, hne]
  have hlhs : unnormRDM j (unitaryActGeneral U ψ) a b =
      ∑ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        unitaryActGeneral U ψ (e (a, rest)) * star (unitaryActGeneral U ψ (e (b, rest))) := by
    simp only [unnormRDM, Matrix.of_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro rest _
      have hej : e (a, rest) j = a := by simp [e]
      have hupd : Function.update (e (a, rest)) j b = e (b, rest) := by
        funext k
        by_cases h : k = j
        · subst h; simp [e]
        · simp [e, h]
      simp [hej, hupd]
    · intro v _ hva
      apply Finset.sum_eq_zero; intro rest _
      have hej : e (v, rest) j = v := by simp [e]
      simp [hej, hva]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hlhs]
  simp_rw [hact]
  have hortho (r₁ r₂ : ∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)) :
      ∑ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        (∏ k : {k : Fin L // k ≠ j}, (U k.1).val (rest k) (r₁ k)) *
          star (∏ k : {k : Fin L // k ≠ j}, (U k.1).val (rest k) (r₂ k)) =
      if r₁ = r₂ then 1 else 0 := by
    have hrew : ∀ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        (∏ k : {k : Fin L // k ≠ j}, (U k.1).val (rest k) (r₁ k)) *
          star (∏ k : {k : Fin L // k ≠ j}, (U k.1).val (rest k) (r₂ k)) =
        ∏ k : {k : Fin L // k ≠ j}, star ((U k.1).val (rest k) (r₂ k)) * (U k.1).val (rest k) (r₁ k) := by
      intro rest
      rw [star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro k _; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun k q => star ((U k.1).val q (r₂ k)) * (U k.1).val q (r₁ k))]
    have hfac (k : {k : Fin L // k ≠ j}) :
        ∑ q : Fin (n k.1), star ((U k.1).val q (r₂ k)) * (U k.1).val q (r₁ k) =
          if r₂ k = r₁ k then 1 else 0 := by
      have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp (U k.1).2) (r₂ k)) (r₁ k)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    simp_rw [hfac]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp
    · rw [ite_eq_right hrr]
      have hex : ∃ k : {k : Fin L // k ≠ j}, r₂ k ≠ r₁ k := by
        by_contra hall; push Not at hall
        exact hrr (funext fun k => (hall k).symm)
      rcases hex with ⟨k0, hk0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
  -- Expand and collapse the orthogonal sum over `rest`
  have hexpand : ∑ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
      (∑ v₁ : Fin (n j), ∑ r₁ : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        (U j).val a v₁ * (∏ k, (U k.1).val (rest k) (r₁ k)) * ψ (e (v₁, r₁))) *
      star (∑ v₂ : Fin (n j), ∑ r₂ : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        (U j).val b v₂ * (∏ k, (U k.1).val (rest k) (r₂ k)) * ψ (e (v₂, r₂))) =
      ∑ v₁ : Fin (n j), ∑ v₂ : Fin (n j),
        (U j).val a v₁ * star ((U j).val b v₂) *
          ∑ r₁ : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
            ψ (e (v₁, r₁)) * star (ψ (e (v₂, r₁))) := by
    have hstep1 : ∀ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        (∑ v₁, ∑ r₁, (U j).val a v₁ * (∏ k, (U k.1).val (rest k) (r₁ k)) * ψ (e (v₁, r₁))) *
        star (∑ v₂, ∑ r₂, (U j).val b v₂ * (∏ k, (U k.1).val (rest k) (r₂ k)) * ψ (e (v₂, r₂))) =
        ∑ v₁, ∑ v₂, ∑ r₁, ∑ r₂,
          ((U j).val a v₁ * star ((U j).val b v₂) * (ψ (e (v₁, r₁)) * star (ψ (e (v₂, r₂))))) *
            ((∏ k, (U k.1).val (rest k) (r₁ k)) * star (∏ k, (U k.1).val (rest k) (r₂ k))) := by
      intro rest
      simp_rw [star_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v₁ _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v₂ _
      apply Finset.sum_congr rfl; intro r₁ _
      apply Finset.sum_congr rfl; intro r₂ _
      simp only [star_mul']
      ring
    simp_rw [hstep1]
    -- Push `∑ rest` inside the 4 sums
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v₂ _
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.sum_comm]
    have hinner : ∑ r₂ : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        ∑ rest : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
          ((U j).val a v₁ * star ((U j).val b v₂) * (ψ (e (v₁, r₁)) * star (ψ (e (v₂, r₂))))) *
            ((∏ k, (U k.1).val (rest k) (r₁ k)) * star (∏ k, (U k.1).val (rest k) (r₂ k))) =
        (U j).val a v₁ * star ((U j).val b v₂) * (ψ (e (v₁, r₁)) * star (ψ (e (v₂, r₁)))) := by
      simp_rw [← Finset.mul_sum, hortho]
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r₂ _ hr2; simp [Ne.symm hr2]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    exact hinner
  rw [hexpand]
  -- Match RHS ((U j) * unnormRDM j ψ * (U j)ᴴ) a b
  have hrdm (v₁ v₂ : Fin (n j)) :
      unnormRDM j ψ v₁ v₂ = ∑ r₁ : (∀ k : {k : Fin L // k ≠ j}, Fin (n k.1)),
        ψ (e (v₁, r₁)) * star (ψ (e (v₂, r₁))) := by
    simp only [unnormRDM, Matrix.of_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single v₁]
    · apply Finset.sum_congr rfl; intro rest _
      have hej : e (v₁, rest) j = v₁ := by simp [e]
      have hupd : Function.update (e (v₁, rest)) j v₂ = e (v₂, rest) := by
        funext k
        by_cases h : k = j
        · subst h; simp [e]
        · simp [e, h]
      simp [hej, hupd]
    · intro v _ hv; apply Finset.sum_eq_zero; intro rest _; simp [e, hv]
    · intro h; exact absurd (Finset.mem_univ v₁) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v₁ _
  apply Finset.sum_congr rfl; intro v₂ _
  rw [hrdm v₁ v₂]
  ring

/-- Local unitary transformations preserve the Euclidean norm `tensorNormSq`. -/
public theorem tensorNormSq_unitaryAct {L : ℕ} (hL : 1 ≤ L) {n : Fin L → ℕ}
    (U : ∀ k : Fin L, Matrix.unitaryGroup (Fin (n k)) ℂ) (ψ : GeneralTensor n) :
    tensorNormSq (unitaryActGeneral U ψ) = tensorNormSq ψ := by
  let j0 : Fin L := ⟨0, hL⟩
  have htr : (unnormRDM j0 (unitaryActGeneral U ψ)).trace = (unnormRDM j0 ψ).trace := by
    have hu : (U j0).valᴴ * (U j0).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (U j0).2
    rw [unnormRDM_unitaryAct, Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  rw [trace_unnormRDM, trace_unnormRDM] at htr
  exact Complex.ofReal_injective htr

/-- Normalized one-particle reduced density matrix is unitarily covariant under local unitaries:
`rdmGeneral j (unitaryActGeneral U ψ) = (U j) * rdmGeneral j ψ * (U j)ᴴ`. -/
public theorem rdmGeneral_unitaryAct {L : ℕ} {n : Fin L → ℕ} (j : Fin L)
    (U : ∀ k : Fin L, Matrix.unitaryGroup (Fin (n k)) ℂ) (ψ : GeneralTensor n) :
    rdmGeneral j (unitaryActGeneral U ψ) = (U j).val * rdmGeneral j ψ * (U j).valᴴ := by
  have hL : 1 ≤ L := by have := j.isLt; omega
  simp only [rdmGeneral, tensorNormSq_unitaryAct hL, unnormRDM_unitaryAct, Matrix.smul_mul,
    Matrix.mul_smul]

/-- Two Hermitian matrices have the same spectrum iff they are unitarily conjugate. -/
public def SameHermitianSpectrum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin n) ℂ, U.val * A * U.valᴴ = B

/-- For Hermitian matrices, `SameHermitianSpectrum` is equivalent to having the same
characteristic polynomial (and the same sorted eigenvalues). -/
public theorem sameHermitianSpectrum_iff_charpoly {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SameHermitianSpectrum A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨U, rfl⟩
    have hmul : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  · intro hchar
    have heig : hA.eigenvalues = hB.eigenvalues := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr hchar
    let U : Matrix.unitaryGroup (Fin n) ℂ := hB.eigenvectorUnitary * star hA.eigenvectorUnitary
    refine ⟨U, ?_⟩
    have hA_spec := hA.spectral_theorem
    have hB_spec := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hA_spec hB_spec
    have hA_u : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    have hA_u' : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    have hUval : U.val = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
    have hUconj : U.valᴴ = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [hUval, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hA_spec' : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := hA_spec
    have hB_spec' : B = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := hB_spec
    rw [hUconj, hUval]
    calc
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
          ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ)
        = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
              (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          rw [← hA_spec']
      _ = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
            ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
            (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          rw [heig]; simp only [Matrix.mul_assoc]
      _ = (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
            (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          rw [hA_u, Matrix.mul_one, Matrix.mul_one]
      _ = B := hB_spec'.symm

/-- Reduced-spectrum criterion for distinguishable particles (Theorem 6.2/6.3):
two nonzero states are LU-equivalent iff all their one-particle reduced density matrices have the
same spectra. -/
public def ReducedSpectrumDeterminesLUGeneral {L : ℕ} (n : Fin L → ℕ) : Prop :=
  ∀ ψ₁ ψ₂ : GeneralTensor n, ψ₁ ≠ 0 → ψ₂ ≠ 0 →
    ((∀ j : Fin L, SameHermitianSpectrum (rdmGeneral j ψ₁) (rdmGeneral j ψ₂)) ↔
      LUEquivGeneral ψ₁ ψ₂)

/-- Reduced-spectrum criterion for bosons (`L ≥ 1`). -/
public def ReducedSpectrumDeterminesLUBoson {L n : ℕ} (hL : 1 ≤ L) : Prop :=
  ∀ ψ₁ ψ₂ : BosonTensor L n, IsSymmetricTensor ψ₁ → IsSymmetricTensor ψ₂ →
    ψ₁ ≠ 0 → ψ₂ ≠ 0 →
    (SameHermitianSpectrum (rdmBoson hL ψ₁) (rdmBoson hL ψ₂) ↔ LUEquivBoson ψ₁ ψ₂)

/-- Reduced-spectrum criterion for fermions (`L ≥ 1`). -/
public def ReducedSpectrumDeterminesLUFermion {L n : ℕ} (hL : 1 ≤ L) : Prop :=
  ∀ ψ₁ ψ₂ : FermionTensor L n, IsAlternatingTensor ψ₁ → IsAlternatingTensor ψ₂ →
    ψ₁ ≠ 0 → ψ₂ ≠ 0 →
    (SameHermitianSpectrum (rdmFermion hL ψ₁) (rdmFermion hL ψ₂) ↔ LUEquivFermion ψ₁ ψ₂)

/-- Forward necessity: LU-equivalent distinguishable states always have unitarily conjugate
one-particle reduced density matrices. -/
private theorem sameSpectrum_of_luEquivGeneral {L : ℕ} {n : Fin L → ℕ}
    {ψ₁ ψ₂ : GeneralTensor n} (hLU : LUEquivGeneral ψ₁ ψ₂) (j : Fin L) :
    SameHermitianSpectrum (rdmGeneral j ψ₁) (rdmGeneral j ψ₂) := by
  rcases hLU with ⟨c, U, hc, hact⟩
  refine ⟨U j, ?_⟩
  rw [← rdmGeneral_unitaryAct j U ψ₁, hact, rdmGeneral_smul j hc]

/-!
### Unitary matrix helpers: extending unit vectors, Gram isometry, Autonne–Takagi, and Youla
-/

/-- Building a unitary matrix whose columns form an orthonormal family in `EuclideanSpace ℂ (Fin n)`. -/
private noncomputable def unitaryOfOrthonormal {n : ℕ}
    (cols : Fin n → EuclideanSpace ℂ (Fin n)) (h : Orthonormal ℂ cols) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j => cols j i, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    change ((Matrix.of fun i j => cols j i)ᴴ * (Matrix.of fun i j => cols j i)) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin n, star (cols i k) * cols j k = @inner ℂ _ _ (cols i) (cols j) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp h i j]⟩

/-- Every unit vector `u` in `ℂⁿ` (`n = m + 1`) is the first column of some unitary matrix
`U ∈ U(m + 1)`. -/
private theorem exists_unitary_first_col {m : ℕ} (u : Fin (m + 1) → ℂ)
    (hu : ∑ i : Fin (m + 1), Complex.normSq (u i) = 1) :
    ∃ U : Matrix.unitaryGroup (Fin (m + 1)) ℂ, ∀ i : Fin (m + 1), U.val i 0 = u i := by
  let uE : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 u
  have hu_norm : ‖uE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin (m + 1), ‖uE i‖ ^ 2 = 1 := by
      simpa [uE, Complex.normSq_eq_norm_sq] using hu
    rw [hsq, Real.sqrt_one]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1))) := Submodule.span ℂ {uE}
  have hSdim : Module.finrank ℂ S = 1 :=
    finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
  have hOdim : Module.finrank ℂ Sᗮ = m := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [hSdim, finrank_euclideanSpace_fin] at hadd
    omega
  let bO : OrthonormalBasis (Fin m) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hOdim)
  let cols : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) :=
    Fin.cases uE (fun j => (bO j).1)
  have hortho : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [cols, inner_self_eq_norm_sq_to_K, hu_norm]
    · have hmem : (bO j').1 ∈ Sᗮ := (bO j').2
      have h0 := hmem uE (Submodule.subset_span (Set.mem_singleton uE))
      simp [cols, h0, (Fin.succ_ne_zero j').symm]
    · have hmem : (bO i').1 ∈ Sᗮ := (bO i').2
      have h0 := hmem uE (Submodule.subset_span (Set.mem_singleton uE))
      simp [cols, inner_eq_zero_symm.mp h0]
    · have hinner : @inner ℂ _ _ (bO i').1 (bO j').1 = @inner ℂ _ _ (bO i') (bO j') := rfl
      simp only [cols, Fin.cases_succ, hinner, orthonormal_iff_ite.mp bO.orthonormal i' j',
        Fin.succ_inj]
  refine ⟨unitaryOfOrthonormal cols hortho, fun i => rfl⟩

/-- **Gram-matrix unitary equivalence:** if two `m × n` complex matrices `M₁, M₂` satisfy
`M₁ * M₁ᴴ = M₂ * M₂ᴴ`, then there exists `V ∈ U(n)` such that `M₁ * Vᵀ = M₂`. -/
private theorem exists_unitary_mul_transpose_of_gram_eq {m n : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin n) ℂ) (hgram : M₁ * M₁ᴴ = M₂ * M₂ᴴ) :
    ∃ V : Matrix.unitaryGroup (Fin n) ℂ, M₁ * V.valᵀ = M₂ := by
  -- Work with row vectors r₁ i = M₁ i, r₂ i = M₂ i in EuclideanSpace ℂ (Fin n)
  let r₁ : Fin m → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (fun j => M₁ i j)
  let r₂ : Fin m → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (fun j => M₂ i j)
  have hinner_eq (i j : Fin m) : @inner ℂ _ _ (r₁ j) (r₁ i) = @inner ℂ _ _ (r₂ j) (r₂ i) := by
    have hij := congr_fun (congr_fun hgram i) j
    simpa [r₁, r₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hij
  have hnorm_sum (g : Fin m → ℂ) :
      ‖∑ i : Fin m, g i • r₁ i‖ ^ 2 = ‖∑ i : Fin m, g i • r₂ i‖ ^ 2 := by
    have hnorm (r : Fin m → EuclideanSpace ℂ (Fin n)) :
        ((‖∑ i : Fin m, g i • r i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin m, ∑ j : Fin m, star (g i) * g j * @inner ℂ _ _ (r i) (r j) := by
      have hself : ((‖∑ i : Fin m, g i • r i‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ _ _ (∑ i : Fin m, g i • r i) (∑ i : Fin m, g i • r i) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      rw [hself]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    apply Complex.ofReal_injective
    rw [hnorm r₁, hnorm r₂]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hinner_eq j i]
  let S₁ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range r₁)
  let S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range r₂)
  let b₁ := stdOrthonormalBasis ℂ S₁
  let k := Module.finrank ℂ S₁
  -- Express each basis vector b₁ t as a linear combination of r₁
  have hrepr (t : Fin k) : ∃ g : Fin m → ℂ, ∑ i : Fin m, g i • r₁ i = (b₁ t).1 := by
    have hmem : (b₁ t).1 ∈ Submodule.span ℂ (Set.range r₁) := (b₁ t).2
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  choose g hg using hrepr
  let img : Fin k → EuclideanSpace ℂ (Fin n) := fun t => ∑ i : Fin m, g t i • r₂ i
  have hinner_comb (c₁ c₂ : Fin m → ℂ) :
      @inner ℂ _ _ (∑ i, c₁ i • r₁ i) (∑ j, c₂ j • r₁ j) =
      @inner ℂ _ _ (∑ i, c₁ i • r₂ i) (∑ j, c₂ j • r₂ j) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [hinner_eq i j]
  have himg_mem (t : Fin k) : img t ∈ S₂ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have himg_ortho : Orthonormal ℂ (fun t : Fin k => (⟨img t, himg_mem t⟩ : S₂)) := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    change @inner ℂ _ _ (img t₁) (img t₂) = _
    rw [← hinner_comb (g t₁) (g t₂), hg t₁, hg t₂]
    exact orthonormal_iff_ite.mp b₁.orthonormal t₁ t₂
  have hdim_eq : Module.finrank ℂ S₂ = k := by
    have hle1 : k ≤ Module.finrank ℂ S₂ := by
      have hind := himg_ortho.linearIndependent
      simpa [k] using hind.fintype_card_le_finrank
    -- Symmetrically S₂ has dimension ≤ S₁
    let b₂ := stdOrthonormalBasis ℂ S₂
    have hrepr2 (t : Fin (Module.finrank ℂ S₂)) : ∃ c : Fin m → ℂ, ∑ i, c i • r₂ i = (b₂ t).1 :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (b₂ t).2
    choose c hc using hrepr2
    have himg2_ortho : Orthonormal ℂ (fun t : Fin (Module.finrank ℂ S₂) =>
        (⟨∑ i, c t i • r₁ i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : S₁)) := by
      rw [orthonormal_iff_ite]
      intro t₁ t₂
      change @inner ℂ _ _ (∑ i, c t₁ i • r₁ i) (∑ i, c t₂ i • r₁ i) = _
      rw [hinner_comb, hc t₁, hc t₂]
      exact orthonormal_iff_ite.mp b₂.orthonormal t₁ t₂
    have hle2 : Module.finrank ℂ S₂ ≤ k := by
      simpa [k] using himg2_ortho.linearIndependent.fintype_card_le_finrank
    omega
  -- Extend both orthonormal sets on S₁ and S₂ using their orthogonal complements
  have hO1_dim : Module.finrank ℂ S₁ᗮ = n - k := by
    have h := Submodule.finrank_add_finrank_orthogonal S₁
    rw [finrank_euclideanSpace_fin] at h; omega
  have hO2_dim : Module.finrank ℂ S₂ᗮ = n - k := by
    have h := Submodule.finrank_add_finrank_orthogonal S₂
    rw [hdim_eq, finrank_euclideanSpace_fin] at h; omega
  let bO₁ : OrthonormalBasis (Fin (n - k)) ℂ S₁ᗮ :=
    (stdOrthonormalBasis ℂ S₁ᗮ).reindex (finCongr hO1_dim)
  let bO₂ : OrthonormalBasis (Fin (n - k)) ℂ S₂ᗮ :=
    (stdOrthonormalBasis ℂ S₂ᗮ).reindex (finCongr hO2_dim)
  have hkn : k + (n - k) = n := by
    have hle : k ≤ n := by
      have := Submodule.finrank_le S₁; rwa [finrank_euclideanSpace_fin] at this
    omega
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr hkn)
  let cols₁ : Fin n → EuclideanSpace ℂ (Fin n) := fun p =>
    Sum.elim (fun t => (b₁ t).1) (fun s => (bO₁ s).1) (eIdx.symm p)
  let cols₂ : Fin n → EuclideanSpace ℂ (Fin n) := fun p =>
    Sum.elim img (fun s => (bO₂ s).1) (eIdx.symm p)
  have hortho₁ : Orthonormal ℂ cols₁ := by
    rw [orthonormal_iff_ite]
    intro p q
    simp only [cols₁]
    cases hp : eIdx.symm p with
    | inl t₁ =>
      cases hq : eIdx.symm q with
      | inl t₂ =>
        have hiff : p = q ↔ t₁ = t₂ := by
          constructor
          · intro h; subst h; rw [hp] at hq; exact Sum.inl.inj hq
          · intro h; subst h; exact eIdx.symm.injective (hp.trans hq.symm)
        have hi := orthonormal_iff_ite.mp b₁.orthonormal t₁ t₂
        change @inner ℂ _ _ (b₁ t₁) (b₁ t₂) = _
        rw [hi]; by_cases h : t₁ = t₂ <;> simp [h, hiff]
      | inr s₂ =>
        have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inl_ne_inr hq
        have h0 := (bO₁ s₂).2 (b₁ t₁).1 (b₁ t₁).2
        simp [hne, h0]
    | inr s₁ =>
      cases hq : eIdx.symm q with
      | inl t₂ =>
        have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inr_ne_inl hq
        have h0 := (bO₁ s₁).2 (b₁ t₂).1 (b₁ t₂).2
        simp [hne, inner_eq_zero_symm.mp h0]
      | inr s₂ =>
        have hiff : p = q ↔ s₁ = s₂ := by
          constructor
          · intro h; subst h; rw [hp] at hq; exact Sum.inr.inj hq
          · intro h; subst h; exact eIdx.symm.injective (hp.trans hq.symm)
        have hi := orthonormal_iff_ite.mp bO₁.orthonormal s₁ s₂
        change @inner ℂ _ _ (bO₁ s₁) (bO₁ s₂) = _
        rw [hi]; by_cases h : s₁ = s₂ <;> simp [h, hiff]
  have hortho₂ : Orthonormal ℂ cols₂ := by
    rw [orthonormal_iff_ite]
    intro p q
    simp only [cols₂]
    cases hp : eIdx.symm p with
    | inl t₁ =>
      cases hq : eIdx.symm q with
      | inl t₂ =>
        have hiff : p = q ↔ t₁ = t₂ := by
          constructor
          · intro h; subst h; rw [hp] at hq; exact Sum.inl.inj hq
          · intro h; subst h; exact eIdx.symm.injective (hp.trans hq.symm)
        have hi := orthonormal_iff_ite.mp himg_ortho t₁ t₂
        change @inner ℂ _ _ (⟨img t₁, himg_mem t₁⟩ : S₂) (⟨img t₂, himg_mem t₂⟩ : S₂) = _
        rw [hi]; by_cases h : t₁ = t₂ <;> simp [h, hiff]
      | inr s₂ =>
        have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inl_ne_inr hq
        have h0 := (bO₂ s₂).2 (img t₁) (himg_mem t₁)
        simp [hne, h0]
    | inr s₁ =>
      cases hq : eIdx.symm q with
      | inl t₂ =>
        have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inr_ne_inl hq
        have h0 := (bO₂ s₁).2 (img t₂) (himg_mem t₂)
        simp [hne, inner_eq_zero_symm.mp h0]
      | inr s₂ =>
        have hiff : p = q ↔ s₁ = s₂ := by
          constructor
          · intro h; subst h; rw [hp] at hq; exact Sum.inr.inj hq
          · intro h; subst h; exact eIdx.symm.injective (hp.trans hq.symm)
        have hi := orthonormal_iff_ite.mp bO₂.orthonormal s₁ s₂
        change @inner ℂ _ _ (bO₂ s₁) (bO₂ s₂) = _
        rw [hi]; by_cases h : s₁ = s₂ <;> simp [h, hiff]
  let Q₁ := unitaryOfOrthonormal cols₁ hortho₁
  let Q₂ := unitaryOfOrthonormal cols₂ hortho₂
  let V : Matrix.unitaryGroup (Fin n) ℂ := Q₂ * star Q₁
  refine ⟨V, ?_⟩
  ext i q
  -- Show (V *ᵥ r₁ i) q = r₂ i q!
  have hrow : V.val *ᵥ (fun j => M₁ i j) = (fun j => M₂ i j) := by
    -- Express r₁ i in the basis b₁
    have hr1_mem : r₁ i ∈ S₁ := Submodule.subset_span ⟨i, rfl⟩
    let coeffs : Fin k → ℂ := fun t => @inner ℂ _ _ (b₁ t).1 (r₁ i)
    have hr1_eq : r₁ i = ∑ t : Fin k, coeffs t • (b₁ t).1 := by
      have hrep := b₁.sum_repr ⟨r₁ i, hr1_mem⟩
      have hval := congrArg Subtype.val hrep
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      simpa [coeffs, b₁.repr_apply_apply] using hval.symm
    have hr2_eq : r₂ i = ∑ t : Fin k, coeffs t • img t := by
      have hzero : ‖r₂ i - ∑ t : Fin k, coeffs t • img t‖ ^ 2 = 0 := by
        let w : Fin m → ℂ := fun a => (if a = i then 1 else 0) - ∑ t : Fin k, coeffs t * g t a
        have hw1 : ∑ a : Fin m, w a • r₁ a = 0 := by
          have h1 : ∑ a : Fin m, w a • r₁ a = r₁ i - ∑ t : Fin k, coeffs t • (b₁ t).1 := by
            simp only [w, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            congr 1
            simp_rw [Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            rw [← Finset.smul_sum, hg t]
          rw [h1, hr1_eq, sub_self]
        have hw2 : ∑ a : Fin m, w a • r₂ a = r₂ i - ∑ t : Fin k, coeffs t • img t := by
          simp only [w, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          rw [← Finset.smul_sum]
        rw [← hw2, ← hnorm_sum w, hw1, norm_zero, zero_pow (by norm_num)]
      have hnorm0 : ‖r₂ i - ∑ t : Fin k, coeffs t • img t‖ = 0 := by nlinarith [norm_nonneg (r₂ i - ∑ t, coeffs t • img t)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hV_col (t : Fin k) : V.val *ᵥ (fun j => (b₁ t).1 j) = (fun j => img t j) := by
      have hQ1_col : (Q₁.val)ᴴ *ᵥ (fun j => (b₁ t).1 j) = Pi.single (eIdx (Sum.inl t)) 1 := by
        ext p
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Q₁,
          unitaryOfOrthonormal, Matrix.of_apply, Pi.single_apply]
        have hcol_p : cols₁ (eIdx (Sum.inl t)) = (b₁ t).1 := by simp [cols₁]
        have hinner : ∑ j : Fin n, star (cols₁ p j) * (b₁ t).1 j = @inner ℂ _ _ (cols₁ p) (cols₁ (eIdx (Sum.inl t))) := by
          rw [hcol_p]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp hortho₁ p (eIdx (Sum.inl t)), eq_comm]
      have hQ2_single : Q₂.val *ᵥ Pi.single (eIdx (Sum.inl t)) 1 = (fun j => img t j) := by
        ext j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, Q₂, unitaryOfOrthonormal, cols₂]
      change (Q₂.val * Q₁.valᴴ) *ᵥ (fun j => (b₁ t).1 j) = _
      rw [← Matrix.mulVec_mulVec, hQ1_col, hQ2_single]
    have hvec1 : (fun j => M₁ i j) = ∑ t : Fin k, coeffs t • (fun j => (b₁ t).1 j) := by
      funext j
      have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v j) hr1_eq
      simpa [r₁, Finset.sum_apply, Pi.smul_apply] using hj
    have hvec2 : (fun j => M₂ i j) = ∑ t : Fin k, coeffs t • (fun j => img t j) := by
      funext j
      have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v j) hr2_eq
      simpa [r₂, Finset.sum_apply, Pi.smul_apply] using hj
    rw [hvec1, hvec2, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [Matrix.mulVec_smul, hV_col t]
  have hq := congr_fun hrow q
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm] using hq

/-- **Autonne–Takagi factorization:** every complex symmetric matrix `M` (`Mᵀ = M`) factors as
`U * M * Uᵀ = diagonal (fun i => (d i : ℂ))` for some `U ∈ U(n)` and `d : Fin n → ℝ` with
`∀ i, 0 ≤ d i`. -/
public theorem exists_takagi_factorization :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.IsSymm →
      ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
        (∀ i, 0 ≤ d i) ∧ U.val * M * U.valᵀ = Matrix.diagonal (fun i => (d i : ℂ))
  | 0, M, _ => ⟨1, Fin.elim0, fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i⟩
  | n + 1, M, hSymm => by
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := M * Mᴴ
    have hH : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let v : Fin (n + 1) → ℂ := fun i => hH.eigenvectorBasis 0 i
    let lam : ℝ := hH.eigenvalues 0
    have hv_norm : ∑ i : Fin (n + 1), Complex.normSq (v i) = 1 := by
      have h1 : @inner ℂ _ _ (hH.eigenvectorBasis 0) (hH.eigenvectorBasis 0) = 1 := by simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      have hre := congrArg Complex.re h1
      simp only [dotProduct, Complex.re_sum, Complex.one_re] at hre
      convert hre using 1
      apply Finset.sum_congr rfl; intro i _
      dsimp [v]; rw [Complex.mul_conj, Complex.ofReal_re]
    have hv_eig : H *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam] using hH.mulVec_eigenvectorBasis 0
    have hlam_nn : 0 ≤ lam := by
      have hinner : (lam : ℂ) = ∑ i : Fin (n + 1), (Complex.normSq ((Mᴴ *ᵥ v) i) : ℂ) := by
        have h1 : dotProduct (star v) (H *ᵥ v) = (lam : ℂ) := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul]
          have hv1 : dotProduct (star v) v = 1 := by
            have := congrArg (Complex.ofReal) hv_norm
            simpa [dotProduct, Complex.mul_conj, mul_comm] using this
          rw [hv1, mul_one]
        have h2 : dotProduct (star v) (H *ᵥ v) = dotProduct (star (Mᴴ *ᵥ v)) (Mᴴ *ᵥ v) := by
          let w := Mᴴ *ᵥ v
          have hHw : H *ᵥ v = M *ᵥ w := (Matrix.mulVec_mulVec v M Mᴴ).symm
          rw [hHw]
          change dotProduct (star v) (M *ᵥ w) = dotProduct (star w) w
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          have hterm : ∑ x, star v x * (M x k * w k) = (∑ x, star v x * M x k) * w k := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
          rw [hterm]
          congr 1
          dsimp [w]
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
            Complex.star_def, starRingEnd_self_apply]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [← h1, h2]
        simp [dotProduct, Complex.mul_conj, mul_comm]
      have hre := congrArg Complex.re hinner
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hM_conj : Mᴴ = M.map star := by
      ext i j
      have hji : M j i = M i j := congr_fun (congr_fun hSymm.eq i) j
      simp [Matrix.conjTranspose_apply, hji]
    -- Find a unit Takagi vector `u` satisfying `M *ᵥ star u = (√lam : ℂ) • u`!
    have hex_u : ∃ u : Fin (n + 1) → ℂ,
        (∑ i : Fin (n + 1), Complex.normSq (u i) = 1) ∧
        M *ᵥ star u = (Real.sqrt lam : ℂ) • u := by
      by_cases hlam0 : lam = 0
      · refine ⟨v, hv_norm, ?_⟩
        rw [hlam0, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
        have hMh : Mᴴ *ᵥ v = 0 := by
          have h0 : ∑ i : Fin (n + 1), Complex.normSq ((Mᴴ *ᵥ v) i) = 0 := by
            have h1 : dotProduct (star v) (H *ᵥ v) = 0 := by
              rw [hv_eig, hlam0, Complex.ofReal_zero, zero_smul, dotProduct_zero]
            have h2 : dotProduct (star v) (H *ᵥ v) = ∑ k, (Complex.normSq ((Mᴴ *ᵥ v) k) : ℂ) := by
              let w := Mᴴ *ᵥ v
              have hHw : H *ᵥ v = M *ᵥ w := (Matrix.mulVec_mulVec v M Mᴴ).symm
              rw [hHw]
              change dotProduct (star v) (M *ᵥ w) = ∑ k, (Complex.normSq (w k) : ℂ)
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro k _
              have hterm : ∑ x, star v x * (M x k * w k) = (∑ x, star v x * M x k) * w k := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
              rw [hterm, ← Complex.mul_conj, ← Complex.star_def, mul_comm]
              congr 1
              dsimp [w]
              simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
                Complex.star_def, starRingEnd_self_apply]
              apply Finset.sum_congr rfl; intro i _; ring
            rw [h2] at h1
            have hre := congrArg Complex.re h1
            simpa using hre
          funext k
          have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp h0 k
            (Finset.mem_univ k)
          exact Complex.normSq_eq_zero.mp hk
        funext i
        have hconj : star ((Mᴴ *ᵥ v) i) = (M *ᵥ star v) i := by
          rw [hM_conj]; simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
        rw [← hconj, hMh, Pi.zero_apply, star_zero]
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
        set σ : ℝ := Real.sqrt lam
        let σC : ℂ := (σ : ℂ)
        have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlam_pos
        have hσ_ne : σC ≠ 0 := by dsimp [σC]; exact_mod_cast ne_of_gt hσ_pos
        have hσ2 : σC * σC = (lam : ℂ) := by
          dsimp [σC]; exact_mod_cast Real.mul_self_sqrt hlam_nn
        let Tv : Fin (n + 1) → ℂ := σC⁻¹ • (M *ᵥ star v)
        have hTT : σC⁻¹ • (M *ᵥ star Tv) = v := by
          have hMstar : M *ᵥ star (M *ᵥ star v) = H *ᵥ v := by
            ext i
            simp only [H, hM_conj, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
              Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            ring
          have hstar_smul : star Tv = σC⁻¹ • star (M *ᵥ star v) := by
            ext i; simp [Tv, σC, star_mul']
          rw [hstar_smul, Matrix.mulVec_smul, hMstar, hv_eig, smul_smul, smul_smul]
          have hcoef : σC⁻¹ * σC⁻¹ * (lam : ℂ) = 1 := by
            rw [← hσ2]; field_simp [hσ_ne]
          rw [hcoef, one_smul]
        let w : Fin (n + 1) → ℂ := if v + Tv = 0 then Complex.I • v else v + Tv
        have hw_ne : w ≠ 0 := by
          dsimp [w]
          by_cases h : v + Tv = 0
          · rw [ite_eq_left h]
            intro h0
            have hv0 : v = 0 := by
              have := congrArg (fun x => (-Complex.I) • x) h0
              simpa [smul_smul] using this
            rw [hv0] at hv_norm; simp at hv_norm
          · rw [ite_eq_right h]; exact h
        have hw_eig : M *ᵥ star w = σC • w := by
          dsimp [w]
          by_cases h : v + Tv = 0
          · rw [ite_eq_left h]
            have hTv : Tv = -v := eq_neg_of_add_eq_zero_right h
            have h1 : M *ᵥ star v = (-σC) • v := by
              have := congrArg (fun x => σC • x) hTv
              dsimp [Tv] at this
              rw [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul] at this
              simpa [smul_neg, neg_smul] using this
            have hstarI : star (Complex.I • v) = (-Complex.I) • star v := by
              ext i; simp [star_mul']
            rw [hstarI, Matrix.mulVec_smul, h1, smul_smul, smul_smul]
            congr 1; ring
          · rw [ite_eq_right h, star_add, Matrix.mulVec_add]
            have h1 : M *ᵥ star v = σC • Tv := by
              dsimp [Tv]; rw [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul]
            have h2 : M *ᵥ star Tv = σC • v := by
              have := congrArg (fun x => σC • x) hTT
              rwa [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul] at this
            rw [h1, h2, smul_add]
            exact add_comm _ _
        set r : ℝ := Real.sqrt (∑ i : Fin (n + 1), Complex.normSq (w i))
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
          have hpos : 0 < tensorNormSq (n := fun _ : Fin 1 => n + 1) (fun x => w (x 0)) := by
            rw [tensorNormSq_pos_iff]; intro h0; apply hw_ne; funext i
            exact congr_fun h0 (fun _ => i)
          have hsum : ∑ i : Fin (n + 1), Complex.normSq (w i) =
              tensorNormSq (n := fun _ : Fin 1 => n + 1) (fun x => w (x 0)) := by
            dsimp [tensorNormSq]
            let e : Fin (n + 1) ≃ (Fin 1 → Fin (n + 1)) :=
              { toFun := fun i _ => i, invFun := fun x => x 0, left_inv := fun _ => rfl,
                right_inv := fun x => funext fun k => by fin_cases k; rfl }
            exact Equiv.sum_comp e (fun x => Complex.normSq (w (x 0)))
          linarith)
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
        let u : Fin (n + 1) → ℂ := (r : ℂ)⁻¹ • w
        refine ⟨u, ?_, ?_⟩
        · have hns : ∑ i, Complex.normSq (u i) = (r ^ 2)⁻¹ * ∑ i, Complex.normSq (w i) := by
            simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.normSq_ofReal,
              ← Finset.mul_sum, sq]
          have hsq_eq : r ^ 2 = ∑ i, Complex.normSq (w i) :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
          rw [hns, hsq_eq]
          exact inv_mul_cancel₀ (ne_of_gt (by nlinarith))
        · have hstar_u : star u = (r : ℂ)⁻¹ • star w := by
            ext i; simp [u, star_mul']
          rw [hstar_u, Matrix.mulVec_smul, hw_eig, smul_smul, smul_smul, mul_comm]
    rcases hex_u with ⟨u, hu_norm, hu_eig⟩
    obtain ⟨V, hV0⟩ := exists_unitary_first_col u hu_norm
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := V.valᴴ * M * V.val.map star
    have hB_symm : B.IsSymm := by
      ext i j
      have h1 : Bᵀ = B := by
        calc
          Bᵀ = (V.val.map star)ᵀ * Mᵀ * (V.valᴴ)ᵀ := by
            simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = V.valᴴ * M * V.val.map star := by
            rw [hSymm.eq]; rfl
      exact congr_fun (congr_fun h1 i) j
    have hB_col0 (i : Fin (n + 1)) : B i 0 = if i = 0 then (Real.sqrt lam : ℂ) else 0 := by
      have hstep : (M * V.val.map star) *ᵥ Pi.single 0 1 = (Real.sqrt lam : ℂ) • u := by
        have hcol : (V.val.map star) *ᵥ Pi.single 0 1 = star u := by
          ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hV0 k]
        rw [← Matrix.mulVec_mulVec, hcol, hu_eig]
      have hBi : B i 0 = (B *ᵥ Pi.single 0 1) i := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hBi]
      change ((V.valᴴ * M * V.val.map star) *ᵥ Pi.single 0 1) i = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      have hVu : (V.valᴴ *ᵥ u) i = if i = 0 then 1 else 0 := by
        have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp V.2) i) 0
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hV0] using h1
      rw [hVu]; split_ifs <;> ring
    have hB_row0 (j : Fin (n + 1)) : B 0 j = if j = 0 then (Real.sqrt lam : ℂ) else 0 := by
      have hji : B 0 j = B j 0 := (congr_fun (congr_fun hB_symm.eq 0) j).symm
      rw [hji, hB_col0 j]
    let M' : Matrix (Fin n) (Fin n) ℂ := B.submatrix Fin.succ Fin.succ
    have hSymm' : M'.IsSymm := by
      ext i j; exact congr_fun (congr_fun hB_symm.eq i.succ) j.succ
    obtain ⟨U', d', hd'_nn, hU'⟩ := exists_takagi_factorization n M' hSymm'
    -- Lift U' to U_lift = block(1, U') in U(n + 1) and set Q = U_lift * Vᴴ!
    let U_lift_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U'.val i' j') j) i
    have hU_lift_unit : U_lift_mat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      change (U_lift_mat * U_lift_matᴴ) i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [U_lift_mat]
      · simp [U_lift_mat, (Fin.succ_ne_zero j').symm]
      · simp [U_lift_mat]
      · simp only [U_lift_mat, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.cases_zero,
          Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
        have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U'.2) i') j'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    let Q : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨U_lift_mat, hU_lift_unit⟩ * star V
    refine ⟨Q, Fin.cons (Real.sqrt lam) d', ?_, ?_⟩
    · intro i; refine Fin.cases (Real.sqrt_nonneg lam) hd'_nn i
    · have hQ_eq : Q.val * M * Q.valᵀ = U_lift_mat * B * U_lift_matᵀ := by
        have hQT : Q.valᵀ = V.val.map star * U_lift_matᵀ := by
          change (U_lift_mat * V.valᴴ)ᵀ = _
          rw [Matrix.transpose_mul]; rfl
        change (U_lift_mat * V.valᴴ) * M * Q.valᵀ = _
        rw [hQT]
        simp only [B, Matrix.mul_assoc]
      rw [hQ_eq]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hmul_row (p q : Fin (n + 1)) :
          (U_lift_mat * B) p q =
            Fin.cases (if q = 0 then (Real.sqrt lam : ℂ) else 0)
              (fun p' => Fin.cases 0 (fun q' => (U'.val * M') p' q') q) p := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun p' => ?_) p
        · simp [U_lift_mat, hB_row0 q]
        · refine Fin.cases ?_ (fun q' => ?_) q
          · simp [U_lift_mat, hB_col0]
          · simp [U_lift_mat, M', Matrix.mul_apply]
      simp_rw [hmul_row]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [U_lift_mat]
      · simp [U_lift_mat, (Fin.succ_ne_zero j').symm]
      · simp [U_lift_mat]
      · simp only [U_lift_mat, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero,
          Fin.cases_succ, zero_mul, zero_add, Matrix.diagonal_apply, Fin.succ_inj, Fin.cons_succ]
        have h := congr_fun (congr_fun hU' i') j'
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using h

/-- Standard Youla block-diagonal skew-symmetric normal form for `s : Fin (n / 2) → ℝ`:
blocks `[[0, s k], [-s k, 0]]` at pairs `(2k, 2k+1)` (and a final `0` when `n` is odd). -/
public def youlaBlock {n : ℕ} (s : Fin (n / 2) → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if h1 : i.val % 2 = 0 ∧ j.val = i.val + 1 then (s ⟨i.val / 2, by omega⟩ : ℂ)
    else if h2 : j.val % 2 = 0 ∧ i.val = j.val + 1 then -(s ⟨j.val / 2, by omega⟩ : ℂ)
    else 0

/-- `youlaBlock s * (youlaBlock s)ᴴ` is diagonal with entries `s (i / 2)²` (for `2 * (i / 2) + 1 < n`)
and `0` (for the unpaired last index when `n` is odd). -/
private theorem youlaBlock_mul_conjTranspose {n : ℕ} (s : Fin (n / 2) → ℝ) :
    youlaBlock s * (youlaBlock s)ᴴ =
      Matrix.diagonal fun i : Fin n =>
        if h : i.val / 2 < n / 2 then ((s ⟨i.val / 2, h⟩) ^ 2 : ℂ) else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi_even : i.val % 2 = 0
  · by_cases hi_pair : i.val + 1 < n
    · have hdiv : i.val / 2 < n / 2 := by omega
      let k0 : Fin n := ⟨i.val + 1, hi_pair⟩
      rw [Finset.sum_eq_single k0]
      · by_cases hij : i = j
        · subst hij
          simp [youlaBlock, k0, hi_even, hdiv, sq]
        · have hj_ne : ¬ (j.val % 2 = 0 ∧ k0.val = j.val + 1) := by
            intro ⟨_, h⟩; apply hij; exact Fin.ext (by dsimp [k0] at h; omega)
          have hj_ne2 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by
            intro ⟨h, _⟩; dsimp [k0] at h; omega
          simp only [Matrix.conjTranspose_apply, youlaBlock, Matrix.of_apply]
          rw [dite_eq_right hj_ne, dite_eq_right hj_ne2, star_zero, mul_zero, ite_eq_right hij]
      · intro k _ hk
        have h1 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := by
          intro ⟨_, h⟩; apply hk; exact Fin.ext (by dsimp [k0]; omega)
        have h2 : ¬ (k.val % 2 = 0 ∧ i.val = k.val + 1) := by
          intro ⟨h, h'⟩; omega
        simp [youlaBlock, h1, h2]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · have hndiv : ¬ i.val / 2 < n / 2 := by omega
      have h0 : ∑ k : Fin n, youlaBlock s i k * (youlaBlock s)ᴴ k j = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have h1 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := by intro ⟨_, h⟩; have := k.isLt; omega
        have h2 : ¬ (k.val % 2 = 0 ∧ i.val = k.val + 1) := by intro ⟨h, h'⟩; omega
        simp [youlaBlock, h1, h2]
      rw [h0]
      by_cases hij : i = j
      · subst hij; simp [hndiv]
      · simp [hij]
  · have hi_pos : 0 < i.val := by omega
    have hdiv : i.val / 2 < n / 2 := by have := i.isLt; omega
    let k0 : Fin n := ⟨i.val - 1, by omega⟩
    have hk0_even : k0.val % 2 = 0 := by dsimp [k0]; omega
    have hk0_succ : i.val = k0.val + 1 := by dsimp [k0]; omega
    have hk0_div : k0.val / 2 = i.val / 2 := by dsimp [k0]; omega
    rw [Finset.sum_eq_single k0]
    · by_cases hij : i = j
      · subst hij
        have hnot1 : ¬ (i.val % 2 = 0 ∧ k0.val = i.val + 1) := fun ⟨h, _⟩ => hi_even h
        have hcond2 : k0.val % 2 = 0 ∧ i.val = k0.val + 1 := ⟨hk0_even, hk0_succ⟩
        have heq_idx : (⟨k0.val / 2, by omega⟩ : Fin (n / 2)) = ⟨i.val / 2, hdiv⟩ := Fin.ext hk0_div
        rw [Matrix.conjTranspose_apply, youlaBlock, Matrix.of_apply,
          dite_eq_right hnot1, dite_eq_left hcond2, ite_eq_left rfl, dite_eq_left hdiv, heq_idx]
        simp [sq]
      · have hj_ne1 : ¬ (j.val % 2 = 0 ∧ k0.val = j.val + 1) := by intro ⟨h, _⟩; omega
        have hj_ne2 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by
          intro ⟨_, h⟩; apply hij; exact Fin.ext (by omega)
        simp only [Matrix.conjTranspose_apply, youlaBlock, Matrix.of_apply]
        rw [dite_eq_right hj_ne1, dite_eq_right hj_ne2, star_zero, mul_zero, ite_eq_right hij]
    · intro k _ hk
      have h1 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := by intro ⟨h, _⟩; exact hi_even h
      have h2 : ¬ (k.val % 2 = 0 ∧ i.val = k.val + 1) := by
        intro ⟨_, h⟩; apply hk; exact Fin.ext (by dsimp [k0]; omega)
      simp [youlaBlock, h1, h2]
    · intro h; exact absurd (Finset.mem_univ k0) h

/-- **Youla normal form:** every complex skew-symmetric matrix `M` (`Mᵀ = -M`) is unitarily
congruent to `youlaBlock s` for some `U ∈ U(n)` and nonnegative `s : Fin (n / 2) → ℝ`. -/
public theorem exists_youla_normal_form :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Mᵀ = -M →
      ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (s : Fin (n / 2) → ℝ),
        (∀ k, 0 ≤ s k) ∧ U.val * M * U.valᵀ = youlaBlock s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hSkew
    match n with
    | 0 => exact ⟨1, Fin.elim0, fun k => Fin.elim0 k, Matrix.ext fun i => Fin.elim0 i⟩
    | 1 =>
      refine ⟨1, Fin.elim0, fun k => Fin.elim0 k, ?_⟩
      ext i j; fin_cases i; fin_cases j
      have h00 := congr_fun (congr_fun hSkew 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
      have hM0 : M 0 0 = 0 := (mul_eq_zero.mp (by linear_combination h00 : (2 : ℂ) * M 0 0 = 0)).resolve_left (by norm_num)
      simp [youlaBlock, hM0]
    | m + 2 =>
      let H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := M * Mᴴ
      have hH : H.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hM_conj : Mᴴ = -M.map star := by
        ext i j
        have hji : M j i = -M i j := by simpa using congr_fun (congr_fun hSkew i) j
        simp [Matrix.conjTranspose_apply, hji]
      -- Find a nonzero eigenvalue if M ≠ 0, or if M = 0 take U = 1, s = 0
      by_cases hM0 : M = 0
      · refine ⟨1, fun _ => 0, fun _ => le_refl 0, ?_⟩
        ext i j; simp [hM0, youlaBlock]
      · have hH0 : H ≠ 0 := by
          intro hzero
          apply hM0; ext i j
          have hii := congr_fun (congr_fun hzero i) i
          simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hii
          have hre := congrArg Complex.re hii
          have hsum : ∑ k : Fin (m + 2), Complex.normSq (M i k) = 0 := by
            simpa [Complex.mul_conj] using hre
          have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hsum j
            (Finset.mem_univ j)
          exact Complex.normSq_eq_zero.mp hj
        have hex_eig : ∃ idx : Fin (m + 2), 0 < hH.eigenvalues idx := by
          by_contra hall; push Not at hall
          have hnn (idx : Fin (m + 2)) : 0 ≤ hH.eigenvalues idx := by
            let v : Fin (m + 2) → ℂ := fun i => hH.eigenvectorBasis idx i
            have hv_eig : H *ᵥ v = (hH.eigenvalues idx : ℂ) • v := by
              simpa [v] using hH.mulVec_eigenvectorBasis idx
            have hv1 : dotProduct (star v) v = 1 := by
              have h1 : @inner ℂ _ _ (hH.eigenvectorBasis idx) (hH.eigenvectorBasis idx) = 1 := by simp
              rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
              simpa [v, dotProduct, mul_comm] using h1
            have h1 : dotProduct (star v) (H *ᵥ v) = (hH.eigenvalues idx : ℂ) := by
              rw [hv_eig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
            have h2 : dotProduct (star v) (H *ᵥ v) = ∑ k, (Complex.normSq ((Mᴴ *ᵥ v) k) : ℂ) := by
              let w := Mᴴ *ᵥ v
              have hHw : H *ᵥ v = M *ᵥ w := (Matrix.mulVec_mulVec v M Mᴴ).symm
              rw [hHw]
              change dotProduct (star v) (M *ᵥ w) = ∑ k, (Complex.normSq (w k) : ℂ)
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro k _
              have hterm : ∑ x, star v x * (M x k * w k) = (∑ x, star v x * M x k) * w k := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
              rw [hterm, ← Complex.mul_conj, ← Complex.star_def, mul_comm]
              congr 1
              dsimp [w]
              simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
                Complex.star_def, starRingEnd_self_apply]
              apply Finset.sum_congr rfl; intro i _; ring
            have hre := congrArg Complex.re (h1.symm.trans h2)
            simp only [Complex.ofReal_re, Complex.re_sum] at hre
            rw [hre]
            exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
          have heig0 : hH.eigenvalues = 0 := funext fun idx => le_antisymm (hall idx) (hnn idx)
          apply hH0
          rw [hH.spectral_theorem, heig0]
          simp [Unitary.conjStarAlgAut_apply]
        rcases hex_eig with ⟨idx, hlam_pos⟩
        set lam : ℝ := hH.eigenvalues idx
        set σ : ℝ := Real.sqrt lam
        have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlam_pos
        have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hσ_pos
        have hσ2 : (σ : ℂ) * (σ : ℂ) = (lam : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (le_of_lt hlam_pos)
        let u₁ : Fin (m + 2) → ℂ := fun i => hH.eigenvectorBasis idx i
        let u₂ : Fin (m + 2) → ℂ := -(σ : ℂ)⁻¹ • (M *ᵥ star u₁)
        have hu1_eig : H *ᵥ u₁ = (lam : ℂ) • u₁ := by
          simpa [u₁, lam] using hH.mulVec_eigenvectorBasis idx
        have hu1_norm : ∑ i, Complex.normSq (u₁ i) = 1 := by
          have h1 : @inner ℂ _ _ (hH.eigenvectorBasis idx) (hH.eigenvectorBasis idx) = 1 := by simp
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          have hre := congrArg Complex.re h1
          simp only [dotProduct, Complex.re_sum, Complex.one_re] at hre
          convert hre using 1
          apply Finset.sum_congr rfl; intro i _
          dsimp [u₁]; rw [Complex.mul_conj, Complex.ofReal_re]
        have hu1_M : M *ᵥ star u₁ = -(σ : ℂ) • u₂ := by
          dsimp [u₂]
          rw [smul_smul]
          have hcoef : -(σ : ℂ) * -(σ : ℂ)⁻¹ = 1 := by field_simp [hσ_ne]
          rw [hcoef, one_smul]
        have hu2_M : M *ᵥ star u₂ = (σ : ℂ) • u₁ := by
          have hMstar : M *ᵥ star (M *ᵥ star u₁) = -(H *ᵥ u₁) := by
            ext i
            simp only [H, hM_conj, Matrix.mul_neg, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec,
              dotProduct, Matrix.mul_apply, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
              star_star, Finset.mul_sum, Finset.sum_mul, neg_neg]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            ring
          have hstar_u2 : star u₂ = -(σ : ℂ)⁻¹ • star (M *ᵥ star u₁) := by
            ext i; simp [u₂, star_mul']
          rw [hstar_u2, Matrix.mulVec_smul, hMstar, hu1_eig, smul_neg, neg_smul, neg_neg,
            smul_smul, ← hσ2]
          congr 1; field_simp [hσ_ne]
        have hu1_u2_ortho : dotProduct (star u₁) u₂ = 0 := by
          have hskew_quad : dotProduct (star u₁) (M *ᵥ star u₁) = 0 := by
            have h1 : dotProduct (star u₁) (M *ᵥ star u₁) = -dotProduct (star u₁) (M *ᵥ star u₁) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              rw [← Finset.sum_neg_distrib, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl; intro i _
              have hji : M j i = -M i j := by simpa using congr_fun (congr_fun hSkew i) j
              rw [hji]; ring
            exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * dotProduct (star u₁) (M *ᵥ star u₁) = 0)).resolve_left (by norm_num)
          simp only [u₂, neg_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, hskew_quad,
            mul_zero, neg_zero]
        have hu2_norm : dotProduct (star u₂) u₂ = 1 := by
          have h1 : dotProduct (star u₂) (M *ᵥ star u₁) = -(σ : ℂ) * dotProduct (star u₂) u₂ := by
            rw [hu1_M, neg_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
          have h2 : dotProduct (star u₂) (M *ᵥ star u₁) = -dotProduct (star u₁) (M *ᵥ star u₂) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [← Finset.sum_neg_distrib, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i _
            have hji : M j i = -M i j := by simpa using congr_fun (congr_fun hSkew i) j
            rw [hji]; ring
          have hu1_dot : dotProduct (star u₁) u₁ = 1 := by
            have := congrArg Complex.ofReal hu1_norm
            simpa [dotProduct, Complex.mul_conj, mul_comm] using this
          rw [hu2_M, dotProduct_smul, smul_eq_mul, hu1_dot, mul_one] at h2
          have heq : -(σ : ℂ) * dotProduct (star u₂) u₂ = -(σ : ℂ) := h1.symm.trans h2
          exact (mul_left_cancel₀ (neg_ne_zero.mpr hσ_ne) (by simpa using heq))
        -- Extend orthonormal pair {u₁, u₂} to a unitary matrix V ∈ U(m + 2)!
        let u1E : EuclideanSpace ℂ (Fin (m + 2)) := WithLp.toLp 2 u₁
        let u2E : EuclideanSpace ℂ (Fin (m + 2)) := WithLp.toLp 2 u₂
        have hp_ortho : Orthonormal ℂ ![u1E, u2E] := by
          rw [orthonormal_iff_ite]
          intro a b
          have hu1_dot : dotProduct (star u₁) u₁ = 1 := by
            have := congrArg Complex.ofReal hu1_norm
            simpa [dotProduct, Complex.mul_conj, mul_comm] using this
          have hu2_u1 : dotProduct (star u₂) u₁ = 0 := by
            have := congrArg star hu1_u2_ortho
            simpa [dotProduct, star_sum, star_mul', mul_comm] using this
          fin_cases a <;> fin_cases b <;> dsimp
          · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hu1_dot
          · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hu1_u2_ortho
          · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hu2_u1
          · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hu2_norm
        let S : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 2))) := Submodule.span ℂ (Set.range ![u1E, u2E])
        have hSdim : Module.finrank ℂ S = 2 := by
          rw [finrank_span_eq_card hp_ortho.linearIndependent, Fintype.card_fin]
        have hOdim : Module.finrank ℂ Sᗮ = m := by
          have hadd := Submodule.finrank_add_finrank_orthogonal S
          rw [hSdim, finrank_euclideanSpace_fin] at hadd; omega
        let bO : OrthonormalBasis (Fin m) ℂ Sᗮ := (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hOdim)
        let e2 : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (by omega))
        let cols : Fin (m + 2) → EuclideanSpace ℂ (Fin (m + 2)) := fun p =>
          Sum.elim ![u1E, u2E] (fun s => (bO s).1) (e2.symm p)
        have hcols_ortho : Orthonormal ℂ cols := by
          rw [orthonormal_iff_ite]
          intro p q; simp only [cols]
          cases hp : e2.symm p with
          | inl a =>
            cases hq : e2.symm q with
            | inl b =>
              have hiff : p = q ↔ a = b :=
                ⟨fun h => by subst h; rw [hp] at hq; exact Sum.inl.inj hq,
                 fun h => by subst h; exact e2.symm.injective (hp.trans hq.symm)⟩
              dsimp only [Sum.elim_inl]
              rw [orthonormal_iff_ite.mp hp_ortho a b]
              by_cases h : a = b <;> simp [h, hiff]
            | inr s =>
              have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inl_ne_inr hq
              have h0 := (bO s).2 (![u1E, u2E] a) (Submodule.subset_span ⟨a, rfl⟩)
              simp [hne, h0]
          | inr s₁ =>
            cases hq : e2.symm q with
            | inl b =>
              have hne : p ≠ q := fun h => by subst h; rw [hp] at hq; exact Sum.inr_ne_inl hq
              have h0 := (bO s₁).2 (![u1E, u2E] b) (Submodule.subset_span ⟨b, rfl⟩)
              simp [hne, inner_eq_zero_symm.mp h0]
            | inr s₂ =>
              have hiff : p = q ↔ s₁ = s₂ :=
                ⟨fun h => by subst h; rw [hp] at hq; exact Sum.inr.inj hq,
                 fun h => by subst h; exact e2.symm.injective (hp.trans hq.symm)⟩
              have hi := orthonormal_iff_ite.mp bO.orthonormal s₁ s₂
              change @inner ℂ _ _ (bO s₁) (bO s₂) = _
              rw [hi]; by_cases h : s₁ = s₂ <;> simp [h, hiff]
        let V := unitaryOfOrthonormal cols hcols_ortho
        have hVcol0 (i : Fin (m + 2)) : V.val i 0 = u₁ i := by
          have h0 : e2.symm 0 = Sum.inl 0 := e2.symm_apply_eq.mpr (Fin.ext (by
            simp only [e2, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, Fin.val_castAdd]; rfl))
          simp [V, unitaryOfOrthonormal, cols, h0, u1E]
        have hVcol1 (i : Fin (m + 2)) : V.val i 1 = u₂ i := by
          have h1 : e2.symm 1 = Sum.inl 1 := e2.symm_apply_eq.mpr (Fin.ext (by
            have hv1 : (1 : Fin (m + 2)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
            simp only [e2, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, Fin.val_castAdd, hv1]; rfl))
          simp [V, unitaryOfOrthonormal, cols, h1, u2E]
        let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := V.valᴴ * M * V.val.map star
        have hB_skew : Bᵀ = -B := by
          calc
            Bᵀ = (V.val.map star)ᵀ * Mᵀ * (V.valᴴ)ᵀ := by
              simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = V.valᴴ * (-M) * V.val.map star := by rw [hSkew]; rfl
            _ = -B := by simp [B]
        have hB_col0 (i : Fin (m + 2)) : B i 0 = if i = 1 then -(σ : ℂ) else 0 := by
          have hBi : B i 0 = (V.valᴴ *ᵥ (M *ᵥ star u₁)) i := by
            have hcol : (V.val.map star) *ᵥ Pi.single 0 1 = star u₁ := by
              ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hVcol0 k]
            have h1 : B i 0 = (B *ᵥ Pi.single 0 1) i := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [h1]; simp only [B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hcol]
          rw [hBi, hu1_M, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.neg_apply,
            Pi.smul_apply, smul_eq_mul]
          have hVu2 : (V.valᴴ *ᵥ u₂) i = if i = 1 then 1 else 0 := by
            have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp V.2) i) 1
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hVcol1] using h1
          rw [hVu2]; split_ifs <;> ring
        have hB_col1 (i : Fin (m + 2)) : B i 1 = if i = 0 then (σ : ℂ) else 0 := by
          have hBi : B i 1 = (V.valᴴ *ᵥ (M *ᵥ star u₂)) i := by
            have hcol : (V.val.map star) *ᵥ Pi.single 1 1 = star u₂ := by
              ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hVcol1 k]
            have h1 : B i 1 = (B *ᵥ Pi.single 1 1) i := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [h1]; simp only [B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hcol]
          rw [hBi, hu2_M, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hVu1 : (V.valᴴ *ᵥ u₁) i = if i = 0 then 1 else 0 := by
            have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp V.2) i) 0
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hVcol0] using h1
          rw [hVu1]; split_ifs <;> ring
        have hB_row0 (j : Fin (m + 2)) : B 0 j = if j = 1 then (σ : ℂ) else 0 := by
          have h := congr_fun (congr_fun hB_skew j) 0
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hB_col0 j] at h
          rw [h]; split_ifs <;> ring
        have hB_row1 (j : Fin (m + 2)) : B 1 j = if j = 0 then -(σ : ℂ) else 0 := by
          have h := congr_fun (congr_fun hB_skew j) 1
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hB_col1 j] at h
          rw [h]; split_ifs <;> ring
        let M' : Matrix (Fin m) (Fin m) ℂ := B.submatrix (fun i : Fin m => ⟨i.val + 2, by omega⟩)
          (fun j : Fin m => ⟨j.val + 2, by omega⟩)
        have hSkew' : M'ᵀ = -M' := by
          ext i j
          simpa [M'] using congr_fun (congr_fun hB_skew ⟨i.val + 2, by omega⟩) ⟨j.val + 2, by omega⟩
        obtain ⟨U', s', hs'_nn, hU'⟩ := ih m (by omega) M' hSkew'
        let U_lift_mat : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
          (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 U'.val).submatrix e2.symm e2.symm
        have hU_lift_unit : U_lift_mat ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext i j
          change (U_lift_mat * U_lift_matᴴ) i j = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_lift_mat, Matrix.submatrix_apply,
            Matrix.one_apply]
          rw [← Equiv.sum_comp e2, Fintype.sum_sum_type]
          cases hi : e2.symm i with
          | inl a =>
            cases hj : e2.symm j with
            | inl b =>
              have hiff : i = j ↔ a = b :=
                ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inl.inj hj,
                 fun h => by subst h; exact e2.symm.injective (hi.trans hj.symm)⟩
              simp [Matrix.one_apply, hiff]
            | inr b =>
              have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
              simp [hne]
          | inr a =>
            cases hj : e2.symm j with
            | inl b =>
              have hne : i ≠ j := fun h => by subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
              simp [hne]
            | inr b =>
              have hiff : i = j ↔ a = b :=
                ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inr.inj hj,
                 fun h => by subst h; exact e2.symm.injective (hi.trans hj.symm)⟩
              have hU'u := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U'.2) a) b
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hiff] using hU'u
        let Q : Matrix.unitaryGroup (Fin (m + 2)) ℂ := ⟨U_lift_mat, hU_lift_unit⟩ * star V
        let s : Fin ((m + 2) / 2) → ℝ := fun k =>
          if h : k.val = 0 then σ else s' ⟨k.val - 1, by omega⟩
        refine ⟨Q, s, ?_, ?_⟩
        · intro k; dsimp [s]; split_ifs
          · exact le_of_lt hσ_pos
          · exact hs'_nn _
        · have hQ_eq : Q.val * M * Q.valᵀ = U_lift_mat * B * U_lift_matᵀ := by
            have hQT : Q.valᵀ = V.val.map star * U_lift_matᵀ := by
              change (U_lift_mat * V.valᴴ)ᵀ = _; rw [Matrix.transpose_mul]; rfl
            change (U_lift_mat * V.valᴴ) * M * Q.valᵀ = _
            rw [hQT]; simp only [B, Matrix.mul_assoc]
          have hB_block : B = (Matrix.fromBlocks !![(0 : ℂ), (σ : ℂ); -(σ : ℂ), 0] 0 0 M').submatrix
              e2.symm e2.symm := by
            have he2_0 : e2 (Sum.inl 0) = 0 := Fin.ext (by
              simp only [e2, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, Fin.val_castAdd]; rfl)
            have he2_1 : e2 (Sum.inl 1) = 1 := Fin.ext (by
              have hv1 : (1 : Fin (m + 2)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
              simp only [e2, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, Fin.val_castAdd, hv1]; rfl)
            have he2_r (x : Fin m) : e2 (Sum.inr x) = ⟨x.val + 2, by omega⟩ := Fin.ext (by
              simp only [e2, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]; omega)
            ext i j
            simp only [Matrix.submatrix_apply]
            cases hi : e2.symm i with
            | inl a =>
              have hi' : i = e2 (Sum.inl a) := by rw [← hi, e2.apply_symm_apply]
              cases hj : e2.symm j with
              | inl b =>
                have hj' : j = e2 (Sum.inl b) := by rw [← hj, e2.apply_symm_apply]
                rw [hi', hj']
                fin_cases a <;> fin_cases b <;> dsimp
                · rw [he2_0]; simp [hB_row0]
                · rw [he2_0, he2_1]; simp [hB_row0]
                · rw [he2_0, he2_1]; simp [hB_row1]
                · rw [he2_1]; simp [hB_row1]
              | inr b =>
                have hj' : j = ⟨b.val + 2, by omega⟩ := by
                  calc j = e2 (e2.symm j) := (e2.apply_symm_apply j).symm
                    _ = e2 (Sum.inr b) := by rw [hj]
                    _ = ⟨b.val + 2, by omega⟩ := he2_r b
                have hj0 : j ≠ 0 := by rw [hj']; intro h; have := congrArg Fin.val h; simp at this
                have hj1 : j ≠ 1 := by rw [hj']; intro h; have := congrArg Fin.val h; simp at this
                rw [hi']; fin_cases a <;> dsimp
                · rw [he2_0]; simp [hB_row0, hj1]
                · rw [he2_1]; simp [hB_row1, hj0]
            | inr a =>
              have hi' : i = ⟨a.val + 2, by omega⟩ := by
                calc i = e2 (e2.symm i) := (e2.apply_symm_apply i).symm
                  _ = e2 (Sum.inr a) := by rw [hi]
                  _ = ⟨a.val + 2, by omega⟩ := he2_r a
              have hi0 : i ≠ 0 := by rw [hi']; intro h; have := congrArg Fin.val h; simp at this
              have hi1 : i ≠ 1 := by rw [hi']; intro h; have := congrArg Fin.val h; simp at this
              cases hj : e2.symm j with
              | inl b =>
                have hj' : j = e2 (Sum.inl b) := by rw [← hj, e2.apply_symm_apply]
                rw [hj']; fin_cases b <;> dsimp
                · rw [he2_0]; simp [hB_col0, hi1]
                · rw [he2_1]; simp [hB_col1, hi0]
              | inr b =>
                have hj' : j = ⟨b.val + 2, by omega⟩ := by
                  calc j = e2 (e2.symm j) := (e2.apply_symm_apply j).symm
                    _ = e2 (Sum.inr b) := by rw [hj]
                    _ = ⟨b.val + 2, by omega⟩ := he2_r b
                rw [hi', hj']; rfl
          have hmul_sub (X Y : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) :
              X.submatrix e2.symm e2.symm * Y.submatrix e2.symm e2.symm =
                (X * Y).submatrix e2.symm e2.symm := by
            ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
            exact Equiv.sum_comp e2.symm (fun k => X (e2.symm p) k * Y k (e2.symm q))
          have hU_liftT : U_lift_matᵀ =
              (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 U'.valᵀ).submatrix e2.symm e2.symm := by
            ext p q; simp only [Matrix.transpose_apply, U_lift_mat, Matrix.submatrix_apply]
            cases e2.symm p <;> cases e2.symm q <;> simp [Matrix.one_apply, eq_comm]
          rw [hQ_eq, hB_block, hU_liftT]
          change (Matrix.fromBlocks 1 0 0 U'.val).submatrix e2.symm e2.symm * _ * _ = _
          rw [hmul_sub, hmul_sub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            add_zero, zero_add, hU']
          ext i j
          cases hi : e2.symm i with
          | inl a =>
            have hival : i.val = a.val := by
              have h := congrArg (fun x => (e2 x).val) hi
              simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd] at h
              exact h
            cases hj : e2.symm j with
            | inl b =>
              have hjval : j.val = b.val := by
                have h := congrArg (fun x => (e2 x).val) hj
                simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd] at h
                exact h
              fin_cases a <;> fin_cases b <;> dsimp at hival hjval ⊢ <;>
                simp [hi, hj, youlaBlock, s, hival, hjval]
            | inr b =>
              have hjval : j.val = 2 + b.val := by
                have h := congrArg (fun x => (e2 x).val) hj
                simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd] at h
                exact h
              fin_cases a <;> dsimp at hival ⊢ <;>
                simp [hi, hj, youlaBlock, hival, hjval]; omega
          | inr a =>
            have hival : i.val = 2 + a.val := by
              have h := congrArg (fun x => (e2 x).val) hi
              simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd] at h
              exact h
            cases hj : e2.symm j with
            | inl b =>
              have hjval : j.val = b.val := by
                have h := congrArg (fun x => (e2 x).val) hj
                simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd] at h
                exact h
              fin_cases b <;> dsimp at hjval ⊢ <;>
                simp [hi, hj, youlaBlock, hival, hjval]; omega
            | inr b =>
              have hjval : j.val = 2 + b.val := by
                have h := congrArg (fun x => (e2 x).val) hj
                simp only [Equiv.apply_symm_apply, e2, Equiv.trans_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd] at h
                exact h
              simp only [Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₂, youlaBlock,
                Matrix.of_apply]
              have hmod_i : i.val % 2 = a.val % 2 := by omega
              have hmod_j : j.val % 2 = b.val % 2 := by omega
              have hsucc1 : j.val = i.val + 1 ↔ b.val = a.val + 1 := by omega
              have hsucc2 : i.val = j.val + 1 ↔ a.val = b.val + 1 := by omega
              by_cases h1 : a.val % 2 = 0 ∧ b.val = a.val + 1
              · have h1' : i.val % 2 = 0 ∧ j.val = i.val + 1 := ⟨by omega, by omega⟩
                have hnz : i.val / 2 ≠ 0 := by omega
                have hidx : (⟨i.val / 2 - 1, by omega⟩ : Fin (m / 2)) = ⟨a.val / 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [dite_eq_left h1, dite_eq_left h1']
                simp [s, hnz, hidx]
              · have h1' : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by omega
                by_cases h2 : b.val % 2 = 0 ∧ a.val = b.val + 1
                · have h2' : j.val % 2 = 0 ∧ i.val = j.val + 1 := ⟨by omega, by omega⟩
                  have hnz : j.val / 2 ≠ 0 := by omega
                  have hidx : (⟨j.val / 2 - 1, by omega⟩ : Fin (m / 2)) = ⟨b.val / 2, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [dite_eq_right h1, dite_eq_right h1', dite_eq_left h2, dite_eq_left h2']
                  simp [s, hnz, hidx]
                · have h2' : ¬ (j.val % 2 = 0 ∧ i.val = j.val + 1) := by omega
                  rw [dite_eq_right h1, dite_eq_right h1', dite_eq_right h2, dite_eq_right h2']

/-!
### Spherical cases (`L = 1`, `L = 2`, and fermionic `n - L ≤ 2`): reduced spectra determine LU equivalence
-/

/-- **Spherical Case (`L = 1`, distinguishable):** any two nonzero vectors in `ℂⁿ` are LU-equivalent. -/
public theorem reducedSpectrumDeterminesLU_distinguishable_one {n : Fin 1 → ℕ} (hn : 1 ≤ n 0) :
    ReducedSpectrumDeterminesLUGeneral n := by
  intro ψ₁ ψ₂ h₁ h₂
  refine ⟨fun _ => ?_, fun hLU => sameSpectrum_of_luEquivGeneral hLU⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n 0 ≠ 0) with ⟨m, hm⟩
  let e : Fin (n 0) ≃ Fin (m + 1) := finCongr hm
  let r₁ : ℝ := Real.sqrt (tensorNormSq ψ₁)
  let r₂ : ℝ := Real.sqrt (tensorNormSq ψ₂)
  have hr1 : 0 < r₁ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₁).mpr h₁)
  have hr2 : 0 < r₂ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₂).mpr h₂)
  let u₁ : Fin (m + 1) → ℂ := fun i => (r₁ : ℂ)⁻¹ * ψ₁ (fun j => match j with | ⟨0, _⟩ => e.symm i)
  let u₂ : Fin (m + 1) → ℂ := fun i => (r₂ : ℂ)⁻¹ * ψ₂ (fun j => match j with | ⟨0, _⟩ => e.symm i)
  have hu_norm (ψ : GeneralTensor n) (hψ : ψ ≠ 0) :
      ∑ i : Fin (m + 1), Complex.normSq ((Real.sqrt (tensorNormSq ψ) : ℂ)⁻¹ *
        ψ (fun j => match j with | ⟨0, _⟩ => e.symm i)) = 1 := by
    have hpos : 0 < tensorNormSq ψ := (tensorNormSq_pos_iff ψ).mpr hψ
    have hsum : ∑ i : Fin (m + 1), Complex.normSq (ψ (fun j => match j with | ⟨0, _⟩ => e.symm i)) =
        tensorNormSq ψ := by
      dsimp [tensorNormSq]
      let eT : Fin (m + 1) ≃ (∀ j : Fin 1, Fin (n j)) :=
        { toFun := fun i j => match j with | ⟨0, _⟩ => e.symm i
          invFun := fun x => e (x 0)
          left_inv := fun i => by simp
          right_inv := fun x => by funext j; fin_cases j; simp }
      exact Equiv.sum_comp eT (fun x => Complex.normSq (ψ x))
    simp only [map_mul, map_inv₀, Complex.normSq_ofReal, ← Finset.mul_sum, hsum]
    rw [Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  obtain ⟨U₁, hU₁⟩ := exists_unitary_first_col u₁ (hu_norm ψ₁ h₁)
  obtain ⟨U₂, hU₂⟩ := exists_unitary_first_col u₂ (hu_norm ψ₂ h₂)
  let W : Matrix.unitaryGroup (Fin (m + 1)) ℂ := U₂ * star U₁
  let W_n : Matrix (Fin (n 0)) (Fin (n 0)) ℂ := W.val.submatrix e e
  have hW_unit : W_n ∈ Matrix.unitaryGroup (Fin (n 0)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    change (W_n * W_nᴴ) i j = (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℂ) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_n, Matrix.submatrix_apply,
      Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => W.val (e i) k * star (W.val (e j) k))]
    have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp W.2) (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using h
  let Wfam : ∀ j : Fin 1, Matrix.unitaryGroup (Fin (n j)) ℂ := fun j => match j with | ⟨0, _⟩ => ⟨W_n, hW_unit⟩
  refine ⟨(r₁ : ℂ) * (r₂ : ℂ)⁻¹, Wfam,
    mul_ne_zero (by exact_mod_cast ne_of_gt hr1) (inv_ne_zero (by exact_mod_cast ne_of_gt hr2)), ?_⟩
  funext z
  rw [unitaryActGeneral, tensorMap_mulVecLin_apply]
  have hWu : W.val *ᵥ u₁ = u₂ := by
    have h1 : U₁.valᴴ *ᵥ u₁ = Pi.single 0 1 := by
      ext p
      have hp := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U₁.2) p) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, hU₁] using hp
    have h2 : U₂.val *ᵥ Pi.single 0 1 = u₂ := by
      ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hU₂]
    change (U₂.val * U₁.valᴴ) *ᵥ u₁ = u₂
    rw [← Matrix.mulVec_mulVec, h1, h2]
  have hz_eq := congr_fun hWu (e (z 0))
  have hlhs : ∑ y : (∀ j : Fin 1, Fin (n j)), (∏ j : Fin 1, (Wfam j).val (z j) (y j)) * ψ₁ y =
      (r₁ : ℂ) * (W.val *ᵥ u₁) (e (z 0)) := by
    let eT : Fin (m + 1) ≃ (∀ j : Fin 1, Fin (n j)) :=
      { toFun := fun i j => match j with | ⟨0, _⟩ => e.symm i
        invFun := fun x => e (x 0)
        left_inv := fun i => by simp
        right_inv := fun x => by funext j; fin_cases j; simp }
    rw [← Equiv.sum_comp eT]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Fin.prod_univ_one]
    apply Finset.sum_congr rfl; intro i _
    have hW : (Wfam 0).val (z 0) (eT i 0) = W.val (e (z 0)) i := by simp [Wfam, W_n, eT]
    have hψ : (r₁ : ℂ) * u₁ i = ψ₁ (eT i) := by
      dsimp [u₁, eT]; rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hr1), one_mul]
    rw [hW, ← hψ]; ring
  have hzu2 : z = (fun j => match j with | ⟨0, _⟩ => e.symm (e (z 0))) := by
    funext j; fin_cases j; simp
  rw [hlhs, hz_eq]
  simp only [Pi.smul_apply, smul_eq_mul, u₂]
  rw [← hzu2]; ring

/-- **Spherical Case (`L = 1`, bosons):** `ReducedSpectrumDeterminesLUBoson` holds for `L = 1, n ≥ 1`. -/
public theorem reducedSpectrumDeterminesLU_boson_one {n : ℕ} (hn : 1 ≤ n) :
    ReducedSpectrumDeterminesLUBoson (L := 1) (n := n) (le_refl 1) := by
  intro ψ₁ ψ₂ _ _ h₁ h₂
  refine ⟨fun hspec => ?_, fun ⟨c, U, hc, hact⟩ => by
    refine ⟨U, ?_⟩
    rw [rdmBoson, ← rdmGeneral_unitaryAct ⟨0, le_refl 1⟩ (fun _ => U) ψ₁]
    change rdmGeneral ⟨0, le_refl 1⟩ (unitaryActBoson 1 n U ψ₁) = _
    rw [hact, rdmGeneral_smul _ hc]; rfl⟩
  have hLU := (reducedSpectrumDeterminesLU_distinguishable_one (n := fun _ : Fin 1 => n) hn ψ₁ ψ₂ h₁ h₂).mp
    (fun j => by fin_cases j; exact hspec)
  rcases hLU with ⟨c, U, hc, hact⟩
  refine ⟨c, U 0, hc, ?_⟩
  have heq : (fun _ : Fin 1 => (U 0).val.mulVecLin) = (fun j : Fin 1 => (U j).val.mulVecLin) := by
    funext j; fin_cases j; rfl
  change tensorMap (fun _ : Fin 1 => (U 0).val.mulVecLin) ψ₁ = c • ψ₂
  rw [heq]; exact hact

/-- **Spherical Case (`L = 1`, fermions):** `ReducedSpectrumDeterminesLUFermion` holds for `L = 1, n ≥ 1`. -/
public theorem reducedSpectrumDeterminesLU_fermion_one {n : ℕ} (hn : 1 ≤ n) :
    ReducedSpectrumDeterminesLUFermion (L := 1) (n := n) (le_refl 1) := by
  intro ψ₁ ψ₂ _ _ h₁ h₂
  exact reducedSpectrumDeterminesLU_boson_one hn ψ₁ ψ₂
    (fun σ z => by have hσ : σ = 1 := Subsingleton.elim _ _; subst hσ; rfl)
    (fun σ z => by have hσ : σ = 1 := Subsingleton.elim _ _; subst hσ; rfl) h₁ h₂

/-- Connecting `unnormRDM 0` of a two-particle tensor to `M * Mᴴ`. -/
private theorem unnormRDM_twoParty_zero {n₁ n₂ : ℕ} (ψ : GeneralTensor ![n₁, n₂]) :
    unnormRDM (0 : Fin 2) ψ = twoPartyToMatrix n₁ n₂ ψ * (twoPartyToMatrix n₁ n₂ ψ)ᴴ := by
  ext a b
  change (∑ x : (∀ k : Fin 2, Fin (![n₁, n₂] k)),
      if x 0 = a then ψ x * star (ψ (Function.update x 0 b)) else 0) =
    ∑ j : Fin n₂, twoPartyToMatrix n₁ n₂ ψ a j * star (twoPartyToMatrix n₁ n₂ ψ b j)
  let e : (Fin n₁ × Fin n₂) ≃ (∀ j : Fin 2, Fin (![n₁, n₂] j)) :=
    { toFun := fun ⟨i, j⟩ k => match k with | ⟨0, _⟩ => i | ⟨1, _⟩ => j
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by funext k; fin_cases k <;> rfl }
  let a' : Fin n₁ := a
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · apply Finset.sum_congr rfl; intro j _
    have h0 : e (a', j) 0 = a := rfl
    have hupd : Function.update (e (a', j)) 0 b = e (b, j) := by
      funext k; fin_cases k <;> rfl
    rw [h0, ite_eq_left rfl, hupd]; rfl
  · intro i _ hia; apply Finset.sum_eq_zero; intro j _; simp [e, hia, a']
  · intro h; exact absurd (Finset.mem_univ a') h

/-- Connecting `unitaryActGeneral` on two-particle tensors to `U * M * Vᵀ`. -/
private theorem twoPartyToMatrix_unitaryAct {n₁ n₂ : ℕ}
    (U : Matrix.unitaryGroup (Fin n₁) ℂ) (V : Matrix.unitaryGroup (Fin n₂) ℂ)
    (ψ : GeneralTensor ![n₁, n₂]) :
    twoPartyToMatrix n₁ n₂
        (unitaryActGeneral (n := ![n₁, n₂])
          (fun j => match j with | ⟨0, _⟩ => U | ⟨1, _⟩ => V) ψ) =
      U.val * twoPartyToMatrix n₁ n₂ ψ * V.valᵀ := by
  ext p q
  change tensorMap _ ψ (fun k => match k with | ⟨0, _⟩ => p | ⟨1, _⟩ => q) = _
  rw [tensorMap_mulVecLin_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  have hrhs : ∑ j : Fin n₂, (U.val * twoPartyToMatrix n₁ n₂ ψ) p j * V.val q j =
      ∑ r : Fin n₁, ∑ s : Fin n₂, (U.val p r * V.val q s) *
        ψ (fun k => match k with | ⟨0, _⟩ => r | ⟨1, _⟩ => s) := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _
    change U.val p r * ψ (fun k => match k with | ⟨0, _⟩ => r | ⟨1, _⟩ => s) * V.val q s = _
    ring
  rw [hrhs, ← Fintype.sum_prod_type']
  let e : (Fin n₁ × Fin n₂) ≃ (∀ j : Fin 2, Fin (![n₁, n₂] j)) :=
    { toFun := fun x k => match k with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
      invFun := fun y => (y 0, y 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by funext k; fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; rintro ⟨r, s⟩ _
  simp only [Fin.prod_univ_two]
  dsimp [e]
  congr 1

/-- **Spherical Case (`L = 2`, distinguishable):** spectra of reduced density matrices determine
LU equivalence on `H₁ ⊗ H₂`. -/
public theorem reducedSpectrumDeterminesLU_distinguishable_two (n₁ n₂ : ℕ) :
    ReducedSpectrumDeterminesLUGeneral ![n₁, n₂] := by
  intro ψ₁ ψ₂ h₁ h₂
  refine ⟨fun hspec => ?_, fun hLU => sameSpectrum_of_luEquivGeneral hLU⟩
  rcases hspec 0 with ⟨U, hU⟩
  let U1 : Matrix.unitaryGroup (Fin n₁) ℂ := U
  let r₁ : ℝ := Real.sqrt (tensorNormSq ψ₁)
  let r₂ : ℝ := Real.sqrt (tensorNormSq ψ₂)
  have hr1 : 0 < r₁ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₁).mpr h₁)
  have hr2 : 0 < r₂ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₂).mpr h₂)
  let M₁ : Matrix (Fin n₁) (Fin n₂) ℂ := ((r₁ : ℂ)⁻¹) • (U1.val * twoPartyToMatrix n₁ n₂ ψ₁)
  let M₂ : Matrix (Fin n₁) (Fin n₂) ℂ := ((r₂ : ℂ)⁻¹) • twoPartyToMatrix n₁ n₂ ψ₂
  have hgram : M₁ * M₁ᴴ = M₂ * M₂ᴴ := by
    let R₁ : Matrix (Fin n₁) (Fin n₁) ℂ := rdmGeneral (0 : Fin 2) ψ₁
    let R₂ : Matrix (Fin n₁) (Fin n₁) ℂ := rdmGeneral (0 : Fin 2) ψ₂
    have hrdm1 : R₁ =
        ((tensorNormSq ψ₁ : ℂ)⁻¹) • (twoPartyToMatrix n₁ n₂ ψ₁ * (twoPartyToMatrix n₁ n₂ ψ₁)ᴴ) :=
      congrArg (((tensorNormSq ψ₁ : ℂ)⁻¹) • ·) (unnormRDM_twoParty_zero ψ₁)
    have hrdm2 : R₂ =
        ((tensorNormSq ψ₂ : ℂ)⁻¹) • (twoPartyToMatrix n₁ n₂ ψ₂ * (twoPartyToMatrix n₁ n₂ ψ₂)ᴴ) :=
      congrArg (((tensorNormSq ψ₂ : ℂ)⁻¹) • ·) (unnormRDM_twoParty_zero ψ₂)
    have h1 : M₁ * M₁ᴴ = U1.val * R₁ * U1.valᴴ := by
      rw [hrdm1]
      simp only [M₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
      congr 1
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv]; congr 1
      exact_mod_cast Real.mul_self_sqrt (le_of_lt ((tensorNormSq_pos_iff ψ₁).mpr h₁))
    have h2 : M₂ * M₂ᴴ = R₂ := by
      rw [hrdm2]
      simp only [M₂, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv]; congr 1
      exact_mod_cast Real.mul_self_sqrt (le_of_lt ((tensorNormSq_pos_iff ψ₂).mpr h₂))
    rw [h1, h2]; exact hU
  obtain ⟨V, hV⟩ := exists_unitary_mul_transpose_of_gram_eq M₁ M₂ hgram
  refine ⟨(r₁ : ℂ) * (r₂ : ℂ)⁻¹, fun j => match j with | ⟨0, _⟩ => U1 | ⟨1, _⟩ => V,
    mul_ne_zero (by exact_mod_cast ne_of_gt hr1) (inv_ne_zero (by exact_mod_cast ne_of_gt hr2)), ?_⟩
  apply (twoPartyToMatrix n₁ n₂).injective
  rw [twoPartyToMatrix_unitaryAct U1 V ψ₁, map_smul]
  have h1 := congrArg ((r₁ : ℂ) • ·) hV
  simp only [M₁, M₂, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hr1 : (r₁ : ℂ) ≠ 0), one_smul] at h1
  exact h1

/-- Connecting `unnormRDM 0` of a two-boson / two-fermion tensor to `M * Mᴴ`. -/
private theorem unnormRDM_twoBoson_zero {n : ℕ} (ψ : BosonTensor 2 n) :
    unnormRDM (n := fun _ : Fin 2 => n) (0 : Fin 2) ψ =
      twoBosonToMatrix n ψ * (twoBosonToMatrix n ψ)ᴴ := by
  ext a b
  simp only [unnormRDM, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun ⟨i, j⟩ => ![i, j], invFun := fun x => (x 0, x 1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun x => by funext k; fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl; intro j _
    have h0 : e (a, j) 0 = a := rfl
    have hupd : Function.update (e (a, j)) 0 b = e (b, j) := by
      funext k; fin_cases k <;> rfl
    rw [h0, ite_eq_left rfl, hupd]; rfl
  · intro i _ hia; apply Finset.sum_eq_zero; intro j _; simp [e, hia]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Connecting `unitaryActBoson 2 n` to `U * M * Uᵀ`. -/
private theorem twoBosonToMatrix_unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (ψ : BosonTensor 2 n) :
    twoBosonToMatrix n (unitaryActBoson 2 n U ψ) = U.val * twoBosonToMatrix n ψ * U.valᵀ := by
  ext p q
  change tensorMap (fun _ : Fin 2 => U.val.mulVecLin) ψ ![p, q] = _
  rw [tensorMap_mulVecLin_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  have hrhs : ∑ j : Fin n, (U.val * twoBosonToMatrix n ψ) p j * U.val q j =
      ∑ r : Fin n, ∑ s : Fin n, (U.val p r * U.val q s) * ψ ![r, s] := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _
    change U.val p r * ψ ![r, s] * U.val q s = _; ring
  rw [hrhs, ← Fintype.sum_prod_type']
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun x => ![x.1, x.2], invFun := fun y => (y 0, y 1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun y => by funext k; fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; rintro ⟨r, s⟩ _
  simp only [Fin.prod_univ_two]
  dsimp [e]

/-- Permutation matrix `P_σ` in `Matrix.unitaryGroup (Fin n) ℂ`. -/
private def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j => if σ i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    change ((Matrix.of fun i j => if σ i = j then (1 : ℂ) else 0) *
        (Matrix.of fun i j => if σ i = j then (1 : ℂ) else 0)ᴴ) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := σ.injective.ne (Ne.symm hij)
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- If two real-diagonal matrices `diagonal a` and `diagonal b` have equal characteristic
polynomials, then `a` and `b` agree up to a permutation `σ : Equiv.Perm (Fin n)`. -/
private theorem exists_perm_of_diagonal_charpoly_eq {n : ℕ} (a b : Fin n → ℝ)
    (hchar : (Matrix.diagonal (fun i => (a i : ℂ))).charpoly =
      (Matrix.diagonal (fun i => (b i : ℂ))).charpoly) :
    ∃ σ : Equiv.Perm (Fin n), a ∘ σ = b := by
  have hroots : Multiset.map (fun i : Fin n => (a i : ℂ)) Finset.univ.val =
      Multiset.map (fun i : Fin n => (b i : ℂ)) Finset.univ.val := by
    have ha : (Matrix.diagonal (fun i => (a i : ℂ))).charpoly.roots =
        Multiset.map (fun i : Fin n => (a i : ℂ)) Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hb : (Matrix.diagonal (fun i => (b i : ℂ))).charpoly.roots =
        Multiset.map (fun i : Fin n => (b i : ℂ)) Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [← ha, ← hb, hchar]
  have hreal : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
    have := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using this
  -- Build a bijection fiberwise from equal cardinalities of fibers
  have hcard_eq (r : ℝ) : (Finset.univ.filter (fun i : Fin n => a i = r)).card =
      (Finset.univ.filter (fun i : Fin n => b i = r)).card := by
    have hc (f : Fin n → ℝ) : (Finset.univ.filter (fun i : Fin n => f i = r)).card =
        Multiset.count r (Multiset.map f Finset.univ.val) := by
      rw [Multiset.count_map]
      change (Finset.univ.val.filter fun i => f i = r).card = (Finset.univ.val.filter fun i => r = f i).card
      congr 1
      simp only [eq_comm]
    rw [hc a, hc b, hreal]
  have hfib (r : ℝ) : Nonempty ({i : Fin n // b i = r} ≃ {i : Fin n // a i = r}) := by
    apply Fintype.card_eq.mp
    have hc1 : Fintype.card {i : Fin n // b i = r} = (Finset.univ.filter (fun i => b i = r)).card :=
      Fintype.card_subtype _
    have hc2 : Fintype.card {i : Fin n // a i = r} = (Finset.univ.filter (fun i => a i = r)).card :=
      Fintype.card_subtype _
    rw [hc1, hc2, hcard_eq r]
  let eqv (r : ℝ) : {i : Fin n // b i = r} ≃ {i : Fin n // a i = r} := Classical.choice (hfib r)
  let fwd : Fin n → Fin n := fun j => (eqv (b j) ⟨j, rfl⟩).1
  let bwd : Fin n → Fin n := fun i => ((eqv (a i)).symm ⟨i, rfl⟩).1
  have hfwd_val (j : Fin n) : a (fwd j) = b j := (eqv (b j) ⟨j, rfl⟩).2
  have hbwd_val (i : Fin n) : b (bwd i) = a i := ((eqv (a i)).symm ⟨i, rfl⟩).2
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, funext hfwd_val⟩
  · intro j
    have h1 : a (fwd j) = b j := hfwd_val j
    dsimp [bwd]
    have hsub : (⟨fwd j, h1⟩ : {i : Fin n // a i = b j}) = eqv (b j) ⟨j, rfl⟩ := rfl
    have hcast : ∀ (r₁ r₂ : ℝ) (_ : r₁ = r₂) (hr₁ : a (fwd j) = r₁) (hr₂ : a (fwd j) = r₂),
        ((eqv r₁).symm ⟨fwd j, hr₁⟩).1 = ((eqv r₂).symm ⟨fwd j, hr₂⟩).1 := by
      rintro _ _ rfl _ _; rfl
    rw [hcast (a (fwd j)) (b j) h1 rfl h1, hsub, Equiv.symm_apply_apply]
  · intro i
    have h1 : b (bwd i) = a i := hbwd_val i
    dsimp [fwd]
    have hsub : (⟨bwd i, h1⟩ : {j : Fin n // b j = a i}) = (eqv (a i)).symm ⟨i, rfl⟩ := rfl
    have hcast : ∀ (r₁ r₂ : ℝ) (_ : r₁ = r₂) (hr₁ : b (bwd i) = r₁) (hr₂ : b (bwd i) = r₂),
        (eqv r₁ ⟨bwd i, hr₁⟩).1 = (eqv r₂ ⟨bwd i, hr₂⟩).1 := by
      rintro _ _ rfl _ _; rfl
    rw [hcast (b (bwd i)) (a i) h1 rfl h1, hsub, Equiv.apply_symm_apply]

/-- **Spherical Case (`L = 2`, bosons):** spectra of single-particle reduced density matrices
determine LU equivalence on `S² ℂⁿ`. -/
public theorem reducedSpectrumDeterminesLU_boson_two (n : ℕ) :
    ReducedSpectrumDeterminesLUBoson (L := 2) (n := n) (by omega) := by
  intro ψ₁ ψ₂ hsym₁ hsym₂ h₁ h₂
  refine ⟨fun hspec => ?_, fun ⟨c, U, hc, hact⟩ => by
    refine ⟨U, ?_⟩
    rw [rdmBoson, ← rdmGeneral_unitaryAct ⟨0, by omega⟩ (fun _ => U) ψ₁]
    change rdmGeneral ⟨0, by omega⟩ (unitaryActBoson 2 n U ψ₁) = _
    rw [hact, rdmGeneral_smul _ hc]; rfl⟩
  let r₁ : ℝ := Real.sqrt (tensorNormSq ψ₁)
  let r₂ : ℝ := Real.sqrt (tensorNormSq ψ₂)
  have hr1 : 0 < r₁ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₁).mpr h₁)
  have hr2 : 0 < r₂ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₂).mpr h₂)
  let M₁ : Matrix (Fin n) (Fin n) ℂ := ((r₁ : ℂ)⁻¹) • twoBosonToMatrix n ψ₁
  let M₂ : Matrix (Fin n) (Fin n) ℂ := ((r₂ : ℂ)⁻¹) • twoBosonToMatrix n ψ₂
  have hSymm_of (ψ : BosonTensor 2 n) (hs : IsSymmetricTensor ψ) : (twoBosonToMatrix n ψ).IsSymm := by
    ext i j
    change ψ ![j, i] = ψ ![i, j]
    have h := hs (Equiv.swap (0 : Fin 2) 1) ![i, j]
    have harg : (fun k : Fin 2 => ![i, j] (Equiv.swap 0 1 k)) = ![j, i] := by
      funext k; fin_cases k <;> rfl
    rwa [harg] at h
  have hM1S : M₁.IsSymm := by
    ext i j
    have h : twoBosonToMatrix n ψ₁ j i = twoBosonToMatrix n ψ₁ i j :=
      congr_fun (congr_fun (hSymm_of ψ₁ hsym₁).eq i) j
    change ((r₁ : ℂ)⁻¹) * twoBosonToMatrix n ψ₁ j i = ((r₁ : ℂ)⁻¹) * twoBosonToMatrix n ψ₁ i j
    rw [h]
  have hM2S : M₂.IsSymm := by
    ext i j
    have h : twoBosonToMatrix n ψ₂ j i = twoBosonToMatrix n ψ₂ i j :=
      congr_fun (congr_fun (hSymm_of ψ₂ hsym₂).eq i) j
    change ((r₂ : ℂ)⁻¹) * twoBosonToMatrix n ψ₂ j i = ((r₂ : ℂ)⁻¹) * twoBosonToMatrix n ψ₂ i j
    rw [h]
  obtain ⟨Q₁, d₁, hd1_nn, hQ1⟩ := exists_takagi_factorization n M₁ hM1S
  obtain ⟨Q₂, d₂, hd2_nn, hQ2⟩ := exists_takagi_factorization n M₂ hM2S
  -- M_i M_iᴴ = rdmBoson ψ_i, so D_1² and D_2² have equal charpoly!
  have hM_rdm (ψ : BosonTensor 2 n) (hψ : ψ ≠ 0) :
      (((Real.sqrt (tensorNormSq ψ) : ℂ)⁻¹) • twoBosonToMatrix n ψ) *
        ((((Real.sqrt (tensorNormSq ψ) : ℂ)⁻¹) • twoBosonToMatrix n ψ))ᴴ =
      rdmBoson (by omega : 1 ≤ 2) ψ := by
    have h0 : unnormRDM (n := fun _ : Fin 2 => n) ⟨0, by omega⟩ ψ =
        twoBosonToMatrix n ψ * (twoBosonToMatrix n ψ)ᴴ := unnormRDM_twoBoson_zero ψ
    rw [rdmBoson, rdmGeneral, h0]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv]; congr 1
    exact_mod_cast Real.mul_self_sqrt (le_of_lt ((tensorNormSq_pos_iff ψ).mpr hψ))
  have hD_sq (Q : Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
      (hQ : Q.val * M * Q.valᵀ = Matrix.diagonal (fun i => (d i : ℂ))) :
      Q.val * (M * Mᴴ) * Q.valᴴ = Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
    have hQT_conj : (Q.valᵀ) * (Q.valᵀ)ᴴ = 1 := by
      have h1 : Q.valᴴ * Q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
      exact h2
    have hmul : (Q.val * M * Q.valᵀ) * (Q.val * M * Q.valᵀ)ᴴ = Q.val * (M * Mᴴ) * Q.valᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc
        Q.val * (M * (Q.valᵀ * ((Q.valᵀ)ᴴ * (Mᴴ * Q.valᴴ))))
          = Q.val * (M * ((Q.valᵀ * (Q.valᵀ)ᴴ) * (Mᴴ * Q.valᴴ))) := by simp only [Matrix.mul_assoc]
        _ = Q.val * (M * (Mᴴ * Q.valᴴ)) := by rw [hQT_conj, Matrix.one_mul]
    rw [← hmul, hQ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, sq]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hchar : (Matrix.diagonal (fun i => ((d₁ i ^ 2 : ℝ) : ℂ))).charpoly =
      (Matrix.diagonal (fun i => ((d₂ i ^ 2 : ℝ) : ℂ))).charpoly := by
    have h1 := hD_sq Q₁ M₁ d₁ hQ1
    have h2 := hD_sq Q₂ M₂ d₂ hQ2
    rw [hM_rdm ψ₁ h₁] at h1
    rw [hM_rdm ψ₂ h₂] at h2
    have hc1 : (Matrix.diagonal (fun i => ((d₁ i ^ 2 : ℝ) : ℂ))).charpoly =
        (rdmBoson (by omega : 1 ≤ 2) ψ₁).charpoly := by
      have hq : Q₁.valᴴ * Q₁.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₁.2
      rw [← h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    have hc2 : (Matrix.diagonal (fun i => ((d₂ i ^ 2 : ℝ) : ℂ))).charpoly =
        (rdmBoson (by omega : 1 ≤ 2) ψ₂).charpoly := by
      have hq : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
      rw [← h2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    rw [hc1, hc2]
    exact (sameHermitianSpectrum_iff_charpoly (rdmGeneral_isHermitian _ ψ₁)
      (rdmGeneral_isHermitian _ ψ₂)).mp hspec
  obtain ⟨σ, hσ⟩ := exists_perm_of_diagonal_charpoly_eq (fun i => d₁ i ^ 2) (fun i => d₂ i ^ 2) hchar
  have hd_eq (i : Fin n) : d₁ (σ i) = d₂ i := by
    have hsq : d₁ (σ i) ^ 2 = d₂ i ^ 2 := congr_fun hσ i
    nlinarith [hd1_nn (σ i), hd2_nn i]
  let P := permUnitary σ
  have hPD : P.val * Matrix.diagonal (fun i => (d₁ i : ℂ)) * P.valᵀ =
      Matrix.diagonal (fun i => (d₂ i : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, permUnitary, Matrix.of_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp [hd_eq i]
        · have hne : σ i ≠ σ j := σ.injective.ne hij
          simp [hij, hne]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let W : Matrix.unitaryGroup (Fin n) ℂ := star Q₂ * P * Q₁
  have hWM : W.val * M₁ * W.valᵀ = M₂ := by
    have hQ2_mul : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
    have hQ2T_mul : Q₂.valᵀ * (Q₂.valᴴ)ᵀ = 1 := by
      have h1 : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
      have h := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h; exact h
    have hWT : W.valᵀ = Q₁.valᵀ * P.valᵀ * (Q₂.valᴴ)ᵀ := by
      change (Q₂.valᴴ * P.val * Q₁.val)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    change (Q₂.valᴴ * P.val * Q₁.val) * M₁ * W.valᵀ = M₂
    rw [hWT]
    calc
      Q₂.valᴴ * P.val * Q₁.val * M₁ * (Q₁.valᵀ * P.valᵀ * (Q₂.valᴴ)ᵀ)
        = Q₂.valᴴ * (P.val * (Q₁.val * M₁ * Q₁.valᵀ) * P.valᵀ) * (Q₂.valᴴ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q₂.valᴴ * (Q₂.val * M₂ * Q₂.valᵀ) * (Q₂.valᴴ)ᵀ := by rw [hQ1, hPD, ← hQ2]
      _ = (Q₂.valᴴ * Q₂.val) * M₂ * (Q₂.valᵀ * (Q₂.valᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = M₂ := by rw [hQ2_mul, hQ2T_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(r₁ : ℂ) * (r₂ : ℂ)⁻¹, W,
    mul_ne_zero (by exact_mod_cast ne_of_gt hr1) (inv_ne_zero (by exact_mod_cast ne_of_gt hr2)), ?_⟩
  apply (twoBosonToMatrix n).injective
  rw [twoBosonToMatrix_unitaryAct, map_smul]
  have h1 := congrArg ((r₁ : ℂ) • ·) hWM
  simp only [M₁, M₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hr1 : (r₁ : ℂ) ≠ 0), one_smul] at h1
  exact h1

/-- **Spherical Case (`L = 2`, fermions):** spectra of single-particle reduced density matrices
determine LU equivalence on `Λ² ℂⁿ`. -/
public theorem reducedSpectrumDeterminesLU_fermion_two (n : ℕ) :
    ReducedSpectrumDeterminesLUFermion (L := 2) (n := n) (by omega) := by
  intro ψ₁ ψ₂ halt₁ halt₂ h₁ h₂
  refine ⟨fun hspec => ?_, fun ⟨c, U, hc, hact⟩ => by
    refine ⟨U, ?_⟩
    rw [rdmFermion, ← rdmGeneral_unitaryAct ⟨0, by omega⟩ (fun _ => U) ψ₁]
    change rdmGeneral ⟨0, by omega⟩ (unitaryActFermion 2 n U ψ₁) = _
    rw [hact, rdmGeneral_smul _ hc]; rfl⟩
  let r₁ : ℝ := Real.sqrt (tensorNormSq ψ₁)
  let r₂ : ℝ := Real.sqrt (tensorNormSq ψ₂)
  have hr1 : 0 < r₁ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₁).mpr h₁)
  have hr2 : 0 < r₂ := Real.sqrt_pos.mpr ((tensorNormSq_pos_iff ψ₂).mpr h₂)
  let M₁ : Matrix (Fin n) (Fin n) ℂ := ((r₁ : ℂ)⁻¹) • twoFermionToMatrix n ψ₁
  let M₂ : Matrix (Fin n) (Fin n) ℂ := ((r₂ : ℂ)⁻¹) • twoFermionToMatrix n ψ₂
  have hSkew_of (ψ : FermionTensor 2 n) (ha : IsAlternatingTensor ψ) :
      (twoFermionToMatrix n ψ)ᵀ = -(twoFermionToMatrix n ψ) := by
    ext i j
    change ψ ![j, i] = -ψ ![i, j]
    have h := ha (Equiv.swap (0 : Fin 2) 1) ![i, j]
    have harg : (fun k : Fin 2 => ![i, j] (Equiv.swap 0 1 k)) = ![j, i] := by
      funext k; fin_cases k <;> rfl
    rw [harg] at h; simpa using h
  have hM1Sk : M₁ᵀ = -M₁ := by
    ext i j
    have h := congr_fun (congr_fun (hSkew_of ψ₁ halt₁) i) j
    simpa [M₁] using congrArg (((r₁ : ℂ)⁻¹) * ·) h
  have hM2Sk : M₂ᵀ = -M₂ := by
    ext i j
    have h := congr_fun (congr_fun (hSkew_of ψ₂ halt₂) i) j
    simpa [M₂] using congrArg (((r₂ : ℂ)⁻¹) * ·) h
  obtain ⟨Q₁, s₁, hs1_nn, hQ1⟩ := exists_youla_normal_form n M₁ hM1Sk
  obtain ⟨Q₂, s₂, hs2_nn, hQ2⟩ := exists_youla_normal_form n M₂ hM2Sk
  let diagOf (s : Fin (n / 2) → ℝ) : Fin n → ℝ := fun i =>
    if h : i.val / 2 < n / 2 then (s ⟨i.val / 2, h⟩) ^ 2 else 0
  have hM_rdm (ψ : FermionTensor 2 n) (hψ : ψ ≠ 0) :
      (((Real.sqrt (tensorNormSq ψ) : ℂ)⁻¹) • twoFermionToMatrix n ψ) *
        ((((Real.sqrt (tensorNormSq ψ) : ℂ)⁻¹) • twoFermionToMatrix n ψ))ᴴ =
      rdmFermion (by omega : 1 ≤ 2) ψ := by
    have h0 : unnormRDM (n := fun _ : Fin 2 => n) ⟨0, by omega⟩ ψ =
        twoFermionToMatrix n ψ * (twoFermionToMatrix n ψ)ᴴ := unnormRDM_twoBoson_zero ψ
    rw [rdmFermion, rdmGeneral, h0]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv]; congr 1
    exact_mod_cast Real.mul_self_sqrt (le_of_lt ((tensorNormSq_pos_iff ψ).mpr hψ))
  have hY_sq (Q : Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
      (s : Fin (n / 2) → ℝ) (hQ : Q.val * M * Q.valᵀ = youlaBlock s) :
      Q.val * (M * Mᴴ) * Q.valᴴ = Matrix.diagonal (fun i => (diagOf s i : ℂ)) := by
    have hQT_conj : (Q.valᵀ) * (Q.valᵀ)ᴴ = 1 := by
      have h1 : Q.valᴴ * Q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h2; exact h2
    have hmul : (Q.val * M * Q.valᵀ) * (Q.val * M * Q.valᵀ)ᴴ = Q.val * (M * Mᴴ) * Q.valᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc
        Q.val * (M * (Q.valᵀ * ((Q.valᵀ)ᴴ * (Mᴴ * Q.valᴴ))))
          = Q.val * (M * ((Q.valᵀ * (Q.valᵀ)ᴴ) * (Mᴴ * Q.valᴴ))) := by simp only [Matrix.mul_assoc]
        _ = Q.val * (M * (Mᴴ * Q.valᴴ)) := by rw [hQT_conj, Matrix.one_mul]
    rw [← hmul, hQ, youlaBlock_mul_conjTranspose]
    congr 1; funext i; dsimp [diagOf]; split_ifs <;> simp
  have hchar : (Matrix.diagonal (fun i => (diagOf s₁ i : ℂ))).charpoly =
      (Matrix.diagonal (fun i => (diagOf s₂ i : ℂ))).charpoly := by
    have h1 := hY_sq Q₁ M₁ s₁ hQ1
    have h2 := hY_sq Q₂ M₂ s₂ hQ2
    rw [hM_rdm ψ₁ h₁] at h1
    rw [hM_rdm ψ₂ h₂] at h2
    have hc1 : (Matrix.diagonal (fun i => (diagOf s₁ i : ℂ))).charpoly =
        (rdmFermion (by omega : 1 ≤ 2) ψ₁).charpoly := by
      have hq : Q₁.valᴴ * Q₁.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₁.2
      rw [← h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    have hc2 : (Matrix.diagonal (fun i => (diagOf s₂ i : ℂ))).charpoly =
        (rdmFermion (by omega : 1 ≤ 2) ψ₂).charpoly := by
      have hq : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
      rw [← h2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    rw [hc1, hc2]
    exact (sameHermitianSpectrum_iff_charpoly (rdmGeneral_isHermitian _ ψ₁)
      (rdmGeneral_isHermitian _ ψ₂)).mp hspec
  -- Equal fiber cardinalities for diagOf s₁ and diagOf s₂ imply equal fiber cardinalities for s₁² and s₂²!
  obtain ⟨τ, hτ⟩ := exists_perm_of_diagonal_charpoly_eq (diagOf s₁) (diagOf s₂) hchar
  have hcard_s (r : ℝ) : (Finset.univ.filter (fun k : Fin (n / 2) => s₁ k ^ 2 = r)).card =
      (Finset.univ.filter (fun k : Fin (n / 2) => s₂ k ^ 2 = r)).card := by
    have hfull (s : Fin (n / 2) → ℝ) :
        (Finset.univ.filter (fun i : Fin n => diagOf s i = r)).card =
          2 * (Finset.univ.filter (fun k : Fin (n / 2) => s k ^ 2 = r)).card +
            if n % 2 = 1 ∧ (0 : ℝ) = r then 1 else 0 := by
      have hsplit : Finset.univ.filter (fun i : Fin n => diagOf s i = r) =
          (Finset.univ.filter (fun i : Fin n => i.val / 2 < n / 2 ∧ diagOf s i = r)) ∪
          (Finset.univ.filter (fun i : Fin n => ¬ i.val / 2 < n / 2 ∧ diagOf s i = r)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : i.val / 2 < n / 2 <;> simp [h]
      rw [hsplit, Finset.card_union_of_disjoint]
      · congr 1
        · have hbij : (Finset.univ.filter (fun i : Fin n => i.val / 2 < n / 2 ∧ diagOf s i = r)).card =
              ((Finset.univ.filter (fun k : Fin (n / 2) => s k ^ 2 = r)) ×ˢ
                (Finset.univ : Finset (Fin 2))).card := by
            refine Finset.card_bij (fun i hi =>
                (⟨i.val / 2, (Finset.mem_filter.mp hi).2.1⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩))
              ?_ ?_ ?_
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨hdiv, hval⟩
              simp only [diagOf, hdiv, ↓reduceDIte] at hval
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, Finset.mem_univ _⟩
            · intro i₁ _ i₂ _ heq
              have h1 := congrArg (fun p : Fin (n / 2) × Fin 2 => p.1.val) heq
              have h2 := congrArg (fun p : Fin (n / 2) × Fin 2 => p.2.val) heq
              dsimp at h1 h2; exact Fin.ext (by omega)
            · rintro ⟨k, b⟩ hkb
              have hk := (Finset.mem_filter.mp (Finset.mem_product.mp hkb).1).2
              refine ⟨⟨2 * k.val + b.val, by have := k.isLt; have := b.isLt; omega⟩, ?_, ?_⟩
              · have hdiv : (2 * k.val + b.val) / 2 < n / 2 := by have := k.isLt; have := b.isLt; omega
                have hidx : (⟨(2 * k.val + b.val) / 2, hdiv⟩ : Fin (n / 2)) = k :=
                  Fin.ext (by dsimp; have := b.isLt; omega)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv, ?_⟩
                simp only [diagOf, hdiv, ↓reduceDIte, hidx, hk]
              · ext <;> dsimp <;> have := b.isLt <;> omega
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
        · by_cases hodd : n % 2 = 1 ∧ (0 : ℝ) = r
          · rw [ite_eq_left hodd]
            have hsing : Finset.univ.filter (fun i : Fin n => ¬ i.val / 2 < n / 2 ∧ diagOf s i = r) =
                {⟨n - 1, by omega⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hndiv, _⟩; exact Fin.ext (by dsimp; have := i.isLt; omega)
              · intro hi; subst hi
                have hndiv : ¬ (n - 1) / 2 < n / 2 := by omega
                exact ⟨hndiv, by simp [diagOf, hndiv, hodd.2]⟩
            rw [hsing, Finset.card_singleton]
          · rw [ite_eq_right hodd]
            apply Finset.card_eq_zero.mpr
            rw [Finset.filter_eq_empty_iff]
            rintro i _ ⟨hndiv, hval⟩
            simp only [diagOf, hndiv, ↓reduceDIte] at hval
            have := i.isLt
            exact hodd ⟨by omega, hval⟩
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
    have htot : (Finset.univ.filter (fun i : Fin n => diagOf s₁ i = r)).card =
        (Finset.univ.filter (fun i : Fin n => diagOf s₂ i = r)).card := by
      refine Finset.card_bij (fun i _ => τ.symm i) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := congr_fun hτ (τ.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm.trans h1⟩
      · intro _ _ _ _ h; exact τ.symm.injective h
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := congr_fun hτ j
        exact ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans h1⟩, by simp⟩
    rw [hfull s₁, hfull s₂] at htot
    omega
  -- Build a block permutation σ : Equiv.Perm (Fin (n / 2)) with s₁ ∘ σ = s₂
  have hfib (r : ℝ) : Nonempty ({k : Fin (n / 2) // s₂ k ^ 2 = r} ≃ {k : Fin (n / 2) // s₁ k ^ 2 = r}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard_s r]
  let eqv (r : ℝ) : {k : Fin (n / 2) // s₂ k ^ 2 = r} ≃ {k : Fin (n / 2) // s₁ k ^ 2 = r} :=
    Classical.choice (hfib r)
  let fwd : Fin (n / 2) → Fin (n / 2) := fun j => (eqv (s₂ j ^ 2) ⟨j, rfl⟩).1
  let bwd : Fin (n / 2) → Fin (n / 2) := fun i => ((eqv (s₁ i ^ 2)).symm ⟨i, rfl⟩).1
  have hfwd_val (j : Fin (n / 2)) : s₁ (fwd j) ^ 2 = s₂ j ^ 2 := (eqv (s₂ j ^ 2) ⟨j, rfl⟩).2
  have hbwd_val (i : Fin (n / 2)) : s₂ (bwd i) ^ 2 = s₁ i ^ 2 := ((eqv (s₁ i ^ 2)).symm ⟨i, rfl⟩).2
  let σ : Equiv.Perm (Fin (n / 2)) :=
    { toFun := fwd, invFun := bwd,
      left_inv := fun j => by
        have h1 : s₁ (fwd j) ^ 2 = s₂ j ^ 2 := hfwd_val j
        dsimp [bwd]
        have hcast : ∀ (r₁ r₂ : ℝ) (_ : r₁ = r₂) (hr₁ : s₁ (fwd j) ^ 2 = r₁) (hr₂ : s₁ (fwd j) ^ 2 = r₂),
            ((eqv r₁).symm ⟨fwd j, hr₁⟩).1 = ((eqv r₂).symm ⟨fwd j, hr₂⟩).1 := by
          rintro _ _ rfl _ _; rfl
        rw [hcast (s₁ (fwd j) ^ 2) (s₂ j ^ 2) h1 rfl h1]
        change ((eqv (s₂ j ^ 2)).symm (eqv (s₂ j ^ 2) ⟨j, rfl⟩)).1 = j
        rw [Equiv.symm_apply_apply]
      right_inv := fun i => by
        have h1 : s₂ (bwd i) ^ 2 = s₁ i ^ 2 := hbwd_val i
        dsimp [fwd]
        have hcast : ∀ (r₁ r₂ : ℝ) (_ : r₁ = r₂) (hr₁ : s₂ (bwd i) ^ 2 = r₁) (hr₂ : s₂ (bwd i) ^ 2 = r₂),
            (eqv r₁ ⟨bwd i, hr₁⟩).1 = (eqv r₂ ⟨bwd i, hr₂⟩).1 := by
          rintro _ _ rfl _ _; rfl
        rw [hcast (s₂ (bwd i) ^ 2) (s₁ i ^ 2) h1 rfl h1]
        change (eqv (s₁ i ^ 2) ((eqv (s₁ i ^ 2)).symm ⟨i, rfl⟩)).1 = i
        rw [Equiv.apply_symm_apply] }
  have hs_eq (k : Fin (n / 2)) : s₁ (σ k) = s₂ k := by
    have hsq : s₁ (σ k) ^ 2 = s₂ k ^ 2 := hfwd_val k
    nlinarith [hs1_nn (σ k), hs2_nn k]
  -- Lift σ to a block-pair permutation π ∈ Equiv.Perm (Fin n)
  let π_fun (σ' : Equiv.Perm (Fin (n / 2))) (i : Fin n) : Fin n :=
    if h : i.val / 2 < n / 2 then ⟨2 * (σ' ⟨i.val / 2, h⟩).val + i.val % 2, by
      have := (σ' ⟨i.val / 2, h⟩).isLt; omega⟩ else i
  let π : Equiv.Perm (Fin n) :=
    { toFun := π_fun σ, invFun := π_fun σ.symm,
      left_inv := fun i => by
        dsimp [π_fun]; by_cases h : i.val / 2 < n / 2
        · simp only [h, ↓reduceDIte]
          have h' : (2 * (σ ⟨i.val / 2, h⟩).val + i.val % 2) / 2 < n / 2 := by
            have := (σ ⟨i.val / 2, h⟩).isLt; omega
          simp only [h', ↓reduceDIte]
          have hidx : (⟨(2 * (σ ⟨i.val / 2, h⟩).val + i.val % 2) / 2, h'⟩ : Fin (n / 2)) =
              σ ⟨i.val / 2, h⟩ := Fin.ext (by dsimp; omega)
          apply Fin.ext; dsimp
          have hv : (σ.symm ⟨(2 * (σ ⟨i.val / 2, h⟩).val + i.val % 2) / 2, h'⟩).val = i.val / 2 := by
            rw [hidx, Equiv.symm_apply_apply]
          rw [hv]; omega
        · simp [h]
      right_inv := fun i => by
        dsimp [π_fun]; by_cases h : i.val / 2 < n / 2
        · simp only [h, ↓reduceDIte]
          have h' : (2 * (σ.symm ⟨i.val / 2, h⟩).val + i.val % 2) / 2 < n / 2 := by
            have := (σ.symm ⟨i.val / 2, h⟩).isLt; omega
          simp only [h', ↓reduceDIte]
          have hidx : (⟨(2 * (σ.symm ⟨i.val / 2, h⟩).val + i.val % 2) / 2, h'⟩ : Fin (n / 2)) =
              σ.symm ⟨i.val / 2, h⟩ := Fin.ext (by dsimp; omega)
          apply Fin.ext; dsimp
          have hv : (σ ⟨(2 * (σ.symm ⟨i.val / 2, h⟩).val + i.val % 2) / 2, h'⟩).val = i.val / 2 := by
            rw [hidx, Equiv.apply_symm_apply]
          rw [hv]; omega
        · simp [h] }
  let P := permUnitary π
  have hPY : P.val * youlaBlock s₁ * P.valᵀ = youlaBlock s₂ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (π j)]
    · rw [Finset.sum_eq_single (π i)]
      · simp only [↓reduceIte, one_mul, mul_one, youlaBlock, Matrix.of_apply]
        have hπ_prop (t : Fin n) :
            (π t).val % 2 = t.val % 2 ∧
            ((π t).val / 2 < n / 2 ↔ t.val / 2 < n / 2) := by
          dsimp [π, π_fun]
          by_cases h : t.val / 2 < n / 2
          · simp only [h, ↓reduceDIte]
            have := (σ ⟨t.val / 2, h⟩).isLt
            exact ⟨by omega, by simp; omega⟩
          · simp [h]
        have hpair_iff (a b : Fin n) :
            ((π a).val % 2 = 0 ∧ (π b).val = (π a).val + 1) ↔ (a.val % 2 = 0 ∧ b.val = a.val + 1) := by
          constructor
          · rintro ⟨ha0, hba⟩
            have ha0' : a.val % 2 = 0 := by have := (hπ_prop a).1; omega
            have ha_div : a.val / 2 < n / 2 := by
              have hpa : (π a).val / 2 < n / 2 := by have := (π b).isLt; omega
              exact (hπ_prop a).2.mp hpa
            have hb_div : b.val / 2 < n / 2 := by
              have hpb : (π b).val / 2 < n / 2 := by have := (π b).isLt; omega
              exact (hπ_prop b).2.mp hpb
            have h1 : (π a).val = 2 * (σ ⟨a.val / 2, ha_div⟩).val + a.val % 2 := by
              simp [π, π_fun, ha_div]
            have h2 : (π b).val = 2 * (σ ⟨b.val / 2, hb_div⟩).val + b.val % 2 := by
              simp [π, π_fun, hb_div]
            have hσeq : σ ⟨b.val / 2, hb_div⟩ = σ ⟨a.val / 2, ha_div⟩ := Fin.ext (by omega)
            have hdiv_eq : b.val / 2 = a.val / 2 := congrArg Fin.val (σ.injective hσeq)
            exact ⟨ha0', by omega⟩
          · rintro ⟨ha0, hba⟩
            have ha_div : a.val / 2 < n / 2 := by have := b.isLt; omega
            have hb_div : b.val / 2 < n / 2 := by have := b.isLt; omega
            have hdiv_eq : (⟨b.val / 2, hb_div⟩ : Fin (n / 2)) = ⟨a.val / 2, ha_div⟩ :=
              Fin.ext (by dsimp; omega)
            have h1 : (π a).val = 2 * (σ ⟨a.val / 2, ha_div⟩).val + a.val % 2 := by
              simp [π, π_fun, ha_div]
            have h2 : (π b).val = 2 * (σ ⟨b.val / 2, hb_div⟩).val + b.val % 2 := by
              simp [π, π_fun, hb_div]
            rw [hdiv_eq] at h2
            exact ⟨by omega, by omega⟩
        by_cases h1 : i.val % 2 = 0 ∧ j.val = i.val + 1
        · have h1' := (hpair_iff i j).mpr h1
          have hi_div : i.val / 2 < n / 2 := by have := j.isLt; omega
          have hπi : (π i).val = 2 * (σ ⟨i.val / 2, hi_div⟩).val + i.val % 2 := by
            simp [π, π_fun, hi_div]
          have hidx : (⟨(π i).val / 2, by omega⟩ : Fin (n / 2)) = σ ⟨i.val / 2, hi_div⟩ :=
            Fin.ext (by dsimp; omega)
          rw [dite_eq_left h1, dite_eq_left h1', hidx, hs_eq]
        · have h1' : ¬ ((π i).val % 2 = 0 ∧ (π j).val = (π i).val + 1) := mt (hpair_iff i j).mp h1
          by_cases h2 : j.val % 2 = 0 ∧ i.val = j.val + 1
          · have h2' := (hpair_iff j i).mpr h2
            have hj_div : j.val / 2 < n / 2 := by have := i.isLt; omega
            have hπj : (π j).val = 2 * (σ ⟨j.val / 2, hj_div⟩).val + j.val % 2 := by
              simp [π, π_fun, hj_div]
            have hidx : (⟨(π j).val / 2, by omega⟩ : Fin (n / 2)) = σ ⟨j.val / 2, hj_div⟩ :=
              Fin.ext (by dsimp; omega)
            rw [dite_eq_right h1, dite_eq_right h1', dite_eq_left h2, dite_eq_left h2', hidx, hs_eq]
          · have h2' : ¬ ((π j).val % 2 = 0 ∧ (π i).val = (π j).val + 1) := mt (hpair_iff j i).mp h2
            rw [dite_eq_right h1, dite_eq_right h1', dite_eq_right h2, dite_eq_right h2']
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let W : Matrix.unitaryGroup (Fin n) ℂ := star Q₂ * P * Q₁
  have hWM : W.val * M₁ * W.valᵀ = M₂ := by
    have hQ2_mul : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
    have hQ2T_mul : Q₂.valᵀ * (Q₂.valᴴ)ᵀ = 1 := by
      have h1 : Q₂.valᴴ * Q₂.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q₂.2
      have h := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h; exact h
    have hWT : W.valᵀ = Q₁.valᵀ * P.valᵀ * (Q₂.valᴴ)ᵀ := by
      change (Q₂.valᴴ * P.val * Q₁.val)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    change (Q₂.valᴴ * P.val * Q₁.val) * M₁ * W.valᵀ = M₂
    rw [hWT]
    calc
      Q₂.valᴴ * P.val * Q₁.val * M₁ * (Q₁.valᵀ * P.valᵀ * (Q₂.valᴴ)ᵀ)
        = Q₂.valᴴ * (P.val * (Q₁.val * M₁ * Q₁.valᵀ) * P.valᵀ) * (Q₂.valᴴ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q₂.valᴴ * (Q₂.val * M₂ * Q₂.valᵀ) * (Q₂.valᴴ)ᵀ := by rw [hQ1, hPY, ← hQ2]
      _ = (Q₂.valᴴ * Q₂.val) * M₂ * (Q₂.valᵀ * (Q₂.valᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = M₂ := by rw [hQ2_mul, hQ2T_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(r₁ : ℂ) * (r₂ : ℂ)⁻¹, W,
    mul_ne_zero (by exact_mod_cast ne_of_gt hr1) (inv_ne_zero (by exact_mod_cast ne_of_gt hr2)), ?_⟩
  apply (twoFermionToMatrix n).injective
  change twoBosonToMatrix n (unitaryActBoson 2 n W ψ₁) = twoBosonToMatrix n (((r₁ : ℂ) * (r₂ : ℂ)⁻¹) • ψ₂)
  rw [twoBosonToMatrix_unitaryAct, map_smul]
  have h1 := congrArg ((r₁ : ℂ) • ·) hWM
  simp only [M₁, M₂, twoFermionToMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hr1 : (r₁ : ℂ) ≠ 0), one_smul] at h1
  exact h1

/-!
### Unitary Hodge duality for fermionic `n - L ≤ 2`
-/

/-- Entrywise complex conjugate of a unitary matrix is unitary. -/
private def unitaryConj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨U.val.map star, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    change ((U.val.map star) * (U.val.map star)ᴴ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    have hij : (U.val * U.valᴴ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
      congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.2) i) j
    have hstar := congrArg star hij
    rw [Matrix.mul_apply, star_sum] at hstar
    rw [Matrix.mul_apply]
    calc
      ∑ k, (U.val.map star) i k * (U.val.map star)ᴴ k j
        = ∑ k, star (U.val i k * U.valᴴ k j) := by
          apply Finset.sum_congr rfl; intro k _
          simp [Matrix.conjTranspose_apply, mul_comm]
      _ = star ((1 : Matrix (Fin n) (Fin n) ℂ) i j) := hstar
      _ = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
          simp only [Matrix.one_apply]; split_ifs <;> simp⟩

/-- Hodge duality preserves LU equivalence of alternating fermionic states (`L + m = n`). -/
public theorem luEquivFermion_hodgeStar_iff {L m n : ℕ} (hLm : L + m = n)
    {ψ₁ ψ₂ : FermionTensor L n} (h₁ : IsAlternatingTensor ψ₁) (h₂ : IsAlternatingTensor ψ₂) :
    LUEquivFermion ψ₁ ψ₂ ↔ LUEquivFermion (hodgeStar hLm ψ₁) (hodgeStar hLm ψ₂) := by
  have hdir : ∀ {a b : ℕ} (hab : a + b = n) {φ₁ φ₂ : FermionTensor a n},
      LUEquivFermion φ₁ φ₂ → LUEquivFermion (hodgeStar hab φ₁) (hodgeStar hab φ₂) := by
    rintro a b hab φ₁ φ₂ ⟨c, U, hc, hact⟩
    have hUdet : U.val.det ≠ 0 := by
      have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp U.2)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hUinvT : (U.val⁻¹)ᵀ = (unitaryConj U).val := by
      have hinv : U.val⁻¹ = U.valᴴ := by
        have h1 : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
        have h2 : U.val⁻¹ * (U.val * U.valᴴ) = U.val⁻¹ * 1 := congrArg (U.val⁻¹ * ·) h1
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hUdet),
          Matrix.one_mul, Matrix.mul_one] at h2
        exact h2.symm
      rw [hinv]; rfl
    refine ⟨c * (U.val.det)⁻¹, unitaryConj U, mul_ne_zero hc (inv_ne_zero hUdet), ?_⟩
    have h1 := congrArg (hodgeStar hab) hact
    rw [unitaryActFermion, hodgeStar_tensorMap_of_det_ne_zero hab hUdet φ₁, hUinvT, map_smul] at h1
    have h2 := congrArg ((U.val.det)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hUdet, one_smul, smul_smul] at h2
    simpa [unitaryActFermion, mul_comm] using h2
  refine ⟨hdir hLm, fun h => ?_⟩
  have hback := hdir (by omega : m + L = n) h
  rw [hodgeStar_hodgeStar hLm (by omega : m + L = n) h₁,
    hodgeStar_hodgeStar hLm (by omega : m + L = n) h₂] at hback
  rcases hback with ⟨c, U, hc, hact⟩
  let s : ℂ := (blockSwapSign hLm (by omega : m + L = n) : ℂ)
  have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast Units.ne_zero _
  refine ⟨c, U, hc, ?_⟩
  change unitaryActFermion L n U (s • ψ₁) = c • (s • ψ₂) at hact
  rw [map_smul, smul_smul, mul_comm c s, ← smul_smul] at hact
  have h3 := congrArg (s⁻¹ • ·) hact
  simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hs] using h3

/-- **Exact Hodge duality RDM identity:** for any alternating tensor `ψ ∈ Λ^L ℂⁿ` (`L + m = n`,
`1 ≤ L`, `1 ≤ m`), the unnormalized reduced density matrices satisfy
`m!⁻¹ • unnormRDM 0 (⋆ψ) = (L!⁻¹ * ‖ψ‖² / m) • I_n - (L / (m * L!)) • (unnormRDM 0 ψ)ᵀ` —
hence for normalized RDMs, `rdmFermion (⋆ψ) = m⁻¹ • (1 - L • (rdmFermion ψ)ᵀ)`. -/
public theorem rdmFermion_hodgeStar {L m n : ℕ} (hLm : L + m = n) (hL : 1 ≤ L) (hm : 1 ≤ m)
    {ψ : FermionTensor L n} (hψ : IsAlternatingTensor ψ) (hne : ψ ≠ 0) :
    rdmFermion hm (hodgeStar hLm ψ) =
      ((m : ℂ)⁻¹) • (1 - (L : ℂ) • (rdmFermion hL ψ)ᵀ) := by
  -- Prove the exact unnormalized identity for every alternating tensor `ψ`!
  -- First compute `tensorNormSq (hodgeStar hLm ψ) = (m! / L!) * tensorNormSq ψ` and
  -- `unnormRDM 0 (hodgeStar hLm ψ) a b = (m! / (m * L!)) * (‖ψ‖² δ_{ab} - L * unnormRDM 0 ψ b a)`.
  have hstar_norm_rdm :
      (m.factorial : ℂ)⁻¹ * (tensorNormSq (hodgeStar hLm ψ) : ℂ) =
        (L.factorial : ℂ)⁻¹ * (tensorNormSq ψ : ℂ) ∧
      ∀ a b : Fin n,
        unnormRDM (n := fun _ : Fin m => n) ⟨0, hm⟩ (hodgeStar hLm ψ) a b =
          ((m.factorial : ℂ) * (m : ℂ)⁻¹ * (L.factorial : ℂ)⁻¹) *
            ((tensorNormSq ψ : ℂ) * (if a = b then 1 else 0) -
              (L : ℂ) * unnormRDM (n := fun _ : Fin L => n) ⟨0, hL⟩ ψ b a) := by
    -- Express both sides in the orthonormal basis of strictly-increasing L-subsets S ⊆ Fin n!
    -- For any alternating ψ, every injective tuple y with image S has |ψ y|² = |ψ(sort S)|².
    -- Even simpler: prove entrywise directly by expanding `hodgeStar` and summing over permutations!
    have hentry (a b : Fin n) :
        unnormRDM (n := fun _ : Fin m => n) ⟨0, hm⟩ (hodgeStar hLm ψ) a b =
          ((m.factorial : ℂ) * (m : ℂ)⁻¹ * (L.factorial : ℂ)⁻¹) *
            ((tensorNormSq ψ : ℂ) * (if a = b then 1 else 0) -
              (L : ℂ) * unnormRDM (n := fun _ : Fin L => n) ⟨0, hL⟩ ψ b a) := by
      -- For each tuple y : Fin L → Fin n, evaluate
      -- ∑_{z : z 0 = a} leviCivita y z * leviCivita y' (update z 0 b)
      -- Wait: since ψ is alternating, `hodgeStar hLm ψ z` is simply `± ψ(compl z)`!
      -- Expand LHS = (L!^2)⁻¹ * ∑_{z : z 0 = a} ∑_{y₁, y₂} ε(y₁, z) ε(y₂, upd z 0 b) ψ(y₁) conj(ψ(y₂))
      -- Fix y₁ (injective, image S of size L):
      -- Case a = b: z must be a bijection onto Sᶜ with z 0 = a.
      --   If a ∈ S: 0 such z!
      --   If a ∉ S: (m - 1)! such z, and for each such z, y₂ runs over L! permutations of y₁,
      --     contributing L! * |ψ(y₁)|²!
      --   Total for y₁ = (m - 1)! * L! * (if a ∉ range y₁ then |ψ(y₁)|² else 0).
      --   Summing over all y₁: (m - 1)! / L! * ∑_{y₁ : a ∉ range y₁} |ψ(y₁)|².
      --   And ∑_{y₁ : a ∈ range y₁} |ψ(y₁)|² = L * ∑_{y₁ : y₁ 0 = a} |ψ(y₁)|² = L * unnormRDM 0 ψ a a!
      -- Case a ≠ b: z has z 0 = a and z(1..m-1) disjoint from {a, b} (otherwise upd z 0 b repeats b!).
      --   So S = range y₁ must satisfy a ∉ S and b ∈ S!
      --   Then z(1..m-1) runs over (m - 1)! bijections onto (S ∪ {a})ᶜ!
      --   And y₂ has range (S \ {b}) ∪ {a}: specifically, replacing the unique slot where y₁ = b by a
      --   (up to L! permutations), with sign -1 (one transposition swapping a and b between y and z)!
      --   Total = -(m - 1)! / L! * L * unnormRDM 0 ψ b a!
      have hfactL : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfact_m : (m.factorial : ℂ) * (m : ℂ)⁻¹ = ((m - 1).factorial : ℂ) := by
        cases m with
        | zero => omega
        | succ m' =>
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          field_simp [hm_ne]
      rw [hfact_m]
      -- Simplify each z-summand in `unnormRDM 0 (hodgeStar hLm ψ) a b`
      have hstar_eval (z : Fin m → Fin n) (y : Fin L → Fin n)
          (hbij : Function.Bijective (concatIdx hLm y z)) :
          hodgeStar hLm ψ z = leviCivita hLm y z * ψ y := by
        simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
        have hsub : ∑ y' : Fin L → Fin n, leviCivita hLm y' z * ψ y' =
            ∑ y' ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin L) => y ∘ σ),
              leviCivita hLm y' z * ψ y' := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro y' _ hy'
          by_cases hb' : Function.Bijective (concatIdx hLm y' z)
          · exfalso; apply hy'
            have hrange : Set.range y' = Set.range y := by
              have hc (w : Fin L → Fin n) (hw : Function.Bijective (concatIdx hLm w z)) :
                  Set.range w = (Set.range z)ᶜ := by
                ext t; simp only [Set.mem_range, Set.mem_compl_iff]
                constructor
                · rintro ⟨i, rfl⟩ ⟨j, hj⟩
                  have h1 : concatIdx hLm w z ((Fin.castAdd m i).cast hLm) =
                      concatIdx hLm w z ((Fin.natAdd L j).cast hLm) := by
                    simpa [concatIdx, Fin.append_left, Fin.append_right] using hj.symm
                  have h2 := congrArg Fin.val (hw.1 h1)
                  simp at h2; have := i.isLt; omega
                · intro hnz
                  obtain ⟨c, hc⟩ := hw.2 t
                  by_cases hlt : c.val < L
                  · refine ⟨⟨c.val, hlt⟩, ?_⟩
                    have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
                    rw [concatIdx, hcc, Fin.append_left] at hc; exact hc
                  · exfalso; apply hnz; refine ⟨⟨c.val - L, by omega⟩, ?_⟩
                    have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
                    rw [concatIdx, hcc, Fin.append_right] at hc; exact hc
              rw [hc y' hb', hc y hbij]
            have hmem (i : Fin L) : y' i ∈ Set.range y := by rw [← hrange]; exact ⟨i, rfl⟩
            choose f hf using hmem
            have hfinj : Function.Injective f := by
              intro i₁ i₂ heq
              have hy'_inj : Function.Injective y' := by
                intro p q hpq
                have h1 : concatIdx hLm y' z ((Fin.castAdd m p).cast hLm) =
                    concatIdx hLm y' z ((Fin.castAdd m q).cast hLm) := by
                  simpa [concatIdx, Fin.append_left] using hpq
                have h2 := congrArg Fin.val (hb'.1 h1)
                simp at h2; exact Fin.ext h2
              exact hy'_inj (by rw [← hf i₁, ← hf i₂, heq])
            exact Finset.mem_image.mpr ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
              Finset.mem_univ _, funext hf⟩
          · rw [leviCivita_eq_zero_of_not_injective hLm (fun hi => hb' (Finite.injective_iff_bijective.mp hi)), zero_mul]
        rw [hsub, Finset.sum_image]
        · have hterm (σ : Equiv.Perm (Fin L)) : leviCivita hLm (y ∘ σ) z * ψ (y ∘ σ) = leviCivita hLm y z * ψ y := by
            have hψ' : ψ (y ∘ σ) = (Equiv.Perm.sign σ : ℂ) * ψ y := hψ σ y
            rw [leviCivita_perm_left hLm y z σ, hψ']
            have hsq : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
              rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
            calc
              (Equiv.Perm.sign σ : ℂ) * leviCivita hLm y z * ((Equiv.Perm.sign σ : ℂ) * ψ y)
                = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * (leviCivita hLm y z * ψ y) := by ring
              _ = leviCivita hLm y z * ψ y := by rw [hsq, one_mul]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hfactL, one_mul]
        · intro σ₁ _ σ₂ _ heq
          have hy_inj : Function.Injective y := by
            intro p q hpq
            have h1 : concatIdx hLm y z ((Fin.castAdd m p).cast hLm) =
                concatIdx hLm y z ((Fin.castAdd m q).cast hLm) := by
              simpa [concatIdx, Fin.append_left] using hpq
            have h2 := congrArg Fin.val (hbij.1 h1)
            simp at h2; exact Fin.ext h2
          apply Equiv.ext; intro i; exact hy_inj (congr_fun heq i)
      -- Now evaluate by splitting a = b vs a ≠ b!
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one, unnormRDM, Matrix.of_apply]
        -- For every y, count valid z (z 0 = a, disjoint from range y): (m - 1)! if y injective and a ∉ range y, else 0.
        have hlhs_sum : ∑ z : Fin m → Fin n,
              (if z ⟨0, hm⟩ = a then hodgeStar hLm ψ z * star (hodgeStar hLm ψ (Function.update z ⟨0, hm⟩ a)) else 0) =
            ((m - 1).factorial : ℂ) * (L.factorial : ℂ)⁻¹ *
              ∑ y : Fin L → Fin n, if a ∉ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0 := by
          -- Count pairs (y, z) with z 0 = a and (y, z) bijective, weighted by |ψ y|²!
          let valid (y : Fin L → Fin n) (z : Fin m → Fin n) : Prop :=
            z ⟨0, hm⟩ = a ∧ Function.Bijective (concatIdx hLm y z)
          have hdouble1 : ∑ z : Fin m → Fin n, ∑ y : Fin L → Fin n,
                (if valid y z then (Complex.normSq (ψ y) : ℂ) else 0) =
              (L.factorial : ℂ) * ∑ z : Fin m → Fin n,
                if z ⟨0, hm⟩ = a then hodgeStar hLm ψ z * star (hodgeStar hLm ψ (Function.update z ⟨0, hm⟩ a)) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro z _
            by_cases hza : z ⟨0, hm⟩ = a
            · rw [ite_eq_left hza, Function.update_eq_self_iff.mpr hza.symm]
              by_cases hz_inj : Function.Injective z
              · -- Pick one y0 completing z to a bijection
                let S : Finset (Fin n) := (Finset.univ.image z)ᶜ
                have hScard : S.card = L := by
                  rw [Finset.card_compl, Finset.card_image_of_injective _ hz_inj, Finset.card_univ,
                    Fintype.card_fin, Fintype.card_fin]; omega
                let eS : Fin L ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
                let y0 : Fin L → Fin n := fun i => (eS i).1
                have hy0_bij : Function.Bijective (concatIdx hLm y0 z) := by
                  refine Finite.injective_iff_bijective.mp ?_
                  intro c₁ c₂ heq
                  by_cases hc1 : c₁.val < L <;> by_cases hc2 : c₂.val < L
                  · have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                    have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                    simp only [concatIdx, hcc1, hcc2, Fin.append_left] at heq
                    exact Fin.ext (by have := congrArg Fin.val (eS.injective (Subtype.ext heq)); dsimp at this; exact this)
                  · exfalso
                    have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                    have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                    simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right] at heq
                    have hmS : y0 ⟨c₁.val, hc1⟩ ∈ S := (eS _).2
                    rw [heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
                  · exfalso
                    have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                    have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                    simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right] at heq
                    have hmS : y0 ⟨c₂.val, hc2⟩ ∈ S := (eS _).2
                    rw [← heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
                  · have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                    have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                    simp only [concatIdx, hcc1, hcc2, Fin.append_right] at heq
                    have hidx := congrArg Fin.val (hz_inj heq); dsimp at hidx; exact Fin.ext (by omega)
                rw [hstar_eval z y0 hy0_bij]
                have heps_sq : leviCivita hLm y0 z * star (leviCivita hLm y0 z) = 1 := by
                  rw [leviCivita_eq_sign hLm (Equiv.ofBijective _ hy0_bij) rfl]
                  simp only [Complex.star_def, map_intCast]
                  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
                have hrhs_val : (leviCivita hLm y0 z * ψ y0) * star (leviCivita hLm y0 z * ψ y0) =
                    (Complex.normSq (ψ y0) : ℂ) := by
                  rw [star_mul']
                  calc
                    leviCivita hLm y0 z * ψ y0 * (star (leviCivita hLm y0 z) * star (ψ y0))
                      = (leviCivita hLm y0 z * star (leviCivita hLm y0 z)) * (ψ y0 * star (ψ y0)) := by ring
                    _ = Complex.normSq (ψ y0) := by rw [heps_sq, one_mul, Complex.star_def, Complex.mul_conj]
                rw [hrhs_val]
                -- Sum over valid y is over the L! permutations of y0
                have hsub : ∑ y : Fin L → Fin n, (if valid y z then (Complex.normSq (ψ y) : ℂ) else 0) =
                    ∑ y ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin L) => y0 ∘ σ),
                      (if valid y z then (Complex.normSq (ψ y) : ℂ) else 0) := by
                  symm; apply Finset.sum_subset (Finset.subset_univ _)
                  intro y _ hy
                  by_cases hv : valid y z
                  · exfalso; apply hy
                    have hymem (i : Fin L) : y i ∈ S := by
                      rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨j, _, hj⟩
                      have hc1 : ((Fin.castAdd m i).cast hLm).cast hLm.symm = Fin.castAdd m i := Fin.ext rfl
                      have hc2 : ((Fin.natAdd L j).cast hLm).cast hLm.symm = Fin.natAdd L j := Fin.ext rfl
                      have h1 : concatIdx hLm y z ((Fin.castAdd m i).cast hLm) =
                          concatIdx hLm y z ((Fin.natAdd L j).cast hLm) := by
                        rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
                        exact hj.symm
                      have h2 := congrArg Fin.val (hv.2.1 h1); simp at h2; have := i.isLt; omega
                    let g : Fin L → Fin L := fun i => eS.symm ⟨y i, hymem i⟩
                    have hginj : Function.Injective g := by
                      intro i₁ i₂ heq
                      have hy_eq : y i₁ = y i₂ := congrArg Subtype.val (eS.symm.injective heq)
                      have h1 : concatIdx hLm y z ((Fin.castAdd m i₁).cast hLm) =
                          concatIdx hLm y z ((Fin.castAdd m i₂).cast hLm) := by
                        simpa [concatIdx, Fin.append_left] using hy_eq
                      exact Fin.ext (by have := congrArg Fin.val (hv.2.1 h1); simp at this; exact this)
                    refine Finset.mem_image.mpr ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
                      Finset.mem_univ _, funext fun i => by change (eS (eS.symm ⟨y i, hymem i⟩)).1 = y i; simp⟩
                  · simp [hv]
                rw [hsub, Finset.sum_image]
                · have hterm (σ : Equiv.Perm (Fin L)) :
                      (if valid (y0 ∘ σ) z then (Complex.normSq (ψ (y0 ∘ σ)) : ℂ) else 0) =
                        (Complex.normSq (ψ y0) : ℂ) := by
                    have hbij_σ : Function.Bijective (concatIdx hLm (y0 ∘ σ) z) := by
                      refine Finite.injective_iff_bijective.mp ?_
                      intro c₁ c₂ heq
                      have hne0 : leviCivita hLm (y0 ∘ σ) z ≠ 0 := by
                        rw [leviCivita_perm_left hLm y0 z σ,
                          leviCivita_eq_sign hLm (Equiv.ofBijective _ hy0_bij) rfl]
                        exact mul_ne_zero (by exact_mod_cast Units.ne_zero _) (by exact_mod_cast Units.ne_zero _)
                      by_contra hne; exact hne0 (leviCivita_eq_zero_of_not_injective hLm fun hi => hne (hi heq))
                    have hψ' : ψ (y0 ∘ σ) = (Equiv.Perm.sign σ : ℂ) * ψ y0 := hψ σ y0
                    rw [ite_eq_left ⟨hza, hbij_σ⟩, hψ', map_mul]
                    have hsq : Complex.normSq (Equiv.Perm.sign σ : ℂ) = 1 := by
                      have h1 : (Equiv.Perm.sign σ : ℂ) * star (Equiv.Perm.sign σ : ℂ) = 1 := by
                        simp only [Complex.star_def, map_intCast]
                        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
                      rw [Complex.star_def, Complex.mul_conj] at h1
                      exact_mod_cast h1
                    rw [hsq, one_mul]
                  simp_rw [hterm]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
                · intro σ₁ _ σ₂ _ heq; apply Equiv.ext; intro i; exact eS.injective (Subtype.ext (congr_fun heq i))
              · -- z is not injective: both sides are 0!
                simp only [Function.Injective] at hz_inj; push Not at hz_inj
                rcases hz_inj with ⟨j₁, j₂, heq, hne⟩
                rw [(hodgeStar_isAlternating hLm ψ).eq_zero_of_eq hne heq, zero_mul, mul_zero]
                apply Finset.sum_eq_zero; intro y _
                have hnv : ¬ valid y z := by
                  rintro ⟨_, hbij⟩
                  have hc1 : ((Fin.natAdd L j₁).cast hLm).cast hLm.symm = Fin.natAdd L j₁ := Fin.ext rfl
                  have hc2 : ((Fin.natAdd L j₂).cast hLm).cast hLm.symm = Fin.natAdd L j₂ := Fin.ext rfl
                  have h1 : concatIdx hLm y z ((Fin.natAdd L j₁).cast hLm) =
                      concatIdx hLm y z ((Fin.natAdd L j₂).cast hLm) := by
                    rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right]
                    exact heq
                  have h2 := congrArg Fin.val (hbij.1 h1); simp at h2; exact hne (Fin.ext (by omega))
                simp [hnv]
            · rw [ite_eq_right hza, mul_zero]
              apply Finset.sum_eq_zero; intro y _
              simp [valid, hza]
          have hdouble2 : ∑ y : Fin L → Fin n, ∑ z : Fin m → Fin n,
                (if valid y z then (Complex.normSq (ψ y) : ℂ) else 0) =
              ((m - 1).factorial : ℂ) * ∑ y : Fin L → Fin n,
                if a ∉ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            by_cases hy_ok : Function.Injective y ∧ a ∉ Set.range y
            · rw [ite_eq_left hy_ok.2]
              let T : Finset (Fin n) := (Finset.univ.image y ∪ {a})ᶜ
              have hTcard : T.card = m - 1 := by
                have ha_not : a ∉ Finset.univ.image y := by
                  rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact hy_ok.2 ⟨i, hi⟩
                rw [Finset.card_compl, Finset.card_union_of_disjoint (by simp [ha_not]),
                  Finset.card_image_of_injective _ hy_ok.1, Finset.card_singleton, Finset.card_univ,
                  Fintype.card_fin, Fintype.card_fin]
                omega
              let eT : Fin (m - 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
              have hcnt : (Finset.univ.filter (fun z : Fin m → Fin n => valid y z)).card = (m - 1).factorial := by
                have hbij : (Finset.univ.filter (fun z : Fin m → Fin n => valid y z)).card =
                    (Finset.univ : Finset (Equiv.Perm (Fin (m - 1)))).card := by
                  refine Finset.card_bij (fun z hz => by
                      have hv := (Finset.mem_filter.mp hz).2
                      have hmem (j : Fin (m - 1)) : z ⟨j.val + 1, by omega⟩ ∈ T := by
                        rw [Finset.mem_compl, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                        rintro (⟨i, _, hi⟩ | haeq)
                        · have hc1 : ((Fin.castAdd m i).cast hLm).cast hLm.symm = Fin.castAdd m i := Fin.ext rfl
                          have hc2 : ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                          have h1 : concatIdx hLm y z ((Fin.castAdd m i).cast hLm) =
                              concatIdx hLm y z ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm) := by
                            rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
                            exact hi
                          have h2 := congrArg Fin.val (hv.2.1 h1); simp at h2; have := i.isLt; omega
                        · have hc1 : ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                          have hc2 : ((Fin.natAdd L ⟨0, hm⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨0, hm⟩ := Fin.ext rfl
                          have h1 : concatIdx hLm y z ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm) =
                              concatIdx hLm y z ((Fin.natAdd L ⟨0, hm⟩).cast hLm) := by
                            rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right, hv.1]
                            exact haeq
                          have h2 := congrArg Fin.val (hv.2.1 h1); simp at h2
                      let f : Fin (m - 1) → Fin (m - 1) := fun j => eT.symm ⟨z ⟨j.val + 1, by omega⟩, hmem j⟩
                      have hfinj : Function.Injective f := by
                        intro j₁ j₂ heq
                        have hz_eq : z ⟨j₁.val + 1, by omega⟩ = z ⟨j₂.val + 1, by omega⟩ :=
                          congrArg Subtype.val (eT.symm.injective heq)
                        have hc1 : ((Fin.natAdd L ⟨j₁.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                            Fin.natAdd L ⟨j₁.val + 1, by omega⟩ := Fin.ext rfl
                        have hc2 : ((Fin.natAdd L ⟨j₂.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                            Fin.natAdd L ⟨j₂.val + 1, by omega⟩ := Fin.ext rfl
                        have h1 : concatIdx hLm y z ((Fin.natAdd L ⟨j₁.val + 1, by omega⟩).cast hLm) =
                            concatIdx hLm y z ((Fin.natAdd L ⟨j₂.val + 1, by omega⟩).cast hLm) := by
                          rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right]
                          exact hz_eq
                        have h2 := congrArg Fin.val (hv.2.1 h1); simp at h2; exact Fin.ext (by omega)
                      exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj))
                    (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · intro z₁ hz₁ z₂ hz₂ heq
                    have hv1 := (Finset.mem_filter.mp hz₁).2
                    have hv2 := (Finset.mem_filter.mp hz₂).2
                    funext k
                    by_cases hk0 : k.val = 0
                    · have hk : k = ⟨0, hm⟩ := Fin.ext hk0; rw [hk, hv1.1, hv2.1]
                    · let j : Fin (m - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
                      have hkj : (⟨j.val + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [j]; omega)
                      have h1 := congrArg (fun τ : Equiv.Perm (Fin (m - 1)) => (eT (τ j)).1) heq
                      simpa [hkj] using h1
                  · intro τ _
                    let z : Fin m → Fin n := fun k =>
                      if hk : k.val = 0 then a else (eT (τ ⟨k.val - 1, by have := k.isLt; omega⟩)).1
                    have hz_val : valid y z := by
                      refine ⟨by simp [z], Finite.injective_iff_bijective.mp ?_⟩
                      intro c₁ c₂ heq
                      by_cases hc1 : c₁.val < L <;> by_cases hc2 : c₂.val < L
                      · have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left] at heq
                        exact Fin.ext (by have := congrArg Fin.val (hy_ok.1 heq); dsimp at this; exact this)
                      · exfalso
                        have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, z] at heq
                        split_ifs at heq with h0
                        · exact hy_ok.2 ⟨⟨c₁.val, hc1⟩, heq⟩
                        · have hmT := (eT (τ ⟨c₂.val - L - 1, by omega⟩)).2
                          rw [← heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exfalso
                        have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, z] at heq
                        split_ifs at heq with h0
                        · exact hy_ok.2 ⟨⟨c₂.val, hc2⟩, heq.symm⟩
                        · have hmT := (eT (τ ⟨c₁.val - L - 1, by omega⟩)).2
                          rw [heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        simp only [concatIdx, hcc1, hcc2, Fin.append_right, z] at heq
                        split_ifs at heq with h1 h2
                        · exact Fin.ext (by omega)
                        · exfalso; have hmT := (eT (τ ⟨c₂.val - L - 1, by omega⟩)).2; rw [← heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_right _ (Finset.mem_singleton_self a))
                        · exfalso; have hmT := (eT (τ ⟨c₁.val - L - 1, by omega⟩)).2; rw [heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_right _ (Finset.mem_singleton_self a))
                        · have hidx := congrArg Fin.val (τ.injective (eT.injective (Subtype.ext heq)))
                          dsimp at hidx; exact Fin.ext (by omega)
                    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_val⟩, ?_⟩
                    apply Equiv.ext; intro j; simp [z]
                rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
              rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]
            · push Not at hy_ok
              by_cases hinj : Function.Injective y
              · have ha_mem : a ∈ Set.range y := hy_ok hinj
                rw [ite_eq_right (not_not.mpr ha_mem), mul_zero]
                apply Finset.sum_eq_zero; intro z _
                have hnv : ¬ valid y z := by
                  rintro ⟨hza, hbij⟩
                  rcases ha_mem with ⟨i, hi⟩
                  have hc1 : ((Fin.castAdd m i).cast hLm).cast hLm.symm = Fin.castAdd m i := Fin.ext rfl
                  have hc2 : ((Fin.natAdd L ⟨0, hm⟩).cast hLm).cast hLm.symm = Fin.natAdd L ⟨0, hm⟩ := Fin.ext rfl
                  have h1 : concatIdx hLm y z ((Fin.castAdd m i).cast hLm) =
                      concatIdx hLm y z ((Fin.natAdd L ⟨0, hm⟩).cast hLm) := by
                    rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right, hza]
                    exact hi
                  have h2 := congrArg Fin.val (hbij.1 h1); simp at h2; have := i.isLt; omega
                simp [hnv]
              · simp only [Function.Injective] at hinj; push Not at hinj
                rcases hinj with ⟨i₁, i₂, heq, hne⟩
                rw [hψ.eq_zero_of_eq hne heq, map_zero, Complex.ofReal_zero]
                have h0 : (if a ∉ Set.range y then (0 : ℂ) else 0) = 0 := by split_ifs <;> rfl
                rw [h0, mul_zero]
                apply Finset.sum_eq_zero; intro z _; split_ifs <;> rfl
          have hcomm := hdouble1.symm.trans ((Finset.sum_comm).trans hdouble2)
          have hres := congrArg ((L.factorial : ℂ)⁻¹ * ·) hcomm
          rw [← mul_assoc, inv_mul_cancel₀ hfactL, one_mul] at hres
          rw [hres]; ring
        rw [hlhs_sum]
        have hcomp : ∑ y : Fin L → Fin n, (if a ∉ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0) =
            (tensorNormSq ψ : ℂ) -
              (L : ℂ) * ∑ y : Fin L → Fin n, if y ⟨0, hL⟩ = a then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0 := by
          have hsplit : (tensorNormSq ψ : ℂ) =
              (∑ y : Fin L → Fin n, if a ∉ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0) +
              (∑ y : Fin L → Fin n, if a ∈ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0) := by
            rw [tensorNormSq, Complex.ofReal_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _
            by_cases h : a ∈ Set.range y <;> simp [h]
          have hmem_eq : ∑ y : Fin L → Fin n, (if a ∈ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0) =
              (L : ℂ) * ∑ y : Fin L → Fin n,
                if y ⟨0, hL⟩ = a then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0 := by
            have hper_slot (i : Fin L) :
                ∑ y : Fin L → Fin n, (if y i = a then (Complex.normSq (ψ y) : ℂ) else 0) =
                ∑ y : Fin L → Fin n, if y ⟨0, hL⟩ = a then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0 := by
              let σ : Equiv.Perm (Fin L) := Equiv.swap i ⟨0, hL⟩
              let e : (Fin L → Fin n) ≃ (Fin L → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
              rw [← Equiv.sum_comp e]
              apply Finset.sum_congr rfl; intro y _
              have hei : e y i = y ⟨0, hL⟩ := by simp [e, σ]
              rw [hei]
              by_cases h0 : y ⟨0, hL⟩ = a
              · rw [ite_eq_left h0, ite_eq_left h0, Function.update_eq_self_iff.mpr h0.symm]
                have hψe : ψ (e y) = (Equiv.Perm.sign σ.symm : ℂ) * ψ y := hψ σ.symm y
                rw [hψe, map_mul]
                have hsq : Complex.normSq (Equiv.Perm.sign σ.symm : ℂ) = 1 := by
                  have h1 : (Equiv.Perm.sign σ.symm : ℂ) * star (Equiv.Perm.sign σ.symm : ℂ) = 1 := by
                    simp only [Complex.star_def, map_intCast]
                    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
                  rw [Complex.star_def, Complex.mul_conj] at h1
                  exact_mod_cast h1
                rw [hsq, one_mul, Complex.star_def, Complex.mul_conj]
              · simp [h0]
            have hsum_slots : ∑ i : Fin L, ∑ y : Fin L → Fin n,
                  (if y i = a then (Complex.normSq (ψ y) : ℂ) else 0) =
                ∑ y : Fin L → Fin n, if a ∈ Set.range y then (Complex.normSq (ψ y) : ℂ) else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              by_cases hinj : Function.Injective y
              · by_cases hmem : a ∈ Set.range y
                · rcases hmem with ⟨i0, hi0⟩
                  rw [ite_eq_left ⟨i0, hi0⟩, Finset.sum_eq_single i0]
                  · simp [hi0]
                  · intro i _ hi; have : y i ≠ a := fun h => hi (hinj (h.trans hi0.symm)); simp [this]
                  · intro h; exact absurd (Finset.mem_univ i0) h
                · rw [ite_eq_right hmem]
                  apply Finset.sum_eq_zero; intro i _
                  have : y i ≠ a := fun h => hmem ⟨i, h⟩; simp [this]
              · simp only [Function.Injective] at hinj; push Not at hinj
                rcases hinj with ⟨i₁, i₂, heq, hne⟩
                rw [hψ.eq_zero_of_eq hne heq, map_zero, Complex.ofReal_zero]
                have h1 : ∀ i : Fin L, (if y i = a then (0 : ℂ) else 0) = 0 := fun i => by split_ifs <;> rfl
                simp_rw [h1]; simp
            rw [← hsum_slots]
            simp_rw [hper_slot]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsplit, hmem_eq]; ring
        rw [hcomp]
      · -- Off-diagonal case `a ≠ b`!
        rw [ite_eq_right hab, mul_zero, zero_sub]
        simp only [unnormRDM, Matrix.of_apply]
        -- Pair each valid (y, z) with z 0 = a, y 0 = b, and (y, z) bijective!
        -- Notice: updating y 0 -> a and z 0 -> b swaps positions (0 : Fin n) and (L : Fin n) in concatIdx,
        -- multiplying leviCivita by -1!
        let validOff (y : Fin L → Fin n) (z : Fin m → Fin n) : Prop :=
          y ⟨0, hL⟩ = b ∧ z ⟨0, hm⟩ = a ∧ Function.Bijective (concatIdx hLm y z)
        have hswap_eps (y : Fin L → Fin n) (z : Fin m → Fin n) (hv : validOff y z) :
            leviCivita hLm (Function.update y ⟨0, hL⟩ a) (Function.update z ⟨0, hm⟩ b) =
              -leviCivita hLm y z := by
          let p0 : Fin n := (Fin.castAdd m ⟨0, hL⟩).cast hLm
          let q0 : Fin n := (Fin.natAdd L ⟨0, hm⟩).cast hLm
          have hpq : p0 ≠ q0 := by
            intro h; have := congrArg Fin.val h; simp [p0, q0] at this; omega
          let sw : Equiv.Perm (Fin n) := Equiv.swap p0 q0
          have hcat : concatIdx hLm (Function.update y ⟨0, hL⟩ a) (Function.update z ⟨0, hm⟩ b) =
              concatIdx hLm y z ∘ sw := by
            funext c
            by_cases hc_p : c = p0
            · subst hc_p
              have hsw : sw p0 = q0 := Equiv.swap_apply_left p0 q0
              have hc1 : p0.cast hLm.symm = Fin.castAdd m ⟨0, hL⟩ := Fin.ext rfl
              have hc2 : q0.cast hLm.symm = Fin.natAdd L ⟨0, hm⟩ := Fin.ext rfl
              rw [Function.comp_apply, hsw, concatIdx, concatIdx, hc1, hc2, Fin.append_left,
                Fin.append_right, Function.update_self, hv.2.1]
            · by_cases hc_q : c = q0
              · subst hc_q
                have hsw : sw q0 = p0 := Equiv.swap_apply_right p0 q0
                have hc1 : q0.cast hLm.symm = Fin.natAdd L ⟨0, hm⟩ := Fin.ext rfl
                have hc2 : p0.cast hLm.symm = Fin.castAdd m ⟨0, hL⟩ := Fin.ext rfl
                rw [Function.comp_apply, hsw, concatIdx, concatIdx, hc1, hc2, Fin.append_right,
                  Fin.append_left, Function.update_self, hv.1]
              · have hsw : sw c = c := Equiv.swap_apply_of_ne_of_ne hc_p hc_q
                simp only [Function.comp_apply, hsw, concatIdx]
                by_cases hlt : c.val < L
                · have hcc : c.cast hLm.symm = Fin.castAdd m ⟨c.val, hlt⟩ := Fin.ext rfl
                  have hne0 : (⟨c.val, hlt⟩ : Fin L) ≠ ⟨0, hL⟩ := by
                    intro h; apply hc_p; apply Fin.ext; simp [p0]; exact congrArg Fin.val h
                  rw [hcc, Fin.append_left, Fin.append_left, Function.update_of_ne hne0]
                · have hcc : c.cast hLm.symm = Fin.natAdd L ⟨c.val - L, by omega⟩ := Fin.ext (by simp; omega)
                  have hne0 : (⟨c.val - L, by omega⟩ : Fin m) ≠ ⟨0, hm⟩ := by
                    intro h; apply hc_q; apply Fin.ext; simp [q0]; have := congrArg Fin.val h; dsimp at this; omega
                  rw [hcc, Fin.append_right, Fin.append_right, Function.update_of_ne hne0]
          have hmat : (Matrix.of fun r c : Fin n =>
              basisVectorN (concatIdx hLm (Function.update y ⟨0, hL⟩ a) (Function.update z ⟨0, hm⟩ b) c) r) =
              ((Matrix.of fun r c : Fin n => basisVectorN (concatIdx hLm y z c) r)ᵀ.submatrix sw id)ᵀ := by
            ext r c; simp [hcat]
          rw [leviCivita, hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
            Equiv.Perm.sign_swap hpq]
          simp [leviCivita]
        -- Compute double sum of `if validOff y z then ψ y * star (ψ (update y 0 a)) else 0` two ways!
        have hdouble1 : ∑ z : Fin m → Fin n, ∑ y : Fin L → Fin n,
              (if validOff y z then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0) =
            -((L - 1).factorial : ℂ) * ∑ z : Fin m → Fin n,
              if z ⟨0, hm⟩ = a then hodgeStar hLm ψ z * star (hodgeStar hLm ψ (Function.update z ⟨0, hm⟩ b)) else 0 := by
          rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro z _
          by_cases hza : z ⟨0, hm⟩ = a
          · rw [ite_eq_left hza]
            by_cases hz_ok : Function.Injective z ∧ b ∉ Set.range z
            · -- Pick one y0 with y0 0 = b completing z to a bijection!
              let S : Finset (Fin n) := (Finset.univ.image z ∪ {b})ᶜ
              have hScard : S.card = L - 1 := by
                have hb_not : b ∉ Finset.univ.image z := by
                  rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; exact hz_ok.2 ⟨j, hj⟩
                rw [Finset.card_compl, Finset.card_union_of_disjoint (by simp [hb_not]),
                  Finset.card_image_of_injective _ hz_ok.1, Finset.card_singleton, Finset.card_univ,
                  Fintype.card_fin, Fintype.card_fin]; omega
              let eS : Fin (L - 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
              let y0 : Fin L → Fin n := fun i =>
                if hi : i.val = 0 then b else (eS ⟨i.val - 1, by have := i.isLt; omega⟩).1
              have hy0_val : validOff y0 z := by
                refine ⟨by simp [y0], hza, Finite.injective_iff_bijective.mp ?_⟩
                intro c₁ c₂ heq
                by_cases hc1 : c₁.val < L <;> by_cases hc2 : c₂.val < L
                · have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                  have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                  simp only [concatIdx, hcc1, hcc2, Fin.append_left, y0] at heq
                  split_ifs at heq with h1 h2
                  · exact Fin.ext (by omega)
                  · exfalso; have hmS := (eS ⟨c₂.val - 1, by omega⟩).2; rw [← heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_union_right _ (Finset.mem_singleton_self b))
                  · exfalso; have hmS := (eS ⟨c₁.val - 1, by omega⟩).2; rw [heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_union_right _ (Finset.mem_singleton_self b))
                  · have hidx := congrArg Fin.val (eS.injective (Subtype.ext heq)); dsimp at hidx
                    exact Fin.ext (by omega)
                · exfalso
                  have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                  have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                  simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, y0] at heq
                  split_ifs at heq with h1
                  · exact hz_ok.2 ⟨⟨c₂.val - L, by omega⟩, heq.symm⟩
                  · have hmS := (eS ⟨c₁.val - 1, by omega⟩).2; rw [heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                · exfalso
                  have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                  have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                  simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, y0] at heq
                  split_ifs at heq with h2
                  · exact hz_ok.2 ⟨⟨c₁.val - L, by omega⟩, heq⟩
                  · have hmS := (eS ⟨c₂.val - 1, by omega⟩).2; rw [← heq] at hmS
                    exact (Finset.mem_compl.mp hmS) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                · have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                  have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                  simp only [concatIdx, hcc1, hcc2, Fin.append_right] at heq
                  have hidx := congrArg Fin.val (hz_ok.1 heq); dsimp at hidx; exact Fin.ext (by omega)
              have hbij_upd : Function.Bijective (concatIdx hLm (Function.update y0 ⟨0, hL⟩ a)
                  (Function.update z ⟨0, hm⟩ b)) := by
                refine Finite.injective_iff_bijective.mp ?_
                have hne0 : leviCivita hLm (Function.update y0 ⟨0, hL⟩ a) (Function.update z ⟨0, hm⟩ b) ≠ 0 := by
                  rw [hswap_eps y0 z hy0_val, leviCivita_eq_sign hLm (Equiv.ofBijective _ hy0_val.2.2) rfl]
                  exact neg_ne_zero.mpr (by exact_mod_cast Units.ne_zero _)
                intro c₁ c₂ heq; by_contra hne
                exact hne0 (leviCivita_eq_zero_of_not_injective hLm fun hi => hne (hi heq))
              rw [hstar_eval z y0 hy0_val.2.2,
                hstar_eval (Function.update z ⟨0, hm⟩ b) (Function.update y0 ⟨0, hL⟩ a) hbij_upd,
                hswap_eps y0 z hy0_val]
              have heps_sq : leviCivita hLm y0 z * star (leviCivita hLm y0 z) = 1 := by
                rw [leviCivita_eq_sign hLm (Equiv.ofBijective _ hy0_val.2.2) rfl]
                simp only [Complex.star_def, map_intCast]
                rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
              have hprod_eq : -(leviCivita hLm y0 z * ψ y0 *
                  star (-leviCivita hLm y0 z * ψ (Function.update y0 ⟨0, hL⟩ a))) =
                  ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a)) := by
                rw [star_mul', star_neg]
                calc
                  -(leviCivita hLm y0 z * ψ y0 * (-star (leviCivita hLm y0 z) * star (ψ (Function.update y0 ⟨0, hL⟩ a))))
                    = (leviCivita hLm y0 z * star (leviCivita hLm y0 z)) * (ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a))) := by ring
                  _ = ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a)) := by rw [heps_sq, one_mul]
              rw [← mul_neg, hprod_eq]
              -- The valid y's for z are exactly permutations of y0 fixing slot 0, so (L - 1)! terms, all equal!
              have hsub : ∑ y : Fin L → Fin n,
                    (if validOff y z then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0) =
                  ∑ y ∈ Finset.univ.filter (fun y : Fin L → Fin n => validOff y z),
                    ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) := by
                rw [Finset.sum_filter]
              rw [hsub]
              -- Biject validOff y z with Equiv.Perm (Fin (L - 1))
              let liftPerm (σ : Equiv.Perm (Fin (L - 1))) : Equiv.Perm (Fin L) :=
                { toFun := fun i => if hi : i.val = 0 then ⟨0, hL⟩ else ⟨(σ ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1, by have := (σ ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩
                  invFun := fun i => if hi : i.val = 0 then ⟨0, hL⟩ else ⟨(σ.symm ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1, by have := (σ.symm ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩
                  left_inv := fun i => by
                    by_cases hi : i.val = 0
                    · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
                    · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                      apply Fin.ext; dsimp
                      rw [Equiv.symm_apply_apply]; dsimp; omega
                  right_inv := fun i => by
                    by_cases hi : i.val = 0
                    · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
                    · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                      apply Fin.ext; dsimp
                      rw [Equiv.apply_symm_apply]; dsimp; omega }
              have hbij_y : ∑ y ∈ Finset.univ.filter (fun y : Fin L → Fin n => validOff y z),
                    ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) =
                  ∑ σ : Equiv.Perm (Fin (L - 1)),
                    ψ (y0 ∘ liftPerm σ) * star (ψ (Function.update (y0 ∘ liftPerm σ) ⟨0, hL⟩ a)) := by
                symm
                refine Finset.sum_bij (fun σ _ => y0 ∘ liftPerm σ) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro σ _
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y0, liftPerm], hza, ?_⟩
                  refine Finite.injective_iff_bijective.mp ?_
                  have hne0 : leviCivita hLm (y0 ∘ liftPerm σ) z ≠ 0 := by
                    rw [leviCivita_perm_left hLm y0 z (liftPerm σ),
                      leviCivita_eq_sign hLm (Equiv.ofBijective _ hy0_val.2.2) rfl]
                    exact mul_ne_zero (by exact_mod_cast Units.ne_zero _) (by exact_mod_cast Units.ne_zero _)
                  intro c₁ c₂ heq; by_contra hne
                  exact hne0 (leviCivita_eq_zero_of_not_injective hLm fun hi => hne (hi heq))
                · intro σ₁ _ σ₂ _ heq
                  apply Equiv.ext; intro j
                  have hj := congr_fun heq ⟨j.val + 1, by omega⟩
                  simp only [Function.comp_apply, liftPerm, Equiv.coe_fn_mk, Nat.add_eq_zero_iff,
                    one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, y0] at hj
                  exact eS.injective (Subtype.ext hj)
                · intro y hy
                  have hv := (Finset.mem_filter.mp hy).2
                  have hymem (j : Fin (L - 1)) : y ⟨j.val + 1, by omega⟩ ∈ S := by
                    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                    rintro (⟨k, _, hk⟩ | hbeq)
                    · have hc1 : ((Fin.castAdd m ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                          Fin.castAdd m ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                      have hc2 : ((Fin.natAdd L k).cast hLm).cast hLm.symm = Fin.natAdd L k := Fin.ext rfl
                      have h1 : concatIdx hLm y z ((Fin.castAdd m ⟨j.val + 1, by omega⟩).cast hLm) =
                          concatIdx hLm y z ((Fin.natAdd L k).cast hLm) := by
                        rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
                        exact hk.symm
                      have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2; omega
                    · have hc1 : ((Fin.castAdd m ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                          Fin.castAdd m ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                      have hc2 : ((Fin.castAdd m ⟨0, hL⟩).cast hLm).cast hLm.symm =
                          Fin.castAdd m ⟨0, hL⟩ := Fin.ext rfl
                      have h1 : concatIdx hLm y z ((Fin.castAdd m ⟨j.val + 1, by omega⟩).cast hLm) =
                          concatIdx hLm y z ((Fin.castAdd m ⟨0, hL⟩).cast hLm) := by
                        rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_left, hv.1]
                        exact hbeq
                      have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2
                  let f : Fin (L - 1) → Fin (L - 1) := fun j => eS.symm ⟨y ⟨j.val + 1, by omega⟩, hymem j⟩
                  have hfinj : Function.Injective f := by
                    intro j₁ j₂ heq
                    have hy_eq : y ⟨j₁.val + 1, by omega⟩ = y ⟨j₂.val + 1, by omega⟩ :=
                      congrArg Subtype.val (eS.symm.injective heq)
                    have hc1 : ((Fin.castAdd m ⟨j₁.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                        Fin.castAdd m ⟨j₁.val + 1, by omega⟩ := Fin.ext rfl
                    have hc2 : ((Fin.castAdd m ⟨j₂.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                        Fin.castAdd m ⟨j₂.val + 1, by omega⟩ := Fin.ext rfl
                    have h1 : concatIdx hLm y z ((Fin.castAdd m ⟨j₁.val + 1, by omega⟩).cast hLm) =
                        concatIdx hLm y z ((Fin.castAdd m ⟨j₂.val + 1, by omega⟩).cast hLm) := by
                      rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_left]
                      exact hy_eq
                    have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2; exact Fin.ext (by omega)
                  let σ : Equiv.Perm (Fin (L - 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
                  refine ⟨σ, Finset.mem_univ _, ?_⟩
                  funext i
                  by_cases hi : i.val = 0
                  · have hi0 : i = ⟨0, hL⟩ := Fin.ext hi; rw [hi0, hv.1]; simp [liftPerm, y0]
                  · let j : Fin (L - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
                    have hij : (⟨j.val + 1, by omega⟩ : Fin L) = i := Fin.ext (by dsimp [j]; omega)
                    simp only [Function.comp_apply, liftPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte, y0,
                      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
                    change (eS (eS.symm ⟨y ⟨j.val + 1, by omega⟩, hymem j⟩)).1 = y i
                    simp [hij]
              rw [hbij_y]
              have hterm (σ : Equiv.Perm (Fin (L - 1))) :
                  ψ (y0 ∘ liftPerm σ) * star (ψ (Function.update (y0 ∘ liftPerm σ) ⟨0, hL⟩ a)) =
                    ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a)) := by
                have hupd_eq : Function.update (y0 ∘ liftPerm σ) ⟨0, hL⟩ a =
                    (Function.update y0 ⟨0, hL⟩ a) ∘ liftPerm σ := by
                  funext i
                  by_cases hi : i = ⟨0, hL⟩
                  · subst hi; simp [liftPerm]
                  · have hne0 : (liftPerm σ i) ≠ ⟨0, hL⟩ := by
                      intro h; apply hi; exact (liftPerm σ).injective (by simpa [liftPerm] using h)
                    simp [Function.update_of_ne hi, Function.update_of_ne hne0]
                have hψ1 : ψ (y0 ∘ liftPerm σ) = (Equiv.Perm.sign (liftPerm σ) : ℂ) * ψ y0 :=
                  hψ (liftPerm σ) y0
                have hψ2 : ψ ((Function.update y0 ⟨0, hL⟩ a) ∘ liftPerm σ) =
                    (Equiv.Perm.sign (liftPerm σ) : ℂ) * ψ (Function.update y0 ⟨0, hL⟩ a) :=
                  hψ (liftPerm σ) (Function.update y0 ⟨0, hL⟩ a)
                rw [hupd_eq, hψ1, hψ2, star_mul']
                have hsq : (Equiv.Perm.sign (liftPerm σ) : ℂ) * star (Equiv.Perm.sign (liftPerm σ) : ℂ) = 1 := by
                  simp only [Complex.star_def, map_intCast]
                  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
                calc
                  (Equiv.Perm.sign (liftPerm σ) : ℂ) * ψ y0 *
                      (star (Equiv.Perm.sign (liftPerm σ) : ℂ) * star (ψ (Function.update y0 ⟨0, hL⟩ a)))
                    = ((Equiv.Perm.sign (liftPerm σ) : ℂ) * star (Equiv.Perm.sign (liftPerm σ) : ℂ)) *
                        (ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a))) := by ring
                  _ = ψ y0 * star (ψ (Function.update y0 ⟨0, hL⟩ a)) := by rw [hsq, one_mul]
              simp_rw [hterm]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
            · -- Either z is not injective OR b ∈ range z -> both sides vanish!
              have hzero_rhs : hodgeStar hLm ψ z * star (hodgeStar hLm ψ (Function.update z ⟨0, hm⟩ b)) = 0 := by
                push Not at hz_ok
                by_cases hinj : Function.Injective z
                · rcases hz_ok hinj with ⟨j, hj⟩
                  have hj0 : j ≠ ⟨0, hm⟩ := by intro h; subst h; rw [hza] at hj; exact hab hj
                  have hrep : Function.update z ⟨0, hm⟩ b ⟨0, hm⟩ = Function.update z ⟨0, hm⟩ b j := by
                    simp [Function.update_of_ne hj0, hj]
                  rw [(hodgeStar_isAlternating hLm ψ).eq_zero_of_eq (Ne.symm hj0) hrep, star_zero, mul_zero]
                · simp only [Function.Injective] at hinj; push Not at hinj
                  rcases hinj with ⟨j₁, j₂, heq, hne⟩
                  rw [(hodgeStar_isAlternating hLm ψ).eq_zero_of_eq hne heq, zero_mul]
              rw [hzero_rhs, mul_zero, neg_zero]
              apply Finset.sum_eq_zero; intro y _
              have hnv : ¬ validOff y z := by
                rintro ⟨hyb, _, hbij⟩
                push Not at hz_ok
                by_cases hinj : Function.Injective z
                · rcases hz_ok hinj with ⟨j, hj⟩
                  have hc1 : ((Fin.castAdd m ⟨0, hL⟩).cast hLm).cast hLm.symm =
                      Fin.castAdd m ⟨0, hL⟩ := Fin.ext rfl
                  have hc2 : ((Fin.natAdd L j).cast hLm).cast hLm.symm = Fin.natAdd L j := Fin.ext rfl
                  have h1 : concatIdx hLm y z ((Fin.castAdd m ⟨0, hL⟩).cast hLm) =
                      concatIdx hLm y z ((Fin.natAdd L j).cast hLm) := by
                    rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right, hyb]
                    exact hj.symm
                  have h2 := congrArg Fin.val (hbij.1 h1); simp at h2; omega
                · simp only [Function.Injective] at hinj; push Not at hinj
                  rcases hinj with ⟨j₁, j₂, heq, hne⟩
                  have hc1 : ((Fin.natAdd L j₁).cast hLm).cast hLm.symm = Fin.natAdd L j₁ := Fin.ext rfl
                  have hc2 : ((Fin.natAdd L j₂).cast hLm).cast hLm.symm = Fin.natAdd L j₂ := Fin.ext rfl
                  have h1 : concatIdx hLm y z ((Fin.natAdd L j₁).cast hLm) =
                      concatIdx hLm y z ((Fin.natAdd L j₂).cast hLm) := by
                    rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right]
                    exact heq
                  have h2 := congrArg Fin.val (hbij.1 h1); simp at h2; exact hne (Fin.ext (by omega))
              simp [hnv]
          · rw [ite_eq_right hza, mul_zero, neg_zero]
            apply Finset.sum_eq_zero; intro y _; simp [validOff, hza]
        have hdouble2 : ∑ y : Fin L → Fin n, ∑ z : Fin m → Fin n,
              (if validOff y z then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0) =
            ((m - 1).factorial : ℂ) * ∑ y : Fin L → Fin n,
              if y ⟨0, hL⟩ = b then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          by_cases hyb : y ⟨0, hL⟩ = b
          · rw [ite_eq_left hyb]
            by_cases hy_ok : Function.Injective y ∧ a ∉ Set.range y
            · let T : Finset (Fin n) := (Finset.univ.image y ∪ {a})ᶜ
              have hTcard : T.card = m - 1 := by
                have ha_not : a ∉ Finset.univ.image y := by
                  rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact hy_ok.2 ⟨i, hi⟩
                rw [Finset.card_compl, Finset.card_union_of_disjoint (by simp [ha_not]),
                  Finset.card_image_of_injective _ hy_ok.1, Finset.card_singleton, Finset.card_univ,
                  Fintype.card_fin, Fintype.card_fin]; omega
              let eT : Fin (m - 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
              have hcnt : (Finset.univ.filter (fun z : Fin m → Fin n => validOff y z)).card = (m - 1).factorial := by
                have hbij : (Finset.univ.filter (fun z : Fin m → Fin n => validOff y z)).card =
                    (Finset.univ : Finset (Equiv.Perm (Fin (m - 1)))).card := by
                  refine Finset.card_bij (fun z hz => by
                      have hv := (Finset.mem_filter.mp hz).2
                      have hmem (j : Fin (m - 1)) : z ⟨j.val + 1, by omega⟩ ∈ T := by
                        rw [Finset.mem_compl, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                        rintro (⟨i, _, hi⟩ | haeq)
                        · have hc1 : ((Fin.castAdd m i).cast hLm).cast hLm.symm = Fin.castAdd m i := Fin.ext rfl
                          have hc2 : ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                          have h1 : concatIdx hLm y z ((Fin.castAdd m i).cast hLm) =
                              concatIdx hLm y z ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm) := by
                            rw [concatIdx, concatIdx, hc1, hc2, Fin.append_left, Fin.append_right]
                            exact hi
                          have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2; have := i.isLt; omega
                        · have hc1 : ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨j.val + 1, by omega⟩ := Fin.ext rfl
                          have hc2 : ((Fin.natAdd L ⟨0, hm⟩).cast hLm).cast hLm.symm =
                              Fin.natAdd L ⟨0, hm⟩ := Fin.ext rfl
                          have h1 : concatIdx hLm y z ((Fin.natAdd L ⟨j.val + 1, by omega⟩).cast hLm) =
                              concatIdx hLm y z ((Fin.natAdd L ⟨0, hm⟩).cast hLm) := by
                            rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right, hv.2.1]
                            exact haeq
                          have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2
                      let f : Fin (m - 1) → Fin (m - 1) := fun j => eT.symm ⟨z ⟨j.val + 1, by omega⟩, hmem j⟩
                      have hfinj : Function.Injective f := by
                        intro j₁ j₂ heq
                        have hz_eq : z ⟨j₁.val + 1, by omega⟩ = z ⟨j₂.val + 1, by omega⟩ :=
                          congrArg Subtype.val (eT.symm.injective heq)
                        have hc1 : ((Fin.natAdd L ⟨j₁.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                            Fin.natAdd L ⟨j₁.val + 1, by omega⟩ := Fin.ext rfl
                        have hc2 : ((Fin.natAdd L ⟨j₂.val + 1, by omega⟩).cast hLm).cast hLm.symm =
                            Fin.natAdd L ⟨j₂.val + 1, by omega⟩ := Fin.ext rfl
                        have h1 : concatIdx hLm y z ((Fin.natAdd L ⟨j₁.val + 1, by omega⟩).cast hLm) =
                            concatIdx hLm y z ((Fin.natAdd L ⟨j₂.val + 1, by omega⟩).cast hLm) := by
                          rw [concatIdx, concatIdx, hc1, hc2, Fin.append_right, Fin.append_right]
                          exact hz_eq
                        have h2 := congrArg Fin.val (hv.2.2.1 h1); simp at h2; exact Fin.ext (by omega)
                      exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj))
                    (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · intro z₁ hz₁ z₂ hz₂ heq
                    have hv1 := (Finset.mem_filter.mp hz₁).2
                    have hv2 := (Finset.mem_filter.mp hz₂).2
                    funext k
                    by_cases hk0 : k.val = 0
                    · have hk : k = ⟨0, hm⟩ := Fin.ext hk0; rw [hk, hv1.2.1, hv2.2.1]
                    · let j : Fin (m - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
                      have hkj : (⟨j.val + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [j]; omega)
                      have h1 := congrArg (fun τ : Equiv.Perm (Fin (m - 1)) => (eT (τ j)).1) heq
                      simpa [hkj] using h1
                  · intro τ _
                    let z : Fin m → Fin n := fun k =>
                      if hk : k.val = 0 then a else (eT (τ ⟨k.val - 1, by have := k.isLt; omega⟩)).1
                    have hz_val : validOff y z := by
                      refine ⟨hyb, by simp [z], Finite.injective_iff_bijective.mp ?_⟩
                      intro c₁ c₂ heq
                      by_cases hc1 : c₁.val < L <;> by_cases hc2 : c₂.val < L
                      · have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left] at heq
                        exact Fin.ext (by have := congrArg Fin.val (hy_ok.1 heq); dsimp at this; exact this)
                      · exfalso
                        have hcc1 : c₁.cast hLm.symm = Fin.castAdd m ⟨c₁.val, hc1⟩ := Fin.ext rfl
                        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, z] at heq
                        split_ifs at heq with h0
                        · exact hy_ok.2 ⟨⟨c₁.val, hc1⟩, heq⟩
                        · have hmT := (eT (τ ⟨c₂.val - L - 1, by omega⟩)).2; rw [← heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exfalso
                        have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        have hcc2 : c₂.cast hLm.symm = Fin.castAdd m ⟨c₂.val, hc2⟩ := Fin.ext rfl
                        simp only [concatIdx, hcc1, hcc2, Fin.append_left, Fin.append_right, z] at heq
                        split_ifs at heq with h0
                        · exact hy_ok.2 ⟨⟨c₂.val, hc2⟩, heq.symm⟩
                        · have hmT := (eT (τ ⟨c₁.val - L - 1, by omega⟩)).2; rw [heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · have hcc1 : c₁.cast hLm.symm = Fin.natAdd L ⟨c₁.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        have hcc2 : c₂.cast hLm.symm = Fin.natAdd L ⟨c₂.val - L, by omega⟩ := Fin.ext (by simp; omega)
                        simp only [concatIdx, hcc1, hcc2, Fin.append_right, z] at heq
                        split_ifs at heq with h1 h2
                        · exact Fin.ext (by omega)
                        · exfalso; have hmT := (eT (τ ⟨c₂.val - L - 1, by omega⟩)).2; rw [← heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_right _ (Finset.mem_singleton_self a))
                        · exfalso; have hmT := (eT (τ ⟨c₁.val - L - 1, by omega⟩)).2; rw [heq] at hmT
                          exact (Finset.mem_compl.mp hmT) (Finset.mem_union_right _ (Finset.mem_singleton_self a))
                        · have hidx := congrArg Fin.val (τ.injective (eT.injective (Subtype.ext heq)))
                          dsimp at hidx; exact Fin.ext (by omega)
                    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_val⟩, ?_⟩
                    apply Equiv.ext; intro j; simp [z]
                rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
              rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]
            · push Not at hy_ok
              have hzero : ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) = 0 := by
                by_cases hinj : Function.Injective y
                · rcases hy_ok hinj with ⟨i, hi⟩
                  have hi0 : i ≠ ⟨0, hL⟩ := by intro h; subst h; rw [hyb] at hi; exact hab hi.symm
                  have hrep : Function.update y ⟨0, hL⟩ a ⟨0, hL⟩ = Function.update y ⟨0, hL⟩ a i := by
                    simp [Function.update_of_ne hi0, hi]
                  rw [hψ.eq_zero_of_eq (Ne.symm hi0) hrep, star_zero, mul_zero]
                · simp only [Function.Injective] at hinj; push Not at hinj
                  rcases hinj with ⟨i₁, i₂, heq, hne⟩
                  rw [hψ.eq_zero_of_eq hne heq, zero_mul]
              rw [hzero, mul_zero]
              apply Finset.sum_eq_zero; intro z _; split_ifs <;> rfl
          · rw [ite_eq_right hyb, mul_zero]
            apply Finset.sum_eq_zero; intro z _; simp [validOff, hyb]
        have hcomm := hdouble1.symm.trans ((Finset.sum_comm).trans hdouble2)
        have hfactL1 : (L.factorial : ℂ) = (L : ℂ) * ((L - 1).factorial : ℂ) := by
          cases L with | zero => omega | succ L' => rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hfactL1_ne : ((L - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hres : (∑ z : Fin m → Fin n,
              if z ⟨0, hm⟩ = a then hodgeStar hLm ψ z * star (hodgeStar hLm ψ (Function.update z ⟨0, hm⟩ b)) else 0) =
            -((L - 1).factorial : ℂ)⁻¹ * (((m - 1).factorial : ℂ) *
              ∑ y : Fin L → Fin n, if y ⟨0, hL⟩ = b then ψ y * star (ψ (Function.update y ⟨0, hL⟩ a)) else 0) := by
          apply mul_left_cancel₀ (neg_ne_zero.mpr hfactL1_ne)
          rw [hcomm]
          field_simp [hfactL1_ne]
        rw [hres, hfactL1]
        have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hL_ne, hfactL1_ne]
    refine ⟨?_, hentry⟩
    -- Take trace of `hentry` to get the exact norm identity!
    have htr := trace_unnormRDM (n := fun _ : Fin m => n) ⟨0, hm⟩ (hodgeStar hLm ψ)
    have htr_eval : (unnormRDM (n := fun _ : Fin m => n) ⟨0, hm⟩ (hodgeStar hLm ψ)).trace =
        ((m.factorial : ℂ) * (m : ℂ)⁻¹ * (L.factorial : ℂ)⁻¹) *
          ((n : ℂ) * (tensorNormSq ψ : ℂ) - (L : ℂ) * (tensorNormSq ψ : ℂ)) := by
      simp only [Matrix.trace, Matrix.diag]
      simp_rw [hentry]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : (tensorNormSq ψ : ℂ) * ∑ _a : Fin n, (if True then (1 : ℂ) else 0) =
          (n : ℂ) * (tensorNormSq ψ : ℂ) := by simp [mul_comm]
      have h2 : ∑ a : Fin n, unnormRDM (n := fun _ : Fin L => n) ⟨0, hL⟩ ψ a a =
          (tensorNormSq ψ : ℂ) := trace_unnormRDM ⟨0, hL⟩ ψ
      rw [h1, h2]
    rw [htr_eval] at htr
    have hnmL : (n : ℂ) - (L : ℂ) = (m : ℂ) := by
      have : (L : ℂ) + (m : ℂ) = (n : ℂ) := by exact_mod_cast hLm
      linear_combination -this
    have hfactm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfactL_ne : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
    calc
      (m.factorial : ℂ)⁻¹ * (tensorNormSq (hodgeStar hLm ψ) : ℂ)
        = (m.factorial : ℂ)⁻¹ * (((m.factorial : ℂ) * (m : ℂ)⁻¹ * (L.factorial : ℂ)⁻¹) *
            (((n : ℂ) - (L : ℂ)) * (tensorNormSq ψ : ℂ))) := by rw [← htr]; ring
      _ = (m.factorial : ℂ)⁻¹ * (((m.factorial : ℂ) * (m : ℂ)⁻¹ * (L.factorial : ℂ)⁻¹) *
            ((m : ℂ) * (tensorNormSq ψ : ℂ))) := by rw [hnmL]
      _ = (L.factorial : ℂ)⁻¹ * (tensorNormSq ψ : ℂ) := by field_simp [hfactm_ne, hm_ne, hfactL_ne]
  -- Now divide `hstar_norm_rdm.2` by `tensorNormSq (hodgeStar hLm ψ)`!
  have hnorm_ne : (tensorNormSq ψ : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, tensorNormSq_eq_zero_iff]; exact hne
  have hfactm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfactL_ne : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstar_norm : (tensorNormSq (hodgeStar hLm ψ) : ℂ) =
      (m.factorial : ℂ) * (L.factorial : ℂ)⁻¹ * (tensorNormSq ψ : ℂ) := by
    have h1 := congrArg ((m.factorial : ℂ) * ·) hstar_norm_rdm.1
    rw [← mul_assoc, mul_inv_cancel₀ hfactm_ne, one_mul] at h1
    rw [h1]; ring
  ext a b
  simp only [rdmFermion, rdmGeneral, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [hstar_norm_rdm.2 a b, hstar_norm]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, mul_one]
    field_simp [hnorm_ne, hfactm_ne, hfactL_ne, hm_ne]
  · simp only [hab, ↓reduceIte, mul_zero, zero_sub]
    field_simp [hnorm_ne, hfactm_ne, hfactL_ne, hm_ne]

/-- Hodge duality transports `ReducedSpectrumDeterminesLUFermion` from `m` to `L` (`L + m = n`,
`1 ≤ L`, `1 ≤ m`). -/
public theorem reducedSpectrumDeterminesLU_fermion_of_compl {L m n : ℕ} (hLm : L + m = n)
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hM : ReducedSpectrumDeterminesLUFermion (L := m) (n := n) hm) :
    ReducedSpectrumDeterminesLUFermion (L := L) (n := n) hL := by
  intro ψ₁ ψ₂ h₁ h₂ hne₁ hne₂
  have hstar_ne (ψ : FermionTensor L n) (hψ : IsAlternatingTensor ψ) (hne : ψ ≠ 0) :
      hodgeStar hLm ψ ≠ 0 := by
    intro h0
    have hb := congrArg (hodgeStar (by omega : m + L = n)) h0
    rw [map_zero, hodgeStar_hodgeStar hLm (by omega : m + L = n) hψ] at hb
    exact hne ((smul_eq_zero.mp hb).resolve_left (by exact_mod_cast Units.ne_zero _))
  have hspec_iff :
      SameHermitianSpectrum (rdmFermion hL ψ₁) (rdmFermion hL ψ₂) ↔
      SameHermitianSpectrum (rdmFermion hm (hodgeStar hLm ψ₁)) (rdmFermion hm (hodgeStar hLm ψ₂)) := by
    rw [rdmFermion_hodgeStar hLm hL hm h₁ hne₁, rdmFermion_hodgeStar hLm hL hm h₂ hne₂]
    have hconj_transpose : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ),
        U.val * A * U.valᴴ = B → (unitaryConj U).val * Aᵀ * (unitaryConj U).valᴴ = Bᵀ := by
      intro U A B h
      have hT := congrArg Matrix.transpose h
      have hUconj : (unitaryConj U).val = (U.valᴴ)ᵀ := rfl
      have hUconjH : (unitaryConj U).valᴴ = U.valᵀ := by
        ext i j; simp [unitaryConj, Matrix.conjTranspose_apply]
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at hT
      rw [hUconjH, hUconj, Matrix.mul_assoc]
      exact hT
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨unitaryConj U, ?_⟩
      have hUT := hconj_transpose U _ _ hU
      have hUunit : (unitaryConj U).val * (unitaryConj U).valᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (unitaryConj U).2
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUunit,
        Matrix.mul_smul, Matrix.smul_mul, hUT]
    · rintro ⟨U, hU⟩
      have hUunit : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUunit,
        Matrix.mul_smul, Matrix.smul_mul] at hU
      have h1 := congrArg ((m : ℂ) • ·) hU
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul, one_smul] at h1
      have h2 : (L : ℂ) • (U.val * (rdmFermion hL ψ₁)ᵀ * U.valᴴ) =
          (L : ℂ) • (rdmFermion hL ψ₂)ᵀ := by
        have := congrArg (1 - ·) h1
        simpa [sub_sub_cancel] using this
      have h3 := congrArg ((L : ℂ)⁻¹ • ·) h2
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hL_ne, one_smul, one_smul] at h3
      refine ⟨unitaryConj U, ?_⟩
      have hT := hconj_transpose U _ _ h3
      simpa [Matrix.transpose_transpose] using hT
  rw [hspec_iff, luEquivFermion_hodgeStar_iff hLm h₁ h₂]
  exact hM (hodgeStar hLm ψ₁) (hodgeStar hLm ψ₂) (hodgeStar_isAlternating hLm ψ₁)
    (hodgeStar_isAlternating hLm ψ₂) (hstar_ne ψ₁ h₁ hne₁) (hstar_ne ψ₂ h₂ hne₂)

/-- Top exterior power `Λ^n ℂⁿ` (`L = n ≥ 1`) is 1-dimensional, so every two nonzero alternating
states are proportional (hence LU-equivalent with `U = 1`). -/
public theorem reducedSpectrumDeterminesLU_fermion_top {n : ℕ} (hn : 1 ≤ n) :
    ReducedSpectrumDeterminesLUFermion (L := n) (n := n) hn := by
  intro ψ₁ ψ₂ h₁ h₂ hne₁ hne₂
  refine ⟨fun _ => ?_, fun ⟨c, U, hc, hact⟩ => by
    refine ⟨U, ?_⟩
    rw [rdmFermion, ← rdmGeneral_unitaryAct ⟨0, hn⟩ (fun _ => U) ψ₁]
    change rdmGeneral ⟨0, hn⟩ (unitaryActFermion n n U ψ₁) = _
    rw [hact, rdmGeneral_smul _ hc]; rfl⟩
  have h1d (ψ : FermionTensor n n) (hψ : IsAlternatingTensor ψ) (x : Fin n → Fin n) :
      ψ x = (if h : Function.Bijective x then (Equiv.Perm.sign (Equiv.ofBijective x h) : ℂ) * ψ id else 0) := by
    by_cases hbij : Function.Bijective x
    · rw [dite_eq_left hbij]
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective x hbij
      have hx : x = id ∘ σ := rfl
      simpa [hx] using hψ σ id
    · rw [dite_eq_right hbij]
      have hni : ¬ Function.Injective x := fun h => hbij (Finite.injective_iff_bijective.mp h)
      simp only [Function.Injective] at hni; push Not at hni
      rcases hni with ⟨i₁, i₂, heq, hne⟩
      exact hψ.eq_zero_of_eq hne heq
  have h1id : ψ₁ id ≠ 0 := by
    intro h0; apply hne₁; funext x; rw [h1d ψ₁ h₁ x, h0]; simp
  have h2id : ψ₂ id ≠ 0 := by
    intro h0; apply hne₂; funext x; rw [h1d ψ₂ h₂ x, h0]; simp
  refine ⟨ψ₁ id * (ψ₂ id)⁻¹, 1, mul_ne_zero h1id (inv_ne_zero h2id), ?_⟩
  rw [unitaryActFermion, show (1 : Matrix.unitaryGroup (Fin n) ℂ).val = 1 from rfl, tensorMap_one]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, h1d ψ₁ h₁ x, h1d ψ₂ h₂ x]
  split_ifs
  · field_simp [h2id]
  · simp

/-!
### Non-spherical cases (`L ≥ 3` and fermionic `L ≥ 3, n - L ≥ 3`): W vs asymmetric-GHZ obstruction
-/

/-- Unitary transformations preserve `generalCone`, hence preserve `RankAtMost`. -/
private theorem rankAtMost_unitaryActGeneral {L : ℕ} {n : Fin L → ℕ}
    (U : ∀ j : Fin L, Matrix.unitaryGroup (Fin (n j)) ℂ) {r : ℕ} {ψ : GeneralTensor n}
    (hr : RankAtMost (generalCone n) r ψ) :
    RankAtMost (generalCone n) r (unitaryActGeneral U ψ) := by
  apply rankAtMost_map (unitaryActGeneral U) _ hr
  rintro _ ⟨a, rfl⟩
  exact ⟨fun j => (U j).val.mulVecLin (a j), tensorMap_generalProduct _ a⟩

/-- Unitary transformations preserve `bosonCone`, hence preserve `RankAtMost`. -/
private theorem rankAtMost_unitaryActBoson {L n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {r : ℕ} {ψ : BosonTensor L n}
    (hr : RankAtMost (bosonCone L n) r ψ) :
    RankAtMost (bosonCone L n) r (unitaryActBoson L n U ψ) := by
  apply rankAtMost_map (unitaryActBoson L n U) _ hr
  rintro _ ⟨c, a, rfl⟩
  exact ⟨c, U.val.mulVecLin a, by rw [unitaryActBoson, map_smul, tensorMap_bosonPower]⟩

/-- Unitary transformations preserve `fermionCone`, hence preserve `RankAtMost`. -/
private theorem rankAtMost_unitaryActFermion {L n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {r : ℕ} {ψ : FermionTensor L n}
    (hr : RankAtMost (fermionCone L n) r ψ) :
    RankAtMost (fermionCone L n) r (unitaryActFermion L n U ψ) := by
  apply rankAtMost_map (unitaryActFermion L n U) _ hr
  rintro _ ⟨c, v, rfl⟩
  exact ⟨c, fun j => U.val.mulVecLin (v j), by rw [unitaryActFermion, map_smul, tensorMap_wedgeProd]⟩

/-- **Obstruction for distinguishable particles (`L ≥ 3, n_j ≥ 2`):** `generalW hn` (rank 3) and
the asymmetric GHZ state `√2 |0000...0⟩ + |1110...0⟩` (rank ≤ 2) have identical one-particle
reduced density matrices at every party yet are not LU-equivalent. -/
public theorem not_reducedSpectrumDeterminesLU_distinguishable {k : ℕ} {n : Fin (3 + k) → ℕ}
    (hn : ∀ j : Fin (3 + k), 2 ≤ n j) :
    ¬ ReducedSpectrumDeterminesLUGeneral n := by
  intro hcrit
  let e0 (j : Fin (3 + k)) : Fin (n j) := Fin.castLE (hn j) 0
  let e1 (j : Fin (3 + k)) : Fin (n j) := Fin.castLE (hn j) 1
  have he01 (j : Fin (3 + k)) : e0 j ≠ e1 j := by
    intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  let ψW : GeneralTensor n := generalW hn
  let x0 : ∀ j : Fin (3 + k), Fin (n j) := fun j => e0 j
  let x1 : ∀ j : Fin (3 + k), Fin (n j) := fun j => if j.val < 3 then e1 j else e0 j
  let prod0 : GeneralTensor n := generalProduct (fun j => basisVectorN (x0 j))
  let prod1 : GeneralTensor n := generalProduct (fun j => basisVectorN (x1 j))
  let ψG : GeneralTensor n := ((Real.sqrt 2 : ℝ) : ℂ) • prod0 + prod1
  have hprod_eval (t : ∀ j : Fin (3 + k), Fin (n j)) (z : ∀ j : Fin (3 + k), Fin (n j)) :
      generalProduct (fun j => basisVectorN (t j)) z = if z = t then 1 else 0 := by
    simp only [generalProduct]
    by_cases hzt : z = t
    · subst hzt; simp [basisVectorN]
    · rw [ite_eq_right hzt]
      have hex : ∃ j, z j ≠ t j := by
        by_contra hall; push Not at hall; exact hzt (funext hall)
      rcases hex with ⟨j0, hj0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [basisVectorN, hj0])
  have hx01_ne : x0 ≠ x1 := by
    intro h
    have h0 := congr_fun h (Fin.castAdd k 0)
    simp only [x0, x1, Fin.val_castAdd, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] at h0
    exact he01 _ h0
  have hψG_ne : ψG ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 x1
    simp only [ψG, prod0, prod1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hprod_eval, hx01_ne.symm, ↓reduceIte, mul_zero, zero_add] at h1
    exact one_ne_zero h1
  have hψG_rank2 : RankAtMost (generalCone n) 2 ψG := by
    refine ⟨![((Real.sqrt 2 : ℝ) : ℂ) • prod0, prod1], ?_, by simp [Fin.sum_univ_two, ψG]⟩
    intro i; fin_cases i <;> dsimp
    · refine ⟨fun j => if j.val = 0 then ((Real.sqrt 2 : ℝ) : ℂ) • basisVectorN (x0 j) else basisVectorN (x0 j), ?_⟩
      funext z
      simp only [Pi.smul_apply, prod0, generalProduct]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k 0)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k 0))]
      have hrest : ∏ j ∈ Finset.univ.erase (Fin.castAdd k 0),
            (if j.val = 0 then ((Real.sqrt 2 : ℝ) : ℂ) • basisVectorN (x0 j) else basisVectorN (x0 j)) (z j) =
          ∏ j ∈ Finset.univ.erase (Fin.castAdd k 0), basisVectorN (x0 j) (z j) := by
        apply Finset.prod_congr rfl; intro j hj
        have hne : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hne]
      rw [hrest]; simp [mul_assoc]
    · exact ⟨fun j => basisVectorN (x1 j), rfl⟩
  -- Explicit coordinate values of ψW = generalW hn!
  let wIdx (m : Fin 3) : ∀ j : Fin (3 + k), Fin (n j) := fun j =>
    if j = Fin.castAdd k m then e1 j else e0 j
  have hψW_eval (z : ∀ j : Fin (3 + k), Fin (n j)) :
      ψW z = (if z = wIdx 0 then 1 else 0) + (if z = wIdx 1 then 1 else 0) +
        (if z = wIdx 2 then 1 else 0) := by
    simp only [ψW, generalW, embedDims, LinearMap.coe_mk, AddHom.coe_mk, extendedW, embedW,
      wState, basis3, product3, basisVector, Pi.add_apply]
    by_cases hlt2 : ∀ j : Fin (3 + k), (z j).val < 2
    · rw [ite_eq_left hlt2]
      have hcast (j : Fin (3 + k)) :
          Fin.ofNat 2 (z j).val = 0 ↔ z j = e0 j := by
        have hlt := hlt2 j
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hlt] at hv
          exact Fin.ext (by simp [e0, hv])
        · intro h
          apply Fin.ext
          simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hlt]
          rw [h]; simp [e0]
      have hcast1 (j : Fin (3 + k)) :
          Fin.ofNat 2 (z j).val = 1 ↔ z j = e1 j := by
        have hlt := hlt2 j
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_ofNat, Fin.val_one, Nat.mod_eq_of_lt hlt] at hv
          exact Fin.ext (by simp [e1, hv])
        · intro h
          apply Fin.ext
          simp only [Fin.val_ofNat, Fin.val_one, Nat.mod_eq_of_lt hlt]
          rw [h]; simp [e1]
      have heq_w (m : Fin 3) : z = wIdx m ↔
          (z (Fin.castAdd k 0) = (if (0 : Fin 3) = m then e1 _ else e0 _) ∧
           z (Fin.castAdd k 1) = (if (1 : Fin 3) = m then e1 _ else e0 _) ∧
           z (Fin.castAdd k 2) = (if (2 : Fin 3) = m then e1 _ else e0 _) ∧
           ∀ r : Fin k, z (Fin.natAdd 3 r) = e0 (Fin.natAdd 3 r)) := by
        constructor
        · intro hz; subst hz; refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp [wIdx]; by_cases h : (0 : Fin 3) = m <;> simp [h, Fin.castAdd_inj]
          · dsimp [wIdx]; by_cases h : (1 : Fin 3) = m <;> simp [h, Fin.castAdd_inj]
          · dsimp [wIdx]; by_cases h : (2 : Fin 3) = m <;> simp [h, Fin.castAdd_inj]
          · intro r; dsimp [wIdx]
            have hne : Fin.natAdd 3 r ≠ Fin.castAdd k m := by
              intro h; have := congrArg Fin.val h; simp at this; have := m.isLt; omega
            simp [hne]
        · rintro ⟨h0, h1, h2, hr⟩
          funext j
          by_cases hj : j.val < 3
          · obtain ⟨j3, rfl⟩ : ∃ j3 : Fin 3, Fin.castAdd k j3 = j := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
            fin_cases j3 <;> dsimp
            · simpa [wIdx, Fin.castAdd_inj] using h0
            · simpa [wIdx, Fin.castAdd_inj] using h1
            · simpa [wIdx, Fin.castAdd_inj] using h2
          · let r : Fin k := ⟨j.val - 3, by omega⟩
            have hnat : Fin.natAdd 3 r = j := Fin.ext (by dsimp [r]; omega)
            rw [← hnat, hr r]
            have hne : Fin.natAdd 3 r ≠ Fin.castAdd k m := by
              intro h; have := congrArg Fin.val h; simp at this; have := m.isLt; omega
            simp [wIdx, hne]
      by_cases hall : ∀ r : Fin k, z (Fin.natAdd 3 r) = e0 (Fin.natAdd 3 r)
      · have hall' : ∀ r : Fin k, Fin.ofNat 2 (z (Fin.natAdd 3 r)).val = 0 :=
          fun r => (hcast _).mpr (hall r)
        rw [ite_eq_left hall']
        have he10 (j : Fin (3 + k)) : e1 j ≠ e0 j := (he01 j).symm
        simp only [hcast, hcast1, heq_w, hall]
        by_cases h00 : z (Fin.castAdd k 0) = e0 _ <;>
          by_cases h01 : z (Fin.castAdd k 0) = e1 _ <;>
          by_cases h10 : z (Fin.castAdd k 1) = e0 _ <;>
          by_cases h11 : z (Fin.castAdd k 1) = e1 _ <;>
          by_cases h20 : z (Fin.castAdd k 2) = e0 _ <;>
          by_cases h21 : z (Fin.castAdd k 2) = e1 _ <;>
          simp [h00, h01, h10, h11, h20, h21, he01, he10]
      · have hall' : ¬ ∀ r : Fin k, Fin.ofNat 2 (z (Fin.natAdd 3 r)).val = 0 :=
          fun h => hall fun r => (hcast _).mp (h r)
        rw [ite_eq_right hall']
        simp only [heq_w, hall, and_false, ↓reduceIte]
        norm_num
    · rw [ite_eq_right hlt2]
      have hne_w (m : Fin 3) : z ≠ wIdx m := by
        intro h; subst h; apply hlt2; intro j
        dsimp [wIdx]; split_ifs <;> simp [e0, e1]
      simp [hne_w 0, hne_w 1, hne_w 2]
  -- Compute exact RDMs of ψW and ψG: both equal diag(2/3, 1/3, 0, ...) on j < 3 and diag(1, 0, ...) on j ≥ 3!
  have hrdm_eq (j : Fin (3 + k)) : rdmGeneral j ψW = rdmGeneral j ψG := by
    have hnormW : tensorNormSq ψW = 3 := by
      dsimp [tensorNormSq]
      have hw01 : wIdx 0 ≠ wIdx 1 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 0)))
      have hw02 : wIdx 0 ≠ wIdx 2 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 0)))
      have hw12 : wIdx 1 ≠ wIdx 2 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 1)))
      have hsupp : ∑ x, Complex.normSq (ψW x) = ∑ x ∈ ({wIdx 0, wIdx 1, wIdx 2} : Finset _), Complex.normSq (ψW x) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        rw [hψW_eval x]; simp [hx.1, hx.2.1, hx.2.2]
      rw [hsupp, Finset.sum_insert (by simp [hw01, hw02]), Finset.sum_insert (by simp [hw12]),
        Finset.sum_singleton]
      simp [hψW_eval, hw01, hw02, hw12, hw01.symm, hw02.symm, hw12.symm]
      norm_num
    have hnormG : tensorNormSq ψG = 3 := by
      dsimp [tensorNormSq]
      have hsupp : ∑ x, Complex.normSq (ψG x) = ∑ x ∈ ({x0, x1} : Finset _), Complex.normSq (ψG x) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        simp [ψG, prod0, prod1, hprod_eval, hx.1, hx.2]
      rw [hsupp, Finset.sum_insert (by simp [hx01_ne]), Finset.sum_singleton]
      simp [ψG, prod0, prod1, hprod_eval, hx01_ne, hx01_ne.symm, Complex.normSq_ofReal]
      norm_num
    have hun_eq : unnormRDM j ψW = unnormRDM j ψG := by
      ext a b
      simp only [unnormRDM, Matrix.of_apply]
      have hw01 : wIdx 0 ≠ wIdx 1 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 0)))
      have hw02 : wIdx 0 ≠ wIdx 2 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 0)))
      have hw12 : wIdx 1 ≠ wIdx 2 := fun h => he01 _ (Eq.symm (by simpa [wIdx] using congr_fun h (Fin.castAdd k 1)))
      have hlhs : ∑ x, (if x j = a then ψW x * star (ψW (Function.update x j b)) else 0) =
          ∑ x ∈ ({wIdx 0, wIdx 1, wIdx 2} : Finset _),
            if x j = a then ψW x * star (ψW (Function.update x j b)) else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        split_ifs
        · rw [hψW_eval x]; simp [hx.1, hx.2.1, hx.2.2]
        · rfl
      have hrhs : ∑ x, (if x j = a then ψG x * star (ψG (Function.update x j b)) else 0) =
          ∑ x ∈ ({x0, x1} : Finset _),
            if x j = a then ψG x * star (ψG (Function.update x j b)) else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        split_ifs
        · simp [ψG, prod0, prod1, hprod_eval, hx.1, hx.2]
        · rfl
      -- Helper: updating one slot of wIdx m never reaches wIdx m' for m ≠ m' (they differ in 2 slots!)
      have hupd_w_ne (m m' : Fin 3) (hmm : m ≠ m') : Function.update (wIdx m) j b ≠ wIdx m' := by
        intro h
        by_cases hjm : j = Fin.castAdd k m
        · have h1 := congr_fun h (Fin.castAdd k m')
          have hne : Fin.castAdd k m' ≠ j := by rw [hjm]; exact fun e => hmm (Fin.castAdd_inj.mp e).symm
          simp only [Function.update_of_ne hne, wIdx, Fin.castAdd_inj, hmm.symm, ↓reduceIte] at h1
          exact he01 _ h1
        · have h1 := congr_fun h (Fin.castAdd k m)
          simp only [Function.update_of_ne (Ne.symm hjm), wIdx, ↓reduceIte, Fin.castAdd_inj, hmm] at h1
          exact he01 _ h1.symm
      have hupd_x01 : Function.update x0 j b ≠ x1 := by
        intro h
        have hex : ∃ m : Fin 3, Fin.castAdd k m ≠ j := by
          by_cases h0 : Fin.castAdd k 0 = j
          · exact ⟨1, by rw [← h0]; intro e; exact absurd (Fin.castAdd_inj.mp e) (by decide)⟩
          · exact ⟨0, h0⟩
        rcases hex with ⟨m, hm⟩
        have h1 := congr_fun h (Fin.castAdd k m)
        simp only [Function.update_of_ne hm, x0, x1, Fin.val_castAdd, m.isLt, ↓reduceIte] at h1
        exact he01 _ h1
      have hupd_x10 : Function.update x1 j b ≠ x0 := by
        intro h
        have hex : ∃ m : Fin 3, Fin.castAdd k m ≠ j := by
          by_cases h0 : Fin.castAdd k 0 = j
          · exact ⟨1, by rw [← h0]; intro e; exact absurd (Fin.castAdd_inj.mp e) (by decide)⟩
          · exact ⟨0, h0⟩
        rcases hex with ⟨m, hm⟩
        have h1 := congr_fun h (Fin.castAdd k m)
        simp only [Function.update_of_ne hm, x0, x1, Fin.val_castAdd, m.isLt, ↓reduceIte] at h1
        exact he01 _ h1.symm
      have hupd_self (t : ∀ i, Fin (n i)) : Function.update t j b = t ↔ b = t j :=
        ⟨fun h => by simpa using congr_fun h j, fun h => by rw [h, Function.update_eq_self]⟩
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have he10 (i : Fin (3 + k)) : e1 i ≠ e0 i := (he01 i).symm
      rw [hlhs, hrhs, Finset.sum_insert (by simp [hw01, hw02]), Finset.sum_insert (by simp [hw12]),
        Finset.sum_singleton, Finset.sum_insert (by simp [hx01_ne]), Finset.sum_singleton]
      simp only [hψW_eval, hw01, hw02, hw12, hw01.symm, hw02.symm, hw12.symm,
        hupd_w_ne 0 1 (by decide), hupd_w_ne 0 2 (by decide), hupd_w_ne 1 0 (by decide),
        hupd_w_ne 1 2 (by decide), hupd_w_ne 2 0 (by decide), hupd_w_ne 2 1 (by decide),
        ψG, prod0, prod1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hprod_eval, hx01_ne,
        hx01_ne.symm, hupd_x01, hupd_x10, hupd_self]
      by_cases hj3 : j.val < 3
      · obtain ⟨j3, rfl⟩ : ∃ j3 : Fin 3, Fin.castAdd k j3 = j := ⟨⟨j.val, hj3⟩, Fin.ext rfl⟩
        by_cases ha0 : e0 (Fin.castAdd k j3) = a
        · subst ha0
          by_cases hb0 : b = e0 (Fin.castAdd k j3)
          · subst hb0
            fin_cases j3 <;> (dsimp; simp [wIdx, x0, x1, he10, Complex.conj_ofReal, hsq2]; norm_num)
          · fin_cases j3 <;> (dsimp at hb0 ⊢; simp [wIdx, x0, x1, hb0, he10])
        · by_cases ha1 : e1 (Fin.castAdd k j3) = a
          · subst ha1
            by_cases hb1 : b = e1 (Fin.castAdd k j3)
            · subst hb1
              fin_cases j3 <;> (dsimp; simp [wIdx, x0, x1, he01])
            · fin_cases j3 <;> (dsimp at hb1 ⊢; simp [wIdx, x0, x1, hb1, he01])
          · fin_cases j3 <;> (dsimp at ha0 ha1 ⊢; simp [wIdx, x0, x1, ha0, ha1])
      · have hne0 : j ≠ Fin.castAdd k 0 := fun h => hj3 (by rw [h]; simp)
        have hne1 : j ≠ Fin.castAdd k 1 := fun h => hj3 (by rw [h]; simp)
        have hne2 : j ≠ Fin.castAdd k 2 := fun h => hj3 (by rw [h]; simp)
        simp only [wIdx, x0, x1, hne0, hne1, hne2, hj3, ↓reduceIte]
        by_cases ha0 : e0 j = a
        · subst ha0
          by_cases hb0 : b = e0 j
          · subst hb0; simp [Complex.conj_ofReal, hsq2]; norm_num
          · simp [hb0]
        · simp [ha0]
    simp only [rdmGeneral, hnormW, hnormG, hun_eq]
  have hLU : LUEquivGeneral ψW ψG :=
    (hcrit ψW ψG (generalW_ne_zero hn) hψG_ne).mp fun j => ⟨1, by simp [hrdm_eq j]⟩
  rcases hLU with ⟨c, U, hc, hact⟩
  have hW_rank2 : RankAtMost (generalCone n) 2 ψW := by
    have hact_inv : ψW = c • unitaryActGeneral (fun j => star (U j)) ψG := by
      have h1 := congrArg (unitaryActGeneral (fun j => star (U j))) hact
      rw [unitaryActGeneral, unitaryActGeneral, tensorMap_mul, map_smul] at h1
      have hmul : (fun j => ((star (U j)).val * (U j).val).mulVecLin) =
          (fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ).mulVecLin) := by
        funext j; congr 1; exact Matrix.mem_unitaryGroup_iff'.mp (U j).2
      rw [hmul, tensorMap_one] at h1
      exact h1
    rw [hact_inv]
    have h1 := rankAtMost_unitaryActGeneral (fun j => star (U j)) hψG_rank2
    rw [show c • unitaryActGeneral (fun j => star (U j)) ψG =
      (c • (LinearMap.id : GeneralTensor n →ₗ[ℂ] GeneralTensor n))
        (unitaryActGeneral (fun j => star (U j)) ψG) by simp]
    refine rankAtMost_map (c • LinearMap.id) ?_ h1
    rintro _ ⟨a, rfl⟩
    refine ⟨fun j => if j.val = 0 then c • a j else a j, ?_⟩
    funext z
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, generalProduct]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k 0)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k 0))]
    have hrest : ∏ j ∈ Finset.univ.erase (Fin.castAdd k 0),
          (if j.val = 0 then c • a j else a j) (z j) =
        ∏ j ∈ Finset.univ.erase (Fin.castAdd k 0), a j (z j) := by
      apply Finset.prod_congr rfl; intro j hj
      have hne : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [hne]
    rw [hrest]; simp [mul_assoc]
  exact (generalW_rank_three hn).2 hW_rank2

/-- **Obstruction for bosons (`L ≥ 3, n ≥ 2`):** `bosonW hn` (rank `L ≥ 3`) and the symmetric
rank-2 state `√(L - 1) e₀^L + e₁^L` have identical single-particle reduced density matrices yet
are not LU-equivalent. -/
public theorem not_reducedSpectrumDeterminesLU_boson {k n : ℕ} (hn : 2 ≤ n) :
    ¬ ReducedSpectrumDeterminesLUBoson (L := 3 + k) (n := n) (by omega) := by
  intro hcrit
  let L : ℕ := 3 + k
  let e0 : Fin n := Fin.castLE hn 0
  let e1 : Fin n := Fin.castLE hn 1
  have he01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e0, e1] at this
  let ψW : BosonTensor L n := bosonW hn
  let p0 : BosonTensor L n := bosonPower (basisVectorN e0)
  let p1 : BosonTensor L n := bosonPower (basisVectorN e1)
  let ψG : BosonTensor L n := ((Real.sqrt (2 + k : ℝ) : ℝ) : ℂ) • p0 + p1
  have hψG_sym : IsSymmetricTensor ψG :=
    (symmetricSubmodule L n).add_mem
      ((symmetricSubmodule L n).smul_mem _ (bosonPower_symmetric _))
      (bosonPower_symmetric _)
  have hp_eval (v : Fin n) (x : Fin L → Fin n) :
      bosonPower (L := L) (basisVectorN v) x = if x = fun _ => v then 1 else 0 := by
    simp only [bosonPower]
    by_cases hxv : x = fun _ => v
    · subst hxv; simp [basisVectorN]
    · rw [ite_eq_right hxv]
      have hex : ∃ j, x j ≠ v := by by_contra hall; push Not at hall; exact hxv (funext hall)
      rcases hex with ⟨j0, hj0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [basisVectorN, hj0])
  have hconst_ne : (fun _ : Fin L => e0) ≠ (fun _ : Fin L => e1) :=
    fun h => he01 (congr_fun h ⟨0, by omega⟩)
  have hψG_ne : ψG ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (fun _ => e1)
    simp only [ψG, p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hp_eval,
      hconst_ne.symm, ↓reduceIte, mul_zero, zero_add] at h1
    exact one_ne_zero h1
  have hψG_rank2 : RankAtMost (bosonCone L n) 2 ψG := by
    refine ⟨![((Real.sqrt (2 + k : ℝ) : ℝ) : ℂ) • p0, p1], ?_, by simp [Fin.sum_univ_two, ψG]⟩
    intro i; fin_cases i
    · exact ⟨((Real.sqrt (2 + k : ℝ) : ℝ) : ℂ), basisVectorN e0, rfl⟩
    · exact ⟨1, basisVectorN e1, by simp [p1]⟩
  -- Both ψW and ψG have tensorNormSq = L = 3 + k and unnormRDM 0 = diag(2 + k, 1, 0, ...)
  let wIdx (j : Fin L) : Fin L → Fin n := fun i => if i = j then e1 else e0
  have hwIdx_inj : Function.Injective wIdx := by
    intro j₁ j₂ h
    by_contra hne
    have := congr_fun h j₁
    simp [wIdx, hne] at this
    exact he01 this.symm
  have hψW_eval (x : Fin L → Fin n) :
      ψW x = if ∃ j : Fin L, x = wIdx j then 1 else 0 := by
    rw [show ψW x = bosonW hn x from rfl, bosonW_apply]
    by_cases hex : ∃ j : Fin L, x = wIdx j
    · rw [ite_eq_left hex]
      rcases hex with ⟨j0, rfl⟩
      rw [Finset.sum_eq_single j0]
      · apply Finset.prod_eq_one; intro i _
        by_cases hi : i = j0 <;> simp [hi, wIdx, basisVectorN, e0, e1]
      · intro j _ hj
        apply Finset.prod_eq_zero (Finset.mem_univ j0)
        simp [Ne.symm hj, wIdx, basisVectorN, he01.symm, e0]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · rw [ite_eq_right hex]
      apply Finset.sum_eq_zero; intro j _
      have hne : x ≠ wIdx j := fun h => hex ⟨j, h⟩
      have hex_i : ∃ i, x i ≠ wIdx j i := by by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex_i with ⟨i0, hi0⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      by_cases h : i0 = j <;> simp [h, wIdx, basisVectorN, e0, e1] at hi0 ⊢ <;> exact hi0
  have hrdm_eq : rdmBoson (by omega : 1 ≤ L) ψW = rdmBoson (by omega : 1 ≤ L) ψG := by
    have hnormW : tensorNormSq ψW = (L : ℝ) := by
      dsimp [tensorNormSq]
      have hsupp : ∑ x, Complex.normSq (ψW x) = ∑ x ∈ Finset.univ.image wIdx, Complex.normSq (ψW x) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hnot : ¬ ∃ j : Fin L, x = wIdx j := by
          rintro ⟨j, rfl⟩; exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        rw [hψW_eval x, ite_eq_right hnot, map_zero]
      rw [hsupp, Finset.sum_image (fun a _ b _ h => hwIdx_inj h)]
      have h1 : ∀ j : Fin L, Complex.normSq (ψW (wIdx j)) = 1 := fun j => by
        rw [hψW_eval, ite_eq_left ⟨j, rfl⟩, map_one]
      simp [h1]
    have hnormG : tensorNormSq ψG = (L : ℝ) := by
      dsimp [tensorNormSq]
      have hsupp : ∑ x, Complex.normSq (ψG x) =
          ∑ x ∈ ({fun _ : Fin L => e0, fun _ : Fin L => e1} : Finset _), Complex.normSq (ψG x) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        simp [ψG, p0, p1, hp_eval, hx.1, hx.2]
      rw [hsupp, Finset.sum_insert (by simp [hconst_ne]), Finset.sum_singleton]
      simp only [ψG, p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_eval, hconst_ne,
        hconst_ne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, map_one,
        Complex.normSq_ofReal]
      have hsq : Real.sqrt (2 + (k : ℝ)) * Real.sqrt (2 + (k : ℝ)) = 2 + (k : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      rw [hsq]; push_cast [L]; ring
    have hun_eq : unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ ψW =
        unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ ψG := by
      ext a b
      simp only [unnormRDM, Matrix.of_apply]
      have hlhs : ∑ x : Fin L → Fin n,
            (if x ⟨0, by omega⟩ = a then ψW x * star (ψW (Function.update x ⟨0, by omega⟩ b)) else 0) =
          ∑ j : Fin L,
            if wIdx j ⟨0, by omega⟩ = a then
              ψW (wIdx j) * star (ψW (Function.update (wIdx j) ⟨0, by omega⟩ b)) else 0 := by
        have hsupp : ∑ x : Fin L → Fin n,
              (if x ⟨0, by omega⟩ = a then ψW x * star (ψW (Function.update x ⟨0, by omega⟩ b)) else 0) =
            ∑ x ∈ Finset.univ.image wIdx,
              if x ⟨0, by omega⟩ = a then ψW x * star (ψW (Function.update x ⟨0, by omega⟩ b)) else 0 := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx
          have hnot : ¬ ∃ j : Fin L, x = wIdx j := by
            rintro ⟨j, rfl⟩; exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          split_ifs
          · rw [hψW_eval x, ite_eq_right hnot, zero_mul]
          · rfl
        rw [hsupp, Finset.sum_image (fun x _ y _ h => hwIdx_inj h)]
      have hrhs : ∑ x : Fin L → Fin n,
            (if x ⟨0, by omega⟩ = a then ψG x * star (ψG (Function.update x ⟨0, by omega⟩ b)) else 0) =
          ∑ x ∈ ({fun _ : Fin L => e0, fun _ : Fin L => e1} : Finset _),
            if x ⟨0, by omega⟩ = a then ψG x * star (ψG (Function.update x ⟨0, by omega⟩ b)) else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; push Not at hx
        split_ifs
        · simp [ψG, p0, p1, hp_eval, hx.1, hx.2]
        · rfl
      have hupd_w (j : Fin L) :
          (∃ j' : Fin L, Function.update (wIdx j) ⟨0, by omega⟩ b = wIdx j') ↔ b = wIdx j ⟨0, by omega⟩ := by
        constructor
        · rintro ⟨j', hj'⟩
          have hj_eq : j' = j := by
            by_contra hne
            by_cases hj0 : j = ⟨0, by omega⟩
            · have h1 := congr_fun hj' j'
              have hj'0 : j' ≠ ⟨0, by omega⟩ := by rwa [hj0] at hne
              rw [Function.update_of_ne hj'0] at h1
              simp only [wIdx, hne, ↓reduceIte] at h1
              exact he01 h1
            · have h1 := congr_fun hj' j
              rw [Function.update_of_ne hj0] at h1
              simp only [wIdx, Ne.symm hne, ↓reduceIte] at h1
              exact he01 h1.symm
          subst hj_eq
          simpa using congr_fun hj' ⟨0, by omega⟩
        · intro hb; exact ⟨j, by rw [hb, Function.update_eq_self]⟩
      have hne10 : (⟨1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hupd_c0 : Function.update (fun _ : Fin L => e0) ⟨0, by omega⟩ b ≠ (fun _ : Fin L => e1) := by
        intro h; have := congr_fun h ⟨1, by omega⟩
        rw [Function.update_of_ne hne10] at this
        exact he01 this
      have hupd_c1 : Function.update (fun _ : Fin L => e1) ⟨0, by omega⟩ b ≠ (fun _ : Fin L => e0) := by
        intro h; have := congr_fun h ⟨1, by omega⟩
        rw [Function.update_of_ne hne10] at this
        exact he01 this.symm
      have hupd_self (t : Fin L → Fin n) : Function.update t ⟨0, by omega⟩ b = t ↔ b = t ⟨0, by omega⟩ :=
        ⟨fun h => by simpa using congr_fun h ⟨0, by omega⟩, fun h => by rw [h, Function.update_eq_self]⟩
      rw [hlhs, hrhs, Finset.sum_insert (by simp [hconst_ne]), Finset.sum_singleton]
      simp_rw [hψW_eval, hupd_w]
      have hsplit_j : ∑ j : Fin L,
            (if wIdx j ⟨0, by omega⟩ = a then
              (if ∃ j', wIdx j = wIdx j' then (1 : ℂ) else 0) *
                star (if b = wIdx j ⟨0, by omega⟩ then (1 : ℂ) else 0) else 0) =
          (if e1 = a ∧ b = e1 then (1 : ℂ) else 0) +
            ((2 + k : ℕ) : ℂ) * (if e0 = a ∧ b = e0 then (1 : ℂ) else 0) := by
        let eL : Fin ((2 + k) + 1) ≃ Fin L := finCongr (by omega)
        rw [← Equiv.sum_comp eL, Fin.sum_univ_succ]
        have heL0 : eL 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eL])
        have heLs (j : Fin (2 + k)) : eL j.succ ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [eL] at this
        have hhead : (if wIdx (eL 0) ⟨0, by omega⟩ = a then
              (if ∃ j', wIdx (eL 0) = wIdx j' then (1 : ℂ) else 0) *
                star (if b = wIdx (eL 0) ⟨0, by omega⟩ then (1 : ℂ) else 0) else 0) =
            if e1 = a ∧ b = e1 then 1 else 0 := by
          have hw0 : wIdx (eL 0) ⟨0, by omega⟩ = e1 := by rw [heL0]; simp [wIdx]
          have hex0 : ∃ j', wIdx (eL 0) = wIdx j' := ⟨eL 0, rfl⟩
          rw [hw0]; simp only [hex0, ↓reduceIte, one_mul]
          by_cases ha : e1 = a <;> by_cases hb : b = e1 <;> simp [ha, hb]
        have htail (j : Fin (2 + k)) :
            (if wIdx (eL j.succ) ⟨0, by omega⟩ = a then
              (if ∃ j', wIdx (eL j.succ) = wIdx j' then (1 : ℂ) else 0) *
                star (if b = wIdx (eL j.succ) ⟨0, by omega⟩ then (1 : ℂ) else 0) else 0) =
            if e0 = a ∧ b = e0 then 1 else 0 := by
          have hw : wIdx (eL j.succ) ⟨0, by omega⟩ = e0 := by
            dsimp [wIdx]; exact ite_eq_right (Ne.symm (heLs j))
          have hexj : ∃ j', wIdx (eL j.succ) = wIdx j' := ⟨eL j.succ, rfl⟩
          rw [hw]; simp only [hexj, ↓reduceIte, one_mul]
          by_cases ha : e0 = a <;> by_cases hb : b = e0 <;> simp [ha, hb]
        rw [hhead]
        simp_rw [htail]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsplit_j]
      have hsqC : ((Real.sqrt (2 + (k : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 + (k : ℝ)) : ℝ) : ℂ) = 2 + (k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 + (k : ℝ))
      simp only [ψG, p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_eval, hconst_ne,
        hconst_ne.symm, hupd_c0, hupd_c1, hupd_self]
      by_cases ha0 : e0 = a
      · subst ha0
        by_cases hb0 : b = e0
        · subst hb0; simp [he01.symm, Complex.conj_ofReal, hsqC]
        · simp [hb0, he01.symm]
      · by_cases ha1 : e1 = a
        · subst ha1
          by_cases hb1 : b = e1
          · subst hb1; simp [he01]
          · simp [hb1, he01]
        · simp [ha0, ha1]
    simp only [rdmBoson, rdmGeneral, hnormW, hnormG, hun_eq]
  have hLU : LUEquivBoson ψW ψG :=
    (hcrit ψW ψG (bosonW_symmetric hn) hψG_sym (bosonW_ne_zero hn) hψG_ne).mp
      ⟨1, by simp [hrdm_eq]⟩
  rcases hLU with ⟨c, U, hc, hact⟩
  have hW_rank2 : RankAtMost (bosonCone L n) 2 ψW := by
    have hact_inv : ψW = c • unitaryActBoson L n (star U) ψG := by
      have h1 := congrArg (unitaryActBoson L n (star U)) hact
      rw [unitaryActBoson, unitaryActBoson, tensorMap_mul, map_smul] at h1
      have hmul : (fun _ : Fin L => ((star U).val * U.val).mulVecLin) =
          (fun _ : Fin L => (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
        funext _; congr 1; exact Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [hmul, tensorMap_one] at h1
      exact h1
    rw [hact_inv]
    rw [show c • unitaryActBoson L n (star U) ψG =
      (c • (LinearMap.id : BosonTensor L n →ₗ[ℂ] BosonTensor L n))
        (unitaryActBoson L n (star U) ψG) by simp]
    refine rankAtMost_map (c • LinearMap.id) ?_ (rankAtMost_unitaryActBoson (star U) hψG_rank2)
    rintro _ ⟨d, a, rfl⟩
    exact ⟨c * d, a, by simp [smul_smul, mul_comm]⟩
  exact bosonW_not_rankAtMost_two hn hW_rank2

/-- **Obstruction for fermions (`L ≥ 3, n - L ≥ 3`):** `generalFermionW hn` (Plücker rank 3) and
the transported rank-2 state `√2 (e₀∧e₁∧e₂) + (e₃∧e₄∧e₅)` wedged with `e₆∧...∧e_{5+k}` have
identical single-particle reduced density matrices yet are not LU-equivalent. -/
public theorem not_reducedSpectrumDeterminesLU_fermion {k n : ℕ} (hn : 6 + k ≤ n) :
    ¬ ReducedSpectrumDeterminesLUFermion (L := 3 + k) (n := n) (by omega) := by
  intro hcrit
  let L : ℕ := 3 + k
  let ψW : FermionTensor L n := generalFermionW hn
  let ghz6 : FermionTensor 3 6 :=
    ((Real.sqrt 2 : ℝ) : ℂ) • fermionBasis3 0 1 2 + fermionBasis3 3 4 5
  let ψG : FermionTensor L n := embedFermionDims hn (embedFermionStep k ghz6)
  have hghz6_alt : IsAlternatingTensor ghz6 :=
    ((wedgeProd_alternating _).smul _).add (wedgeProd_alternating _)
  -- One-step `appendLast` and `embedFermionDims` preserve alternating tensors and scale RDMs!
  -- Actually even cleaner: construct ψG directly as a sum of 2 explicit Slater determinants in `FermionTensor L n`!
  let tailVecs (base : Fin 3 → Fin 6) : Fin L → Fin n → ℂ := fun j =>
    if hj : j.val < 3 then basisVectorN ⟨(base ⟨j.val, hj⟩).val, by have := (base ⟨j.val, hj⟩).isLt; omega⟩
    else basisVectorN ⟨j.val + 3, by have := j.isLt; omega⟩
  let fA : FermionTensor L n := wedgeProd (tailVecs ![0, 1, 2])
  let fB : FermionTensor L n := wedgeProd (tailVecs ![3, 4, 5])
  let ψG' : FermionTensor L n := ((Real.sqrt 2 : ℝ) : ℂ) • fA + fB
  let w1 : FermionTensor L n := wedgeProd (tailVecs ![0, 1, 3])
  let w2 : FermionTensor L n := wedgeProd (tailVecs ![0, 2, 4])
  let w3 : FermionTensor L n := wedgeProd (tailVecs ![1, 2, 5])
  -- Helper: evaluate `embedFermionDims hn (embedFermionStep k (fermionBasis3 a b c)) = wedgeProd (tailVecs ![a, b, c])`!
  have hembed_basis (a b c : Fin 6) :
      embedFermionDims hn (embedFermionStep k (fermionBasis3 a b c)) =
        wedgeProd (tailVecs ![a, b, c]) := by
    have hstep : ∀ (m : ℕ),
        embedFermionStep m (fermionBasis3 a b c) =
          wedgeProd fun j : Fin (3 + m) =>
            if hj : j.val < 3 then basisVectorN ⟨(![a, b, c] ⟨j.val, hj⟩).val, by have := (![a, b, c] ⟨j.val, hj⟩).isLt; omega⟩
            else basisVectorN ⟨j.val + 3, by have := j.isLt; omega⟩ := by
      intro m
      induction m with
      | zero =>
        dsimp [embedFermionStep, fermionBasis3]
        congr 1; funext j; simp only [j.isLt]
        fin_cases j <;> rfl
      | succ m ih =>
        dsimp [embedFermionStep]
        rw [ih, appendLast_wedgeProd]
        congr 1; funext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last, Fin.val_last, show ¬ 3 + m < 3 by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          by_cases hj : j'.val < 3
          · simp only [hj, ↓reduceDIte]
            funext x; simp only [liftLast, basisVectorN]
            by_cases hx : x.val < 6 + m
            · rw [dite_eq_left hx]
              have hiff : (⟨x.val, hx⟩ : Fin (6 + m)) = ⟨(![a, b, c] ⟨j'.val, hj⟩).val, by have := (![a, b, c] ⟨j'.val, hj⟩).isLt; omega⟩ ↔
                  x = ⟨(![a, b, c] ⟨j'.val, hj⟩).val, by have := (![a, b, c] ⟨j'.val, hj⟩).isLt; omega⟩ := by
                constructor <;> (intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this))
              by_cases h : x = ⟨(![a, b, c] ⟨j'.val, hj⟩).val, by have := (![a, b, c] ⟨j'.val, hj⟩).isLt; omega⟩
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
              · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
            · rw [dite_eq_right hx]
              have hne : x ≠ ⟨(![a, b, c] ⟨j'.val, hj⟩).val, by have := (![a, b, c] ⟨j'.val, hj⟩).isLt; omega⟩ := by
                intro h; apply hx; rw [h]; have := (![a, b, c] ⟨j'.val, hj⟩).isLt; dsimp; omega
              rw [ite_eq_right hne]
          · simp only [hj, ↓reduceDIte]
            funext x; simp only [liftLast, basisVectorN]
            by_cases hx : x.val < 6 + m
            · rw [dite_eq_left hx]
              have hiff : (⟨x.val, hx⟩ : Fin (6 + m)) = ⟨j'.val + 3, by have := j'.isLt; omega⟩ ↔
                  x = ⟨j'.val + 3, by have := j'.isLt; omega⟩ := by
                constructor <;> (intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this))
              by_cases h : x = ⟨j'.val + 3, by have := j'.isLt; omega⟩
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
              · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
            · rw [dite_eq_right hx]
              have hne : x ≠ ⟨j'.val + 3, by have := j'.isLt; omega⟩ := by
                intro h; apply hx; rw [h]; have := j'.isLt; dsimp; omega
              rw [ite_eq_right hne]
    rw [hstep k, embedFermionDims_wedgeProd]
    congr 1; funext j x
    simp only [liftDim, tailVecs]
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte, basisVectorN]
      by_cases hx : x.val < 6 + k
      · rw [dite_eq_left hx]
        have hiff : (⟨x.val, hx⟩ : Fin (6 + k)) = ⟨(![a, b, c] ⟨j.val, hj⟩).val, by have := (![a, b, c] ⟨j.val, hj⟩).isLt; omega⟩ ↔
            x = ⟨(![a, b, c] ⟨j.val, hj⟩).val, by have := (![a, b, c] ⟨j.val, hj⟩).isLt; omega⟩ := by
          constructor <;> (intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this))
        by_cases h : x = ⟨(![a, b, c] ⟨j.val, hj⟩).val, by have := (![a, b, c] ⟨j.val, hj⟩).isLt; omega⟩
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · rw [dite_eq_right hx]
        have hne : x ≠ ⟨(![a, b, c] ⟨j.val, hj⟩).val, by have := (![a, b, c] ⟨j.val, hj⟩).isLt; omega⟩ := by
          intro h; apply hx; rw [h]; have := (![a, b, c] ⟨j.val, hj⟩).isLt; dsimp; omega
        rw [ite_eq_right hne]
    · simp only [hj, ↓reduceDIte, basisVectorN]
      by_cases hx : x.val < 6 + k
      · rw [dite_eq_left hx]
        have hiff : (⟨x.val, hx⟩ : Fin (6 + k)) = ⟨j.val + 3, by have := j.isLt; omega⟩ ↔
            x = ⟨j.val + 3, by have := j.isLt; omega⟩ := by
          constructor <;> (intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this))
        by_cases h : x = ⟨j.val + 3, by have := j.isLt; omega⟩
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · rw [dite_eq_right hx]
        have hne : x ≠ ⟨j.val + 3, by have := j.isLt; omega⟩ := by
          intro h; apply hx; rw [h]; have := j.isLt; dsimp; omega
        rw [ite_eq_right hne]
  have hψW_decomp : ψW = w1 - w2 + w3 := by
    simp only [ψW, generalFermionW, fermionW, map_add, map_sub, hembed_basis]
    rfl
  have hψG_alt : IsAlternatingTensor ψG' :=
    ((wedgeProd_alternating _).smul _).add (wedgeProd_alternating _)
  have hψG_rank2 : RankAtMost (fermionCone L n) 2 ψG' := by
    refine ⟨![((Real.sqrt 2 : ℝ) : ℂ) • fA, fB], ?_, by simp [Fin.sum_univ_two, ψG']⟩
    intro i; fin_cases i
    · exact ⟨((Real.sqrt 2 : ℝ) : ℂ), tailVecs ![0, 1, 2], rfl⟩
    · exact ⟨1, tailVecs ![3, 4, 5], by simp [fB]⟩
  -- For any injective `s : Fin L → Fin n`, compute `wedgeProd (basisVectorN ∘ s)` explicitly!
  have hbasis_wedge (s : Fin L → Fin n) (hs : Function.Injective s) (x : Fin L → Fin n) :
      wedgeProd (fun j => basisVectorN (s j)) x =
        if h : ∃ σ : Equiv.Perm (Fin L), x = s ∘ σ then (Equiv.Perm.sign h.choose : ℂ) else 0 := by
    simp only [wedgeProd]
    by_cases hex : ∃ σ : Equiv.Perm (Fin L), x = s ∘ σ
    · rw [dite_eq_left hex]
      have hmat : (Matrix.of fun i j : Fin L => basisVectorN (s j) (x i)) =
          (1 : Matrix (Fin L) (Fin L) ℂ).submatrix hex.choose id := by
        ext i j
        have hxi : x i = s (hex.choose i) := congr_fun hex.choose_spec i
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hxi, basisVectorN,
          Matrix.one_apply, hs.eq_iff]
      rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    · rw [dite_eq_right hex]
      by_cases hsub : ∀ i : Fin L, x i ∈ Set.range s
      · choose f hf using hsub
        have hni : ¬ Function.Injective f := by
          intro hinj; apply hex
          refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), funext fun i => (hf i).symm⟩
        simp only [Function.Injective] at hni; push Not at hni
        rcases hni with ⟨i₁, i₂, heq, hne⟩
        have hx_eq : x i₁ = x i₂ := by rw [← hf i₁, ← hf i₂, heq]
        exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hx_eq])
      · push Not at hsub; rcases hsub with ⟨i0, hi0⟩
        exact Matrix.det_eq_zero_of_row_eq_zero i0 fun j => by
          have hne : x i0 ≠ s j := fun h => hi0 ⟨j, h.symm⟩
          simp [basisVectorN, hne]
  -- Cross-RDM of two basis wedges `s₁, s₂` vanishes whenever `|range s₁ ∩ range s₂| ≤ L - 2`,
  -- and self-RDM of `s` is `(L - 1)! * diag(i ∈ range s)`!
  have hself_rdm (s : Fin L → Fin n) (hs : Function.Injective s) (a b : Fin n) :
      unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ (wedgeProd fun j => basisVectorN (s j)) a b =
        if a = b ∧ a ∈ Set.range s then ((L - 1).factorial : ℂ) else 0 := by
    let p0 : Fin L := ⟨0, by omega⟩
    change (unnormRDM (n := fun _ : Fin L => n) p0 (wedgeProd fun j => basisVectorN (s j)) a b) = _
    simp only [unnormRDM, Matrix.of_apply]
    have hsupp : ∑ x : Fin L → Fin n,
          (if x p0 = a then wedgeProd (fun j => basisVectorN (s j)) x *
            star (wedgeProd (fun j => basisVectorN (s j)) (Function.update x p0 b)) else 0) =
        ∑ σ : Equiv.Perm (Fin L),
          if s (σ p0) = a then
            (Equiv.Perm.sign σ : ℂ) *
              star (wedgeProd (fun j => basisVectorN (s j)) (Function.update (s ∘ σ) p0 b)) else 0 := by
      have h1 : ∑ x : Fin L → Fin n,
            (if x p0 = a then wedgeProd (fun j => basisVectorN (s j)) x *
              star (wedgeProd (fun j => basisVectorN (s j)) (Function.update x p0 b)) else 0) =
          ∑ x ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin L) => s ∘ σ),
            if x p0 = a then wedgeProd (fun j => basisVectorN (s j)) x *
              star (wedgeProd (fun j => basisVectorN (s j)) (Function.update x p0 b)) else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hnot : ¬ ∃ σ : Equiv.Perm (Fin L), x = s ∘ σ := by
          rintro ⟨σ, rfl⟩; exact hx (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
        split_ifs
        · rw [hbasis_wedge s hs x, dite_eq_right hnot, zero_mul]
        · rfl
      rw [h1, Finset.sum_image (g := fun σ : Equiv.Perm (Fin L) => s ∘ σ)
        (fun σ₁ _ σ₂ _ h => Equiv.ext fun i => hs (congr_fun h i))]
      apply Finset.sum_congr rfl; intro σ _
      simp only [Function.comp_apply]
      split_ifs
      · let hσ : ∃ τ : Equiv.Perm (Fin L), s ∘ σ = s ∘ τ := ⟨σ, rfl⟩
        rw [hbasis_wedge s hs (s ∘ σ), dite_eq_left hσ]
        have hch : hσ.choose = σ :=
          Equiv.ext fun i => hs (congr_fun hσ.choose_spec i).symm
        rw [hch]
      · rfl
    rw [hsupp]
    by_cases hab : a = b
    · subst hab
      have hterm (σ : Equiv.Perm (Fin L)) :
          (if s (σ p0) = a then (Equiv.Perm.sign σ : ℂ) *
            star (wedgeProd (fun j => basisVectorN (s j)) (Function.update (s ∘ σ) p0 a)) else 0) =
          if s (σ p0) = a then 1 else 0 := by
        by_cases h0 : s (σ p0) = a
        · let hσ : ∃ τ : Equiv.Perm (Fin L), s ∘ σ = s ∘ τ := ⟨σ, rfl⟩
          rw [ite_eq_left h0, ite_eq_left h0,
            Function.update_eq_self_iff.mpr (by simpa using h0.symm), hbasis_wedge s hs (s ∘ σ),
            dite_eq_left hσ]
          have hch : hσ.choose = σ :=
            Equiv.ext fun i => hs (congr_fun hσ.choose_spec i).symm
          rw [hch]; simp only [Complex.star_def, map_intCast]
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
        · rw [ite_eq_right h0, ite_eq_right h0]
      simp_rw [hterm]
      by_cases hmem : a ∈ Set.range s
      · rw [ite_eq_left ⟨trivial, hmem⟩]
        rcases hmem with ⟨j0, rfl⟩
        have hcnt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => s (σ p0) = s j0)).card =
            (L - 1).factorial := by
          have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => s (σ p0) = s j0) =
              Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => σ p0 = j0) := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs.eq_iff]
          rw [h1]
          let fix0 := Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => σ p0 = j0)
          have hcard_all : L * fix0.card = L.factorial := by
            have hbi (j : Fin L) : (Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => σ p0 = j)).card = fix0.card := by
              refine Finset.card_bij (fun σ _ => Equiv.swap j j0 * σ) ?_ ?_ ?_
              · intro σ hσ
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2, Equiv.swap_apply_left]
              · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
              · intro τ hτ
                refine ⟨Equiv.swap j j0 * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  by simp [← mul_assoc]⟩
                simp only [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2, Equiv.swap_apply_right]
            have hpart : ∑ j : Fin L, (Finset.univ.filter (fun σ : Equiv.Perm (Fin L) => σ p0 = j)).card =
                (Finset.univ : Finset (Equiv.Perm (Fin L))).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext σ
                simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
                exact ⟨σ p0, rfl⟩
              · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]
                rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact hne (h1.symm.trans h2)
            simp_rw [hbi] at hpart
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
            exact hpart
          have hfac : L.factorial = L * (L - 1).factorial := by
            dsimp [L]; rw [show 3 + k = (2 + k) + 1 by omega, Nat.factorial_succ]; simp
          rw [hfac] at hcard_all
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) hcard_all
        rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right (fun h => hmem h.2)]
        apply Finset.sum_eq_zero; intro σ _
        have hne : s (σ p0) ≠ a := fun h => hmem ⟨σ p0, h⟩
        rw [ite_eq_right hne]
    · rw [ite_eq_right (fun h => hab h.1)]
      apply Finset.sum_eq_zero; intro σ _
      by_cases h0 : s (σ p0) = a
      · rw [ite_eq_left h0]
        have hnot : ¬ ∃ τ : Equiv.Perm (Fin L), Function.update (s ∘ σ) p0 b = s ∘ τ := by
          rintro ⟨τ, hτ⟩
          have hmem_a : a ∈ Set.range (Function.update (s ∘ σ) p0 b) := by
            rw [hτ]; exact ⟨τ.symm (σ p0), by simp [h0]⟩
          rcases hmem_a with ⟨i, hi⟩
          by_cases hi0 : i = p0
          · rw [hi0, Function.update_self] at hi; exact hab hi.symm
          · simp only [Function.update_of_ne hi0, Function.comp_apply] at hi
            exact hi0 (σ.injective (hs (hi.trans h0.symm)))
        rw [hbasis_wedge s hs _, dite_eq_right hnot, star_zero, mul_zero]
      · rw [ite_eq_right h0]
  -- Cross term between two basis wedges `s₁, s₂` vanishes whenever they differ in at least 2 indices!
  have hcross_zero (s₁ s₂ : Fin L → Fin n) (hs₁ : Function.Injective s₁) (hs₂ : Function.Injective s₂)
      (hsep : ∃ j₁ j₂ : Fin L, j₁ ≠ j₂ ∧ s₁ j₁ ∉ Set.range s₂ ∧ s₁ j₂ ∉ Set.range s₂)
      (a b : Fin n) :
      ∑ x : Fin L → Fin n,
        (if x ⟨0, by omega⟩ = a then
          wedgeProd (fun j => basisVectorN (s₁ j)) x *
            star (wedgeProd (fun j => basisVectorN (s₂ j)) (Function.update x ⟨0, by omega⟩ b)) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    split_ifs with hxa
    · by_cases hx1 : ∃ σ : Equiv.Perm (Fin L), x = s₁ ∘ σ
      · rcases hx1 with ⟨σ, rfl⟩
        rcases hsep with ⟨j₁, j₂, hjne, h1not, h2not⟩
        have hnot2 : ¬ ∃ τ : Equiv.Perm (Fin L), Function.update (s₁ ∘ σ) ⟨0, by omega⟩ b = s₂ ∘ τ := by
          rintro ⟨τ, hτ⟩
          have hex_i : ∃ i : Fin L, i ≠ ⟨0, by omega⟩ ∧ (σ i = j₁ ∨ σ i = j₂) := by
            by_cases h1 : σ.symm j₁ = ⟨0, by omega⟩
            · refine ⟨σ.symm j₂, fun h => hjne (by rw [← σ.apply_symm_apply j₁, ← σ.apply_symm_apply j₂, h1, h]), Or.inr (by simp)⟩
            · exact ⟨σ.symm j₁, h1, Or.inl (by simp)⟩
          rcases hex_i with ⟨i, hi0, hσi⟩
          have hi := congr_fun hτ i
          simp only [Function.update_of_ne hi0, Function.comp_apply] at hi
          rcases hσi with h1 | h2
          · rw [h1] at hi; exact h1not ⟨τ i, hi.symm⟩
          · rw [h2] at hi; exact h2not ⟨τ i, hi.symm⟩
        rw [hbasis_wedge s₂ hs₂ _, dite_eq_right hnot2, star_zero, mul_zero]
      · rw [hbasis_wedge s₁ hs₁ x, dite_eq_right hx1, zero_mul]
    · rfl
  -- Check injectivity of each of the 5 index tuples and pairwise separation (≥ 2 disjoint elements)
  let sIdx (base : Fin 3 → Fin 6) : Fin L → Fin n := fun j =>
    if hj : j.val < 3 then ⟨(base ⟨j.val, hj⟩).val, by have := (base ⟨j.val, hj⟩).isLt; omega⟩
    else ⟨j.val + 3, by have := j.isLt; omega⟩
  have htail_eq (base : Fin 3 → Fin 6) : tailVecs base = fun j => basisVectorN (sIdx base j) := by
    funext j; dsimp [tailVecs, sIdx]; split_ifs <;> rfl
  have hsIdx_inj (base : Fin 3 → Fin 6) (hb : Function.Injective base) : Function.Injective (sIdx base) := by
    intro j₁ j₂ heq
    by_cases h1 : j₁.val < 3 <;> by_cases h2 : j₂.val < 3
    · simp only [sIdx, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq; dsimp at hval
      have hidx := congrArg Fin.val (hb (Fin.ext hval)); dsimp at hidx
      exact Fin.ext hidx
    · simp only [sIdx, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq; dsimp at hval; have := (base ⟨j₁.val, h1⟩).isLt; omega
    · simp only [sIdx, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq; dsimp at hval; have := (base ⟨j₂.val, h2⟩).isLt; omega
    · simp only [sIdx, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
  have hsIdx_mem (base : Fin 3 → Fin 6) (a : Fin n) :
      a ∈ Set.range (sIdx base) ↔
        (∃ i : Fin 3, a.val = (base i).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k) := by
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < 3
      · left; exact ⟨⟨j.val, hj⟩, by simp [sIdx, hj]⟩
      · right; simp only [sIdx, hj, ↓reduceDIte]; have := j.isLt; omega
    · rintro (⟨i, hi⟩ | ⟨h6, hlt⟩)
      · refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
        apply Fin.ext; simp [sIdx, i.isLt, hi]
      · refine ⟨⟨a.val - 3, by omega⟩, ?_⟩
        apply Fin.ext; simp [sIdx, show ¬ a.val - 3 < 3 by omega]; omega
  have hsep_of_base (b₁ b₂ : Fin 3 → Fin 6)
      (h : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ b₁ i₁ ∉ Set.range b₂ ∧ b₁ i₂ ∉ Set.range b₂) :
      ∃ j₁ j₂ : Fin L, j₁ ≠ j₂ ∧ sIdx b₁ j₁ ∉ Set.range (sIdx b₂) ∧ sIdx b₁ j₂ ∉ Set.range (sIdx b₂) := by
    rcases h with ⟨i₁, i₂, hne, h1, h2⟩
    refine ⟨⟨i₁.val, by have := i₁.isLt; omega⟩, ⟨i₂.val, by have := i₂.isLt; omega⟩,
      fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp at this; exact this)), ?_, ?_⟩
    · rw [hsIdx_mem]; rintro (⟨i, hi⟩ | ⟨h6, _⟩)
      · simp only [sIdx, i₁.isLt, ↓reduceDIte] at hi; exact h1 ⟨i, Fin.ext hi.symm⟩
      · simp only [sIdx, i₁.isLt, ↓reduceDIte] at h6; have := (b₁ i₁).isLt; omega
    · rw [hsIdx_mem]; rintro (⟨i, hi⟩ | ⟨h6, _⟩)
      · simp only [sIdx, i₂.isLt, ↓reduceDIte] at hi; exact h2 ⟨i, Fin.ext hi.symm⟩
      · simp only [sIdx, i₂.isLt, ↓reduceDIte] at h6; have := (b₁ i₂).isLt; omega
  -- Prove unnormRDM 0 ψW = unnormRDM 0 ψG' (and hence equal norms and equal RDMs!)
  have hun_eq : unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ ψW =
      unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ ψG' := by
    ext a b
    have hlin_sum (c₁ c₂ c₃ : ℂ) (φ₁ φ₂ φ₃ : FermionTensor L n)
        (h12 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h21 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h13 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₃ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h31 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₃ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h23 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₃ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h32 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₃ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0) :
        unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ (c₁ • φ₁ + c₂ • φ₂ + c₃ • φ₃) a b =
          (c₁ * star c₁) * unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ φ₁ a b +
          (c₂ * star c₂) * unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ φ₂ a b +
          (c₃ * star c₃) * unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ φ₃ a b := by
      simp only [unnormRDM, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_mul', Finset.mul_sum]
      have hterm (x : Fin L → Fin n) :
          (if x ⟨0, by omega⟩ = a then
            (c₁ * φ₁ x + c₂ * φ₂ x + c₃ * φ₃ x) *
              (star c₁ * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) +
               star c₂ * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) +
               star c₃ * star (φ₃ (Function.update x ⟨0, by omega⟩ b))) else 0) =
          (c₁ * star c₁) * (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₂ * star c₂) * (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₃ * star c₃) * (if x ⟨0, by omega⟩ = a then φ₃ x * star (φ₃ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₁ * star c₂) * (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₂ * star c₁) * (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₁ * star c₃) * (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₃ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₃ * star c₁) * (if x ⟨0, by omega⟩ = a then φ₃ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₂ * star c₃) * (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₃ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₃ * star c₂) * (if x ⟨0, by omega⟩ = a then φ₃ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) := by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h12, h21, h13, h31, h23, h32]
      ring
    have hlin_sum2 (c₁ c₂ : ℂ) (φ₁ φ₂ : FermionTensor L n)
        (h12 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0)
        (h21 : ∑ x, (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) = 0) :
        unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ (c₁ • φ₁ + c₂ • φ₂) a b =
          (c₁ * star c₁) * unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ φ₁ a b +
          (c₂ * star c₂) * unnormRDM (n := fun _ : Fin L => n) ⟨0, by omega⟩ φ₂ a b := by
      simp only [unnormRDM, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_mul', Finset.mul_sum]
      have hterm (x : Fin L → Fin n) :
          (if x ⟨0, by omega⟩ = a then
            (c₁ * φ₁ x + c₂ * φ₂ x) *
              (star c₁ * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) +
               star c₂ * star (φ₂ (Function.update x ⟨0, by omega⟩ b))) else 0) =
          (c₁ * star c₁) * (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₂ * star c₂) * (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₁ * star c₂) * (if x ⟨0, by omega⟩ = a then φ₁ x * star (φ₂ (Function.update x ⟨0, by omega⟩ b)) else 0) +
          (c₂ * star c₁) * (if x ⟨0, by omega⟩ = a then φ₂ x * star (φ₁ (Function.update x ⟨0, by omega⟩ b)) else 0) := by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h12, h21]
      ring
    have hw1 : w1 = wedgeProd (fun j => basisVectorN (sIdx ![0, 1, 3] j)) :=
      congrArg wedgeProd (htail_eq ![0, 1, 3])
    have hw2 : w2 = wedgeProd (fun j => basisVectorN (sIdx ![0, 2, 4] j)) :=
      congrArg wedgeProd (htail_eq ![0, 2, 4])
    have hw3 : w3 = wedgeProd (fun j => basisVectorN (sIdx ![1, 2, 5] j)) :=
      congrArg wedgeProd (htail_eq ![1, 2, 5])
    have hfA : fA = wedgeProd (fun j => basisVectorN (sIdx ![0, 1, 2] j)) :=
      congrArg wedgeProd (htail_eq ![0, 1, 2])
    have hfB : fB = wedgeProd (fun j => basisVectorN (sIdx ![3, 4, 5] j)) :=
      congrArg wedgeProd (htail_eq ![3, 4, 5])
    have hW_form : ψW = (1 : ℂ) • wedgeProd (fun j => basisVectorN (sIdx ![0, 1, 3] j)) +
        (-1 : ℂ) • wedgeProd (fun j => basisVectorN (sIdx ![0, 2, 4] j)) +
        (1 : ℂ) • wedgeProd (fun j => basisVectorN (sIdx ![1, 2, 5] j)) := by
      rw [hψW_decomp, hw1, hw2, hw3]; simp [sub_eq_add_neg]
    have hG_form : ψG' = ((Real.sqrt 2 : ℝ) : ℂ) • wedgeProd (fun j => basisVectorN (sIdx ![0, 1, 2] j)) +
        (1 : ℂ) • wedgeProd (fun j => basisVectorN (sIdx ![3, 4, 5] j)) := by
      dsimp [ψG']; rw [hfA, hfB]; simp
    have hi013 : Function.Injective (sIdx ![0, 1, 3]) := hsIdx_inj ![0, 1, 3] (by decide)
    have hi024 : Function.Injective (sIdx ![0, 2, 4]) := hsIdx_inj ![0, 2, 4] (by decide)
    have hi125 : Function.Injective (sIdx ![1, 2, 5]) := hsIdx_inj ![1, 2, 5] (by decide)
    have hi012 : Function.Injective (sIdx ![0, 1, 2]) := hsIdx_inj ![0, 1, 2] (by decide)
    have hi345 : Function.Injective (sIdx ![3, 4, 5]) := hsIdx_inj ![3, 4, 5] (by decide)
    rw [hW_form, hlin_sum 1 (-1) 1 _ _ _
      (hcross_zero (sIdx ![0, 1, 3]) (sIdx ![0, 2, 4]) hi013 hi024
        (hsep_of_base ![0, 1, 3] ![0, 2, 4] ⟨1, 2, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![0, 2, 4]) (sIdx ![0, 1, 3]) hi024 hi013
        (hsep_of_base ![0, 2, 4] ![0, 1, 3] ⟨1, 2, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![0, 1, 3]) (sIdx ![1, 2, 5]) hi013 hi125
        (hsep_of_base ![0, 1, 3] ![1, 2, 5] ⟨0, 2, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![1, 2, 5]) (sIdx ![0, 1, 3]) hi125 hi013
        (hsep_of_base ![1, 2, 5] ![0, 1, 3] ⟨1, 2, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![0, 2, 4]) (sIdx ![1, 2, 5]) hi024 hi125
        (hsep_of_base ![0, 2, 4] ![1, 2, 5] ⟨0, 2, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![1, 2, 5]) (sIdx ![0, 2, 4]) hi125 hi024
        (hsep_of_base ![1, 2, 5] ![0, 2, 4] ⟨0, 2, by decide, by decide, by decide⟩) a b)]
    rw [hG_form, hlin_sum2 ((Real.sqrt 2 : ℝ) : ℂ) 1 _ _
      (hcross_zero (sIdx ![0, 1, 2]) (sIdx ![3, 4, 5]) hi012 hi345
        (hsep_of_base ![0, 1, 2] ![3, 4, 5] ⟨0, 1, by decide, by decide, by decide⟩) a b)
      (hcross_zero (sIdx ![3, 4, 5]) (sIdx ![0, 1, 2]) hi345 hi012
        (hsep_of_base ![3, 4, 5] ![0, 1, 2] ⟨0, 1, by decide, by decide, by decide⟩) a b)]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * star ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq2, show (1 : ℂ) * star (1 : ℂ) = 1 by simp, show (-1 : ℂ) * star (-1 : ℂ) = 1 by simp,
      one_mul, one_mul, one_mul, one_mul,
      hself_rdm (sIdx ![0, 1, 3]) hi013, hself_rdm (sIdx ![0, 2, 4]) hi024,
      hself_rdm (sIdx ![1, 2, 5]) hi125, hself_rdm (sIdx ![0, 1, 2]) hi012,
      hself_rdm (sIdx ![3, 4, 5]) hi345]
    simp only [hsIdx_mem]
    by_cases hab : a = b
    · subst hab
      have hcase : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨
          (6 ≤ a.val ∧ a.val < 6 + k) ∨ 6 + k ≤ a.val := by omega
      rcases hcase with h0 | h1 | h2 | h3 | h4 | h5 | ⟨h6, hlt⟩ | hge
      · have h0' : (∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) := ⟨0, by simp [h0]⟩
        have h1' : (∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) := ⟨0, by simp [h0]⟩
        have h2' : ¬ ((∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h0] at hi; omega]
        have h3' : (∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) := ⟨0, by simp [h0]⟩
        have h4' : ¬ ((∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h0] at hi; omega]
        simp only [true_and, Or.inl h0', Or.inl h1', h2', Or.inl h3', h4', ↓reduceIte]; ring
      · have h0' : (∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) := ⟨1, by simp [h1]⟩
        have h1' : ¬ ((∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h1] at hi; omega]
        have h2' : (∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) := ⟨0, by simp [h1]⟩
        have h3' : (∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) := ⟨1, by simp [h1]⟩
        have h4' : ¬ ((∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h1] at hi; omega]
        simp only [true_and, Or.inl h0', h1', Or.inl h2', Or.inl h3', h4', ↓reduceIte]; ring
      · have h0' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h2] at hi; omega]
        have h1' : (∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) := ⟨1, by simp [h2]⟩
        have h2' : (∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) := ⟨1, by simp [h2]⟩
        have h3' : (∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) := ⟨2, by simp [h2]⟩
        have h4' : ¬ ((∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h2] at hi; omega]
        simp only [true_and, h0', Or.inl h1', Or.inl h2', Or.inl h3', h4', ↓reduceIte]; ring
      · have h0' : (∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) := ⟨2, by simp [h3]⟩
        have h1' : ¬ ((∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h3] at hi; omega]
        have h2' : ¬ ((∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h3] at hi; omega]
        have h3' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h3] at hi; omega]
        have h4' : (∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) := ⟨0, by simp [h3]⟩
        simp only [true_and, Or.inl h0', h1', h2', h3', Or.inl h4', ↓reduceIte]; ring
      · have h0' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h4] at hi; omega]
        have h1' : (∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) := ⟨2, by simp [h4]⟩
        have h2' : ¬ ((∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h4] at hi; omega]
        have h3' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h4] at hi; omega]
        have h4' : (∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) := ⟨1, by simp [h4]⟩
        simp only [true_and, h0', Or.inl h1', h2', h3', Or.inl h4', ↓reduceIte]; ring
      · have h0' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 3] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h5] at hi; omega]
        have h1' : ¬ ((∃ i : Fin 3, a.val = (![0, 2, 4] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h5] at hi; omega]
        have h2' : (∃ i : Fin 3, a.val = (![1, 2, 5] i : Fin 6).val) := ⟨2, by simp [h5]⟩
        have h3' : ¬ ((∃ i : Fin 3, a.val = (![0, 1, 2] i : Fin 6).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨h6, _⟩) <;> [fin_cases i <;> simp [h5] at hi; omega]
        have h4' : (∃ i : Fin 3, a.val = (![3, 4, 5] i : Fin 6).val) := ⟨2, by simp [h5]⟩
        simp only [true_and, h0', h1', Or.inl h2', h3', Or.inl h4', ↓reduceIte]; ring
      · have htail_in : 6 ≤ a.val ∧ a.val < 6 + k := ⟨h6, hlt⟩
        simp only [true_and, Or.inr htail_in, ↓reduceIte]; ring
      · have hnone (base : Fin 3 → Fin 6) :
            ¬ ((∃ i : Fin 3, a.val = (base i).val) ∨ (6 ≤ a.val ∧ a.val < 6 + k)) := by
          rintro (⟨i, hi⟩ | ⟨_, hlt⟩)
          · have := (base i).isLt; omega
          · omega
        simp only [true_and, hnone, ↓reduceIte]; ring
    · simp [hab]
  have hnorm_eq : tensorNormSq ψW = tensorNormSq ψG' := by
    have htr := congrArg Matrix.trace hun_eq
    rw [trace_unnormRDM, trace_unnormRDM] at htr
    exact Complex.ofReal_injective htr
  have hψW_ne : ψW ≠ 0 := generalFermionW_ne_zero hn
  have hψG_ne : ψG' ≠ 0 := by
    intro h0
    have hpos : 0 < tensorNormSq ψW := (tensorNormSq_pos_iff ψW).mpr hψW_ne
    rw [hnorm_eq, h0, (tensorNormSq_eq_zero_iff (0 : FermionTensor L n)).mpr rfl] at hpos
    exact lt_irrefl 0 hpos
  have hrdm_eq : rdmFermion (by omega : 1 ≤ L) ψW = rdmFermion (by omega : 1 ≤ L) ψG' := by
    simp only [rdmFermion, rdmGeneral, hnorm_eq, hun_eq]
  have hLU : LUEquivFermion ψW ψG' :=
    (hcrit ψW ψG' (generalFermionW_alternating hn) hψG_alt hψW_ne hψG_ne).mp
      ⟨1, by simp [hrdm_eq]⟩
  rcases hLU with ⟨c, U, hc, hact⟩
  have hW_rank2 : RankAtMost (fermionCone L n) 2 ψW := by
    have hact_inv : ψW = c • unitaryActFermion L n (star U) ψG' := by
      have h1 := congrArg (unitaryActFermion L n (star U)) hact
      rw [unitaryActFermion, unitaryActFermion, tensorMap_mul, map_smul] at h1
      have hmul : (fun _ : Fin L => ((star U).val * U.val).mulVecLin) =
          (fun _ : Fin L => (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
        funext _; congr 1; exact Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [hmul, tensorMap_one] at h1
      exact h1
    rw [hact_inv]
    rw [show c • unitaryActFermion L n (star U) ψG' =
      (c • (LinearMap.id : FermionTensor L n →ₗ[ℂ] FermionTensor L n))
        (unitaryActFermion L n (star U) ψG') by simp]
    refine rankAtMost_map (c • LinearMap.id) ?_ (rankAtMost_unitaryActFermion (star U) hψG_rank2)
    rintro _ ⟨d, v, rfl⟩
    exact ⟨c * d, v, by simp [smul_smul, mul_comm]⟩
  exact (generalFermionW_rank_three hn).2 hW_rank2

/-!
### Theorems 6.2 and 6.3: full equivalence of sphericity, reduced-spectrum LU determination, and absence of exceptional states
-/

/-- **Theorem 6.2 (Case i — Distinguishable particles):** for every `L ≥ 1` and local dimensions
`n_j ≥ 2`, the action of `GL(H₁) × ... × GL(H_L)` on `ℙ(H₁ ⊗ ... ⊗ H_L)` is spherical if and only
if the spectra of the one-particle reduced density matrices determine LU equivalence. -/
public theorem theorem62_distinguishable {L : ℕ} (hL : 1 ≤ L) {n : Fin L → ℕ}
    (hn : ∀ j : Fin L, 2 ≤ n j) :
    IsSphericalDistinguishable n ↔ ReducedSpectrumDeterminesLUGeneral n := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · exact ⟨fun _ => reducedSpectrumDeterminesLU_distinguishable_one (by have := hn 0; omega),
        fun _ => isSpherical_distinguishable_one (by have := hn 0; omega)⟩
    · obtain ⟨n0, n1, rfl⟩ : ∃ n0 n1, n = ![n0, n1] := ⟨n 0, n 1, by funext j; fin_cases j <;> rfl⟩
      exact ⟨fun _ => reducedSpectrumDeterminesLU_distinguishable_two n0 n1,
        fun _ => isSpherical_distinguishable_two (by have := hn 0; simp at this; omega)
          (by have := hn 1; simp at this; omega)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
    exact ⟨fun h => absurd h (not_isSpherical_distinguishable hn),
      fun h => absurd h (not_reducedSpectrumDeterminesLU_distinguishable hn)⟩

/-- **Theorem 6.2 (Case ii — Bosons):** for every `L ≥ 1` and single-particle dimension `n ≥ 2`,
the action of `GL_n(ℂ)` on `ℙ(S^L ℂⁿ)` is spherical if and only if the spectrum of the one-particle
reduced density matrix determines LU equivalence of symmetric states. -/
public theorem theorem62_bosons {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) :
    IsSphericalBoson L n ↔ ReducedSpectrumDeterminesLUBoson (L := L) (n := n) hL := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · exact ⟨fun _ => reducedSpectrumDeterminesLU_boson_one (by omega),
        fun _ => isSpherical_boson_one (by omega)⟩
    · exact ⟨fun _ => reducedSpectrumDeterminesLU_boson_two n,
        fun _ => isSpherical_boson_two (by omega)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
    exact ⟨fun h => absurd h (not_isSpherical_boson hn),
      fun h => absurd h (not_reducedSpectrumDeterminesLU_boson hn)⟩

/-- **Theorem 6.2 (Case iii — Fermions):** for every `1 ≤ L ≤ n`, the action of `GL_n(ℂ)` on
`ℙ(Λ^L ℂⁿ)` is spherical if and only if the spectrum of the one-particle reduced density matrix
determines LU equivalence of alternating states. -/
public theorem theorem62_fermions {L n : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    IsSphericalFermion L n ↔ ReducedSpectrumDeterminesLUFermion (L := L) (n := n) hL := by
  by_cases hLle2 : L ≤ 2
  · have hL12 : L = 1 ∨ L = 2 := by omega
    rcases hL12 with rfl | rfl
    · exact ⟨fun _ => reducedSpectrumDeterminesLU_fermion_one (by omega),
        fun _ => isSpherical_fermion_one (by omega)⟩
    · exact ⟨fun _ => reducedSpectrumDeterminesLU_fermion_two n,
        fun _ => isSpherical_fermion_two (by omega)⟩
  · by_cases hcodim : n - L ≤ 2
    · have hm : n - L = 0 ∨ n - L = 1 ∨ n - L = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hEq : L = n := by omega
        subst hEq
        exact ⟨fun _ => reducedSpectrumDeterminesLU_fermion_top hL,
          fun _ => (isSphericalFermion_iff_compl (add_zero L)).mpr (isSpherical_fermion_zero L)⟩
      · have hEq : L + 1 = n := by omega
        exact ⟨fun _ => reducedSpectrumDeterminesLU_fermion_of_compl hEq hL (by omega)
            (reducedSpectrumDeterminesLU_fermion_one (by omega)),
          fun _ => (isSphericalFermion_iff_compl hEq).mpr (isSpherical_fermion_one (by omega))⟩
      · have hEq : L + 2 = n := by omega
        exact ⟨fun _ => reducedSpectrumDeterminesLU_fermion_of_compl hEq hL (by omega)
            (reducedSpectrumDeterminesLU_fermion_two n),
          fun _ => (isSphericalFermion_iff_compl hEq).mpr (isSpherical_fermion_two (by omega))⟩
    · obtain ⟨k, rfl⟩ : ∃ k, L = 3 + k := ⟨L - 3, by omega⟩
      have hn : 6 + k ≤ n := by omega
      exact ⟨fun h => absurd h (not_isSpherical_fermion hn),
        fun h => absurd h (not_reducedSpectrumDeterminesLU_fermion hn)⟩

/-- **Theorem 6.3 (Case i — Distinguishable particles):** for every `L ≥ 1` and local dimensions
`n_j ≥ 2`, the spectra of one-particle reduced density matrices determine LU equivalence if and
only if there are no exceptional states with respect to the Segre variety. -/
public theorem theorem63_distinguishable {L : ℕ} (hL : 1 ≤ L) {n : Fin L → ℕ}
    (hn : ∀ j : Fin L, 2 ≤ n j) :
    ReducedSpectrumDeterminesLUGeneral n ↔
      ∀ (r : ℕ) (ψ : GeneralTensor n), ¬ ExceptionalAt (generalCone n) r ψ :=
  (theorem62_distinguishable hL hn).symm.trans (theorem61_distinguishable hL hn)

/-- **Theorem 6.3 (Case ii — Bosons):** for every `L ≥ 1` and single-particle dimension `n ≥ 2`,
the spectrum of the one-particle reduced density matrix determines LU equivalence of symmetric
states if and only if there are no exceptional bosonic states with respect to the Veronese
variety. -/
public theorem theorem63_bosons {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) :
    ReducedSpectrumDeterminesLUBoson (L := L) (n := n) hL ↔
      ∀ (r : ℕ) (ψ : BosonTensor L n), IsSymmetricTensor ψ →
        ¬ ExceptionalAt (bosonCone L n) r ψ :=
  (theorem62_bosons hL hn).symm.trans (theorem61_bosons hL hn)

/-- **Theorem 6.3 (Case iii — Fermions):** for every `1 ≤ L ≤ n`, the spectrum of the one-particle
reduced density matrix determines LU equivalence of alternating states if and only if there are no
exceptional fermionic states with respect to the Plücker variety. -/
public theorem theorem63_fermions {L n : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    ReducedSpectrumDeterminesLUFermion (L := L) (n := n) hL ↔
      ∀ (r : ℕ) (ψ : FermionTensor L n), IsAlternatingTensor ψ →
        ¬ ExceptionalAt (fermionCone L n) r ψ :=
  (theorem62_fermions hL hLn).symm.trans (theorem61_fermions hL hLn)

/-- **Theorem 6.3 obstruction form (Distinguishable particles):** existence of an exceptional
state with respect to the Segre variety implies that one-particle reduced density matrix spectra
do not determine LU equivalence (and conversely). -/
public theorem theorem63_obstruction_distinguishable {L : ℕ} (hL : 1 ≤ L) {n : Fin L → ℕ}
    (hn : ∀ j : Fin L, 2 ≤ n j) :
    (∃ (r : ℕ) (ψ : GeneralTensor n), ExceptionalAt (generalCone n) r ψ) ↔
      ¬ ReducedSpectrumDeterminesLUGeneral n := by
  rw [theorem63_distinguishable hL hn]
  push Not
  rfl

/-- **Theorem 6.3 obstruction form (Bosons):** existence of an exceptional bosonic state with
respect to the Veronese variety implies that one-particle reduced density matrix spectra do not
determine LU equivalence (and conversely). -/
public theorem theorem63_obstruction_bosons {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) :
    (∃ (r : ℕ) (ψ : BosonTensor L n), IsSymmetricTensor ψ ∧ ExceptionalAt (bosonCone L n) r ψ) ↔
      ¬ ReducedSpectrumDeterminesLUBoson (L := L) (n := n) hL := by
  rw [theorem63_bosons hL hn]
  push Not
  rfl

/-- **Theorem 6.3 obstruction form (Fermions):** existence of an exceptional fermionic state with
respect to the Plücker variety implies that one-particle reduced density matrix spectra do not
determine LU equivalence (and conversely). -/
public theorem theorem63_obstruction_fermions {L n : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    (∃ (r : ℕ) (ψ : FermionTensor L n),
        IsAlternatingTensor ψ ∧ ExceptionalAt (fermionCone L n) r ψ) ↔
      ¬ ReducedSpectrumDeterminesLUFermion (L := L) (n := n) hL := by
  rw [theorem63_fermions hL hLn]
  push Not
  rfl

end QatlibQuantumMeasurement.Papers.EntSecant13
