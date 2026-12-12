module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Rank Equivalent Density Matrices for Quantum State Tomography and UDA

Exact finite-dimensional formalization of Section II (Theorem 1 and Corollary 1) and Appendix B.3
(Theorem 4) of

  J. Wu, Z. An, C. Zhang, X. Zhu, S. Huang, and B. Zeng,
  *Investigating Pure State Uniqueness in Tomography via Optimization* (arXiv:2501.00327v1,
  PDF pp. 3–4, 12).

Attribution note: as stated in Section II of arXiv:2501.00327v1, Theorem 1 builds directly upon
the support-subspace rank-reduction construction of Chen et al. [43].

We formalize:
* **Theorem 1** (`exists_low_rank_density`, `exists_low_rank_density_lt_sqrt`): given `m`
  Hermitian observables `A : Fin m → Matrix n n ℂ` and any density matrix `ρ`, there exists a
  density matrix `σ` with `σ.rank ^ 2 < m + 2` (equivalently `(σ.rank : ℝ) < √(m + 2)`) that
  reproduces every expectation value `Tr(A_i σ) = Tr(A_i ρ)`.
* **Corollary 1** (`exists_low_rank_density_with_fidelity`,
  `exists_low_rank_density_with_fidelity_lt_sqrt`): adjoining a pure target projector `|ψ⟩⟨ψ|`
  to `A` yields a density matrix `σ` with `σ.rank ^ 2 < m + 3` (`(σ.rank : ℝ) < √(m + 3)`)
  preserving both all expectation values `Tr(A_i σ) = Tr(A_i ρ)` and the target fidelity
  `Tr(|ψ⟩⟨ψ| σ) = Tr(|ψ⟩⟨ψ| ρ)`.
* **Theorem 4** (`partialTraceLeft_support_containment`): if `ρ` is a bipartite positive
  semidefinite operator and `H` vanishes on `ker ρ` (`H ∈ B(supp ρ)`), then the partial trace
  `Tr_P(H)` vanishes on `ker(Tr_P(ρ))` (`Tr_P(H) ∈ B(supp Tr_P(ρ))`).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.GHZUnique25

open Matrix
open scoped ComplexOrder

/-- A finite-dimensional density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Pure-state outer product `|ψ⟩⟨ψ|` on a finite index type `n`. -/
def pureProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  fun i j => ψ i * star (ψ j)

theorem pureProjector_isHermitian {n : Type*} (ψ : n → ℂ) :
    (pureProjector ψ).IsHermitian := by
  ext i j
  simp [pureProjector, Matrix.conjTranspose_apply, mul_comm]

/-! ## Elementary linear-algebra helpers for spectral rank reduction -/

private def paramHermFun (r : ℕ) (v : Fin r × Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j =>
    if i = j then (v (i, i) : ℂ)
    else if i < j then ⟨v (i, j), v (j, i)⟩
    else ⟨v (j, i), -v (i, j)⟩

private def paramHerm (r : ℕ) : (Fin r × Fin r → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun := paramHermFun r
  map_add' u v := by
    ext i j
    simp only [paramHermFun, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> apply Complex.ext <;> simp [add_comm]
  map_smul' c v := by
    ext i j
    simp only [paramHermFun, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul]
    split_ifs <;> apply Complex.ext <;> simp

private theorem paramHerm_isHermitian (r : ℕ) (v : Fin r × Fin r → ℝ) :
    (paramHerm r v).IsHermitian := by
  ext i j
  change star (paramHermFun r v j i) = paramHermFun r v i j
  simp only [paramHermFun, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne1 : j ≠ i := ne_of_gt hij
    have hnot1 : ¬ j < i := not_lt.mpr (le_of_lt hij)
    have hne2 : i ≠ j := ne_of_lt hij
    simp only [hne1, hnot1, hne2, hij, ↓reduceIte]
    apply Complex.ext <;> simp
  · simp
  · have hne1 : j ≠ i := ne_of_lt hji
    have hne2 : i ≠ j := ne_of_gt hji
    have hnot2 : ¬ i < j := not_lt.mpr (le_of_lt hji)
    simp only [hne1, hji, hne2, hnot2, ↓reduceIte]
    apply Complex.ext <;> simp

private theorem paramHerm_injective (r : ℕ) : Function.Injective (paramHerm r) := by
  intro u v huv
  funext ⟨i, j⟩
  have hij : paramHermFun r u i j = paramHermFun r v i j := congrFun (congrFun huv i) j
  simp only [paramHermFun, Matrix.of_apply] at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := ne_of_lt hlt
    simp only [hne, hlt, ↓reduceIte] at hij
    exact congrArg Complex.re hij
  · simp only [↓reduceIte] at hij
    exact Complex.ofReal_injective hij
  · have hne : i ≠ j := ne_of_gt hgt
    have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp only [hne, hnot, ↓reduceIte] at hij
    have him := congrArg Complex.im hij
    simp only at him
    linarith

private theorem trace_mul_hermitian_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    calc
      star (A * B).trace = ((A * B)ᴴ).trace := (Matrix.trace_conjTranspose (A * B)).symm
      _ = (Bᴴ * Aᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by rw [hA.eq, hB.eq]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  have him : -(A * B).trace.im = (A * B).trace.im := by
    simpa [Complex.star_def] using congrArg Complex.im hstar
  linarith

private theorem trace_hermitian_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.trace.im = 0 := by
  simpa using trace_mul_hermitian_im_zero Matrix.isHermitian_one hH

private theorem rank_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ).rank = M.rank := by
  have hU_unit : IsUnit (U : Matrix n n ℂ) :=
    ⟨⟨U, star (U : Matrix n n ℂ), Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
  have hU_det : IsUnit (U : Matrix n n ℂ).det := (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
  have hUh_det : IsUnit ((U : Matrix n n ℂ)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hU_det.map (starRingEnd ℂ)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det ((U : Matrix n n ℂ)ᴴ) _ hUh_det,
    Matrix.rank_mul_eq_right_of_isUnit_det (U : Matrix n n ℂ) M hU_det]

private theorem isHermitian_rank_eq_card_eigenvalues_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.rank = (Finset.univ.filter fun i : n => hA.eigenvalues i ≠ 0).card := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i : n => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [rank_conj_unitary, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : n // (hA.eigenvalues i : ℂ) ≠ 0} =
      (Finset.univ.filter fun i : n => hA.eigenvalues i ≠ 0).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨i, hi⟩ => ⟨i, fun h0 => hi (by simp [h0])⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, fun h0 => hi (Complex.ofReal_eq_zero.mp h0)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hcard

private theorem exists_nonzero_ker_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (L : V →ₗ[ℝ] W) (hlt : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h v hv0 hv
  have hle : Module.finrank ℝ V ≤ Module.finrank ℝ W := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_le (LinearMap.range L)
  omega

/-- Single rank-reduction step: if `m + 1 < ρ.rank ^ 2`, there exists a density matrix `σ` with
strictly smaller rank `σ.rank < ρ.rank` that reproduces every observable expectation value. -/
private theorem rank_reduction_step {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (hbig : m + 1 < ρ.rank * ρ.rank) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ σ.rank < ρ.rank ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := by
  have hHρ : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix.unitaryGroup n ℂ := hHρ.eigenvectorUnitary
  let lam : n → ℝ := hHρ.eigenvalues
  have hlam_nonneg : ∀ j : n, 0 ≤ lam j := fun j => hρ.1.eigenvalues_nonneg j
  have hspec : ρ = (U : Matrix n n ℂ) * diagonal (fun j : n => (lam j : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hHρ.spectral_theorem
  let S : Finset n := Finset.univ.filter fun j : n => lam j ≠ 0
  have hScard : S.card = ρ.rank := (isHermitian_rank_eq_card_eigenvalues_ne_zero hHρ).symm
  set r : ℕ := S.card
  have hr_eq : r = ρ.rank := hScard
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [← hr_eq, this] at hbig
    omega
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hlam_pos : ∀ k : Fin r, 0 < lam (e k).1 := fun k => by
    have hne : lam (e k).1 ≠ 0 := (Finset.mem_filter.mp (e k).2).2
    exact lt_of_le_of_ne (hlam_nonneg (e k).1) hne.symm
  -- Isometry embedding the `r`-dimensional support subspace into `ℂ^n` in the eigenbasis of `ρ`.
  let P : Matrix n (Fin r) ℂ := Matrix.of fun j k => if j = (e k).1 then 1 else 0
  have hPP : Pᴴ * P = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e k).1]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne : (e k).1 ≠ (e l).1 := fun h => hkl (e.injective (Subtype.ext h))
        simp [hkl, hne]
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let D : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k => (lam (e k).1 : ℂ))
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k => (Real.sqrt (lam (e k).1) : ℂ))
  let Dinv : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k => ((Real.sqrt (lam (e k).1))⁻¹ : ℂ))
  have hDsqrt_herm : Dsqrt.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, Dsqrt, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  have hDinv_herm : Dinv.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, Dinv, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  have hDsqrt_mul_Dinv : Dsqrt * Dinv = 1 := by
    ext k l
    simp only [Dsqrt, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have hne : (Real.sqrt (lam (e k).1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos k)))
      exact mul_inv_cancel₀ hne
    · simp [hkl]
  have hDinv_mul_Dsqrt : Dinv * Dsqrt = 1 := by
    ext k l
    simp only [Dsqrt, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have hne : (Real.sqrt (lam (e k).1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos k)))
      exact inv_mul_cancel₀ hne
    · simp [hkl]
  have hDsqrt_sq : Dsqrt * Dsqrt = D := by
    ext k l
    simp only [Dsqrt, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlam_pos k))]
    · simp [hkl]
  have hPDP : P * D * Pᴴ = diagonal (fun j : n => (lam j : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, D, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hi : i ∈ S
    · let k₀ : Fin r := e.symm ⟨i, hi⟩
      have hk₀ : (e k₀).1 = i := by simp [k₀]
      have hsum1 : ∑ l : Fin r,
          (∑ k : Fin r, (if i = (e k).1 then (1 : ℂ) else 0) *
            if k = l then (lam (e k).1 : ℂ) else 0) *
          star (if j = (e l).1 then (1 : ℂ) else 0) =
          (lam i : ℂ) * star (if j = i then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hkk₀; simp [hkk₀]
          · intro h; exact (h (Finset.mem_univ k₀)).elim
        · intro l _ hlk₀
          have hinner : ∑ k : Fin r, (if i = (e k).1 then (1 : ℂ) else 0) *
              (if k = l then (lam (e k).1 : ℂ) else 0) = 0 := by
            rw [Finset.sum_eq_single l]
            · have hne : i ≠ (e l).1 := fun h =>
                hlk₀ (e.injective (Subtype.ext (h.symm.trans hk₀.symm)))
              simp [hne]
            · intro k _ hkl; simp [hkl]
            · intro h; exact (h (Finset.mem_univ l)).elim
          rw [hinner, zero_mul]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      rw [hsum1]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · have hlam0 : lam i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hsum0 : ∑ l : Fin r,
          (∑ k : Fin r, (if i = (e k).1 then (1 : ℂ) else 0) *
            if k = l then (lam (e k).1 : ℂ) else 0) *
          star (if j = (e l).1 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hinner : ∑ k : Fin r, (if i = (e k).1 then (1 : ℂ) else 0) *
            (if k = l then (lam (e k).1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : i ≠ (e k).1 := fun h => hi (h ▸ (e k).2)
          simp [hne]
        rw [hinner, zero_mul]
      rw [hsum0]
      by_cases hij : i = j
      · subst hij; simp [hlam0]
      · simp [hij]
  -- Embed an `r × r` Hermitian perturbation `H` into `B(supp ρ)` as `embed H = U P H Pᴴ Uᴴ`.
  let embed : Matrix (Fin r) (Fin r) ℂ → Matrix n n ℂ :=
    fun H => (U : Matrix n n ℂ) * (P * H * Pᴴ) * (U : Matrix n n ℂ)ᴴ
  have hembed_add : ∀ H₁ H₂, embed (H₁ + H₂) = embed H₁ + embed H₂ := fun H₁ H₂ => by
    simp only [embed, Matrix.mul_add, Matrix.add_mul]
  have hembed_smul : ∀ (c : ℂ) H, embed (c • H) = c • embed H := fun c H => by
    simp only [embed, Matrix.mul_smul, Matrix.smul_mul]
  have hembed_herm : ∀ H, H.IsHermitian → (embed H).IsHermitian := fun H hH => by
    show (embed H)ᴴ = embed H
    simp only [embed, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have hembed_trace : ∀ H, (embed H).trace = H.trace := fun H => by
    calc
      (embed H).trace
          = ((U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (P * H * Pᴴ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * (P * H * Pᴴ)).trace := by
            rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ]
      _ = (P * H * Pᴴ).trace := by
            have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
              simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
            rw [hUU, Matrix.one_mul]
      _ = (Pᴴ * (P * H)).trace := Matrix.trace_mul_comm _ _
      _ = ((Pᴴ * P) * H).trace := by rw [← Matrix.mul_assoc Pᴴ]
      _ = H.trace := by rw [hPP, Matrix.one_mul]
  have hembed_D : embed D = ρ := by
    rw [hspec]; simp only [embed, hPDP]
  -- Real linear constraint map `L : (Fin r × Fin r → ℝ) →ₗ[ℝ] (Option (Fin m) → ℝ)`.
  let L : (Fin r × Fin r → ℝ) →ₗ[ℝ] (Option (Fin m) → ℝ) :=
    { toFun := fun v opt =>
        match opt with
        | none => (paramHerm r v).trace.re
        | some i => (A i * embed (paramHerm r v)).trace.re
      map_add' := fun u v => by
        funext opt
        cases opt with
        | none => simp [Matrix.trace_add]
        | some i => simp [hembed_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c v => by
        funext opt
        have hsmul : paramHerm r (c • v) = (c : ℂ) • paramHerm r v := by
          rw [map_smul]
          ext a b
          simp [Complex.real_smul]
        cases opt with
        | none =>
          dsimp only
          rw [hsmul, Matrix.trace_smul]
          simp [Complex.mul_re]
        | some i =>
          dsimp only
          rw [hsmul, hembed_smul, Matrix.mul_smul, Matrix.trace_smul]
          simp [Complex.mul_re] }
  have hfin_dom : Module.finrank ℝ (Fin r × Fin r → ℝ) = r * r := by
    simp [Fintype.card_prod]
  have hfin_cod : Module.finrank ℝ (Option (Fin m) → ℝ) = m + 1 := by
    simp [Fintype.card_option]
  have hlt_fin : Module.finrank ℝ (Option (Fin m) → ℝ) <
      Module.finrank ℝ (Fin r × Fin r → ℝ) := by
    rw [hfin_dom, hfin_cod, hr_eq]
    exact hbig
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_nonzero_ker_of_finrank_lt L hlt_fin
  -- Check that `H = paramHerm r v` is nonzero, Hermitian, traceless, and measurement-orthogonal.
  let H : Matrix (Fin r) (Fin r) ℂ := paramHerm r v
  have hH_herm : H.IsHermitian := paramHerm_isHermitian r v
  have hH_ne : H ≠ 0 := fun h0 => hv_ne (paramHerm_injective r (by simpa [H] using h0))
  have hH_tr : H.trace = 0 := by
    apply Complex.ext
    · simpa [L, H] using congrFun hv_ker none
    · exact trace_hermitian_im_zero hH_herm
  have hH_obs : ∀ i : Fin m, (A i * embed H).trace = 0 := fun i => by
    apply Complex.ext
    · simpa [L, H] using congrFun hv_ker (some i)
    · exact trace_mul_hermitian_im_zero (hA i) (hembed_herm H hH_herm)
  -- Conjugated perturbation `K = D^{-1/2} H D^{-1/2}` is nonzero and Hermitian.
  let K : Matrix (Fin r) (Fin r) ℂ := Dinv * H * Dinv
  have hK_herm : K.IsHermitian := by
    show (Dinv * H * Dinv)ᴴ = Dinv * H * Dinv
    simp only [Matrix.conjTranspose_mul, hDinv_herm.eq, hH_herm.eq, Matrix.mul_assoc]
  have hK_ne : K ≠ 0 := by
    intro h0
    have hH0 : H = 0 := by
      calc
        H = 1 * H * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Dsqrt * Dinv) * H * (Dinv * Dsqrt) := by rw [hDsqrt_mul_Dinv, hDinv_mul_Dsqrt]
        _ = Dsqrt * K * Dsqrt := by simp only [K, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact hH_ne hH0
  have hK_eig_ne : hK_herm.eigenvalues ≠ 0 := by
    intro h0
    exact hK_ne (hK_herm.eigenvalues_eq_zero_iff.mp h0)
  obtain ⟨k₀, hk₀_ne⟩ := Function.ne_iff.mp hK_eig_ne
  -- Choose sign `s ∈ {1, -1}` so that `H₀ = s • H` makes `K₀ = D^{-1/2} H₀ D^{-1/2}` have a negative eigenvalue.
  let s : ℝ := if hK_herm.eigenvalues k₀ < 0 then 1 else -1
  let H₀ : Matrix (Fin r) (Fin r) ℂ := (s : ℂ) • H
  have hH₀_herm : H₀.IsHermitian := by
    show ((s : ℂ) • H)ᴴ = (s : ℂ) • H
    rw [Matrix.conjTranspose_smul, hH_herm.eq]
    simp
  have hH₀_tr : H₀.trace = 0 := by
    show ((s : ℂ) • H).trace = 0
    rw [Matrix.trace_smul, hH_tr, smul_zero]
  have hH₀_obs : ∀ i : Fin m, (A i * embed H₀).trace = 0 := fun i => by
    show (A i * embed ((s : ℂ) • H)).trace = 0
    rw [hembed_smul, Matrix.mul_smul, Matrix.trace_smul, hH_obs i, smul_zero]
  let K₀ : Matrix (Fin r) (Fin r) ℂ := Dinv * H₀ * Dinv
  have hK₀_eq : K₀ = (s : ℂ) • K := by
    show Dinv * ((s : ℂ) • H) * Dinv = (s : ℂ) • (Dinv * H * Dinv)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hK₀_herm : K₀.IsHermitian := by
    show (Dinv * H₀ * Dinv)ᴴ = Dinv * H₀ * Dinv
    simp only [Matrix.conjTranspose_mul, hDinv_herm.eq, hH₀_herm.eq, Matrix.mul_assoc]
  have hK₀_has_neg : ∃ k : Fin r, hK₀_herm.eigenvalues k < 0 := by
    by_contra hall
    push Not at hall
    have hpsd : K₀.PosSemidef := hK₀_herm.posSemidef_iff_eigenvalues_nonneg.mpr hall
    let w : Fin r → ℂ := ⇑(hK_herm.eigenvectorBasis k₀)
    have hray_K : (star w ⬝ᵥ K.mulVec w).re = hK_herm.eigenvalues k₀ := by
      simpa [w] using (hK_herm.eigenvalues_eq k₀).symm
    have hray_K₀ : (star w ⬝ᵥ K₀.mulVec w).re = s * hK_herm.eigenvalues k₀ := by
      rw [hK₀_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hray_K]
    have hnonneg : (0 : ℝ) ≤ (star w ⬝ᵥ K₀.mulVec w).re :=
      (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg w)).1
    have hneg_val : s * hK_herm.eigenvalues k₀ < 0 := by
      dsimp only [s]
      split_ifs with hlt
      · linarith
      · have hgt : 0 < hK_herm.eigenvalues k₀ := lt_of_le_of_ne (not_lt.mp hlt) hk₀_ne.symm
        linarith
    linarith
  -- Take the minimum eigenvalue `μ_min < 0` of `K₀` and set step size `t = -μ_min⁻¹ > 0`.
  have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := by
    exact ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let μ_min : ℝ := Finset.univ.inf' huniv_ne hK₀_herm.eigenvalues
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf' huniv_ne hK₀_herm.eigenvalues
  have hμ_le : ∀ k : Fin r, μ_min ≤ hK₀_herm.eigenvalues k :=
    fun k => Finset.inf'_le hK₀_herm.eigenvalues (Finset.mem_univ k)
  have hμ_neg : μ_min < 0 := by
    obtain ⟨k, hk⟩ := hK₀_has_neg
    exact lt_of_le_of_lt (hμ_le k) hk
  let t : ℝ := -μ_min⁻¹
  have ht_pos : 0 < t := by
    dsimp only [t]
    have hinv_neg : μ_min⁻¹ < 0 := inv_lt_zero.mpr hμ_neg
    linarith
  have hμ_cancel : 1 + t * μ_min = 0 := by
    dsimp only [t]
    rw [neg_mul, inv_mul_cancel₀ (ne_of_lt hμ_neg)]
    ring
  -- Build `M = 1 + t • K₀`, verify `M.PosSemidef` and `M.rank < r`.
  let V : Matrix.unitaryGroup (Fin r) ℂ := hK₀_herm.eigenvectorUnitary
  let M : Matrix (Fin r) (Fin r) ℂ := 1 + (t : ℂ) • K₀
  let diagM : Matrix (Fin r) (Fin r) ℂ :=
    diagonal (fun k : Fin r => ((1 + t * hK₀_herm.eigenvalues k : ℝ) : ℂ))
  have hM_spec : M = (V : Matrix (Fin r) (Fin r) ℂ) * diagM * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hK₀_spec : K₀ = (V : Matrix (Fin r) (Fin r) ℂ) *
        diagonal (fun k : Fin r => (hK₀_herm.eigenvalues k : ℂ)) *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
        hK₀_herm.spectral_theorem
    have hVV : (V : Matrix (Fin r) (Fin r) ℂ) * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
    have hdiag_split : diagM = 1 + (t : ℂ) • diagonal (fun k : Fin r => (hK₀_herm.eigenvalues k : ℂ)) := by
      ext a b
      simp only [diagM, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp [Complex.ofReal_add, Complex.ofReal_mul]
      · simp [hab]
    rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV, Matrix.mul_smul,
      Matrix.smul_mul, ← hK₀_spec]
  have hdiagM_psd : diagM.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    have hge : 0 ≤ 1 + t * hK₀_herm.eigenvalues k := by
      have hmul : t * μ_min ≤ t * hK₀_herm.eigenvalues k :=
        mul_le_mul_of_nonneg_left (hμ_le k) (le_of_lt ht_pos)
      linarith
    exact Complex.le_def.mpr ⟨by simpa using hge, by simp⟩
  have hM_psd : M.PosSemidef := by
    rw [hM_spec]
    exact hdiagM_psd.mul_mul_conjTranspose_same (V : Matrix (Fin r) (Fin r) ℂ)
  have hM_rank_lt : M.rank < r := by
    rw [hM_spec, rank_conj_unitary, Matrix.rank_diagonal]
    let filt : Finset (Fin r) := Finset.univ.filter fun k : Fin r =>
      ((1 + t * hK₀_herm.eigenvalues k : ℝ) : ℂ) ≠ 0
    have hcard_eq : Fintype.card {k : Fin r // ((1 + t * hK₀_herm.eigenvalues k : ℝ) : ℂ) ≠ 0} =
        filt.card := Fintype.card_subtype _
    rw [hcard_eq]
    have hnotmem : k_min ∉ filt := by
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [← hk_min, hμ_cancel, Complex.ofReal_zero]
    have hss : filt ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hnotmem (h ▸ Finset.mem_univ k_min)⟩
    simpa using Finset.card_lt_card hss
  -- Form `σ = embed (D^{1/2} M D^{1/2}) = ρ + t • embed H₀`.
  let σ : Matrix n n ℂ := embed (Dsqrt * M * Dsqrt)
  have hDMD : Dsqrt * M * Dsqrt = D + (t : ℂ) • H₀ := by
    calc
      Dsqrt * M * Dsqrt
          = Dsqrt * (1 + (t : ℂ) • (Dinv * H₀ * Dinv)) * Dsqrt := rfl
      _ = Dsqrt * Dsqrt + (t : ℂ) • ((Dsqrt * Dinv) * H₀ * (Dinv * Dsqrt)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
      _ = D + (t : ℂ) • H₀ := by
            rw [hDsqrt_sq, hDsqrt_mul_Dinv, hDinv_mul_Dsqrt, Matrix.one_mul, Matrix.mul_one]
  have hσ_eq : σ = ρ + (t : ℂ) • embed H₀ := by
    show embed (Dsqrt * M * Dsqrt) = ρ + (t : ℂ) • embed H₀
    rw [hDMD, hembed_add, hembed_smul, hembed_D]
  have hσ_psd : σ.PosSemidef := by
    have h1 : (Dsqrt * M * Dsqrt).PosSemidef := by
      have h := hM_psd.mul_mul_conjTranspose_same Dsqrt
      rwa [hDsqrt_herm.eq] at h
    have h2 : (P * (Dsqrt * M * Dsqrt) * Pᴴ).PosSemidef :=
      h1.mul_mul_conjTranspose_same P
    exact h2.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have hσ_tr : σ.trace = 1 := by
    rw [hσ_eq, Matrix.trace_add, Matrix.trace_smul, hembed_trace, hH₀_tr, smul_zero, add_zero, hρ.2]
  have hσ_obs : ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := fun i => by
    rw [hσ_eq, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hH₀_obs i,
      smul_zero, add_zero]
  have hσ_rank : σ.rank < ρ.rank := by
    have h1 : σ.rank = (P * (Dsqrt * M * Dsqrt) * Pᴴ).rank := rank_conj_unitary U _
    have h2 : (P * (Dsqrt * M * Dsqrt) * Pᴴ).rank ≤ (Dsqrt * M * Dsqrt).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h3 : (Dsqrt * M * Dsqrt).rank ≤ M.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  exact ⟨σ, ⟨hσ_psd, hσ_tr⟩, hσ_rank, hσ_obs⟩

/-! ## Theorem 1 and Corollary 1 (Section II, arXiv:2501.00327v1) -/

/-- Theorem 1 of arXiv:2501.00327v1 (following Chen et al. [43]): for any `m` Hermitian
observables `A : Fin m → Matrix n n ℂ` and any density matrix `ρ`, there exists a density matrix
`σ` with `σ.rank ^ 2 < m + 2` reproducing all expectation values `Tr(A_i σ) = Tr(A_i ρ)`. -/
theorem exists_low_rank_density {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ σ.rank ^ 2 < m + 2 ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := by
  -- Strong induction on `k = ρ.rank`.
  suffices h : ∀ (k : ℕ) (ρ₀ : Matrix n n ℂ),
      ρ₀.rank = k → IsDensityMatrix ρ₀ →
      ∃ σ : Matrix n n ℂ,
        IsDensityMatrix σ ∧ σ.rank ^ 2 < m + 2 ∧
        ∀ i : Fin m, (A i * σ).trace = (A i * ρ₀).trace by
    exact h ρ.rank ρ rfl hρ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ρ₀ hrank hρ₀
    by_cases hsmall : ρ₀.rank ^ 2 < m + 2
    · exact ⟨ρ₀, hρ₀, hsmall, fun _ => rfl⟩
    · have hbig : m + 1 < ρ₀.rank * ρ₀.rank := by
        have hsq : ρ₀.rank ^ 2 = ρ₀.rank * ρ₀.rank := sq ρ₀.rank
        omega
      obtain ⟨σ₁, hσ₁_dens, hσ₁_lt, hσ₁_obs⟩ := rank_reduction_step A hA hρ₀ hbig
      obtain ⟨σ, hσ_dens, hσ_sq, hσ_obs⟩ := ih σ₁.rank (hrank ▸ hσ₁_lt) σ₁ rfl hσ₁_dens
      exact ⟨σ, hσ_dens, hσ_sq, fun i => (hσ_obs i).trans (hσ₁_obs i)⟩

/-- Square-root form of Theorem 1: `(σ.rank : ℝ) < √(m + 2)`. -/
theorem exists_low_rank_density_lt_sqrt {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ (σ.rank : ℝ) < Real.sqrt (m + 2 : ℝ) ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := by
  obtain ⟨σ, hσ, hsq, hobs⟩ := exists_low_rank_density A hA hρ
  refine ⟨σ, hσ, ?_, hobs⟩
  have hcast : ((σ.rank : ℝ) ^ 2) < (m + 2 : ℝ) := by exact_mod_cast hsq
  have hpos : (0 : ℝ) ≤ (σ.rank : ℝ) := Nat.cast_nonneg _
  rw [← Real.sqrt_sq hpos]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hcast

/-- Extended low-rank theorem preserving any additional Hermitian observable `F`. -/
theorem exists_low_rank_density_with_observable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (F : Matrix n n ℂ) (hF : F.IsHermitian)
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ σ.rank ^ 2 < m + 3 ∧
      (F * σ).trace = (F * ρ).trace ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := by
  let A' : Fin (m + 1) → Matrix n n ℂ := Fin.snoc A F
  have hA' : ∀ i : Fin (m + 1), (A' i).IsHermitian := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [A'] using hF
    · simpa [A'] using hA j
  obtain ⟨σ, hσ, hsq, hobs⟩ := exists_low_rank_density A' hA' hρ
  refine ⟨σ, hσ, by omega, ?_, fun i => ?_⟩
  · simpa [A'] using hobs (Fin.last m)
  · simpa [A'] using hobs i.castSucc

/-- Corollary 1 of arXiv:2501.00327v1: adjoining a pure target projector `|ψ⟩⟨ψ|` to `A` yields
a density matrix `σ` with `σ.rank ^ 2 < m + 3` preserving both all expectation values
`Tr(A_i σ) = Tr(A_i ρ)` and the target fidelity `Tr(|ψ⟩⟨ψ| σ) = Tr(|ψ⟩⟨ψ| ρ)`. -/
theorem exists_low_rank_density_with_fidelity {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (ψ : n → ℂ) {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ σ.rank ^ 2 < m + 3 ∧
      (pureProjector ψ * σ).trace = (pureProjector ψ * ρ).trace ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace :=
  exists_low_rank_density_with_observable A hA (pureProjector ψ) (pureProjector_isHermitian ψ) hρ

/-- Square-root form of Corollary 1: `(σ.rank : ℝ) < √(m + 3)`. -/
theorem exists_low_rank_density_with_fidelity_lt_sqrt {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (ψ : n → ℂ) {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix n n ℂ,
      IsDensityMatrix σ ∧ (σ.rank : ℝ) < Real.sqrt (m + 3 : ℝ) ∧
      (pureProjector ψ * σ).trace = (pureProjector ψ * ρ).trace ∧
      ∀ i : Fin m, (A i * σ).trace = (A i * ρ).trace := by
  obtain ⟨σ, hσ, hsq, hfid, hobs⟩ := exists_low_rank_density_with_fidelity A hA ψ hρ
  refine ⟨σ, hσ, ?_, hfid, hobs⟩
  have hcast : ((σ.rank : ℝ) ^ 2) < (m + 3 : ℝ) := by exact_mod_cast hsq
  have hpos : (0 : ℝ) ≤ (σ.rank : ℝ) := Nat.cast_nonneg _
  rw [← Real.sqrt_sq hpos]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hcast

/-! ## Theorem 4 (Appendix B.3, arXiv:2501.00327v1): Support containment under partial trace -/

/-- Partial trace over the first subsystem `P` of a bipartite operator on `P × Q`. -/
def partialTraceP {P Q : Type*} [Fintype P] (M : Matrix (P × Q) (P × Q) ℂ) : Matrix Q Q ℂ :=
  fun q q' => ∑ p : P, M (p, q) (p, q')

/-- Theorem 4 of arXiv:2501.00327v1: if `ρ` is a bipartite positive semidefinite operator on
`H_P ⊗ H_Q` and `H` satisfies `ker ρ ⊆ ker H` (i.e. `H ∈ B(supp ρ)`), then its partial trace
`Tr_P(H)` satisfies `ker(Tr_P(ρ)) ⊆ ker(Tr_P(H))` (i.e. `Tr_P(H) ∈ B(supp Tr_P(ρ))`). -/
theorem partialTraceP_support_containment {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    {ρ H : Matrix (P × Q) (P × Q) ℂ} (hρ : ρ.PosSemidef)
    (hsupp : ∀ w : P × Q → ℂ, ρ.mulVec w = 0 → H.mulVec w = 0) :
    ∀ v : Q → ℂ, (partialTraceP ρ).mulVec v = 0 → (partialTraceP H).mulVec v = 0 := by
  intro v hv
  let w : P → P × Q → ℂ := fun p x => if x.1 = p then v x.2 else 0
  have hnonneg : ∀ p : P, (0 : ℂ) ≤ star (w p) ⬝ᵥ ρ.mulVec (w p) :=
    fun p => hρ.dotProduct_mulVec_nonneg (w p)
  have hterm : ∀ p : P,
      star (w p) ⬝ᵥ ρ.mulVec (w p) = ∑ q : Q, ∑ q' : Q, star (v q) * ρ (p, q) (p, q') * v q' := by
    intro p
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, w]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => by ring
      · intro p' _ hp'; simp [hp']
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hp']
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hsum_zero : ∑ p : P, (star (w p) ⬝ᵥ ρ.mulVec (w p)) = 0 := by
    calc
      ∑ p : P, (star (w p) ⬝ᵥ ρ.mulVec (w p))
          = ∑ p : P, ∑ q : Q, ∑ q' : Q, star (v q) * ρ (p, q) (p, q') * v q' :=
            Finset.sum_congr rfl fun p _ => hterm p
      _ = ∑ q : Q, star (v q) * ((partialTraceP ρ).mulVec v q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [Matrix.mulVec, dotProduct, partialTraceP, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q' _ => by ring
      _ = 0 := by simp [hv]
  have hHw : ∀ p : P, H.mulVec (w p) = 0 := fun p => by
    have hq0 : star (w p) ⬝ᵥ ρ.mulVec (w p) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ => hnonneg p')).mp hsum_zero p (Finset.mem_univ p)
    exact hsupp (w p) (hρ.dotProduct_mulVec_zero_iff.mp hq0)
  funext q
  simp only [Matrix.mulVec, dotProduct, partialTraceP, Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hpq := congrFun (hHw p) (p, q)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w] at hpq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p] at hpq
  · simpa using hpq
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ => ?_
    simp [hp']
  · intro hp; exact (hp (Finset.mem_univ p)).elim

end QatlibQuantumMeasurement.Papers.GHZUnique25
