module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Kalev16

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

variable {I E : Type*} [NormedAddCommGroup E]

/-- The noiseless least-residual part of Corollary 1 of arXiv:1511.01433v2.
If the measurements identify the true state among positive semidefinite
matrices, every positive semidefinite minimizer recovers it. -/
theorem strict_measurement_exact_fit (measure : Matrix I I ℂ → E)
    {truth fit : Matrix I I ℂ} {data : E} (ht : truth.PosSemidef) (hf : fit.PosSemidef)
    (hdata : measure truth = data)
    (hstrict : ∀ X : Matrix I I ℂ, X.PosSemidef → measure X = measure truth → X = truth)
    (hfit : ∀ X : Matrix I I ℂ, X.PosSemidef → ‖measure fit - data‖ ≤ ‖measure X - data‖) :
    fit = truth := by
  apply hstrict fit hf
  have hz : ‖measure fit - data‖ ≤ 0 := by simpa [hdata] using hfit truth ht
  have he := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact (sub_eq_zero.mp he).trans hdata.symm

/-- Any two fits feasible for the noisy constraint in Eq. (6) have
predicted measurement data within twice the noise radius. -/
theorem feasible_measurements_close (measure : Matrix I I ℂ → E)
    {truth fit : Matrix I I ℂ} {data : E} {ε : ℝ}
    (ht : ‖measure truth - data‖ ≤ ε) (hf : ‖measure fit - data‖ ≤ ε) :
    ‖measure fit - measure truth‖ ≤ 2 * ε := by
  rw [two_mul]
  rw [← sub_sub_sub_cancel_right (measure fit) (measure truth) data]
  exact norm_sub_le_of_le hf ht

/-! ## Spectral Characterization, Compactness Stability, and Failure-Set Counterexample (c002) -/

/-- Number of strictly positive eigenvalues `n_+(Δ)` of a Hermitian matrix `Δ`. -/
noncomputable def posEigCount {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℂ} (hH : Δ.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun j : Fin d => 0 < hH.eigenvalues j)).card

/-- Number of strictly negative eigenvalues `n_-(Δ)` of a Hermitian matrix `Δ`. -/
noncomputable def negEigCount {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℂ} (hH : Δ.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun j : Fin d => hH.eigenvalues j < 0)).card

/-- Exact (failure-set-free) rank-`r` strict completeness of a linear measurement map `M`
(Definition 2 Eq. (2) without failure set): every PSD matrix `X₁` of rank `≤ r` is uniquely
determined among all PSD matrices `X₂`. -/
def StrictRankRComplete {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] F) (r : ℕ) : Prop :=
  ∀ X₁ X₂ : Matrix (Fin d) (Fin d) ℂ,
    X₁.PosSemidef → X₁.rank ≤ r → X₂.PosSemidef → M X₁ = M X₂ → X₁ = X₂

/-- Helper: Rayleigh quotient expansion of a Hermitian matrix `Δ` in its eigenvector basis. -/
private lemma hermitian_rayleigh_spectral {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Δ.IsHermitian) (v : Fin d → ℂ) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let c : Fin d → ℂ := Uᴴ.mulVec v
    (star v ⬝ᵥ Δ.mulVec v).re = ∑ j : Fin d, hH.eigenvalues j * ‖c j‖ ^ 2 := by
  dsimp only
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set c : Fin d → ℂ := Uᴴ.mulVec v
  have hspec : Δ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hmul : Δ.mulVec v = U.mulVec ((Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).mulVec c) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hdot : star v ⬝ᵥ Δ.mulVec v =
      star c ⬝ᵥ (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).mulVec c := by
    rw [hmul, Matrix.dotProduct_mulVec]
    have hstar : star v ᵥ* U = star c := by
      ext j
      simp only [c, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hstar]
  rw [hdot]
  have hsum : star c ⬝ᵥ (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).mulVec c =
      ∑ j : Fin d, ((hH.eigenvalues j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : star (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star (c j) * ((hH.eigenvalues j : ℂ) * c j)
        = (hH.eigenvalues j : ℂ) * (star (c j) * c j) := by ring
      _ = ((hH.eigenvalues j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]; push_cast; ring
  rw [hsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _

/-- Helper: positive-semidefiniteness of `U * diagonal (d_i) * Uᴴ` for `d_i ≥ 0`. -/
private lemma unitary_conj_diag_posSemidef {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ).PosSemidef := by
  let Dhalf : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun j => ((Real.sqrt (lam j) : ℝ) : ℂ))
  have hfact : U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ = (U * Dhalf) * (U * Dhalf)ᴴ := by
    have hD_conj : Dhalfᴴ = Dhalf := by
      ext i j
      simp only [Dhalf, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
    have hD_sq : Dhalf * Dhalf = Matrix.diagonal (fun j => (lam j : ℂ)) := by
      ext i j
      simp only [Dhalf, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
      · rfl
    calc U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ
        = U * (Dhalf * Dhalf) * Uᴴ := by rw [hD_sq]
      _ = (U * Dhalf) * (Dhalfᴴ * Uᴴ) := by rw [hD_conj]; simp only [Matrix.mul_assoc]
      _ = (U * Dhalf) * (U * Dhalf)ᴴ := by rw [Matrix.conjTranspose_mul]
  rw [hfact]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (U * Dhalf)ᴴ

/-- Helper: rank of a diagonal matrix is at most the number of nonzero diagonal entries. -/
private lemma rank_diagonal_le_card_ne_zero {d : ℕ} (a : Fin d → ℂ) :
    (Matrix.diagonal a).rank ≤ (Finset.univ.filter (fun j : Fin d => a j ≠ 0)).card := by
  let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => a j ≠ 0)
  let W : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (S : Set (Fin d)))
  have hrange : LinearMap.range (Matrix.diagonal a).mulVecLin ≤ W := by
    rintro y ⟨x, rfl⟩
    have hy : (Matrix.diagonal a).mulVecLin x =
        ∑ j ∈ S, (a j * x j) • Pi.single j (1 : ℂ) := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hi : a i = 0
      · have hiS : i ∉ S := by simp [S, hi]
        rw [hi, zero_mul, Finset.sum_eq_zero]
        intro j hj
        have hji : i ≠ j := fun h => hiS (h ▸ hj)
        simp [hji]
      · have hiS : i ∈ S := by simp [S, hi]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd hiS h
    rw [hy]
    refine Submodule.sum_mem W fun j hj => Submodule.smul_mem W _ ?_
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  calc (Matrix.diagonal a).rank
      = Module.finrank ℂ (LinearMap.range (Matrix.diagonal a).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ W := Submodule.finrank_mono hrange
    _ ≤ S.card := by
      have hcard := finrank_span_le_card (R := ℂ)
        ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (S : Set (Fin d)))
      calc Module.finrank ℂ W
          ≤ ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (S : Set (Fin d))).toFinset.card := by
            simpa [W] using hcard
        _ ≤ S.card := by
            rw [Set.toFinset_image]
            have hS : (S : Set (Fin d)).toFinset = S := by ext x; simp
            rw [hS]
            exact Finset.card_image_le

/-- Helper: min-max characterization of `posEigCount hH ≤ r` via `(r + 1)`-dimensional
subspaces: `n_+(Δ) ≤ r` iff every `(r + 1)`-dimensional subspace `V` contains a nonzero
vector `v` with `(star v ⬝ᵥ Δ.mulVec v).re ≤ 0`. -/
private lemma posEigCount_le_iff_subspace {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Δ.IsHermitian) (r : ℕ) :
    posEigCount hH ≤ r ↔
      ∀ V : Submodule ℂ (Fin d → ℂ), Module.finrank ℂ V = r + 1 →
        ∃ v ∈ V, v ≠ 0 ∧ (star v ⬝ᵥ Δ.mulVec v).re ≤ 0 := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  -- Define linear equivalence e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) via Uᴴ.mulVec
  let e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofLinearMap Uᴴ.mulVecLin U.mulVecLin
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hU_mul'])
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hU_mul])
  constructor
  · intro hle V hdimV
    let Spos : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 0 < hH.eigenvalues j)
    let Wneg : Submodule ℂ (Fin d → ℂ) :=
      { carrier := { v | ∀ j ∈ Spos, (Uᴴ.mulVec v) j = 0 }
        add_mem' := fun ha hb j hj => by simp [Matrix.mulVec_add, ha j hj, hb j hj]
        zero_mem' := fun j _ => by simp
        smul_mem' := fun c _ ha j hj => by simp [Matrix.mulVec_smul, ha j hj] }
    -- Wneg corresponds under e to { c | ∀ j ∈ Spos, c j = 0 }
    let Cneg : Submodule ℂ (Fin d → ℂ) :=
      { carrier := { c | ∀ j ∈ Spos, c j = 0 }
        add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun j _ => rfl
        smul_mem' := fun a _ ha j hj => by simp [ha j hj] }
    let Cpos : Submodule ℂ (Fin d → ℂ) :=
      { carrier := { c | ∀ j ∉ Spos, c j = 0 }
        add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun j _ => rfl
        smul_mem' := fun a _ ha j hj => by simp [ha j hj] }
    have hW_eq : Wneg = Cneg.comap e.toLinearMap := by
      ext v; rfl
    have hdim_W : Module.finrank ℂ Wneg = Module.finrank ℂ Cneg := by
      have hmap : Wneg.map e.toLinearMap = Cneg := by
        ext c; constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hc
          refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
          intro j hj
          change (Uᴴ.mulVec (U.mulVec c)) j = 0
          rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
          exact hc j hj
      rw [← hmap]
      exact (e.submoduleMap Wneg).finrank_eq
    -- finrank Cneg + finrank Cpos = d and finrank Cpos ≤ Spos.card
    have hsup : Cneg ⊔ Cpos = ⊤ := by
      rw [eq_top_iff]
      intro c _
      let c1 : Fin d → ℂ := fun j => if j ∈ Spos then 0 else c j
      let c2 : Fin d → ℂ := fun j => if j ∈ Spos then c j else 0
      have hc1 : c1 ∈ Cneg := fun j hj => by simp [c1, hj]
      have hc2 : c2 ∈ Cpos := fun j hj => by simp [c2, hj]
      have hadd : c1 + c2 = c := by ext j; simp [c1, c2]; split_ifs <;> simp
      rw [← hadd]
      exact Submodule.add_mem_sup hc1 hc2
    have hinf : Cneg ⊓ Cpos = ⊥ := by
      rw [eq_bot_iff]
      rintro c ⟨h1, h2⟩
      ext j
      by_cases hj : j ∈ Spos
      · exact h1 j hj
      · exact h2 j hj
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq Cneg Cpos
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum_dim
    have hdim_Cpos : Module.finrank ℂ Cpos ≤ Spos.card := by
      have hle_span : Cpos ≤ Submodule.span ℂ ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (Spos : Set (Fin d))) := by
        intro c hc
        have hdecomp : c = ∑ j ∈ Spos, c j • Pi.single j (1 : ℂ) := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
            mul_one, mul_zero]
          by_cases hi : i ∈ Spos
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact absurd hi h
          · rw [hc i hi, Finset.sum_eq_zero]
            intro j hj
            have hji : i ≠ j := fun h => hi (h ▸ hj)
            simp [hji]
        rw [hdecomp]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      calc Module.finrank ℂ Cpos
          ≤ Module.finrank ℂ (Submodule.span ℂ ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (Spos : Set (Fin d)))) :=
            Submodule.finrank_mono hle_span
        _ ≤ ((fun j : Fin d => Pi.single j (1 : ℂ)) '' (Spos : Set (Fin d))).toFinset.card :=
            finrank_span_le_card (R := ℂ) _
        _ ≤ Spos.card := by
            rw [Set.toFinset_image]
            have hS : (Spos : Set (Fin d)).toFinset = Spos := by ext x; simp
            rw [hS]
            exact Finset.card_image_le
    have hW_ge : d - r ≤ Module.finrank ℂ Wneg := by
      have hpos_le : Spos.card ≤ r := hle
      omega
    have hVW := Submodule.finrank_sup_add_finrank_inf_eq V Wneg
    have hsup_le : Module.finrank ℂ ↥(V ⊔ Wneg) ≤ d := by
      calc Module.finrank ℂ ↥(V ⊔ Wneg) ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
        _ = d := Module.finrank_fin_fun ℂ
    have hinf_pos : 0 < Module.finrank ℂ ↥(V ⊓ Wneg) := by omega
    have hne_bot : (V ⊓ Wneg : Submodule ℂ (Fin d → ℂ)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, ⟨hvV, hvW⟩, hv0⟩
    refine ⟨v, hvV, hv0, ?_⟩
    rw [hermitian_rayleigh_spectral hH v]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : 0 < hH.eigenvalues j
    · have hjS : j ∈ Spos := by simp [Spos, hj]
      have hcj : (Uᴴ.mulVec v) j = 0 := hvW j hjS
      change hH.eigenvalues j * ‖(Uᴴ.mulVec v) j‖ ^ 2 ≤ 0
      simp [hcj]
    · push Not at hj
      exact mul_nonpos_of_nonpos_of_nonneg hj (sq_nonneg _)
  · intro hall
    by_contra hgt
    push Not at hgt
    let Spos : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 0 < hH.eigenvalues j)
    have hcard_ge : r + 1 ≤ Spos.card := hgt
    rcases Finset.exists_subset_card_eq hcard_ge with ⟨T, hTS, hTcard⟩
    let C_T : Submodule ℂ (Fin d → ℂ) :=
      { carrier := { c | ∀ j ∉ T, c j = 0 }
        add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun j _ => rfl
        smul_mem' := fun a _ ha j hj => by simp [ha j hj] }
    let V : Submodule ℂ (Fin d → ℂ) := C_T.comap e.toLinearMap
    -- C_T has dimension T.card = r + 1 via basis {Pi.single j 1 : j ∈ T}
    have hdim_CT : Module.finrank ℂ C_T = r + 1 := by
      let b_fun : T → C_T := fun j => ⟨Pi.single j.1 (1 : ℂ), fun k hk => by
        have hkj : k ≠ j.1 := fun h => hk (h ▸ j.2)
        simp [hkj]⟩
      have hli : LinearIndependent ℂ b_fun := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have hval := congr_arg (fun x : C_T => x.1 j.1) hg
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, b_fun, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Submodule.coe_zero, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single j] at hval
        · simpa using hval
        · intro k _ hkj
          have : j.1 ≠ k.1 := fun h => hkj (Subtype.ext h.symm)
          simp [this]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b_fun) := by
        intro c _
        have hdecomp : c = ∑ j : T, (c.1 j.1) • b_fun j := by
          apply Subtype.ext
          ext i
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, b_fun, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hi : i ∈ T
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro k _ hki
              have : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [c.2 i hi, Finset.sum_eq_zero]
            intro k _
            have : i ≠ k.1 := fun h => hi (h ▸ k.2)
            simp [this]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hbasis := Module.Basis.mk hli hsp
      rw [Module.finrank_eq_card_basis hbasis, Fintype.card_coe, hTcard]
    have hdimV : Module.finrank ℂ V = r + 1 := by
      have hmap : V.map e.toLinearMap = C_T := by
        ext c; constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hc
          refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
          intro j hj
          change (Uᴴ.mulVec (U.mulVec c)) j = 0
          rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
          exact hc j hj
      have h1 : Module.finrank ℂ V = Module.finrank ℂ C_T := by
        rw [← hmap]; exact (e.submoduleMap V).finrank_eq
      rw [h1, hdim_CT]
    rcases hall V hdimV with ⟨v, hvV, hv0, hray⟩
    rw [hermitian_rayleigh_spectral hH v] at hray
    have hc_ne : Uᴴ.mulVec v ≠ 0 := by
      intro h0
      have : v = 0 := by
        calc v = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v := by simp
          _ = (U * Uᴴ).mulVec v := by rw [hU_mul]
          _ = U.mulVec (Uᴴ.mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv0 this
    have hex : ∃ j : Fin d, (Uᴴ.mulVec v) j ≠ 0 := Function.ne_iff.mp hc_ne
    rcases hex with ⟨j0, hj0⟩
    have hj0T : j0 ∈ T := by
      by_contra hnot
      exact hj0 (hvV j0 hnot)
    have hj0pos : 0 < hH.eigenvalues j0 := (Finset.mem_filter.mp (hTS hj0T)).2
    have hterm_pos : 0 < hH.eigenvalues j0 * ‖(Uᴴ.mulVec v) j0‖ ^ 2 :=
      mul_pos hj0pos (sq_pos_of_pos (norm_pos_iff.mpr hj0))
    have hsum_pos : 0 < ∑ j : Fin d, hH.eigenvalues j * ‖(Uᴴ.mulVec v) j‖ ^ 2 := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨j0, Finset.mem_univ j0, hterm_pos⟩
      by_cases hj : j ∈ T
      · exact mul_nonneg (Finset.mem_filter.mp (hTS hj)).2.le (sq_nonneg _)
      · have hcj : (Uᴴ.mulVec v) j = 0 := hvV j hj
        simp [hcj]
    change ∑ j : Fin d, hH.eigenvalues j * ‖(Uᴴ.mulVec v) j‖ ^ 2 ≤ 0 at hray
    linarith

/-- **Claim c002a (Carmeli–Heinosaari–Schultz–Toigo spectral characterization of rank-`r`
strict completeness, Sec. II p. 3)**:
A real-linear measurement map `M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] F` is (failure-set-free)
rank-`r` strictly complete iff EVERY nonzero Hermitian matrix `Δ ∈ ker M` has both at least
`r + 1` strictly positive eigenvalues and at least `r + 1` strictly negative eigenvalues:
`min(n_-(Δ), n_+(Δ)) ≥ r + 1`. -/
theorem carmeli_strict_rank_complete_iff {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] F) (r : ℕ) :
    StrictRankRComplete M r ↔
      ∀ (Δ : Matrix (Fin d) (Fin d) ℂ) (hH : Δ.IsHermitian),
        Δ ≠ 0 → M Δ = 0 → r + 1 ≤ negEigCount hH ∧ r + 1 ≤ posEigCount hH := by
  constructor
  · intro hstrict Δ hH hΔ0 hM0
    let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let lamP : Fin d → ℝ := fun j => max (hH.eigenvalues j) 0
    let lamN : Fin d → ℝ := fun j => max (-hH.eigenvalues j) 0
    let ΔP : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal (fun j => (lamP j : ℂ)) * Uᴴ
    let ΔN : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal (fun j => (lamN j : ℂ)) * Uᴴ
    have hP_psd : ΔP.PosSemidef := unitary_conj_diag_posSemidef U lamP (fun j => le_max_right _ _)
    have hN_psd : ΔN.PosSemidef := unitary_conj_diag_posSemidef U lamN (fun j => le_max_right _ _)
    have hsplit : Δ = ΔP - ΔN := by
      have hspec : Δ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hH.spectral_theorem
      have hdiag : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) =
          Matrix.diagonal (fun j => (lamP j : ℂ)) - Matrix.diagonal (fun j => (lamN j : ℂ)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs with hij
        · subst hij
          rw [← Complex.ofReal_sub]
          congr 1
          dsimp [lamP, lamN]
          rcases le_total (hH.eigenvalues i) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · simp
      rw [hspec, hdiag, Matrix.mul_sub, Matrix.sub_mul]
    have hMeq : M ΔP = M ΔN := by
      have : M (ΔP - ΔN) = 0 := by rwa [← hsplit]
      rw [map_sub, sub_eq_zero] at this
      exact this
    have hne : ΔP ≠ ΔN := fun h => hΔ0 (by rw [hsplit, h, sub_self])
    have hrankP : ΔP.rank ≤ posEigCount hH := by
      have h1 : ΔP.rank ≤ (Matrix.diagonal (fun j => (lamP j : ℂ))).rank :=
        le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      have h2 := rank_diagonal_le_card_ne_zero (fun j => (lamP j : ℂ))
      have hsub : Finset.univ.filter (fun j : Fin d => (lamP j : ℂ) ≠ 0) ⊆
          Finset.univ.filter (fun j : Fin d => 0 < hH.eigenvalues j) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hle
        push Not at hle
        have : lamP j = 0 := max_eq_right hle
        exact hj.2 (by simp [this])
      exact le_trans (le_trans h1 h2) (Finset.card_le_card hsub)
    have hrankN : ΔN.rank ≤ negEigCount hH := by
      have h1 : ΔN.rank ≤ (Matrix.diagonal (fun j => (lamN j : ℂ))).rank :=
        le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      have h2 := rank_diagonal_le_card_ne_zero (fun j => (lamN j : ℂ))
      have hsub : Finset.univ.filter (fun j : Fin d => (lamN j : ℂ) ≠ 0) ⊆
          Finset.univ.filter (fun j : Fin d => hH.eigenvalues j < 0) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hge
        push Not at hge
        have : lamN j = 0 := max_eq_right (by linarith)
        exact hj.2 (by simp [this])
      exact le_trans (le_trans h1 h2) (Finset.card_le_card hsub)
    constructor
    · by_contra hlt
      push Not at hlt
      exact hne (hstrict ΔN ΔP hN_psd (le_trans hrankN (Nat.le_of_lt_succ hlt)) hP_psd hMeq.symm).symm
    · by_contra hlt
      push Not at hlt
      exact hne (hstrict ΔP ΔN hP_psd (le_trans hrankP (Nat.le_of_lt_succ hlt)) hN_psd hMeq)
  · intro hspec X₁ X₂ hX1 hrank1 hX2 hMeq
    by_contra hne
    let Δ := X₁ - X₂
    have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hne
    have hH : Δ.IsHermitian := hX1.isHermitian.sub hX2.isHermitian
    have hM0 : M Δ = 0 := by simp [Δ, map_sub, hMeq]
    have ⟨_, hpos⟩ := hspec Δ hH hΔ0 hM0
    -- Every nonzero v in ker(X₁) satisfies Re ⟨v, Δ v⟩ = -Re ⟨v, X₂ v⟩ ≤ 0
    -- Wait: if posEigCount hH ≥ r + 1, by posEigCount_le_iff_subspace there is an (r+1)-dim V
    -- where Re ⟨v, Δ v⟩ > 0 for all nonzero v ∈ V, hence V ∩ ker(X₁) = {0}, contradicting rank X₁ ≤ r!
    have hnot_le : ¬ posEigCount hH ≤ r := by omega
    rw [posEigCount_le_iff_subspace hH r] at hnot_le
    push Not at hnot_le
    rcases hnot_le with ⟨V, hdimV, hVpos⟩
    have hdisj : V ⊓ LinearMap.ker X₁.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvV, hvKer⟩
      by_contra hv0
      have hpos_v : 0 < (star v ⬝ᵥ Δ.mulVec v).re := hVpos v hvV hv0
      have hX1v : X₁.mulVec v = 0 := by simpa [LinearMap.mem_ker] using hvKer
      have hΔv : Δ.mulVec v = -X₂.mulVec v := by
        simp [Δ, Matrix.sub_mulVec, hX1v]
      have hX2_nn : 0 ≤ (star v ⬝ᵥ X₂.mulVec v).re :=
        (Complex.le_def.mp (hX2.dotProduct_mulVec_nonneg v)).1
      rw [hΔv, dotProduct_neg, Complex.neg_re] at hpos_v
      linarith
    have hker_plus_rank := LinearMap.finrank_range_add_finrank_ker X₁.mulVecLin
    rw [Module.finrank_fin_fun] at hker_plus_rank
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker X₁.mulVecLin)
    rw [hdisj, finrank_bot, add_zero] at hsup
    have hsup_le : Module.finrank ℂ ↥(V ⊔ LinearMap.ker X₁.mulVecLin) ≤ d := by
      calc Module.finrank ℂ ↥(V ⊔ LinearMap.ker X₁.mulVecLin)
          ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
        _ = d := Module.finrank_fin_fun ℂ
    have hrank_eq : X₁.rank = Module.finrank ℂ (LinearMap.range X₁.mulVecLin) := rfl
    omega

/-- Helper: the cone of Hermitian matrices with at most `r` positive eigenvalues is closed. -/
private lemma isClosed_posEigCount_le {d : ℕ} (r : ℕ) :
    IsClosed { Δ : Matrix (Fin d) (Fin d) ℂ |
      ∃ hH : Δ.IsHermitian, posEigCount hH ≤ r } := by
  let S : Set (Matrix (Fin d) (Fin d) ℂ) :=
    { Δ | Δ.IsHermitian ∧ ∀ V : Submodule ℂ (Fin d → ℂ), Module.finrank ℂ V = r + 1 →
      ∃ v ∈ V, v ≠ 0 ∧ (star v ⬝ᵥ Δ.mulVec v).re ≤ 0 }
  have hEq : { Δ : Matrix (Fin d) (Fin d) ℂ | ∃ hH : Δ.IsHermitian, posEigCount hH ≤ r } = S := by
    ext Δ
    constructor
    · rintro ⟨hH, hle⟩
      exact ⟨hH, (posEigCount_le_iff_subspace hH r).mp hle⟩
    · rintro ⟨hH, hall⟩
      exact ⟨hH, (posEigCount_le_iff_subspace hH r).mpr hall⟩
  rw [hEq]
  have hHerm_closed : IsClosed { Δ : Matrix (Fin d) (Fin d) ℂ | Δ.IsHermitian } := by
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => Aᴴ) := by
      have hstar_eq : (fun A : Matrix (Fin d) (Fin d) ℂ => Aᴴ) = star :=
        funext fun A => (Matrix.star_eq_conjTranspose A).symm
      rw [hstar_eq]
      exact continuous_star
    exact isClosed_eq hcont continuous_id
  have hentry : ∀ i j : Fin d, Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => A i j) := by
    intro i j
    let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.continuous_of_finiteDimensional
  have hray_cont : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) =>
      (star p.2 ⬝ᵥ p.1.mulVec p.2).re) := by
    have h1 : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) =>
        ∑ i : Fin d, star (p.2 i) * ∑ j : Fin d, p.1 i j * p.2 j) := by
      refine continuous_finsetSum _ fun i _ => ?_
      refine (continuous_star.comp ((continuous_apply i).comp continuous_snd)).mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((hentry i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
    exact Complex.continuous_re.comp h1
  have hS_eq : S = { Δ : Matrix (Fin d) (Fin d) ℂ | Δ.IsHermitian } ∩
      ⋂ V : { V : Submodule ℂ (Fin d → ℂ) // Module.finrank ℂ V = r + 1 },
        { Δ : Matrix (Fin d) (Fin d) ℂ |
          ∃ w ∈ (V.1 : Set (Fin d → ℂ)) ∩ Metric.sphere 0 1,
            (star w ⬝ᵥ Δ.mulVec w).re ≤ 0 } := by
    ext Δ
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    refine and_congr_right fun _ => forall₂_congr fun V _ => ⟨?_, ?_⟩
    · rintro ⟨v, hvV, hv0, hray⟩
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : Fin d → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hwV : w ∈ V := V.smul_mem _ hvV
      have hwnorm : ‖w‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
          inv_mul_cancel₀ hnv.ne']
      have hwray : (star w ⬝ᵥ Δ.mulVec w).re ≤ 0 := by
        have h1 : star w ⬝ᵥ Δ.mulVec w =
            (((‖v‖⁻¹ ^ 2 : ℝ) : ℂ)) * (star v ⬝ᵥ Δ.mulVec v) := by
          simp only [w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            star_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hray
      exact ⟨w, ⟨hwV, by simpa [Metric.mem_sphere] using hwnorm⟩, hwray⟩
    · rintro ⟨w, ⟨hwV, hwS⟩, hwray⟩
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hwS
        norm_num at hwS
      exact ⟨w, hwV, hw0, hwray⟩
  rw [hS_eq]
  refine hHerm_closed.inter (isClosed_iInter fun V => ?_)
  let K_V : Set (Fin d → ℂ) := (V.1 : Set (Fin d → ℂ)) ∩ Metric.sphere 0 1
  have hK_compact : IsCompact K_V :=
    (isCompact_sphere (0 : Fin d → ℂ) 1).inter_left V.1.closed_of_finiteDimensional
  have : CompactSpace K_V := isCompact_iff_compactSpace.mp hK_compact
  have hF_closed : IsClosed { p : Matrix (Fin d) (Fin d) ℂ × K_V |
      (star p.2.1 ⬝ᵥ p.1.mulVec p.2.1).re ≤ 0 } :=
    isClosed_le (hray_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hproj : Prod.fst '' { p : Matrix (Fin d) (Fin d) ℂ × K_V |
      (star p.2.1 ⬝ᵥ p.1.mulVec p.2.1).re ≤ 0 } =
      { Δ : Matrix (Fin d) (Fin d) ℂ | ∃ w ∈ K_V, (star w ⬝ᵥ Δ.mulVec w).re ≤ 0 } := by
    ext Δ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨_, w, hw, hle, rfl⟩; exact ⟨w, hw, hle⟩
    · rintro ⟨w, hw, hle⟩; exact ⟨Δ, w, hw, hle, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace _ hF_closed

/-- **Claim c002b (Corollary 1 all-convex noiseless uniqueness, and repaired Lemma 3 &
Corollary 2 uniform inverse stability constant `C_E` depending ONLY on the POVM when the
failure set is empty; Sec. III Eqs. (3)–(7) & Appendix A)**:
1. Corollary 1 (Eq. (3)): for ANY objective `C : Matrix I I ℂ → ℝ` (not just least-squares),
   if `M` strictly identifies `truth` among PSD matrices, every PSD feasible point with
   `M fit = M truth` equals `truth`.
2. Repaired Lemma 3 & Corollary 2 (empty failure set): for ANY real-linear measurement map
   `M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] F` into a finite-dimensional real normed space `F`
   that is (failure-set-free) rank-`r` strictly complete (`StrictRankRComplete M r`), there
   exists a uniform constant `C_E > 0` depending **only on `M` and `r`** such that:
   - For all PSD `ρ₀` (`rank ρ₀ ≤ r`), PSD `X`, and noisy data `f`,
     `‖M ρ₀ - f‖ ≤ ε → ‖M X - f‖ ≤ ε → ‖X - ρ₀‖ ≤ C_E * ε`;
   - Consequently, for EVERY solution `X̂ ≥ 0` of BOTH Eq. (6) (`‖M X̂ - f‖ ≤ ε`) AND
     Eq. (7) (`X̂ = arg min_{X ≥ 0} ‖M X - f‖`), when `‖M σ - f‖ ≤ ε` and `‖M ρ₀ - f‖ ≤ ε`,
     `‖X̂ - ρ₀‖ ≤ C_E * ε` AND `‖X̂ - σ‖ ≤ 2 * C_E * ε`. -/
theorem corollary1_and_repaired_corollary2_uniform_stability :
    (∀ {J F : Type*} (M : Matrix J J ℂ → F) (C : Matrix J J ℂ → ℝ)
      {truth fit : Matrix J J ℂ}, fit.PosSemidef →
      (∀ X : Matrix J J ℂ, X.PosSemidef → M X = M truth → X = truth) →
      M fit = M truth →
      fit = truth ∧ C fit = C truth) ∧
    (∀ {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] F) (r : ℕ),
      StrictRankRComplete M r →
      ∃ C_E : ℝ, 0 < C_E ∧
        (∀ (ρ₀ X : Matrix (Fin d) (Fin d) ℂ) (f : F) (ε : ℝ),
          ρ₀.PosSemidef → ρ₀.rank ≤ r → X.PosSemidef →
          ‖M ρ₀ - f‖ ≤ ε → ‖M X - f‖ ≤ ε → ‖X - ρ₀‖ ≤ C_E * ε) ∧
        (∀ (ρ₀ σ Xhat : Matrix (Fin d) (Fin d) ℂ) (f : F) (ε : ℝ),
          ρ₀.PosSemidef → ρ₀.rank ≤ r → σ.PosSemidef → Xhat.PosSemidef →
          ‖M ρ₀ - f‖ ≤ ε → ‖M σ - f‖ ≤ ε →
          (‖M Xhat - f‖ ≤ ε ∨ ∀ X : Matrix (Fin d) (Fin d) ℂ, X.PosSemidef →
            ‖M Xhat - f‖ ≤ ‖M X - f‖) →
          ‖Xhat - ρ₀‖ ≤ C_E * ε ∧ ‖Xhat - σ‖ ≤ 2 * C_E * ε)) := by
  constructor
  · intro J F M C truth fit hfit_psd hstrict hfeas
    have heq := hstrict fit hfit_psd hfeas
    exact ⟨heq, by rw [heq]⟩
  · intro d F _ _ M r hstrict
    let K : Set (Matrix (Fin d) (Fin d) ℂ) :=
      { Δ | ∃ hH : Δ.IsHermitian, posEigCount hH ≤ r } ∩ Metric.sphere 0 1
    have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : Matrix (Fin d) (Fin d) ℂ) 1).inter_left (isClosed_posEigCount_le r)
    have hM_cont : Continuous M := M.continuous_of_finiteDimensional
    have hnormM_cont : Continuous (fun Δ : Matrix (Fin d) (Fin d) ℂ => ‖M Δ‖) :=
      continuous_norm.comp hM_cont
    have hspec := (carmeli_strict_rank_complete_iff M r).mp hstrict
    have hpos_on_K : ∀ Δ ∈ K, 0 < ‖M Δ‖ := by
      rintro Δ ⟨⟨hH, hle⟩, hS⟩
      have hΔ0 : Δ ≠ 0 := by
        intro h0
        rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hS
        norm_num at hS
      have hMne : M Δ ≠ 0 := by
        intro hM0
        have ⟨_, hpos⟩ := hspec Δ hH hΔ0 hM0
        omega
      exact norm_pos_iff.mpr hMne
    -- Obtain positive lower bound c > 0 on K (or c = 1 if K is empty)
    have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ Δ ∈ K, c ≤ ‖M Δ‖ := by
      by_cases hKne : K.Nonempty
      · rcases hK_compact.exists_isMinOn hKne hnormM_cont.continuousOn with ⟨Δ₀, hΔ₀K, hmin⟩
        exact ⟨‖M Δ₀‖, hpos_on_K Δ₀ hΔ₀K, fun Δ hΔ => hmin hΔ⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, zero_lt_one, fun Δ hΔ => by simp [hKne] at hΔ⟩
    rcases hc_ex with ⟨c, hc_pos, hc_le⟩
    have hlip : ∀ (ρ₀ X : Matrix (Fin d) (Fin d) ℂ),
        ρ₀.PosSemidef → ρ₀.rank ≤ r → X.PosSemidef →
        c * ‖X - ρ₀‖ ≤ ‖M (X - ρ₀)‖ := by
      intro ρ₀ X hρ₀ hrank hX
      by_cases hEq : X = ρ₀
      · simp [hEq]
      · let Δ := ρ₀ - X
        have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
        have hH : Δ.IsHermitian := hρ₀.isHermitian.sub hX.isHermitian
        have hn_pos : posEigCount hH ≤ r := by
          -- Every (r + 1)-dim V meets ker(ρ₀), where Re ⟨v, (ρ₀ - X) v⟩ = -Re ⟨v, X v⟩ ≤ 0
          rw [posEigCount_le_iff_subspace hH r]
          intro V hdimV
          have hker_plus_rank := LinearMap.finrank_range_add_finrank_ker ρ₀.mulVecLin
          rw [Module.finrank_fin_fun] at hker_plus_rank
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker ρ₀.mulVecLin)
          have hsup_le : Module.finrank ℂ ↥(V ⊔ LinearMap.ker ρ₀.mulVecLin) ≤ d := by
            calc Module.finrank ℂ ↥(V ⊔ LinearMap.ker ρ₀.mulVecLin)
                ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
              _ = d := Module.finrank_fin_fun ℂ
          have hrank_eq : ρ₀.rank = Module.finrank ℂ (LinearMap.range ρ₀.mulVecLin) := rfl
          have hinf_pos : 0 < Module.finrank ℂ ↥(V ⊓ LinearMap.ker ρ₀.mulVecLin) := by omega
          have hne_bot : (V ⊓ LinearMap.ker ρ₀.mulVecLin : Submodule ℂ (Fin d → ℂ)) ≠ ⊥ := by
            intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
          rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, ⟨hvV, hvKer⟩, hv0⟩
          refine ⟨v, hvV, hv0, ?_⟩
          have hρv : ρ₀.mulVec v = 0 := by simpa [LinearMap.mem_ker] using hvKer
          have hΔv : Δ.mulVec v = -X.mulVec v := by simp [Δ, Matrix.sub_mulVec, hρv]
          have hX_nn : 0 ≤ (star v ⬝ᵥ X.mulVec v).re :=
            (Complex.le_def.mp (hX.dotProduct_mulVec_nonneg v)).1
          rw [hΔv, dotProduct_neg, Complex.neg_re]
          linarith
        have hnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
        let Δ₁ : Matrix (Fin d) (Fin d) ℂ := (‖Δ‖⁻¹ : ℝ) • Δ
        have hH₁ : Δ₁.IsHermitian := by
          unfold Matrix.IsHermitian
          change ((‖Δ‖⁻¹ : ℝ) • Δ)ᴴ = (‖Δ‖⁻¹ : ℝ) • Δ
          rw [Matrix.conjTranspose_smul, star_trivial, hH]
        have hpos₁ : posEigCount hH₁ ≤ r := by
          rw [posEigCount_le_iff_subspace hH₁ r]
          intro V hdimV
          rcases (posEigCount_le_iff_subspace hH r).mp hn_pos V hdimV with ⟨v, hvV, hv0, hray⟩
          refine ⟨v, hvV, hv0, ?_⟩
          have h1 : Δ₁.mulVec v = (‖Δ‖⁻¹ : ℝ) • Δ.mulVec v := Matrix.smul_mulVec _ _ _
          rw [h1, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) hray
        have hΔ₁_K : Δ₁ ∈ K := by
          refine ⟨⟨hH₁, hpos₁⟩, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hbound := hc_le Δ₁ hΔ₁_K
        have hMΔ₁ : ‖M Δ₁‖ = ‖Δ‖⁻¹ * ‖M Δ‖ := by
          rw [show M Δ₁ = (‖Δ‖⁻¹ : ℝ) • M Δ from M.map_smul _ _, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
        rw [hMΔ₁] at hbound
        have h1 : c * ‖Δ‖ ≤ ‖M Δ‖ := by
          have := mul_le_mul_of_nonneg_right hbound hnorm_pos.le
          rwa [mul_comm (‖Δ‖⁻¹ * ‖M Δ‖) ‖Δ‖, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
        have hneg : X - ρ₀ = -Δ := by simp [Δ]
        rw [hneg, norm_neg, map_neg, norm_neg]
        exact h1
    refine ⟨2 / c, by positivity, ?_, ?_⟩
    · intro ρ₀ X f ε hρ₀ hrank hX hρf hXf
      have h2e : ‖M (X - ρ₀)‖ ≤ 2 * ε := by
        rw [map_sub]
        exact feasible_measurements_close M hρf hXf
      have h1 := hlip ρ₀ X hρ₀ hrank hX
      have hle : c * ‖X - ρ₀‖ ≤ 2 * ε := le_trans h1 h2e
      have hdiv : ‖X - ρ₀‖ ≤ (2 * ε) / c := (le_div_iff₀' hc_pos).mpr hle
      linarith [show (2 * ε) / c = (2 / c) * ε by ring]
    · intro ρ₀ σ Xhat f ε hρ₀ hrank hσ hXhat hρf hσf hopt
      have hXhat_f : ‖M Xhat - f‖ ≤ ε := by
        rcases hopt with h6 | h7
        · exact h6
        · exact le_trans (h7 ρ₀ hρ₀) hρf
      have hXhat_ρ : ‖Xhat - ρ₀‖ ≤ (2 / c) * ε := by
        have h2e : ‖M (Xhat - ρ₀)‖ ≤ 2 * ε := by
          rw [map_sub]; exact feasible_measurements_close M hρf hXhat_f
        have hle : c * ‖Xhat - ρ₀‖ ≤ 2 * ε := le_trans (hlip ρ₀ Xhat hρ₀ hrank hXhat) h2e
        have hdiv : ‖Xhat - ρ₀‖ ≤ (2 * ε) / c := (le_div_iff₀' hc_pos).mpr hle
        linarith [show (2 * ε) / c = (2 / c) * ε by ring]
      have hσ_ρ : ‖σ - ρ₀‖ ≤ (2 / c) * ε := by
        have h2e : ‖M (σ - ρ₀)‖ ≤ 2 * ε := by
          rw [map_sub]; exact feasible_measurements_close M hρf hσf
        have hle : c * ‖σ - ρ₀‖ ≤ 2 * ε := le_trans (hlip ρ₀ σ hρ₀ hrank hσ) h2e
        have hdiv : ‖σ - ρ₀‖ ≤ (2 * ε) / c := (le_div_iff₀' hc_pos).mpr hle
        linarith [show (2 * ε) / c = (2 / c) * ε by ring]
      refine ⟨hXhat_ρ, ?_⟩
      have htri : ‖Xhat - σ‖ ≤ ‖Xhat - ρ₀‖ + ‖σ - ρ₀‖ := by
        calc ‖Xhat - σ‖ = ‖(Xhat - ρ₀) - (σ - ρ₀)‖ := by abel_nf
          _ ≤ ‖Xhat - ρ₀‖ + ‖σ - ρ₀‖ := norm_sub_le _ _
      linarith

/-! ## Visually Verified Erratum Counterexample (`e001`) -/

/-- `3 × 3` PSI-complete measurement map `M_PSI` (Flammia et al. / Baldwin–Deutsch–Kalev [14],
cited on p. 3), recording the first row/column `(ρ_{00}, ρ_{01}, ρ_{10}, ρ_{02}, ρ_{20})`
and `Tr(ρ)`. -/
def psiMeasure3 (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 6 → ℂ :=
  ![A 0 0, A 0 1, A 1 0, A 0 2, A 2 0, A 0 0 + A 1 1 + A 2 2]

/-- **Erratum e001 (PDF p. 3 Def. 2, p. 4 Corollary 2, and p. 6 Appendix A Lemma 3)**:
Definition 2 defines a rank-`r` strictly-complete POVM *allowing a nonempty measure-zero
failure set* (such as the PSI-complete / `4r + 1` bases POVMs highlighted on p. 3), yet
Corollary 2 (p. 4) and Lemma 3 (p. 6) assert without an empty-failure-set hypothesis that
there exists a uniform constant `C_E` depending **only on the POVM** such that
`‖X - ρ₀‖ ≤ C_E ε` whenever `‖M[X] - f‖ ≤ ε` and `‖M[ρ₀] - f‖ ≤ ε`.
On the `3 × 3` PSI-complete measurement `psiMeasure3` (which uniquely determines every pure
state outside `{ρ : ρ_{00} = 0}`):
1. On the failure-set pure state `ρ₀ = |1⟩⟨1|`, `X = |2⟩⟨2|` satisfies `psiMeasure3 X = psiMeasure3 ρ₀`
   (`ε = 0`) yet `‖X - ρ₀‖ = 1 > 0`.
2. Even **strictly outside** the failure set, for every `δ ∈ (0, 1/2)` the pure state
   `ρ₀(δ) = |ψ_δ⟩⟨ψ_δ|` (`|ψ_δ⟩ = (√δ, √(1 - δ), 0)`, `ρ₀(δ)_{00} = δ > 0`) and PSD state
   `X(δ) = diag(δ, 0, 1 - δ)` satisfy `‖psiMeasure3 X(δ) - psiMeasure3 ρ₀(δ)‖ = √(δ (1 - δ))`
   while `‖X(δ) - ρ₀(δ)‖ ≥ 1 - δ`; hence for EVERY putative uniform constant `C > 0`, choosing
   `δ` sufficiently small yields `‖X(δ) - ρ₀(δ)‖ > C · ‖psiMeasure3 X(δ) - psiMeasure3 ρ₀(δ)‖`. -/
theorem erratum_e001_cor2_lemma3_failure_set_unbounded_constant :
    (∀ (ψ : Fin 3 → ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ),
      ψ 0 ≠ 0 → X.PosSemidef →
      psiMeasure3 X = psiMeasure3 (Matrix.vecMulVec ψ (star ψ)) →
      X = Matrix.vecMulVec ψ (star ψ)) ∧
    (∃ ρ₀ X : Matrix (Fin 3) (Fin 3) ℂ,
      ρ₀.PosSemidef ∧ X.PosSemidef ∧
      psiMeasure3 X = psiMeasure3 ρ₀ ∧ X ≠ ρ₀) ∧
    (∀ C : ℝ, 0 < C →
      ∃ ρ₀ X : Matrix (Fin 3) (Fin 3) ℂ,
        ρ₀.PosSemidef ∧ X.PosSemidef ∧ ρ₀ 0 0 ≠ 0 ∧
        C * ‖psiMeasure3 X - psiMeasure3 ρ₀‖ < ‖X - ρ₀‖) := by
  refine ⟨?_, ?_, ?_⟩
  · -- PSI-complete strict completeness outside {ρ : ρ₀₀ = 0}
    intro ψ X hψ0 hX hEq
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ψ (star ψ)
    have h00 : X 0 0 = ψ 0 * star (ψ 0) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 0
    have h01 : X 0 1 = ψ 0 * star (ψ 1) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 1
    have h10 : X 1 0 = ψ 1 * star (ψ 0) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 2
    have h02 : X 0 2 = ψ 0 * star (ψ 2) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 3
    have h20 : X 2 0 = ψ 2 * star (ψ 0) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 4
    have htr : X 0 0 + X 1 1 + X 2 2 =
        ψ 0 * star (ψ 0) + ψ 1 * star (ψ 1) + ψ 2 * star (ψ 2) := by
      simpa [psiMeasure3, ρ, Matrix.vecMulVec_apply] using congr_fun hEq 5
    have hdiag_ge : ∀ k : Fin 3, (ρ k k).re ≤ (X k k).re := by
      intro k
      fin_cases k
      · change (ρ 0 0).re ≤ (X 0 0).re
        simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, h00, le_rfl]
      · change (ρ 1 1).re ≤ (X 1 1).re
        let w : Fin 3 → ℂ := ![-(star (ψ 1)), star (ψ 0), 0]
        have hnn : 0 ≤ (star w ⬝ᵥ X.mulVec w).re :=
          (Complex.le_def.mp (hX.dotProduct_mulVec_nonneg w)).1
        have hcalc : star w ⬝ᵥ X.mulVec w =
            (star (ψ 0) * ψ 0) * (X 1 1 - ψ 1 * star (ψ 1)) := by
          simp only [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            Pi.star_apply, star_neg, star_zero, star_star, zero_mul, mul_zero, add_zero,
            h00, h01, h10]
          ring
        rw [hcalc] at hnn
        have hnorm_pos : 0 < ‖ψ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
        have h00_real : star (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h00_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re] at hnn
        have : 0 ≤ (X 1 1).re - (ψ 1 * star (ψ 1)).re :=
          nonneg_of_mul_nonneg_right hnn hnorm_pos
        simpa only [ρ, Matrix.vecMulVec_apply, Pi.star_apply] using (sub_nonneg.mp this)
      · change (ρ 2 2).re ≤ (X 2 2).re
        let w : Fin 3 → ℂ := ![-(star (ψ 2)), 0, star (ψ 0)]
        have hnn : 0 ≤ (star w ⬝ᵥ X.mulVec w).re :=
          (Complex.le_def.mp (hX.dotProduct_mulVec_nonneg w)).1
        have hcalc : star w ⬝ᵥ X.mulVec w =
            (star (ψ 0) * ψ 0) * (X 2 2 - ψ 2 * star (ψ 2)) := by
          simp only [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            Pi.star_apply, star_neg, star_zero, star_star, zero_mul, mul_zero, add_zero,
            h00, h02, h20]
          ring
        rw [hcalc] at hnn
        have hnorm_pos : 0 < ‖ψ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
        have h00_real : star (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h00_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re] at hnn
        have : 0 ≤ (X 2 2).re - (ψ 2 * star (ψ 2)).re :=
          nonneg_of_mul_nonneg_right hnn hnorm_pos
        simpa only [ρ, Matrix.vecMulVec_apply, Pi.star_apply] using (sub_nonneg.mp this)
    have htr_re := congr_arg Complex.re htr
    simp only [Complex.add_re] at htr_re
    have h11_re : (X 1 1).re = (ψ 1 * star (ψ 1)).re := by
      have h1 : (ψ 1 * star (ψ 1)).re ≤ (X 1 1).re := by
        simpa [ρ, Matrix.vecMulVec_apply] using hdiag_ge 1
      have h2 : (ψ 2 * star (ψ 2)).re ≤ (X 2 2).re := by
        simpa [ρ, Matrix.vecMulVec_apply] using hdiag_ge 2
      have h0 : (X 0 0).re = (ψ 0 * star (ψ 0)).re := by rw [h00]
      linarith
    have h22_re : (X 2 2).re = (ψ 2 * star (ψ 2)).re := by
      have h1 : (ψ 1 * star (ψ 1)).re ≤ (X 1 1).re := by
        simpa [ρ, Matrix.vecMulVec_apply] using hdiag_ge 1
      have h2 : (ψ 2 * star (ψ 2)).re ≤ (X 2 2).re := by
        simpa [ρ, Matrix.vecMulVec_apply] using hdiag_ge 2
      have h0 : (X 0 0).re = (ψ 0 * star (ψ 0)).re := by rw [h00]
      linarith
    have hdiag_im : ∀ k : Fin 3, (X k k).im = 0 := fun k => by
      have hH := congr_fun (congr_fun hX.isHermitian k) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      exact Complex.conj_eq_iff_im.mp hH
    have hψ_im : ∀ k : Fin 3, (ψ k * star (ψ k)).im = 0 := fun k => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    have h11 : X 1 1 = ψ 1 * star (ψ 1) :=
      Complex.ext h11_re (by rw [hdiag_im 1, hψ_im 1])
    have h22 : X 2 2 = ψ 2 * star (ψ 2) :=
      Complex.ext h22_re (by rw [hdiag_im 2, hψ_im 2])
    -- Now the 2×2 Schur complement V = X_{12} - ρ_{12} has zero diagonal and is PSD, hence V = 0!
    have h12 : X 1 2 = ψ 1 * star (ψ 2) := by
      let z : ℂ := X 1 2 - ψ 1 * star (ψ 2)
      have h21 : X 2 1 - ψ 2 * star (ψ 1) = star z := by
        have hH := congr_fun (congr_fun hX.isHermitian 2) 1
        simp only [Matrix.conjTranspose_apply] at hH
        simp [z, hH, mul_comm]
      let a : ℂ := 1
      let b : ℂ := -(star z)
      let w : Fin 3 → ℂ := ![-(star (ψ 1) * a + star (ψ 2) * b), star (ψ 0) * a, star (ψ 0) * b]
      have hnn : 0 ≤ (star w ⬝ᵥ X.mulVec w).re :=
        (Complex.le_def.mp (hX.dotProduct_mulVec_nonneg w)).1
      have hcalc : star w ⬝ᵥ X.mulVec w =
          (star (ψ 0) * ψ 0) * (star a * b * z + star b * a * star z) := by
        have hX21 : X 2 1 = ψ 2 * star (ψ 1) + star z := by
          have := h21; linear_combination this
        have hX12 : X 1 2 = ψ 1 * star (ψ 2) + z := by dsimp [z]; ring
        simp only [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Pi.star_apply, star_neg, star_add, star_mul', star_star, h00, h01, h10, h02, h20,
          h11, h22, hX12, hX21]
        ring
      have hnorm_pos : 0 < ‖ψ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
      have h00_real : star (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hinner : star a * b * z + star b * a * star z = ((-2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hz' : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hrew : star a * b * z + star b * a * star z = -(star z * z) - z * star z := by
          dsimp [a, b]; simp; ring
        rw [hrew, hz, hz']
        push_cast; ring
      rw [hcalc, h00_real, hinner, ← Complex.ofReal_mul, Complex.ofReal_re] at hnn
      have hle0 : 0 ≤ -2 * ‖z‖ ^ 2 := nonneg_of_mul_nonneg_right hnn hnorm_pos
      have hsq0 : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖]
      have hz0 : ‖z‖ = 0 := sq_eq_zero_iff.mp hsq0
      exact sub_eq_zero.mp (norm_eq_zero.mp hz0)
    have h21 : X 2 1 = ψ 2 * star (ψ 1) := by
      have hH := congr_fun (congr_fun hX.isHermitian 2) 1
      simp only [Matrix.conjTranspose_apply] at hH
      rw [← hH, h12, star_mul', star_star, mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simpa [ρ, Matrix.vecMulVec_apply] using
        (by first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 |
          exact h20 | exact h21 | exact h22)
  · -- Failure-set counterexample: |1⟩⟨1| vs |2⟩⟨2|
    let e1 : Fin 3 → ℂ := ![0, 1, 0]
    let e2 : Fin 3 → ℂ := ![0, 0, 1]
    refine ⟨Matrix.vecMulVec e1 (star e1), Matrix.vecMulVec e2 (star e2),
      Matrix.posSemidef_vecMulVec_self_star e1, Matrix.posSemidef_vecMulVec_self_star e2, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [psiMeasure3, e1, e2]
    · intro h
      have h11 := congr_fun (congr_fun h 1) 1
      simp [e1, e2] at h11
  · -- Unbounded blow-up strictly OUTSIDE the failure set
    intro C hC
    let δ : ℝ := (4 * (C + 1) ^ 2)⁻¹
    have hδ0 : 0 < δ := by positivity
    have hδ_lt_half : δ < 1 / 2 := by
      dsimp [δ]
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have h1mδ : 0 < 1 - δ := by linarith
    let ψ : Fin 3 → ℂ := ![((Real.sqrt δ : ℝ) : ℂ), ((Real.sqrt (1 - δ) : ℝ) : ℂ), 0]
    let ρ₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ψ (star ψ)
    let X : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![(δ : ℂ), 0, ((1 - δ : ℝ) : ℂ)]
    have hρ₀_psd : ρ₀.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
    have hX_psd : X.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i
      · exact Complex.le_def.mpr ⟨hδ0.le, rfl⟩
      · exact le_rfl
      · exact Complex.le_def.mpr ⟨h1mδ.le, rfl⟩
    have hρ₀00 : ρ₀ 0 0 ≠ 0 := by
      simp only [ρ₀, Matrix.vecMulVec_apply, ψ, Matrix.cons_val_zero, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ0.le]
      exact Complex.ofReal_ne_zero.mpr hδ0.ne'
    refine ⟨ρ₀, X, hρ₀_psd, hX_psd, hρ₀00, ?_⟩
    have hmeas_norm : ‖psiMeasure3 X - psiMeasure3 ρ₀‖ ≤ Real.sqrt (δ * (1 - δ)) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro k
      fin_cases k
      · simp [psiMeasure3, X, ρ₀, ψ, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ0.le,
          Real.sqrt_nonneg]
      · have hval : (psiMeasure3 X - psiMeasure3 ρ₀) 1 = -((Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) := by
          simp [psiMeasure3, X, ρ₀, ψ, ← Complex.ofReal_mul, ← Real.sqrt_mul hδ0.le]
        change ‖(psiMeasure3 X - psiMeasure3 ρ₀) 1‖ ≤ _
        rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      · have hval : (psiMeasure3 X - psiMeasure3 ρ₀) 2 = -((Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) := by
          simp [psiMeasure3, X, ρ₀, ψ, ← Complex.ofReal_mul, ← Real.sqrt_mul h1mδ.le,
            mul_comm (1 - δ) δ]
        change ‖(psiMeasure3 X - psiMeasure3 ρ₀) 2‖ ≤ _
        rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      · simp [psiMeasure3, X, ρ₀, ψ, Real.sqrt_nonneg]
      · simp [psiMeasure3, X, ρ₀, ψ, Real.sqrt_nonneg]
      · have htr_eq : X 0 0 + X 1 1 + X 2 2 - (ρ₀ 0 0 + ρ₀ 1 1 + ρ₀ 2 2) = 0 := by
          simp only [X, ρ₀, ψ, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Real.mul_self_sqrt hδ0.le, Real.mul_self_sqrt h1mδ.le]
          push_cast; ring
        have hval : (psiMeasure3 X - psiMeasure3 ρ₀) 5 = 0 := by
          change X 0 0 + X 1 1 + X 2 2 - (ρ₀ 0 0 + ρ₀ 1 1 + ρ₀ 2 2) = 0
          exact htr_eq
        change ‖(psiMeasure3 X - psiMeasure3 ρ₀) 5‖ ≤ _
        rw [hval, norm_zero]
        exact Real.sqrt_nonneg _
    have hdiff_ge : 1 - δ ≤ ‖X - ρ₀‖ := by
      have h11 : ‖(X - ρ₀) 1 1‖ ≤ ‖X - ρ₀‖ := by
        rw [Matrix.frobenius_norm_def]
        have hsingle : ‖(X - ρ₀) 1 1‖ ^ (2 : ℝ) ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(X - ρ₀) i j‖ ^ (2 : ℝ) := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 3 => ∑ j : Fin 3, ‖(X - ρ₀) i j‖ ^ (2 : ℝ))
            (fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ 1))
          exact Finset.single_le_sum (f := fun j : Fin 3 => ‖(X - ρ₀) 1 j‖ ^ (2 : ℝ))
            (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ 1)
        calc ‖(X - ρ₀) 1 1‖ = (‖(X - ρ₀) 1 1‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
          _ ≤ (∑ i : Fin 3, ∑ j : Fin 3, ‖(X - ρ₀) i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsingle (by norm_num)
      have h11_val : ‖(X - ρ₀) 1 1‖ = 1 - δ := by
        have hsub : (X - ρ₀) 1 1 = -((1 - δ : ℝ) : ℂ) := by
          change X 1 1 - ρ₀ 1 1 = -((1 - δ : ℝ) : ℂ)
          simp only [X, ρ₀, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, ψ,
            Matrix.cons_val_one, Matrix.cons_val_zero, Pi.star_apply, Complex.star_def,
            Complex.conj_ofReal, zero_sub, ← Complex.ofReal_mul, Real.mul_self_sqrt h1mδ.le]
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1mδ.le]
      linarith
    have hC_bound : C * Real.sqrt (δ * (1 - δ)) < 1 - δ := by
      have hrt : Real.sqrt (δ * (1 - δ)) ≤ Real.sqrt δ :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hrtδ : Real.sqrt δ = (2 * (C + 1))⁻¹ := by
        dsimp [δ]
        rw [Real.sqrt_inv, show 4 * (C + 1) ^ 2 = (2 * (C + 1)) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      have hC_lt : C * (2 * (C + 1))⁻¹ < 1 / 2 := by
        rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      nlinarith
    nlinarith

end QatlibQuantumMeasurement.Papers.Kalev16
