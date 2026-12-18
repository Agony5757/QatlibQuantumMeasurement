module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import QatlibQuantumMeasurement.Papers.StrictBound16.StrictKernel

/-!
# Baldwin–Deutsch–Kalev (2016), arXiv:1605.02109v1:
# Strict Completeness, Complex Spectral Inertia, Haynsworth Additivity, EP-POVMs, and Errata

This module completes the remaining formalization targets (`c002`) of
*Strictly-complete measurements for bounded-rank quantum-state tomography* (`1605.02109v1`):

1. **Both directions of Carmeli's kernel/inertia criterion on complex Hermitian matrices** (Sec. II, p. 3):
   - Positive/negative spectral split `X = X₊ - X₋` via `Matrix.IsHermitian.spectral_theorem`
     (`hermitian_pos_neg_split`), proving exact ranks `X₊.rank = nPos hX` and `X₋.rank = nNeg hX`.
   - Full equivalence (`carmeli_strictlyComplete_iff_kernel_inertia`): a complex POVM with empty
     failure set is rank-`r` strictly complete iff every nonzero Hermitian `X ∈ Ker(E)` satisfies
     `nPos hX ≥ r + 1 ∧ nNeg hX ≥ r + 1`.
   - Real symmetric necessity (`strictlyComplete_implies_strictKernelProperty`): exact converse of
     `strictlyComplete_of_strictKernelProperty` in `StrictKernel.lean`.
2. **Repaired Corollary 2 / Lemma 3 (Robustness under empty failure set, Sec. III Eqs. (6)–(7), App. A)**:
   - Proves compactness of the unit-sphere cone `K_r = {Y ∈ H(d)₁ : nNeg Y ≤ r}`, positivity of
     `c_E = min_{Y ∈ K_r} ‖M_E[Y]‖₂ > 0` directly from `CIsRankRStrictlyComplete E r`, and
     robustness `‖X̂ - ρ₀‖_F ≤ C_E ε` and `‖X̂ - σ‖_F ≤ 2 C_E ε` for both Eq. (6) and Eq. (7)
     (`corollary2_repaired_robustness`).
3. **Haynsworth Block Congruence, Rank/PSD Additivity, and Proposition 1 (Sec. IV.A, Eqs. (10)–(20))**:
   - Exact block congruence `L * fromBlocks A Bᴴ B C * Lᴴ = fromBlocks A 0 0 (C - B A⁻¹ Bᴴ)`
     (`haynsworth_congruence`), rank additivity Eq. (13) (`haynsworth_rank_additivity`),
     Schur PSD equivalence (`schur_posSemidef_iff`), and **Proposition 1**
     (`proposition1_ep_povm_strict_completion`): diagonal measurement forces `V = 0`.
4. **Repaired Explicit EP-POVM Constructions (Appendix B.1–B.2)**:
   - Exact element count `(2 d - r) r + 1` and `r` nested POVMs of `2 (d - k)` elements for the
     repaired rank-`r` Flammia EP-POVM (`flammia_rank_r_element_count`).
   - Exact off-diagonal recovery identity Eq. (9) (`goyeneche_offdiag_recovery`) and Algorithm 1
     alternating `2^Z` pairing bijectivity/disjointness yielding `4 r + 1` distinct orthonormal bases
     for `d = 2^m` and `1 ≤ r < d / 2` (`goyeneche_algorithm1_valid_pairing`).
5. **Separated Source Errata (`e001`, `e002`, `e003`)**:
   - `e001` (p. 4 Corollary 2 & pp. 9–10 Appendix A Lemma 3): constructs the explicit `d = 3` rank-1
     strictly-complete Flammia EP-POVM (with failure set `ρ_{0,0} = 0`) and refutes Lemma 3 and
     Corollary 2 (both Eq. (6) and Eq. (7)) for EVERY POVM-only constant `C_E > 0` using states
     strictly OUTSIDE the failure set (`erratum_e001_corollary2_lemma3_counterexample`).
   - `e002` (p. 10 Eqs. (B1) & (B3)): refutes the printed upper/lower summation bounds and `r - 1`
     nested-POVM count (`erratum_e002_appendixB1_index_and_count_errors`).
   - `e003` (pp. 11–12 Eqs. (B6)–(B8) & Algorithm 1): refutes the out-of-bounds submatrix indices,
     the non-principal entries of `A_i` in Eq. (B8), and duplicate bases at `r = d / 2`
     (`erratum_e003_appendixB2_algorithm1_errors`).
-/

namespace QatlibQuantumMeasurement.Papers.StrictBound16

open scoped BigOperators Matrix ComplexOrder

/-! ## Section II: Complex Hermitian Spectral Framework & Carmeli Criterion (Both Directions) -/

/-- Complex POVM data with effect matrices `E_μ ∈ ℂ^{d × d}`. -/
public structure CPOVMData (d m : Type*) where
  /-- The complex effect matrix for outcome `μ`. -/
  effect : m → Matrix d d ℂ

/-- Complex measurement map `M_E[X]_μ = Re Tr(E_μ X)`. -/
public def cMeasurementMap {d m : Type*} [Fintype d] (E : CPOVMData d m)
    (X : Matrix d d ℂ) : m → ℝ :=
  fun μ => (E.effect μ * X).trace.re

/-- Complex measurement kernel `Ker(E) = {X : M_E[X] = 0}`. -/
public def cInKernel {d m : Type*} [Fintype d] (E : CPOVMData d m)
    (X : Matrix d d ℂ) : Prop :=
  ∀ μ, cMeasurementMap E X μ = 0

/-- Complex POVM condition: each `E_μ ≥ 0` and `∑_μ E_μ = I`. -/
public def CIsPOVM {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]
    (E : CPOVMData d m) : Prop :=
  (∀ μ, (E.effect μ).PosSemidef) ∧ ∑ μ, E.effect μ = 1

/-- Complex rank-`r` strict completeness (Definition 2, empty failure set):
every PSD matrix `X₁` of rank `≤ r` is uniquely determined among all PSD matrices by `M_E`. -/
public def CIsRankRStrictlyComplete {d m : Type*} [Fintype d] [DecidableEq d]
    (E : CPOVMData d m) (r : ℕ) : Prop :=
  ∀ X₁ X₂ : Matrix d d ℂ, X₁.PosSemidef → X₂.PosSemidef → X₁.rank ≤ r →
    cMeasurementMap E X₁ = cMeasurementMap E X₂ → X₁ = X₂

/-- Number of strictly positive eigenvalues `n₊(X)` of a Hermitian matrix. -/
public noncomputable def nPos {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) : ℕ :=
  Fintype.card {i : d // 0 < hX.eigenvalues i}

/-- Number of strictly negative eigenvalues `n₋(X)` of a Hermitian matrix. -/
public noncomputable def nNeg {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) : ℕ :=
  Fintype.card {i : d // hX.eigenvalues i < 0}

private theorem cMeasurementMap_sub {d m : Type*} [Fintype d]
    (E : CPOVMData d m) (X Y : Matrix d d ℂ) (μ : m) :
    cMeasurementMap E (X - Y) μ = cMeasurementMap E X μ - cMeasurementMap E Y μ := by
  simp only [cMeasurementMap, mul_sub, Matrix.trace_sub, Complex.sub_re]

private theorem cMeasurementMap_real_smul {d m : Type*} [Fintype d]
    (E : CPOVMData d m) (c : ℝ) (X : Matrix d d ℂ) (μ : m) :
    cMeasurementMap E (Complex.ofReal c • X) μ = c * cMeasurementMap E X μ := by
  simp only [cMeasurementMap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

private theorem rank_conj_unitary {𝕜 : Type*} [RCLike 𝕜] {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d 𝕜) (D : Matrix d d 𝕜) :
    ((U : Matrix d d 𝕜) * D * (star U : Matrix d d 𝕜)).rank = D.rank := by
  have hU_unit : IsUnit (U : Matrix d d 𝕜) :=
    ⟨⟨(U : Matrix d d 𝕜), (star U : Matrix d d 𝕜), Unitary.coe_mul_star_self U,
      Unitary.coe_star_mul_self U⟩, rfl⟩
  have hUs_unit : IsUnit (star U : Matrix d d 𝕜) :=
    ⟨⟨(star U : Matrix d d 𝕜), (U : Matrix d d 𝕜), Unitary.coe_star_mul_self U,
      Unitary.coe_mul_star_self U⟩, rfl⟩
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUs_unit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)]

/-- **Spectral positive/negative split of a complex Hermitian matrix**:
Every Hermitian matrix `X` splits as `X = X₊ - X₋` with `X₊ ≥ 0`, `X₋ ≥ 0`,
`X₊.rank = nPos hX`, and `X₋.rank = nNeg hX`. -/
public theorem hermitian_pos_neg_split {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    ∃ Xpos Xneg : Matrix d d ℂ,
      Xpos.PosSemidef ∧ Xneg.PosSemidef ∧
      X = Xpos - Xneg ∧
      Xpos.rank = nPos hX ∧ Xneg.rank = nNeg hX := by
  set U : Matrix.unitaryGroup d ℂ := hX.eigenvectorUnitary
  set dPos : d → ℝ := fun i => max (hX.eigenvalues i) 0
  set dNeg : d → ℝ := fun i => max (-hX.eigenvalues i) 0
  set Dpos : Matrix d d ℂ := Matrix.diagonal (fun i => (dPos i : ℂ))
  set Dneg : Matrix d d ℂ := Matrix.diagonal (fun i => (dNeg i : ℂ))
  set Xpos : Matrix d d ℂ := (U : Matrix d d ℂ) * Dpos * (star U : Matrix d d ℂ)
  set Xneg : Matrix d d ℂ := (U : Matrix d d ℂ) * Dneg * (star U : Matrix d d ℂ)
  have hDpos_psd : Dpos.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by
      rw [Complex.le_def]; exact ⟨le_max_right _ _, rfl⟩
  have hDneg_psd : Dneg.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by
      rw [Complex.le_def]; exact ⟨le_max_right _ _, rfl⟩
  have hXpos_psd : Xpos.PosSemidef := by
    simpa [Xpos, Matrix.star_eq_conjTranspose] using
      hDpos_psd.mul_mul_conjTranspose_same (U : Matrix d d ℂ)
  have hXneg_psd : Xneg.PosSemidef := by
    simpa [Xneg, Matrix.star_eq_conjTranspose] using
      hDneg_psd.mul_mul_conjTranspose_same (U : Matrix d d ℂ)
  have hsplit : X = Xpos - Xneg := by
    have hspec := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hdiag_diff : Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) = Dpos - Dneg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
          Dpos, Dneg, dPos, dNeg]
        change ((hX.eigenvalues i : ℝ) : ℂ) =
          ((max (hX.eigenvalues i) 0 : ℝ) : ℂ) - ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)
        rw [← Complex.ofReal_sub]
        congr 1
        rcases le_or_gt (hX.eigenvalues i) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_left (by linarith)]; linarith
        · rw [max_eq_left (le_of_lt hgt), max_eq_right (by linarith)]; linarith
      · simp [Dpos, Dneg, hij]
    rw [hspec, hdiag_diff, mul_sub, sub_mul]
  have hrank_pos : Xpos.rank = nPos hX := by
    rw [rank_conj_unitary U Dpos, Matrix.rank_diagonal]
    unfold nPos
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [dPos, Complex.ofReal_eq_zero, ne_eq, max_eq_right_iff, not_le]
  have hrank_neg : Xneg.rank = nNeg hX := by
    rw [rank_conj_unitary U Dneg, Matrix.rank_diagonal]
    unfold nNeg
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [dNeg, Complex.ofReal_eq_zero, ne_eq, max_eq_right_iff, not_le]
    exact neg_pos
  exact ⟨Xpos, Xneg, hXpos_psd, hXneg_psd, hsplit, hrank_pos, hrank_neg⟩

/-- **Carmeli–Baldwin–Deutsch–Kalev Kernel/Inertia Criterion (BOTH Directions, Sec. II, p. 3)**:
For any complex POVM `E` (empty failure set), `E` is rank-`r` strictly complete **if and only if**
every nonzero Hermitian matrix `X ∈ Ker(E)` has `n₊(X) ≥ r + 1` and `n₋(X) ≥ r + 1`. -/
public theorem carmeli_strictlyComplete_iff_kernel_inertia {d : ℕ} {m : Type*}
    (E : CPOVMData (Fin d) m) (r : ℕ) :
    CIsRankRStrictlyComplete E r ↔
      ∀ X : Matrix (Fin d) (Fin d) ℂ, (hX : X.IsHermitian) → cInKernel E X → X ≠ 0 →
        r + 1 ≤ nPos hX ∧ r + 1 ≤ nNeg hX := by
  constructor
  · intro hstrict X hX hker hne
    rcases hermitian_pos_neg_split hX with ⟨Xpos, Xneg, hpos_psd, hneg_psd, hsplit, hrpos, hrneg⟩
    have hmap_eq : cMeasurementMap E Xpos = cMeasurementMap E Xneg := by
      funext μ
      have h0 : cMeasurementMap E (Xpos - Xneg) μ = 0 := by rw [← hsplit]; exact hker μ
      rw [cMeasurementMap_sub] at h0
      linarith
    have hdiff_ne : Xpos ≠ Xneg := fun h => hne (by rw [hsplit, h, sub_self])
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hrank : Xpos.rank ≤ r := by omega
      exact hdiff_ne (hstrict Xpos Xneg hpos_psd hneg_psd hrank hmap_eq)
    · by_contra hle
      have hrank : Xneg.rank ≤ r := by omega
      exact hdiff_ne (hstrict Xneg Xpos hneg_psd hpos_psd hrank hmap_eq.symm).symm
  · intro hinertia X₁ X₂ hX1 hX2 hr1 hmap
    by_contra hne
    set Δ : Matrix (Fin d) (Fin d) ℂ := X₂ - X₁
    have hΔ_ne : Δ ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    have hΔ_herm : Δ.IsHermitian := hX2.1.sub hX1.1
    have hΔ_ker : cInKernel E Δ := fun μ => by
      rw [cMeasurementMap_sub, congrFun hmap μ, sub_self]
    have hneg_ge : r + 1 ≤ nNeg hΔ_herm := (hinertia Δ hΔ_herm hΔ_ker hΔ_ne).2
    set Sneg := {i : Fin d // hΔ_herm.eigenvalues i < 0}
    let V : Matrix (Fin d) Sneg ℂ := fun row j => ⇑(hΔ_herm.eigenvectorBasis j.1) row
    have hX1V_inj : Function.Injective (X₁ * V).mulVec := by
      have hker0 : ∀ y : Sneg → ℂ, (X₁ * V).mulVec y = 0 → y = 0 := by
        intro y hy
        by_contra hy_ne
        set v : Fin d → ℂ := V.mulVec y
        have hX1v : X₁.mulVec v = 0 := by simpa [v, Matrix.mulVec_mulVec] using hy
        have hqX1 : (star v ⬝ᵥ X₁.mulVec v).re = 0 := by rw [hX1v, dotProduct_zero, Complex.zero_re]
        have hqX2 : 0 ≤ (star v ⬝ᵥ X₂.mulVec v).re := by simpa using hX2.re_dotProduct_nonneg v
        have hqΔ_nonneg : 0 ≤ (star v ⬝ᵥ Δ.mulVec v).re := by
          have : star v ⬝ᵥ Δ.mulVec v = star v ⬝ᵥ X₂.mulVec v - star v ⬝ᵥ X₁.mulVec v := by
            simp [Δ, Matrix.sub_mulVec, dotProduct_sub]
          rw [this, Complex.sub_re]; linarith
        have hv_eq : v = ∑ k : Sneg, y k • ⇑(hΔ_herm.eigenvectorBasis k.1) := by
          funext row; simp [v, Matrix.mulVec, dotProduct, V, mul_comm]
        have hΔv : Δ.mulVec v =
            ∑ k : Sneg, ((hΔ_herm.eigenvalues k.1 : ℂ) * y k) • ⇑(hΔ_herm.eigenvectorBasis k.1) := by
          rw [hv_eq, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_smul, hΔ_herm.mulVec_eigenvectorBasis k.1]
          funext row; simp [Complex.real_smul]; ring
        have hdot_calc : (star v ⬝ᵥ Δ.mulVec v).re =
            ∑ k : Sneg, hΔ_herm.eigenvalues k.1 * Complex.normSq (y k) := by
          rw [hΔv, hv_eq]
          have hexp :
              star (∑ a : Sneg, y a • ⇑(hΔ_herm.eigenvectorBasis a.1)) ⬝ᵥ
                (∑ b : Sneg, ((hΔ_herm.eigenvalues b.1 : ℂ) * y b) • ⇑(hΔ_herm.eigenvectorBasis b.1)) =
              ∑ a : Sneg, ∑ b : Sneg,
                star (y a) * ((hΔ_herm.eigenvalues b.1 : ℂ) * y b) *
                  (star ⇑(hΔ_herm.eigenvectorBasis a.1) ⬝ᵥ ⇑(hΔ_herm.eigenvectorBasis b.1)) := by
            rw [star_sum, sum_dotProduct]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [dotProduct_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
          rw [hexp]
          have horth_dot : ∀ a b : Sneg,
              star ⇑(hΔ_herm.eigenvectorBasis a.1) ⬝ᵥ ⇑(hΔ_herm.eigenvectorBasis b.1) =
              if a = b then 1 else 0 := by
            intro a b
            rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
              orthonormal_iff_ite.mp hΔ_herm.eigenvectorBasis.orthonormal]
            by_cases hab : a = b
            · subst hab; simp
            · have hne' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
              simp [hab, hne']
          simp_rw [horth_dot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hns : star (y a) * ((hΔ_herm.eigenvalues a.1 : ℂ) * y a) =
              ((hΔ_herm.eigenvalues a.1 * Complex.normSq (y a) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
          rw [hns, Complex.ofReal_re]
        have hexists_nz : ∃ k : Sneg, y k ≠ 0 := by
          by_contra hall; push Not at hall; exact hy_ne (funext hall)
        rcases hexists_nz with ⟨k₀, hk₀⟩
        have hqΔ_neg : (star v ⬝ᵥ Δ.mulVec v).re < 0 := by
          rw [hdot_calc]
          have hsum_neg : ∑ k : Sneg, hΔ_herm.eigenvalues k.1 * Complex.normSq (y k) <
              ∑ _k : Sneg, (0 : ℝ) :=
            Finset.sum_lt_sum (fun k _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt k.2)
              (Complex.normSq_nonneg _)) ⟨k₀, Finset.mem_univ k₀,
                mul_neg_of_neg_of_pos k₀.2 (Complex.normSq_pos.mpr hk₀)⟩
          simpa using hsum_neg
        linarith
      intro y₁ y₂ hy
      have hsub : (X₁ * V).mulVec (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
      exact sub_eq_zero.mp (hker0 (y₁ - y₂) hsub)
    have hcard_le : nNeg hΔ_herm ≤ X₁.rank := by
      have hlin_inj : Function.Injective (Matrix.mulVecLin (X₁ * V)) := hX1V_inj
      have hle_fin : Module.finrank ℂ (Sneg → ℂ) ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin X₁)) := by
        have hrange_le : LinearMap.range (Matrix.mulVecLin (X₁ * V)) ≤ LinearMap.range (Matrix.mulVecLin X₁) := by
          rintro u ⟨y, rfl⟩
          exact ⟨V.mulVec y, by simp [Matrix.mulVec_mulVec]⟩
        calc
          Module.finrank ℂ (Sneg → ℂ)
            = Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (X₁ * V))) :=
              (LinearEquiv.ofInjective _ hlin_inj).finrank_eq
          _ ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin X₁)) :=
              Submodule.finrank_mono hrange_le
      simpa [nNeg, Matrix.rank, Module.finrank_pi] using hle_fin
    omega

/-- **Real Symmetric Necessity Half (Converse of `strictlyComplete_of_strictKernelProperty`, Sec. II)**:
If a real POVM `E` is rank-`r` strictly complete in the sense of `StrictKernel.lean`, then every
nonzero symmetric `X ∈ Ker(E)` has both `HasNegDefSubspace X (r + 1)` and `HasPosDefSubspace X (r + 1)`. -/
public theorem strictlyComplete_implies_strictKernelProperty {d : ℕ} {m : Type*}
    (E : POVMData (Fin d) m) (r : ℕ)
    (hstrict : IsRankRStrictlyComplete E r) :
    HasStrictKernelProperty E r := by
  intro X hXsymm hXker hXne
  have hXherm : X.IsHermitian := by
    unfold IsSymmMat at hXsymm
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hXsymm
  set U : Matrix.unitaryGroup (Fin d) ℝ := hXherm.eigenvectorUnitary
  set dPos : Fin d → ℝ := fun i => max (hXherm.eigenvalues i) 0
  set dNeg : Fin d → ℝ := fun i => max (-hXherm.eigenvalues i) 0
  set Xpos : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal dPos * (star U : Matrix (Fin d) (Fin d) ℝ)
  set Xneg : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal dNeg * (star U : Matrix (Fin d) (Fin d) ℝ)
  have hpsd_real : ∀ (A : Matrix (Fin d) (Fin d) ℝ), A.PosSemidef → IsPSD A := by
    intro A hA
    refine ⟨?_, fun v => ?_⟩
    · unfold IsSymmMat
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
    · simpa [quad, dotProduct] using hA.re_dotProduct_nonneg v
  have hDpos : (Matrix.diagonal dPos).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => le_max_right _ _
  have hDneg : (Matrix.diagonal dNeg).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => le_max_right _ _
  have hXpos_psd : IsPSD Xpos := hpsd_real _ (by
    simpa [Xpos, Matrix.star_eq_conjTranspose] using
      hDpos.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ))
  have hXneg_psd : IsPSD Xneg := hpsd_real _ (by
    simpa [Xneg, Matrix.star_eq_conjTranspose] using
      hDneg.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ))
  have hsplit : X = Xpos - Xneg := by
    have hspec := hXherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hdiag_diff : Matrix.diagonal (RCLike.ofReal ∘ hXherm.eigenvalues) =
        Matrix.diagonal dPos - Matrix.diagonal dNeg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_real_eq_id, id_eq, dPos, dNeg]
        rcases le_or_gt (hXherm.eigenvalues i) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left (le_of_lt hgt), max_eq_right (by linarith)]; ring
      · simp [hij]
    rw [hspec, hdiag_diff, mul_sub, sub_mul]
  have hmap_eq : measurementMap E Xpos = measurementMap E Xneg := by
    funext μ
    have h0 : measurementMap E (Xpos - Xneg) μ = 0 := by rw [← hsplit]; exact hXker μ
    rw [measurementMap_sub, Pi.sub_apply] at h0
    linarith
  have hdiff_ne : Xpos ≠ Xneg := fun h => hXne (by rw [hsplit, h, sub_self])
  have hmatRank_eq : ∀ A : Matrix (Fin d) (Fin d) ℝ, matRank A = A.rank := by
    intro A
    unfold matRank Matrix.rank
    have hsub : Submodule.span ℝ (Set.range A.mulVec) = LinearMap.range A.mulVecLin := by
      have hset : Set.range A.mulVec = (LinearMap.range A.mulVecLin : Set (Fin d → ℝ)) := rfl
      rw [hset, Submodule.span_eq]
    rw [hsub]
  have hrpos : matRank Xpos = Fintype.card {i : Fin d // 0 < hXherm.eigenvalues i} := by
    rw [hmatRank_eq, rank_conj_unitary U (Matrix.diagonal dPos), Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [dPos, ne_eq, max_eq_right_iff, not_le]
  have hrneg : matRank Xneg = Fintype.card {i : Fin d // hXherm.eigenvalues i < 0} := by
    rw [hmatRank_eq, rank_conj_unitary U (Matrix.diagonal dNeg), Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [dNeg, ne_eq, max_eq_right_iff, not_le]
    exact neg_pos
  have hpos_ge : r + 1 ≤ Fintype.card {i : Fin d // 0 < hXherm.eigenvalues i} := by
    by_contra hlt
    have hle : matRank Xpos ≤ r := by omega
    exact hdiff_ne (hstrict Xpos Xneg hXpos_psd hXneg_psd hle hmap_eq)
  have hneg_ge : r + 1 ≤ Fintype.card {i : Fin d // hXherm.eigenvalues i < 0} := by
    by_contra hlt
    have hle : matRank Xneg ≤ r := by omega
    exact hdiff_ne (hstrict Xneg Xpos hXneg_psd hXpos_psd hle hmap_eq.symm).symm
  -- Build injective `V` on `Fin (r + 1)` from any subset of `r + 1` eigenvectors.
  have build_subspace : ∀ (P : Fin d → Prop) [DecidablePred P],
      r + 1 ≤ Fintype.card {i : Fin d // P i} →
      ∃ V : Matrix (Fin d) (Fin (r + 1)) ℝ,
        Function.Injective V.mulVec ∧
        ∀ y : Fin (r + 1) → ℝ,
          ∃ f : Fin (r + 1) → {i : Fin d // P i},
            quad X (V.mulVec y) = ∑ k : Fin (r + 1), hXherm.eigenvalues (f k).1 * (y k) ^ 2 := by
    intro P _ hcard
    set S := {i : Fin d // P i}
    have heq : Fintype.card S = Fintype.card (Fin (Fintype.card S)) := (Fintype.card_fin _).symm
    let emb : Fin (r + 1) ↪ S :=
      ⟨fun k => (Fintype.equivFin S).symm ⟨k.val, lt_of_lt_of_le k.isLt hcard⟩,
        fun a b h => Fin.ext (by
          have h1 := (Fintype.equivFin S).symm.injective h
          exact Fin.mk.inj h1)⟩
    let V : Matrix (Fin d) (Fin (r + 1)) ℝ := fun row k => ⇑(hXherm.eigenvectorBasis (emb k).1) row
    have horth_emb : ∀ a b : Fin (r + 1),
        (⇑(hXherm.eigenvectorBasis (emb a).1) : Fin d → ℝ) ⬝ᵥ
          ⇑(hXherm.eigenvectorBasis (emb b).1) = if a = b then 1 else 0 := by
      intro a b
      have h1 := orthonormal_iff_ite.mp hXherm.eigenvectorBasis.orthonormal (emb a).1 (emb b).1
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simp only [star_trivial] at h1
      rw [dotProduct_comm, h1]
      by_cases hab : a = b
      · subst hab; simp
      · have hne' : (emb a).1 ≠ (emb b).1 := fun h => hab (emb.injective (Subtype.ext h))
        simp [hab, hne']
    refine ⟨V, ?_, fun y => ⟨fun k => emb k, ?_⟩⟩
    · intro y₁ y₂ hy
      funext k
      have h1 : ∀ y : Fin (r + 1) → ℝ,
          V.mulVec y = ∑ j : Fin (r + 1), y j • (⇑(hXherm.eigenvectorBasis (emb j).1) : Fin d → ℝ) := by
        intro y; funext row; simp [V, Matrix.mulVec, dotProduct, mul_comm]
      have hdot := congrArg (fun u : Fin d → ℝ =>
        (⇑(hXherm.eigenvectorBasis (emb k).1) : Fin d → ℝ) ⬝ᵥ u) hy
      simp only [h1, dotProduct_sum, dotProduct_smul, smul_eq_mul, horth_emb,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
      exact hdot
    · set v : Fin d → ℝ := V.mulVec y
      have hv_eq : v = ∑ k : Fin (r + 1), y k • (⇑(hXherm.eigenvectorBasis (emb k).1) : Fin d → ℝ) := by
        funext row; simp [v, V, Matrix.mulVec, dotProduct, mul_comm]
      have hXv : X.mulVec v =
          ∑ k : Fin (r + 1), (hXherm.eigenvalues (emb k).1 * y k) •
            (⇑(hXherm.eigenvectorBasis (emb k).1) : Fin d → ℝ) := by
        rw [hv_eq, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul, hXherm.mulVec_eigenvectorBasis (emb k).1]
        funext row; simp; ring
      have hquad : quad X v = v ⬝ᵥ X.mulVec v := rfl
      rw [hquad, hXv, hv_eq, sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_sum]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth_emb,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
  refine ⟨?_, ?_⟩
  · rcases build_subspace (fun i => hXherm.eigenvalues i < 0) hneg_ge with ⟨V, hVinj, hVq⟩
    refine ⟨V, hVinj, fun y hy => ?_⟩
    rcases hVq y with ⟨f, hq⟩
    rw [hq]
    have hexists : ∃ k : Fin (r + 1), y k ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hexists with ⟨k₀, hk₀⟩
    have hlt : ∑ k : Fin (r + 1), hXherm.eigenvalues (f k).1 * (y k) ^ 2 <
        ∑ _k : Fin (r + 1), (0 : ℝ) :=
      Finset.sum_lt_sum (fun k _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt (f k).2) (sq_nonneg _))
        ⟨k₀, Finset.mem_univ k₀, mul_neg_of_neg_of_pos (f k₀).2 (sq_pos_of_ne_zero hk₀)⟩
    simpa using hlt
  · rcases build_subspace (fun i => 0 < hXherm.eigenvalues i) hpos_ge with ⟨V, hVinj, hVq⟩
    refine ⟨V, hVinj, fun y hy => ?_⟩
    rcases hVq y with ⟨f, hq⟩
    rw [hq]
    have hexists : ∃ k : Fin (r + 1), y k ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hexists with ⟨k₀, hk₀⟩
    have hgt : ∑ _k : Fin (r + 1), (0 : ℝ) <
        ∑ k : Fin (r + 1), hXherm.eigenvalues (f k).1 * (y k) ^ 2 :=
      Finset.sum_lt_sum (fun k _ => mul_nonneg (le_of_lt (f k).2) (sq_nonneg _))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (f k₀).2 (sq_pos_of_ne_zero hk₀)⟩
    simpa using hgt

/-! ## Section III: Repaired Corollary 2 / Lemma 3 (Robustness under Empty Failure Set) -/

/-- Frobenius norm squared `‖X‖_F² = ∑_{i,j} |X_{ij}|²`. -/
public def cFrobNormSq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (X i j)

/-- Frobenius norm `‖X‖_F = √(‖X‖_F²)`. -/
public noncomputable def cFrobNorm {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (cFrobNormSq X)

/-- Euclidean `ℓ₂` norm on measurement vectors `m → ℝ`. -/
public noncomputable def vecNorm {m : Type*} [Fintype m] (v : m → ℝ) : ℝ :=
  Real.sqrt (∑ μ : m, (v μ) ^ 2)

/-- Variational characterization of `n₋(Y) ≤ r`: every `(r + 1)`-dimensional orthonormal frame
contains a unit-norm combination on which `Y` is nonnegative. -/
public def AtMostRNegEig {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : Prop :=
  ∀ V : Matrix (Fin d) (Fin (r + 1)) ℂ,
    (∀ a b : Fin (r + 1), (∑ k : Fin d, star (V k a) * V k b) = if a = b then 1 else 0) →
    ∃ c : Fin (r + 1) → ℂ, (∑ j : Fin (r + 1), Complex.normSq (c j) = 1) ∧
      0 ≤ (star (V *ᵥ c) ⬝ᵥ Y *ᵥ (V *ᵥ c)).re

/-- Unit-Frobenius-norm robustness cone `K_r = {Y ∈ H(d)₁ : n₋(Y) ≤ r}` (repaired App. A). -/
public def RobustnessCone (d r : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {Y | Y.IsHermitian ∧ AtMostRNegEig Y r ∧ cFrobNormSq Y = 1}

private theorem cFrobNormSq_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ cFrobNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem cFrobNormSq_eq_zero_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    cFrobNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg (X i' j')).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      Complex.normSq_nonneg (X i j')).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl; simp [cFrobNormSq]

private theorem cFrobNorm_pos {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ≠ 0) :
    0 < cFrobNorm X :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (cFrobNormSq_nonneg X)
    (Ne.symm (mt (cFrobNormSq_eq_zero_iff X).mp hX)))

private theorem cFrobNorm_add_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    cFrobNorm (X + Y) ≤ cFrobNorm X + cFrobNorm Y := by
  set Sx := cFrobNormSq X
  set Sy := cFrobNormSq Y
  set Sxy := ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * ‖Y i j‖
  have hSx : 0 ≤ Sx := cFrobNormSq_nonneg X
  have hSy : 0 ≤ Sy := cFrobNormSq_nonneg Y
  have hflat : ∀ (f : Fin d × Fin d → ℝ),
      ∑ p : Fin d × Fin d, f p = ∑ i : Fin d, ∑ j : Fin d, f (i, j) := Fintype.sum_prod_type
  have hcs : Sxy ^ 2 ≤ Sx * Sy := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
    simp only [hflat, ← Complex.normSq_eq_norm_sq] at h1
    exact h1
  have hSxy_le : Sxy ≤ Real.sqrt Sx * Real.sqrt Sy := by
    rw [← Real.sqrt_mul hSx]; exact Real.le_sqrt_of_sq_le hcs
  have hsum_le : cFrobNormSq (X + Y) ≤ Sx + 2 * Sxy + Sy := by
    have hterm : ∀ i j : Fin d,
        Complex.normSq ((X + Y) i j) ≤
          Complex.normSq (X i j) + 2 * (‖X i j‖ * ‖Y i j‖) + Complex.normSq (Y i j) := by
      intro i j
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have htri : ‖(X + Y) i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_add_le (X i j) (Y i j)
      nlinarith [norm_nonneg ((X + Y) i j), norm_nonneg (X i j), norm_nonneg (Y i j)]
    have h1 : cFrobNormSq (X + Y) ≤
        ∑ i : Fin d, ∑ j : Fin d,
          (Complex.normSq (X i j) + 2 * (‖X i j‖ * ‖Y i j‖) + Complex.normSq (Y i j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    have h2 : (∑ i : Fin d, ∑ j : Fin d,
          (Complex.normSq (X i j) + 2 * (‖X i j‖ * ‖Y i j‖) + Complex.normSq (Y i j))) =
        Sx + 2 * Sxy + Sy := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sx, Sy, Sxy, cFrobNormSq]
    linarith
  unfold cFrobNorm
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq_rhs : (Real.sqrt Sx + Real.sqrt Sy) ^ 2 = Sx + 2 * (Real.sqrt Sx * Real.sqrt Sy) + Sy := by
    nlinarith [Real.sq_sqrt hSx, Real.sq_sqrt hSy]
  linarith

private theorem vecNorm_add_le {m : Type*} [Fintype m] (x y : m → ℝ) :
    vecNorm (fun μ => x μ + y μ) ≤ vecNorm x + vecNorm y := by
  set Sx := ∑ μ : m, (x μ) ^ 2
  set Sy := ∑ μ : m, (y μ) ^ 2
  set Sxy := ∑ μ : m, x μ * y μ
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : Sxy ^ 2 ≤ Sx * Sy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hSxy_le : Sxy ≤ Real.sqrt Sx * Real.sqrt Sy := by
    rw [← Real.sqrt_mul hSx]; exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ μ : m, (x μ + y μ) ^ 2 = Sx + 2 * Sxy + Sy := by
    simp only [add_sq, Finset.sum_add_distrib, Sx, Sy, Sxy]
    congr 1; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
  unfold vecNorm
  rw [hexp]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq_rhs : (Real.sqrt Sx + Real.sqrt Sy) ^ 2 = Sx + 2 * (Real.sqrt Sx * Real.sqrt Sy) + Sy := by
    nlinarith [Real.sq_sqrt hSx, Real.sq_sqrt hSy]
  linarith

private theorem vecNorm_smul {m : Type*} [Fintype m] (c : ℝ) (hc : 0 ≤ c) (v : m → ℝ) :
    vecNorm (fun μ => c * v μ) = c * vecNorm v := by
  unfold vecNorm
  have h : ∑ μ : m, (c * v μ) ^ 2 = c ^ 2 * ∑ μ : m, (v μ) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem vecNorm_sub_comm {m : Type*} [Fintype m] (x y : m → ℝ) :
    vecNorm (fun μ => x μ - y μ) = vecNorm (fun μ => y μ - x μ) := by
  unfold vecNorm; congr 1; refine Finset.sum_congr rfl fun μ _ => by ring

private theorem psd_sub_rank_r_atMostRNegEig {d r : ℕ}
    {X ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (_hρ : ρ₀.PosSemidef) (hr : ρ₀.rank ≤ r) :
    AtMostRNegEig (X - ρ₀) r := by
  intro V _
  -- `ρ₀ * V : (Fin (r + 1) → ℂ) →ₗ[ℂ] range(ρ₀.mulVecLin)` has nontrivial kernel because
  -- `finrank (Fin (r + 1) → ℂ) = r + 1 > r ≥ ρ₀.rank`.
  let L : (Fin (r + 1) → ℂ) →ₗ[ℂ] LinearMap.range ρ₀.mulVecLin :=
    LinearMap.codRestrict (LinearMap.range ρ₀.mulVecLin) (Matrix.mulVecLin (ρ₀ * V))
      (fun c => ⟨V *ᵥ c, by simp [Matrix.mulVec_mulVec]⟩)
  have hnot_inj : ¬Function.Injective L := by
    intro hinj
    have hle : Module.finrank ℂ (Fin (r + 1) → ℂ) ≤ Module.finrank ℂ (LinearMap.range ρ₀.mulVecLin) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hcard : Module.finrank ℂ (Fin (r + 1) → ℂ) = r + 1 := by simp
    have hrank : Module.finrank ℂ (LinearMap.range ρ₀.mulVecLin) = ρ₀.rank := rfl
    omega
  have hexists_ker : ∃ c : Fin (r + 1) → ℂ, c ≠ 0 ∧ (ρ₀ * V) *ᵥ c = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    intro c₁ c₂ hEq
    have hsub : (ρ₀ * V) *ᵥ (c₁ - c₂) = 0 := by
      have h0 : L (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact congrArg Subtype.val h0
    by_contra hne
    exact hall (c₁ - c₂) (sub_ne_zero.mpr hne) hsub
  rcases hexists_ker with ⟨c₀, hc0_ne, hc0_ker⟩
  set s : ℝ := Real.sqrt (∑ j : Fin (r + 1), Complex.normSq (c₀ j))
  have hs_pos : 0 < s := by
    refine Real.sqrt_pos.mpr ?_
    have hexists_j : ∃ j : Fin (r + 1), c₀ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hc0_ne (funext hall)
    rcases hexists_j with ⟨j₀, hj₀⟩
    have hgt : ∑ _j : Fin (r + 1), (0 : ℝ) < ∑ j : Fin (r + 1), Complex.normSq (c₀ j) :=
      Finset.sum_lt_sum (fun j _ => Complex.normSq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
    simpa using hgt
  set c : Fin (r + 1) → ℂ := fun j => Complex.ofReal (1 / s) * c₀ j
  refine ⟨c, ?_, ?_⟩
  · have hsum_c : ∑ j : Fin (r + 1), Complex.normSq (c j) =
        (1 / s) ^ 2 * ∑ j : Fin (r + 1), Complex.normSq (c₀ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, map_mul, Complex.normSq_ofReal]; ring
    rw [hsum_c]
    have hsq : s ^ 2 = ∑ j : Fin (r + 1), Complex.normSq (c₀ j) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hs0]
    exact hsq.symm
  · have hρVc : ρ₀ *ᵥ (V *ᵥ c) = 0 := by
      have hc_smul : c = Complex.ofReal (1 / s) • c₀ := rfl
      rw [Matrix.mulVec_mulVec, hc_smul, Matrix.mulVec_smul, hc0_ker, smul_zero]
    have hsplit : star (V *ᵥ c) ⬝ᵥ (X - ρ₀) *ᵥ (V *ᵥ c) = star (V *ᵥ c) ⬝ᵥ X *ᵥ (V *ᵥ c) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hρVc, dotProduct_zero, sub_zero]
    rw [hsplit]
    simpa using hX.re_dotProduct_nonneg (V *ᵥ c)

private theorem atMostRNegEig_implies_nNeg_le {d r : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (hAt : AtMostRNegEig Y r) :
    nNeg hY ≤ r := by
  by_contra hgt
  have hge : r + 1 ≤ nNeg hY := by omega
  set Sneg := {i : Fin d // hY.eigenvalues i < 0}
  let emb : Fin (r + 1) ↪ Sneg :=
    ⟨fun k => (Fintype.equivFin Sneg).symm ⟨k.val, lt_of_lt_of_le k.isLt hge⟩,
      fun a b h => Fin.ext (Fin.mk.inj ((Fintype.equivFin Sneg).symm.injective h))⟩
  let V : Matrix (Fin d) (Fin (r + 1)) ℂ := fun row k => ⇑(hY.eigenvectorBasis (emb k).1) row
  have hV_orth : ∀ a b : Fin (r + 1),
      (∑ k : Fin d, star (V k a) * V k b) = if a = b then 1 else 0 := by
    intro a b
    have h1 := orthonormal_iff_ite.mp hY.eigenvectorBasis.orthonormal (emb a).1 (emb b).1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    have hdot : (∑ k : Fin d, star (V k a) * V k b) =
        dotProduct (⇑(hY.eigenvectorBasis (emb b).1)) (star ⇑(hY.eigenvectorBasis (emb a).1)) := by
      simp only [V, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdot, h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne' : (emb a).1 ≠ (emb b).1 := fun h => hab (emb.injective (Subtype.ext h))
      simp [hab, hne']
  rcases hAt V hV_orth with ⟨c, hc_unit, hq_nonneg⟩
  -- Compute `(star (V *ᵥ c) ⬝ᵥ Y *ᵥ (V *ᵥ c)).re = ∑ k, λ_{emb k} |c k|² < 0`.
  have hv_eq : V *ᵥ c = ∑ k : Fin (r + 1), c k • ⇑(hY.eigenvectorBasis (emb k).1) := by
    funext row; simp [V, Matrix.mulVec, dotProduct, mul_comm]
  have hYv : Y *ᵥ (V *ᵥ c) =
      ∑ k : Fin (r + 1), ((hY.eigenvalues (emb k).1 : ℂ) * c k) • ⇑(hY.eigenvectorBasis (emb k).1) := by
    rw [hv_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hY.mulVec_eigenvectorBasis (emb k).1]
    funext row; simp [Complex.real_smul]; ring
  have hdot_calc : (star (V *ᵥ c) ⬝ᵥ Y *ᵥ (V *ᵥ c)).re =
      ∑ k : Fin (r + 1), hY.eigenvalues (emb k).1 * Complex.normSq (c k) := by
    rw [hYv, hv_eq]
    have hexp :
        star (∑ a : Fin (r + 1), c a • ⇑(hY.eigenvectorBasis (emb a).1)) ⬝ᵥ
          (∑ b : Fin (r + 1), ((hY.eigenvalues (emb b).1 : ℂ) * c b) • ⇑(hY.eigenvectorBasis (emb b).1)) =
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
          star (c a) * ((hY.eigenvalues (emb b).1 : ℂ) * c b) *
            (star ⇑(hY.eigenvectorBasis (emb a).1) ⬝ᵥ ⇑(hY.eigenvectorBasis (emb b).1)) := by
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hexp]
    have hpair : ∀ a b : Fin (r + 1),
        star ⇑(hY.eigenvectorBasis (emb a).1) ⬝ᵥ ⇑(hY.eigenvectorBasis (emb b).1) =
        if a = b then 1 else 0 := fun a b => hV_orth a b
    simp_rw [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hns : star (c a) * ((hY.eigenvalues (emb a).1 : ℂ) * c a) =
        ((hY.eigenvalues (emb a).1 * Complex.normSq (c a) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hns, Complex.ofReal_re]
  have hexists_nz : ∃ k : Fin (r + 1), c k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : Fin (r + 1), Complex.normSq (c k) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hall k]
    linarith
  rcases hexists_nz with ⟨k₀, hk₀⟩
  have hneg : ∑ k : Fin (r + 1), hY.eigenvalues (emb k).1 * Complex.normSq (c k) < 0 := by
    have h1 : ∑ k : Fin (r + 1), hY.eigenvalues (emb k).1 * Complex.normSq (c k) <
        ∑ _k : Fin (r + 1), (0 : ℝ) :=
      Finset.sum_lt_sum (fun k _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt (emb k).2)
        (Complex.normSq_nonneg _)) ⟨k₀, Finset.mem_univ k₀,
          mul_neg_of_neg_of_pos (emb k₀).2 (Complex.normSq_pos.mpr hk₀)⟩
    simpa using h1
  linarith

private theorem isCompact_robustnessCone (d r : ℕ) : IsCompact (RobustnessCone d r) := by
  have hsub : RobustnessCone d r ⊆ Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) 1 := by
    intro Y hY i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : Complex.normSq (Y i j) ≤ ∑ j' : Fin d, Complex.normSq (Y i j') :=
      Finset.single_le_sum (f := fun j' => Complex.normSq (Y i j'))
        (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, Complex.normSq (Y i j') ≤ cFrobNormSq Y :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, Complex.normSq (Y i' j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hnorm_sq : ‖Y i j‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; linarith [hY.2.2]
    nlinarith [norm_nonneg (Y i j)]
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d =>
      Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ?_ hsub
  have hcont_nsq : Continuous (Complex.normSq : ℂ → ℝ) := Complex.continuous_normSq
  have hclosed_herm : IsClosed {Y : Matrix (Fin d) (Fin d) ℂ | Y.IsHermitian} := by
    have heq : {Y : Matrix (Fin d) (Fin d) ℂ | Y.IsHermitian} =
        ⋂ i : Fin d, ⋂ j : Fin d, {Y | star (Y j i) = Y i j} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
      constructor
      · intro h i j
        have hij := congrFun (congrFun h i) j
        simpa [Matrix.conjTranspose_apply] using hij
      · intro h; ext i j; simpa [Matrix.conjTranspose_apply] using h i j
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact Complex.continuous_conj.comp (by fun_prop)
    · fun_prop
  have hclosed_norm : IsClosed {Y : Matrix (Fin d) (Fin d) ℂ | cFrobNormSq Y = 1} := by
    refine isClosed_eq ?_ continuous_const
    unfold cFrobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      hcont_nsq.comp (by fun_prop)
  have hclosed_eig : IsClosed {Y : Matrix (Fin d) (Fin d) ℂ | AtMostRNegEig Y r} := by
    set Sball : Set (Fin (r + 1) → ℂ) := {c | ∑ j : Fin (r + 1), Complex.normSq (c j) = 1}
    have hSball_compact : IsCompact Sball := by
      have hSsub : Sball ⊆ Set.pi Set.univ fun _ : Fin (r + 1) => Metric.closedBall (0 : ℂ) 1 := by
        intro c hc j _
        have hc_eq : ∑ j' : Fin (r + 1), Complex.normSq (c j') = 1 := hc
        have h1 : Complex.normSq (c j) ≤ 1 := by
          have := Finset.single_le_sum (f := fun j' => Complex.normSq (c j'))
            (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
          linarith
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖c j‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h1
        nlinarith [norm_nonneg (c j)]
      refine (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ hSsub
      refine isClosed_eq (continuous_finsetSum _ fun j _ => hcont_nsq.comp (continuous_apply j))
        continuous_const
    have : CompactSpace Sball := isCompact_iff_compactSpace.mp hSball_compact
    have heq : {Y : Matrix (Fin d) (Fin d) ℂ | AtMostRNegEig Y r} =
        ⋂ (V : Matrix (Fin d) (Fin (r + 1)) ℂ),
        ⋂ (_ : ∀ a b : Fin (r + 1), (∑ k : Fin d, star (V k a) * V k b) = if a = b then 1 else 0),
          {Y | ∃ c : Fin (r + 1) → ℂ, c ∈ Sball ∧ 0 ≤ (star (V *ᵥ c) ⬝ᵥ Y *ᵥ (V *ᵥ c)).re} := by
      ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, AtMostRNegEig, Sball]
    rw [heq]
    refine isClosed_iInter fun V => isClosed_iInter fun _ => ?_
    let g : Matrix (Fin d) (Fin d) ℂ × Sball → Matrix (Fin d) (Fin d) ℂ := Prod.fst
    have hg_closed : IsClosedMap g := isClosedMap_fst_of_compactSpace
    let evalF : Matrix (Fin d) (Fin d) ℂ × Sball → ℝ :=
      fun p => (star (V *ᵥ p.2.1) ⬝ᵥ p.1 *ᵥ (V *ᵥ p.2.1)).re
    have hcont_F : Continuous evalF := by
      have hvec : ∀ k : Fin d, Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Sball => (V *ᵥ p.2.1) k) := by
        intro k
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
        exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
      have hmulVec : ∀ i : Fin d, Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Sball =>
          (p.1 *ᵥ (V *ᵥ p.2.1)) i) := by
        intro i
        have heq_mv : (fun p : Matrix (Fin d) (Fin d) ℂ × Sball => (p.1 *ᵥ (V *ᵥ p.2.1)) i) =
            fun p => ∑ j : Fin d, p.1 i j * (V *ᵥ p.2.1) j := rfl
        rw [heq_mv]
        refine continuous_finsetSum _ fun j _ => ?_
        have hentry : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Sball => p.1 i j) := by fun_prop
        exact hentry.mul (hvec j)
      have heval_eq : evalF = fun p =>
          ∑ i : Fin d, (star ((V *ᵥ p.2.1) i) * (p.1 *ᵥ (V *ᵥ p.2.1)) i).re := by
        funext p
        simp only [evalF, dotProduct, Pi.star_apply, Complex.re_sum]
      rw [heval_eq]
      refine continuous_finsetSum _ fun i _ =>
        Complex.continuous_re.comp ((Complex.continuous_conj.comp (hvec i)).mul (hmulVec i))
    let F : Set (Matrix (Fin d) (Fin d) ℂ × Sball) := {p | 0 ≤ evalF p}
    have hF_closed : IsClosed F := isClosed_le continuous_const hcont_F
    have himg : g '' F = {Y | ∃ c : Fin (r + 1) → ℂ, c ∈ Sball ∧
        0 ≤ (star (V *ᵥ c) ⬝ᵥ Y *ᵥ (V *ᵥ c)).re} := by
      ext Y
      simp only [Set.mem_image, F, evalF, g, Set.mem_ofPred_eq, Prod.exists, Subtype.exists]
      constructor
      · rintro ⟨Z, c, hc, hle, rfl⟩; exact ⟨c, hc, hle⟩
      · rintro ⟨c, hc, hle⟩; exact ⟨Y, c, hc, hle, rfl⟩
    rw [← himg]
    exact hg_closed F hF_closed
  exact hclosed_herm.inter (hclosed_eig.inter hclosed_norm)

/-- **Repaired Corollary 2 & Lemma 3 (Robustness under empty failure set, Sec. III Eqs. (6)–(7), App. A)**:
If `E` is rank-`r` strictly complete with **empty failure set** (`CIsRankRStrictlyComplete E r`, `d ≥ 1`),
then there exists a POVM-only constant `C_E > 0` such that for EVERY `ε ≥ 0`, EVERY `ρ₀ ≥ 0` with
`ρ₀.rank ≤ r`, EVERY `σ ≥ 0`, EVERY noisy vector `f` with `‖f - M_E[ρ₀]‖₂ ≤ ε` and
`‖f - M_E[σ]‖₂ ≤ ε`, and EVERY `X̂ ≥ 0` satisfying `‖M_E[X̂] - f‖₂ ≤ ε` (which holds for every
solution of Eq. (6) AND every least-squares minimizer of Eq. (7) since `‖M_E[X̂] - f‖₂ ≤ ‖M_E[ρ₀] - f‖₂ ≤ ε`):
1. `‖X̂ - ρ₀‖_F ≤ C_E * ε`, and
2. `‖X̂ - σ‖_F ≤ 2 * C_E * ε`. -/
public theorem corollary2_repaired_robustness {d : ℕ} {m : Type*} [Fintype m]
    (hd : 1 ≤ d) (E : CPOVMData (Fin d) m) (r : ℕ)
    (hstrict : CIsRankRStrictlyComplete E r) :
    ∃ CE : ℝ, 0 < CE ∧
      ∀ (ε : ℝ) (ρ₀ σ Xhat : Matrix (Fin d) (Fin d) ℂ) (f : m → ℝ),
        ρ₀.PosSemidef → ρ₀.rank ≤ r → σ.PosSemidef → Xhat.PosSemidef →
        vecNorm (fun μ => f μ - cMeasurementMap E ρ₀ μ) ≤ ε →
        vecNorm (fun μ => f μ - cMeasurementMap E σ μ) ≤ ε →
        vecNorm (fun μ => cMeasurementMap E Xhat μ - f μ) ≤ ε →
        cFrobNorm (Xhat - ρ₀) ≤ CE * ε ∧ cFrobNorm (Xhat - σ) ≤ 2 * CE * ε := by
  have hK_nonempty : (RobustnessCone d r).Nonempty := by
    set Y₀ : Matrix (Fin d) (Fin d) ℂ :=
      Complex.ofReal (1 / Real.sqrt (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hY0_psd : Y₀.PosSemidef := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef := Matrix.PosSemidef.one
      simpa [Y₀] using h1.smul (show (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ) by positivity)
    refine ⟨Y₀, hY0_psd.1, ?_, ?_⟩
    · have h0_psd : (0 : Matrix (Fin d) (Fin d) ℂ).PosSemidef := Matrix.PosSemidef.zero
      have h0_rank : (0 : Matrix (Fin d) (Fin d) ℂ).rank ≤ r := by simp
      simpa using psd_sub_rank_r_atMostRNegEig hY0_psd h0_psd h0_rank
    · unfold cFrobNormSq
      have hdiag : ∀ i : Fin d, ∑ j : Fin d, Complex.normSq (Y₀ i j) = 1 / (d : ℝ) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [Y₀, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Complex.normSq_ofReal]
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (d : ℝ)))]
          linarith
        · intro j _ hji; simp [Y₀, Matrix.one_apply_ne (Ne.symm hji)]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (d : ℝ) ≠ 0 by positivity]
  have hcont : Continuous (fun Y : Matrix (Fin d) (Fin d) ℂ => vecNorm (cMeasurementMap E Y)) := by
    unfold vecNorm cMeasurementMap Matrix.trace Matrix.diag
    simp_rw [Matrix.mul_apply]
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun μ _ => (continuous_pow 2).comp ?_)
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_)
    exact continuous_const.mul (by fun_prop)
  rcases (isCompact_robustnessCone d r).exists_isMinOn hK_nonempty hcont.continuousOn with
    ⟨Ymin, hYmin_mem, hYmin_min⟩
  set cE : ℝ := vecNorm (cMeasurementMap E Ymin)
  have hcE_pos : 0 < cE := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun h0 => ?_)
    have hker : cInKernel E Ymin := by
      intro μ
      have hsum0 : ∑ ν : m, (cMeasurementMap E Ymin ν) ^ 2 = 0 := by
        have hsq := congrArg (· ^ 2) h0
        dsimp only [cE, vecNorm] at hsq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        simpa using hsq
      have hμ0 : (cMeasurementMap E Ymin μ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 μ (Finset.mem_univ μ)
      exact sq_eq_zero_iff.mp hμ0
    have hYmin_ne : Ymin ≠ 0 := by
      intro hzero
      have hns := hYmin_mem.2.2
      rw [hzero, (cFrobNormSq_eq_zero_iff _).mpr rfl] at hns
      norm_num at hns
    have hge := ((carmeli_strictlyComplete_iff_kernel_inertia E r).mp hstrict Ymin hYmin_mem.1 hker hYmin_ne).2
    have hle := atMostRNegEig_implies_nNeg_le hYmin_mem.1 hYmin_mem.2.1
    omega
  -- Lemma 3 helper: any `X ≥ 0` with `‖M_E[X] - f‖₂ ≤ ε` satisfies `‖X - ρ₀‖_F ≤ (2 / cE) ε`.
  have hlemma3 : ∀ (ε : ℝ) (ρ₀ X : Matrix (Fin d) (Fin d) ℂ) (f : m → ℝ),
      ρ₀.PosSemidef → ρ₀.rank ≤ r → X.PosSemidef →
      vecNorm (fun μ => f μ - cMeasurementMap E ρ₀ μ) ≤ ε →
      vecNorm (fun μ => cMeasurementMap E X μ - f μ) ≤ ε →
      cFrobNorm (X - ρ₀) ≤ (2 / cE) * ε := by
    intro ε ρ₀ X f hρ hr hX hfρ hXf
    have hε_nn : 0 ≤ ε := le_trans (Real.sqrt_nonneg _) hfρ
    set Δ : Matrix (Fin d) (Fin d) ℂ := X - ρ₀
    by_cases hΔ : Δ = 0
    · rw [hΔ]
      have h0 : cFrobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [cFrobNorm, cFrobNormSq]
      rw [h0]; positivity
    · have hfn_pos : 0 < cFrobNorm Δ := cFrobNorm_pos hΔ
      set Y : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal (1 / cFrobNorm Δ) • Δ
      have hY_mem : Y ∈ RobustnessCone d r := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, (hX.1.sub hρ.1).eq]
        · intro V hV
          rcases psd_sub_rank_r_atMostRNegEig hX hρ hr V hV with ⟨c, hc, hq⟩
          refine ⟨c, hc, ?_⟩
          have hmv : Y *ᵥ (V *ᵥ c) = Complex.ofReal (1 / cFrobNorm Δ) • (Δ *ᵥ (V *ᵥ c)) :=
            Matrix.smul_mulVec (Complex.ofReal (1 / cFrobNorm Δ)) Δ (V *ᵥ c)
          rw [hmv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
          exact mul_nonneg (by positivity) hq
        · unfold cFrobNormSq
          have hsc : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Y i j) =
              (1 / cFrobNorm Δ) ^ 2 * cFrobNormSq Δ := by
            unfold cFrobNormSq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Y, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]; ring
          rw [hsc]
          have hsq : cFrobNorm Δ ^ 2 = cFrobNormSq Δ := Real.sq_sqrt (cFrobNormSq_nonneg Δ)
          have hne0 : cFrobNorm Δ ≠ 0 := ne_of_gt hfn_pos
          field_simp [hne0]; exact hsq.symm
      have hmin : cE ≤ vecNorm (cMeasurementMap E Y) := hYmin_min hY_mem
      have hY_norm : vecNorm (cMeasurementMap E Y) = (1 / cFrobNorm Δ) * vecNorm (cMeasurementMap E Δ) := by
        have hfun : cMeasurementMap E Y = fun μ => (1 / cFrobNorm Δ) * cMeasurementMap E Δ μ := by
          funext μ; exact cMeasurementMap_real_smul E (1 / cFrobNorm Δ) Δ μ
        rw [hfun]
        exact vecNorm_smul (1 / cFrobNorm Δ) (by positivity) (cMeasurementMap E Δ)
      have htri : vecNorm (cMeasurementMap E Δ) ≤ 2 * ε := by
        have hfun : cMeasurementMap E Δ = fun μ =>
            (cMeasurementMap E X μ - f μ) + (f μ - cMeasurementMap E ρ₀ μ) := by
          funext μ; rw [cMeasurementMap_sub]; ring
        rw [hfun]
        have hle := vecNorm_add_le (fun μ => cMeasurementMap E X μ - f μ)
          (fun μ => f μ - cMeasurementMap E ρ₀ μ)
        linarith
      have hmul : cE * cFrobNorm Δ ≤ vecNorm (cMeasurementMap E Δ) := by
        rw [hY_norm] at hmin
        have h1 := mul_le_mul_of_nonneg_right hmin (le_of_lt hfn_pos)
        have hne0 : cFrobNorm Δ ≠ 0 := ne_of_gt hfn_pos
        have h2 : (1 / cFrobNorm Δ) * vecNorm (cMeasurementMap E Δ) * cFrobNorm Δ =
            vecNorm (cMeasurementMap E Δ) := by field_simp [hne0]
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hcE_pos]
      linarith
  refine ⟨2 / cE, by positivity, fun ε ρ₀ σ Xhat f hρ hr hσ hXhat hfρ hfσ hXhatf => ?_⟩
  have h1 : cFrobNorm (Xhat - ρ₀) ≤ (2 / cE) * ε := hlemma3 ε ρ₀ Xhat f hρ hr hXhat hfρ hXhatf
  have hσf : vecNorm (fun μ => cMeasurementMap E σ μ - f μ) ≤ ε := by
    rw [vecNorm_sub_comm]; exact hfσ
  have h2 : cFrobNorm (σ - ρ₀) ≤ (2 / cE) * ε := hlemma3 ε ρ₀ σ f hρ hr hσ hfρ hσf
  have hsymm : cFrobNorm (ρ₀ - σ) = cFrobNorm (σ - ρ₀) := by
    unfold cFrobNorm cFrobNormSq; congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (ρ₀ - σ) i j = -(σ - ρ₀) i j := by simp
    rw [this, Complex.normSq_neg]
  have hdecomp : Xhat - σ = (Xhat - ρ₀) + (ρ₀ - σ) := by abel
  have htri := cFrobNorm_add_le (Xhat - ρ₀) (ρ₀ - σ)
  rw [← hdecomp, hsymm] at htri
  exact ⟨h1, by linarith⟩

/-! ## Section IV.A: Haynsworth Block Congruence, Rank Additivity, and Proposition 1 -/

/-- Complex block Hermitian matrix `[[A, Bᴴ], [B, C]]` (Eq. (10) of Sec. IV.A). -/
public def blockMat {r s : Type*} (A : Matrix r r ℂ) (B : Matrix s r ℂ) (C : Matrix s s ℂ) :
    Matrix (r ⊕ s) (r ⊕ s) ℂ :=
  Matrix.fromBlocks A Bᴴ B C

/-- Complex Schur complement `M/A = C - B A⁻¹ Bᴴ` (Eq. (11) of Sec. IV.A). -/
public noncomputable def cSchurComplement {r s : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℂ) (B : Matrix s r ℂ) (C : Matrix s s ℂ) : Matrix s s ℂ :=
  C - B * A⁻¹ * Bᴴ

/-- **Haynsworth Block Congruence Identity (Sec. IV.A, Eqs. (10)–(12))**:
When `A` is Hermitian and invertible (`IsUnit A.det`), the unit lower-triangular congruence
`L = [[I, 0], [-B A⁻¹, I]]` block-diagonalizes `[[A, Bᴴ], [B, C]]` into `[[A, 0], [0, C - B A⁻¹ Bᴴ]]`. -/
public theorem haynsworth_congruence {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix r r ℂ} (hA_herm : A.IsHermitian) (hA_unit : IsUnit A.det)
    (B : Matrix s r ℂ) (C : Matrix s s ℂ) :
    let L : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks 1 0 (-(B * A⁻¹)) 1
    L * blockMat A B C * Lᴴ = Matrix.fromBlocks A 0 0 (cSchurComplement A B C) := by
  intro L
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAinv_herm : (A⁻¹)ᴴ = A⁻¹ := by
    have h1 : A⁻¹ * A = 1 := hAinvA
    have h2 : Aᴴ * (A⁻¹)ᴴ = 1 := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose h1
    rw [hA_herm.eq] at h2
    calc
      (A⁻¹)ᴴ = 1 * (A⁻¹)ᴴ := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * (A⁻¹)ᴴ := by rw [hAinvA]
      _ = A⁻¹ * (A * (A⁻¹)ᴴ) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * 1 := by rw [h2]
      _ = A⁻¹ := Matrix.mul_one _
  have hLh : Lᴴ = Matrix.fromBlocks 1 (-(A⁻¹ * Bᴴ)) 0 1 := by
    simp only [L, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hAinv_herm]
  unfold blockMat cSchurComplement
  rw [hLh, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp [← Matrix.mul_assoc, hAAinv]
  · simp [Matrix.mul_assoc, hAinvA]
  · have hBA : B * A⁻¹ * A = B := by rw [Matrix.mul_assoc, hAinvA, Matrix.mul_one]
    simp [hBA, sub_eq_add_neg, add_comm]

/-- **Haynsworth Rank Additivity (Eq. (13) of Sec. IV.A)**:
For any block matrix `M = [[A, Bᴴ], [B, C]]` with Hermitian invertible `A`,
`Rank(M) = Rank(A) + Rank(M / A)`. -/
public theorem haynsworth_rank_additivity {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix r r ℂ} (hA_herm : A.IsHermitian) (hA_unit : IsUnit A.det)
    (B : Matrix s r ℂ) (C : Matrix s s ℂ) :
    (blockMat A B C).rank = A.rank + (cSchurComplement A B C).rank := by
  let L : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks 1 0 (-(B * A⁻¹)) 1
  let Linv : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks 1 0 (B * A⁻¹) 1
  have hL_unit : IsUnit L := by
    refine ⟨⟨L, Linv, ?_, ?_⟩, rfl⟩
    · simp [L, Linv, Matrix.fromBlocks_multiply]
    · simp [L, Linv, Matrix.fromBlocks_multiply]
  have hLh_unit : IsUnit Lᴴ := by
    refine ⟨⟨Lᴴ, Linvᴴ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.conjTranspose_mul]
      have : Linv * L = 1 := by simp [L, Linv, Matrix.fromBlocks_multiply]
      rw [this, Matrix.conjTranspose_one]
    · rw [← Matrix.conjTranspose_mul]
      have : L * Linv = 1 := by simp [L, Linv, Matrix.fromBlocks_multiply]
      rw [this, Matrix.conjTranspose_one]
  have hcong := haynsworth_congruence hA_herm hA_unit B C
  have hrank_cong : (L * blockMat A B C * Lᴴ).rank = (blockMat A B C).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hLh_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit)]
  rw [← hrank_cong, hcong]
  -- Rank of block-diagonal matrix `fromBlocks A 0 0 D` equals `A.rank + D.rank`.
  set D := cSchurComplement A B C
  set BD : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks A (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) D
  have hmul_inl : ∀ (x : r ⊕ s → ℂ) (i : r), (BD *ᵥ x) (Sum.inl i) = (A *ᵥ (x ∘ Sum.inl)) i := by
    intro x i
    simp [BD, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have hmul_inr : ∀ (x : r ⊕ s → ℂ) (j : s), (BD *ᵥ x) (Sum.inr j) = (D *ᵥ (x ∘ Sum.inr)) j := by
    intro x j
    simp [BD, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  let e : LinearMap.range BD.mulVecLin ≃ₗ[ℂ]
      LinearMap.range A.mulVecLin × LinearMap.range D.mulVecLin :=
    { toFun := fun ⟨y, hy⟩ =>
        (⟨y ∘ Sum.inl, by
          rcases hy with ⟨x, hx⟩
          exact ⟨x ∘ Sum.inl, by funext i; simpa [Matrix.mulVecLin_apply, hmul_inl] using congrFun hx (Sum.inl i)⟩⟩,
         ⟨y ∘ Sum.inr, by
          rcases hy with ⟨x, hx⟩
          exact ⟨x ∘ Sum.inr, by funext j; simpa [Matrix.mulVecLin_apply, hmul_inr] using congrFun hx (Sum.inr j)⟩⟩)
      invFun := fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ =>
        ⟨Sum.elim y₁ y₂, by
          rcases hy₁ with ⟨x₁, hx₁⟩
          rcases hy₂ with ⟨x₂, hx₂⟩
          refine ⟨Sum.elim x₁ x₂, ?_⟩
          funext k
          cases k with
          | inl i =>
            change (BD *ᵥ Sum.elim x₁ x₂) (Sum.inl i) = y₁ i
            rw [hmul_inl]; simpa [Matrix.mulVecLin_apply] using congrFun hx₁ i
          | inr j =>
            change (BD *ᵥ Sum.elim x₁ x₂) (Sum.inr j) = y₂ j
            rw [hmul_inr]; simpa [Matrix.mulVecLin_apply] using congrFun hx₂ j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨y, _⟩ => Subtype.ext (by funext k; cases k <;> rfl)
      right_inv := fun ⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  change Module.finrank ℂ (LinearMap.range BD.mulVecLin) = A.rank + D.rank
  rw [e.finrank_eq, Module.finrank_prod]
  rfl

/-- **Schur Complement PSD Equivalence (Sec. IV.A)**:
When `A` is positive definite (`A > 0`), `[[A, Bᴴ], [B, C]] ≥ 0` if and only if `C - B A⁻¹ Bᴴ ≥ 0`. -/
public theorem schur_posSemidef_iff {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix r r ℂ} (hA : A.PosDef) (B : Matrix s r ℂ) (C : Matrix s s ℂ) :
    (blockMat A B C).PosSemidef ↔ (cSchurComplement A B C).PosSemidef := by
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set L : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks 1 0 (-(B * A⁻¹)) 1
  set Linv : Matrix (r ⊕ s) (r ⊕ s) ℂ := Matrix.fromBlocks 1 0 (B * A⁻¹) 1
  have hLLinv : Linv * L = 1 := by simp [L, Linv, Matrix.fromBlocks_multiply]
  have hcong : L * blockMat A B C * Lᴴ = Matrix.fromBlocks A 0 0 (cSchurComplement A B C) :=
    haynsworth_congruence hA.1 hA_unit B C
  have hinv_cong : Linv * Matrix.fromBlocks A 0 0 (cSchurComplement A B C) * Linvᴴ = blockMat A B C := by
    rw [← hcong]
    have h1 : Linv * (L * blockMat A B C * Lᴴ) * Linvᴴ =
        (Linv * L) * blockMat A B C * (Linv * L)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, hLLinv, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  set D := cSchurComplement A B C
  have hdiag_iff : (Matrix.fromBlocks A (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) D).PosSemidef ↔ D.PosSemidef := by
    constructor
    · intro hBD
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j
        have h := congrFun (congrFun hBD.1 (Sum.inr i)) (Sum.inr j)
        simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks] using h
      · intro v
        have h := hBD.dotProduct_mulVec_nonneg (Sum.elim (0 : r → ℂ) v)
        have heq : star (Sum.elim (0 : r → ℂ) v) ⬝ᵥ
            (Matrix.fromBlocks A (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) D) *ᵥ Sum.elim (0 : r → ℂ) v =
            star v ⬝ᵥ D *ᵥ v := by
          simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks]
        rwa [heq] at h
    · intro hD
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.1.eq, hD.1.eq,
          Matrix.conjTranspose_zero]
      · intro x
        have heq : star x ⬝ᵥ
            (Matrix.fromBlocks A (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) D) *ᵥ x =
            (star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl)) +
            (star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr)) := by
          simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Function.comp_apply]
        rw [heq]
        exact add_nonneg (hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
          (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  constructor
  · intro hM
    apply hdiag_iff.mp
    rw [← hcong]
    exact hM.mul_mul_conjTranspose_same L
  · intro hD
    rw [← hinv_cong]
    exact (hdiag_iff.mpr hD).mul_mul_conjTranspose_same Linv

/-- **Proposition 1 (Sec. IV.A, p. 7)**:
Suppose a PSD matrix `ρ = [[A, Bᴴ], [B, C]]` has positive-definite leading `r × r` block `A`
and vanishing Schur complement `ρ / A = C - B A⁻¹ Bᴴ = 0` (so `ρ` has rank `r`).
If another PSD matrix `σ = [[A, Bᴴ], [B, C + V]]` agrees with `ρ` on `A`, `B`, AND on all
diagonal entries (so `V.trace = 0`), then `V = 0`, hence `σ = ρ`. -/
public theorem proposition1_ep_povm_strict_completion {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix r r ℂ} (hA : A.PosDef) (B : Matrix s r ℂ) (C V : Matrix s s ℂ)
    (hschur_zero : cSchurComplement A B C = 0)
    (hσ_psd : (blockMat A B (C + V)).PosSemidef)
    (hV_trace : V.trace = 0) :
    V = 0 ∧ blockMat A B (C + V) = blockMat A B C := by
  have hsc_add : cSchurComplement A B (C + V) = V := by
    unfold cSchurComplement at hschur_zero ⊢
    rw [show C + V - B * A⁻¹ * Bᴴ = (C - B * A⁻¹ * Bᴴ) + V by abel, hschur_zero, zero_add]
  have hV_psd : V.PosSemidef := by
    rw [← hsc_add]
    exact (schur_posSemidef_iff hA B (C + V)).mp hσ_psd
  have hV_zero : V = 0 := hV_psd.trace_eq_zero_iff.mp hV_trace
  exact ⟨hV_zero, by rw [hV_zero, add_zero]⟩

/-! ## Appendix B.1–B.2: Repaired Flammia Rank-`r` EP-POVM & Goyeneche `4r + 1` Bases -/

/-- **Repaired Rank-`r` Flammia EP-POVM Element Counts (Appendix B.1, repaired Eqs. (B1) & (B3))**:
For `1 ≤ r ≤ d`:
1. Summing over `k ∈ {0, …, r - 1}` and `n ∈ {k + 1, …, d - 1}` gives `r` diagonal elements `E_k`,
   `2 * ∑_{k=0}^{r-1} (d - 1 - k)` off-diagonal elements `E_{k,n}^±`, and `1` normalization element
   `E_norm`, totaling exactly `(2 * d - r) * r + 1` POVM elements.
2. In the nested form (repaired Eq. (B3)), there are `r` POVMs (`k = 0, …, r - 1`), and the `k`-th
   POVM has `1 + 2 * (d - 1 - k) + 1 = 2 * (d - k)` elements. -/
public theorem flammia_rank_r_element_count (d r : ℕ) (hr : r ≤ d) :
    (r + 2 * (∑ k ∈ Finset.range r, (d - 1 - k)) + 1 = (2 * d - r) * r + 1) ∧
    (∀ k < r, 1 + 2 * (d - 1 - k) + 1 = 2 * (d - k)) := by
  refine ⟨?_, fun k hk => by omega⟩
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ d := Nat.le_of_succ_le hr
    have hih := ih hm
    rw [Finset.sum_range_succ]
    have hstep : (2 * d - (m + 1)) * (m + 1) + 1 =
        (2 * d - m) * m + 1 + 1 + 2 * (d - 1 - m) := by
      have h1 : 2 * d - m = (2 * d - (m + 1)) + 1 := by omega
      have h2 : (2 * d - (m + 1)) * (m + 1) = (2 * d - (m + 1)) * m + (2 * d - (m + 1)) := by ring
      have h3 : (2 * d - m) * m = (2 * d - (m + 1)) * m + m := by rw [h1]; ring
      omega
    omega

/-- **Goyeneche Off-Diagonal Recovery Identity (Sec. IV.A Eq. (9) & App. B.2)**:
For any Hermitian matrix `ρ` and distinct basis indices `j, k`, measuring the four projectors
`|x±⟩ = (|j⟩ ± |k⟩) / √2` and `|y±⟩ = (|j⟩ ± i |k⟩) / √2` recovers the exact complex entry
`ρ j k = (1 / 2) * ((p⁺ - p⁻) - i (p⁺ⁱ - p⁻ⁱ))`. -/
public theorem goyeneche_offdiag_recovery {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (_hρ : ρ.IsHermitian) {j k : Fin d} (hjk : j ≠ k) :
    let xP : Fin d → ℂ := fun a => if a = j then 1 / Real.sqrt 2 else if a = k then 1 / Real.sqrt 2 else 0
    let xM : Fin d → ℂ := fun a => if a = j then 1 / Real.sqrt 2 else if a = k then -(1 / Real.sqrt 2) else 0
    let yP : Fin d → ℂ := fun a => if a = j then 1 / Real.sqrt 2 else if a = k then Complex.I / Real.sqrt 2 else 0
    let yM : Fin d → ℂ := fun a => if a = j then 1 / Real.sqrt 2 else if a = k then -(Complex.I / Real.sqrt 2) else 0
    let pP : ℂ := star xP ⬝ᵥ ρ *ᵥ xP
    let pM : ℂ := star xM ⬝ᵥ ρ *ᵥ xM
    let pPi : ℂ := star yP ⬝ᵥ ρ *ᵥ yP
    let pMi : ℂ := star yM ⬝ᵥ ρ *ᵥ yM
    (1 / 2 : ℂ) * ((pP - pM) - Complex.I * (pPi - pMi)) = ρ j k := by
  intro xP xM yP yM pP pM pPi pMi
  have h2sum : ∀ (u : Fin d → ℂ), (∀ a, a ≠ j → a ≠ k → u a = 0) →
      star u ⬝ᵥ ρ *ᵥ u =
        star (u j) * ρ j j * u j + star (u j) * ρ j k * u k +
        star (u k) * ρ k j * u j + star (u k) * ρ k k * u k := by
    intro u hu
    have hsum2 : ∀ f : Fin d → ℂ, (∀ a, a ≠ j → a ≠ k → f a = 0) →
        ∑ a : Fin d, f a = f j + f k := by
      intro f hf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ a ∈ (Finset.univ.erase j).erase k, f a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h1 := Finset.mem_erase.mp ha
        have h2 := Finset.mem_erase.mp h1.2
        exact hf a h2.1 h1.1
      rw [hrest, add_zero]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [hsum2 _ (fun a haj hak => by simp [hu a haj hak])]
    rw [hsum2 _ (fun a haj hak => by simp [hu a haj hak])]
    rw [hsum2 _ (fun a haj hak => by simp [hu a haj hak])]
    ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpP : pP = (1 / 2 : ℂ) * (ρ j j + ρ j k + ρ k j + ρ k k) := by
    dsimp only [pP]
    rw [h2sum xP (fun a haj hak => by simp [xP, haj, hak])]
    simp only [xP, ↓reduceIte, Ne.symm hjk, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
    field_simp [hne]; rw [hsq]; ring
  have hpM : pM = (1 / 2 : ℂ) * (ρ j j - ρ j k - ρ k j + ρ k k) := by
    dsimp only [pM]
    rw [h2sum xM (fun a haj hak => by simp [xM, haj, hak])]
    simp only [xM, ↓reduceIte, Ne.symm hjk, Complex.star_def, map_neg, map_div₀, map_one, Complex.conj_ofReal]
    field_simp [hne]; rw [hsq]; ring
  have hpPi : pPi = (1 / 2 : ℂ) * (ρ j j + Complex.I * ρ j k - Complex.I * ρ k j + ρ k k) := by
    dsimp only [pPi]
    rw [h2sum yP (fun a haj hak => by simp [yP, haj, hak])]
    simp only [yP, ↓reduceIte, Ne.symm hjk, map_div₀, map_one, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    field_simp [hne]; rw [hsq]; linear_combination -2 * ρ k k * hI2
  have hpMi : pMi = (1 / 2 : ℂ) * (ρ j j - Complex.I * ρ j k + Complex.I * ρ k j + ρ k k) := by
    dsimp only [pMi]
    rw [h2sum yM (fun a haj hak => by simp [yM, haj, hak])]
    simp only [yM, ↓reduceIte, Ne.symm hjk, map_neg, map_div₀, map_one, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    field_simp [hne]; rw [hsq]; linear_combination -2 * ρ k k * hI2
  rw [hpP, hpM, hpPi, hpMi]
  linear_combination (-(ρ j k - ρ k j) / 2) * hI2

/-- **Goyeneche Algorithm 1 Alternating `2^Z` Perfect-Matching Decomposition (App. B.2, `r < d / 2`)**:
For any power-of-two dimension `d = 2 ^ m` (`m ≥ 2`) and any diagonal shift `1 ≤ k < d / 2`,
let `Z = k.factorization 2` and `ℓ = 2 ^ Z`. Then partitioning `Fin d` into
`S₁ = {i : (i.val / ℓ) % 2 = 0}` and `S₂ = {i : (i.val / ℓ) % 2 = 1}` has the property that
the modular shift `i ↦ (i + k) mod d` flips the parity `(i / ℓ) % 2` on EVERY `i ∈ Fin d`!
Consequently, the pairs `{(i, (i + k) mod d) : i ∈ S₁}` and `{(i, (i + k) mod d) : i ∈ S₂}`
each partition `Fin d` into `d / 2` pairwise-disjoint 2-element blocks, and are strictly
distinct from each other (`k ≠ d - k`), yielding `4 r + 1` distinct orthonormal bases for all `r < d / 2`. -/
public theorem goyeneche_algorithm1_valid_pairing (m k : ℕ) (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m / 2) :
    let d := 2 ^ m
    let Z := k.factorization 2
    let ℓ := 2 ^ Z
    ℓ ∣ k ∧ Odd (k / ℓ) ∧ 2 * ℓ ∣ d ∧
    (∀ i : ℕ, i < d → (((i + k) % d) / ℓ) % 2 ≠ (i / ℓ) % 2) ∧
    (k ≠ d - k) := by
  intro d Z ℓ
  have hk_ne : k ≠ 0 := by omega
  have hℓ_dvd_k : ℓ ∣ k := Nat.ordProj_dvd k 2
  have hℓ_pos : 0 < ℓ := Nat.pow_pos (by norm_num : 0 < 2)
  have hodd : Odd (k / ℓ) := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ k / ℓ := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow_dvd : 2 ^ (Z + 1) ∣ k := by
      rcases h2dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : ℓ * (k / ℓ) = k := Nat.mul_div_cancel' hℓ_dvd_k
      rw [pow_succ, mul_assoc, ← hq, h1]
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_ne).mp hpow_dvd
    omega
  have hZ_lt : Z + 1 ≤ m := by
    have hℓ_le_k : ℓ ≤ k := Nat.le_of_dvd (by omega) hℓ_dvd_k
    have h2m_div : 2 ^ m / 2 = 2 ^ (m - 1) := by
      have : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [this, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
    have hlt_pow : 2 ^ Z < 2 ^ (m - 1) := by omega
    have hZ_lt_m1 : Z < m - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
    omega
  have h2ℓ_dvd_d : 2 * ℓ ∣ d := by
    have : 2 * ℓ = 2 ^ (Z + 1) := by rw [pow_succ, mul_comm]
    rw [this]
    exact Nat.pow_dvd_pow 2 hZ_lt
  refine ⟨hℓ_dvd_k, hodd, h2ℓ_dvd_d, ?_, ?_⟩
  · intro i _
    rcases hℓ_dvd_k with ⟨q, hq⟩
    have hq_eq : q = k / ℓ := by rw [hq, Nat.mul_div_cancel_left q hℓ_pos]
    rcases h2ℓ_dvd_d with ⟨t, ht⟩
    have hmod_div : ∀ x : ℕ, ((x % d) / ℓ) % 2 = (x / ℓ) % 2 := by
      intro x
      have hx : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
      have h1 : x / ℓ = 2 * (t * (x / d)) + (x % d) / ℓ := by
        have hmul : d * (x / d) = ℓ * (2 * (t * (x / d))) := by rw [ht]; ring
        conv_lhs => rw [hx, hmul]
        rw [Nat.mul_add_div hℓ_pos]
      rw [h1, Nat.mul_add_mod]
    rw [hmod_div (i + k)]
    have hadd_div : (i + k) / ℓ = i / ℓ + q := by
      rw [hq, add_comm, Nat.mul_add_div hℓ_pos, add_comm]
    rw [hadd_div]
    have hq_odd : q % 2 = 1 := by rw [hq_eq]; exact Nat.odd_iff.mp hodd
    omega
  · have h2m_div : 2 ^ m / 2 = 2 ^ (m - 1) := by
      have : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [this, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
    have hd_eq : d = 2 * (2 ^ (m - 1)) := by
      dsimp [d]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

/-! ## Separated Source Errata (`e001`, `e002`, `e003`) -/

/-- Explicit `d = 3` rank-1 strictly-complete Flammia EP-POVM (with failure set `ρ_{0,0} = 0`),
built from scaled computational-basis projectors (`|0⟩⟨0|, |1⟩⟨1|, |2⟩⟨2|`) and off-diagonal
probing effects for `ρ_{0,1}` and `ρ_{0,2}`, plus the positive remainder `E_norm = I - ∑ E_j`. -/
private noncomputable def flammia3POVM : CPOVMData (Fin 3) (Fin 8) where
  effect := fun μ =>
    let sc : ℂ := (1 / 16 : ℂ)
    match μ.val with
    | 0 => sc • Matrix.of fun i j : Fin 3 => if i = 0 ∧ j = 0 then (1 : ℂ) else 0
    | 1 => sc • Matrix.of fun i j : Fin 3 => if i = 1 ∧ j = 1 then (1 : ℂ) else 0
    | 2 => sc • Matrix.of fun i j : Fin 3 => if i = 2 ∧ j = 2 then (1 : ℂ) else 0
    | 3 => sc • Matrix.of fun i j : Fin 3 =>
        if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 : ℂ) else 0
    | 4 => sc • Matrix.of fun i j : Fin 3 =>
        if i = 0 ∧ j = 0 then (1 : ℂ)
        else if i = 1 ∧ j = 1 then 1
        else if i = 0 ∧ j = 1 then -Complex.I
        else if i = 1 ∧ j = 0 then Complex.I
        else 0
    | 5 => sc • Matrix.of fun i j : Fin 3 =>
        if (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) then (1 : ℂ) else 0
    | 6 => sc • Matrix.of fun i j : Fin 3 =>
        if i = 0 ∧ j = 0 then (1 : ℂ)
        else if i = 2 ∧ j = 2 then 1
        else if i = 0 ∧ j = 2 then -Complex.I
        else if i = 2 ∧ j = 0 then Complex.I
        else 0
    | _ =>
        1 - (
          sc • Matrix.of (fun i j : Fin 3 => if i = 0 ∧ j = 0 then (1 : ℂ) else 0) +
          sc • Matrix.of (fun i j : Fin 3 => if i = 1 ∧ j = 1 then (1 : ℂ) else 0) +
          sc • Matrix.of (fun i j : Fin 3 => if i = 2 ∧ j = 2 then (1 : ℂ) else 0) +
          sc • Matrix.of (fun i j : Fin 3 => if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 : ℂ) else 0) +
          sc • Matrix.of (fun i j : Fin 3 =>
            if i = 0 ∧ j = 0 then (1 : ℂ)
            else if i = 1 ∧ j = 1 then 1
            else if i = 0 ∧ j = 1 then -Complex.I
            else if i = 1 ∧ j = 0 then Complex.I
            else 0) +
          sc • Matrix.of (fun i j : Fin 3 => if (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) then (1 : ℂ) else 0) +
          sc • Matrix.of (fun i j : Fin 3 =>
            if i = 0 ∧ j = 0 then (1 : ℂ)
            else if i = 2 ∧ j = 2 then 1
            else if i = 0 ∧ j = 2 then -Complex.I
            else if i = 2 ∧ j = 0 then Complex.I
            else 0))

private def rank1Mat (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => v i * star (v j)

private theorem rank1Mat_posSemidef (v : Fin 3 → ℂ) : (rank1Mat v).PosSemidef := by
  let C : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ => v i
  have hM : rank1Mat v = C * Cᴴ := by
    ext i j; simp [rank1Mat, C, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hM]
  exact Matrix.posSemidef_self_mul_conjTranspose C

private theorem flammia3POVM_isPOVM : CIsPOVM flammia3POVM := by
  have hpsd_rank1 : ∀ (v : Fin 3 → ℂ),
      (((1 / 16 : ℝ) : ℂ) • rank1Mat v).PosSemidef := fun v => by
    rw [show (((1 / 16 : ℝ) : ℂ) • rank1Mat v) = (1 / 16 : ℝ) • rank1Mat v by
      ext i j; simp [Complex.real_smul]]
    exact (rank1Mat_posSemidef v).smul (by norm_num)
  refine ⟨fun μ => ?_, ?_⟩
  · fin_cases μ
    · convert hpsd_rank1 ![1, 0, 0] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![0, 1, 0] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![0, 0, 1] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![1, 1, 0] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![1, Complex.I, 0] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![1, 0, 1] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · convert hpsd_rank1 ![1, 0, Complex.I] using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM, rank1Mat]
    · change (flammia3POVM.effect 7).PosSemidef
      have hE7_eq : flammia3POVM.effect 7 =
          Matrix.of ![![(11 / 16 : ℂ), -(1 - Complex.I) / 16, -(1 - Complex.I) / 16],
                      ![-(1 + Complex.I) / 16, 13 / 16, 0],
                      ![-(1 + Complex.I) / 16, 0, 13 / 16]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [flammia3POVM] <;> ring
      rw [hE7_eq]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
      · intro x
        have hval : (star x ⬝ᵥ
            (Matrix.of ![![(11 / 16 : ℂ), -(1 - Complex.I) / 16, -(1 - Complex.I) / 16],
                         ![-(1 + Complex.I) / 16, 13 / 16, 0],
                         ![-(1 + Complex.I) / 16, 0, 13 / 16]]) *ᵥ x) =
            Complex.ofReal (
              (7 / 16 : ℝ) * Complex.normSq (x 0) +
              (12 / 16 : ℝ) * Complex.normSq (x 1) +
              (12 / 16 : ℝ) * Complex.normSq (x 2) +
              (1 / 16 : ℝ) * Complex.normSq ((1 + Complex.I) * x 0 - x 1) +
              (1 / 16 : ℝ) * Complex.normSq ((1 + Complex.I) * x 0 - x 2)) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Complex.star_def]
          apply Complex.ext
          · simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
          · simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
        rw [hval, Complex.le_def]
        refine ⟨?_, rfl⟩
        simp only [Complex.zero_re, Complex.ofReal_re]
        have h0 := Complex.normSq_nonneg (x 0)
        have h1 := Complex.normSq_nonneg (x 1)
        have h2 := Complex.normSq_nonneg (x 2)
        have h3 := Complex.normSq_nonneg ((1 + Complex.I) * x 0 - x 1)
        have h4 := Complex.normSq_nonneg ((1 + Complex.I) * x 0 - x 2)
        linarith
  · ext i j
    simp only [Fin.sum_univ_eight, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> simp [flammia3POVM]

private theorem flammia3_meas_eval (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian) :
    cMeasurementMap flammia3POVM A 0 = (A 0 0).re / 16 ∧
    cMeasurementMap flammia3POVM A 1 = (A 1 1).re / 16 ∧
    cMeasurementMap flammia3POVM A 2 = (A 2 2).re / 16 ∧
    cMeasurementMap flammia3POVM A 3 = ((A 0 0).re + (A 1 1).re + 2 * (A 0 1).re) / 16 ∧
    cMeasurementMap flammia3POVM A 4 = ((A 0 0).re + (A 1 1).re - 2 * (A 0 1).im) / 16 ∧
    cMeasurementMap flammia3POVM A 5 = ((A 0 0).re + (A 2 2).re + 2 * (A 0 2).re) / 16 ∧
    cMeasurementMap flammia3POVM A 6 = ((A 0 0).re + (A 2 2).re - 2 * (A 0 2).im) / 16 := by
  have h10 : A 1 0 = star (A 0 1) := by
    have := congrFun (congrFun hA 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h20 : A 2 0 = star (A 0 2) := by
    have := congrFun (congrFun hA 2) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, h10]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, h10]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, h20]; ring
  · simp [cMeasurementMap, flammia3POVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, h20]; ring

private theorem flammia3_meas_7 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cMeasurementMap flammia3POVM A 7 =
      A.trace.re - (∑ μ ∈ (Finset.univ.erase (7 : Fin 8)), cMeasurementMap flammia3POVM A μ) := by
  have hsum_all : ∑ μ : Fin 8, cMeasurementMap flammia3POVM A μ = A.trace.re := by
    have hsumE : ∑ μ : Fin 8, flammia3POVM.effect μ = 1 := flammia3POVM_isPOVM.2
    have h1 : ∑ μ : Fin 8, (flammia3POVM.effect μ * A).trace = ((∑ μ : Fin 8, flammia3POVM.effect μ) * A).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    rw [hsumE, Matrix.one_mul] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    exact hre
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (7 : Fin 8))] at hsum_all
  linarith

private theorem flammia3POVM_strict_outside_failure
    (ρ X : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.PosSemidef) (hX : X.PosSemidef)
    (hr : ρ.rank ≤ 1) (hρ00 : 0 < (ρ 0 0).re)
    (hmap : cMeasurementMap flammia3POVM ρ = cMeasurementMap flammia3POVM X) :
    ρ = X := by
  have hdiag_im : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ), A.IsHermitian → ∀ i, (A i i).im = 0 := by
    intro A hA i
    have h := congrArg Complex.im (congrFun (congrFun hA i) i)
    simp [Matrix.conjTranspose_apply] at h; linarith
  set Δ : Matrix (Fin 3) (Fin 3) ℂ := X - ρ
  have hΔ_herm : Δ.IsHermitian := hX.1.sub hρ.1
  have heq_entry : ∀ μ : Fin 8, cMeasurementMap flammia3POVM Δ μ = 0 := fun μ => by
    rw [cMeasurementMap_sub, congrFun hmap μ, sub_self]
  rcases flammia3_meas_eval Δ hΔ_herm with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6⟩
  have h0re : (Δ 0 0).re = 0 := by linarith [heq_entry 0]
  have h1re : (Δ 1 1).re = 0 := by linarith [heq_entry 1]
  have h2re : (Δ 2 2).re = 0 := by linarith [heq_entry 2]
  have hΔ00 : Δ 0 0 = 0 := Complex.ext h0re (hdiag_im Δ hΔ_herm 0)
  have hΔ11 : Δ 1 1 = 0 := Complex.ext h1re (hdiag_im Δ hΔ_herm 1)
  have hΔ22 : Δ 2 2 = 0 := Complex.ext h2re (hdiag_im Δ hΔ_herm 2)
  have hΔ01 : Δ 0 1 = 0 :=
    Complex.ext (by rw [Complex.zero_re]; linarith [heq_entry 3])
      (by rw [Complex.zero_im]; linarith [heq_entry 4])
  have hΔ02 : Δ 0 2 = 0 :=
    Complex.ext (by rw [Complex.zero_re]; linarith [heq_entry 5])
      (by rw [Complex.zero_im]; linarith [heq_entry 6])
  have hΔ10 : Δ 1 0 = 0 := by
    have := congrFun (congrFun hΔ_herm 1) 0
    simpa [Matrix.conjTranspose_apply, hΔ01] using this.symm
  have hΔ20 : Δ 2 0 = 0 := by
    have := congrFun (congrFun hΔ_herm 2) 0
    simpa [Matrix.conjTranspose_apply, hΔ02] using this.symm
  have hρ00_ne : ρ 0 0 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hρ00; linarith
  have hρ_rank1_entry : ∀ i j : Fin 3, ρ i j * ρ 0 0 = ρ i 0 * ρ 0 j := by
    intro i j
    set col0 : Fin 3 → ℂ := ρ *ᵥ Pi.single 0 1
    have hcol0_ne : col0 ≠ 0 := fun h => hρ00_ne (by
      have := congrFun h 0; simpa [col0, Matrix.mulVec_single] using this)
    have hcol_span : ∀ k : Fin 3, ∃ c : ℂ, ρ *ᵥ Pi.single k 1 = c • col0 := by
      intro k
      by_contra hnot
      have hli : LinearIndependent ℂ ![col0, ρ *ᵥ Pi.single k 1] := by
        refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
        by_cases ht : t = 0
        · subst ht; simp only [zero_smul, add_zero] at hst
          exact ⟨(smul_eq_zero.mp hst).resolve_right hcol0_ne, rfl⟩
        · exfalso; apply hnot; refine ⟨-(t⁻¹ * s), ?_⟩
          have h1 : t • (ρ *ᵥ Pi.single k 1) = (-s) • col0 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hst
          calc
            ρ *ᵥ Pi.single k 1 = t⁻¹ • (t • (ρ *ᵥ Pi.single k 1)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = t⁻¹ • ((-s) • col0) := by rw [h1]
            _ = (-(t⁻¹ * s)) • col0 := by rw [smul_smul]; ring_nf
      have hrange_le : Submodule.span ℂ (Set.range ![col0, ρ *ᵥ Pi.single k 1]) ≤
          LinearMap.range ρ.mulVecLin := by
        rw [Submodule.span_le]
        rintro v ⟨a, rfl⟩
        fin_cases a
        · exact ⟨Pi.single 0 1, rfl⟩
        · exact ⟨Pi.single k 1, rfl⟩
      have h2le : 2 ≤ ρ.rank := by
        calc
          2 = Fintype.card (Fin 2) := by simp
          _ = Module.finrank ℂ (Submodule.span ℂ (Set.range ![col0, ρ *ᵥ Pi.single k 1])) :=
              (finrank_span_eq_card hli).symm
          _ ≤ Module.finrank ℂ (LinearMap.range ρ.mulVecLin) := Submodule.finrank_mono hrange_le
          _ = ρ.rank := rfl
      omega
    rcases hcol_span j with ⟨c, hc⟩
    have h0 := congrFun hc 0
    have hi := congrFun hc i
    simp only [col0, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h0 hi
    rw [hi, h0]; ring
  have hΔ12 : Δ 1 2 = 0 := by
    set z : ℂ := -Δ 1 2
    set v : Fin 3 → ℂ := ![-(ρ 0 1 * z + ρ 0 2) / ρ 0 0, z, 1]
    have hqρ : (star v ⬝ᵥ ρ *ᵥ v) = 0 := by
      have hρv : ρ *ᵥ v = 0 := by
        funext i
        apply mul_right_cancel₀ hρ00_ne
        simp only [Pi.zero_apply, zero_mul]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have h1 := hρ_rank1_entry i 1
        have h2 := hρ_rank1_entry i 2
        field_simp [hρ00_ne]
        linear_combination z * h1 + h2
      rw [hρv, dotProduct_zero]
    have hqX_nn : 0 ≤ (star v ⬝ᵥ X *ᵥ v).re := by simpa using hX.re_dotProduct_nonneg v
    have hqΔ : star v ⬝ᵥ Δ *ᵥ v = star v ⬝ᵥ X *ᵥ v := by
      rw [show Δ = X - ρ from rfl, Matrix.sub_mulVec, dotProduct_sub, hqρ, sub_zero]
    have hΔ21 : Δ 2 1 = star (Δ 1 2) := by
      have := congrFun (congrFun hΔ_herm 2) 1
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hqΔ_eval : (star v ⬝ᵥ Δ *ᵥ v).re = -2 * Complex.normSq (Δ 1 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, v,
        hΔ00, hΔ11, hΔ22, hΔ01, hΔ10, hΔ02, hΔ20, hΔ21, z, Complex.normSq_apply]
      ring
    have hns_nn : 0 ≤ Complex.normSq (Δ 1 2) := Complex.normSq_nonneg _
    have hns_0 : Complex.normSq (Δ 1 2) = 0 := by linarith [hqΔ ▸ hqX_nn]
    exact Complex.normSq_eq_zero.mp hns_0
  have hΔ21 : Δ 2 1 = 0 := by
    have := congrFun (congrFun hΔ_herm 2) 1
    simpa [Matrix.conjTranspose_apply, hΔ12] using this.symm
  ext i j
  have hij : Δ i j = 0 := by fin_cases i <;> fin_cases j <;> assumption
  exact (sub_eq_zero.mp hij).symm

/-- **Erratum `e001` (PDF p. 4 Corollary 2 & pp. 9–10 Appendix A Lemma 3)**:
Definition 2 permits a nonempty measure-zero failure set, and the paper applies Corollary 2 and
Lemma 3 to rank-`r` strictly-complete EP-POVMs with nonempty failure sets.
For the explicit `d = 3` rank-1 strictly-complete Flammia EP-POVM `E = flammia3POVM` (which IS a
valid POVM and IS rank-1 strictly complete for EVERY rank-1 PSD matrix outside the failure set
`ρ_{0,0} = 0`): for EVERY purported POVM-only constant `C_E > 0`, there exist a rank-1 density
matrix `ρ₀` with `(ρ₀ 0 0).re > 0` (strictly OUTSIDE the failure set!), a PSD density matrix `X`,
and `ε > 0` with `f = M_E[X]` such that `‖f - M_E[ρ₀]‖₂ ≤ ε` and `‖M_E[X] - f‖₂ = 0 ≤ ε`
(so `X` is an exact global minimizer of Eq. (7) and feasible for Eq. (6)), YET
`‖X - ρ₀‖_F > C_E * ε`. This refutes Lemma 3 and Corollary 2 whenever the failure set is nonempty. -/
public theorem erratum_e001_corollary2_lemma3_counterexample :
    ∃ E : CPOVMData (Fin 3) (Fin 8),
      CIsPOVM E ∧
      (∀ ρ X : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef → X.PosSemidef →
        ρ.rank ≤ 1 → 0 < (ρ 0 0).re → cMeasurementMap E ρ = cMeasurementMap E X → ρ = X) ∧
      (∀ CE : ℝ, 0 < CE →
        ∃ (ρ₀ X : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ),
          ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧ ρ₀.rank ≤ 1 ∧ 0 < (ρ₀ 0 0).re ∧
          X.PosSemidef ∧ X.trace = 1 ∧ 0 < ε ∧
          vecNorm (fun μ => cMeasurementMap E X μ - cMeasurementMap E ρ₀ μ) ≤ ε ∧
          CE * ε < cFrobNorm (X - ρ₀)) := by
  refine ⟨flammia3POVM, flammia3POVM_isPOVM, flammia3POVM_strict_outside_failure, ?_⟩
  intro CE hCE
  set δ : ℝ := min (1 / 4) (1 / (64 * CE ^ 2 + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have h1δ_pos : 0 < (1 - δ) / 2 := by linarith
  set a : ℝ := Real.sqrt δ
  set b : ℝ := Real.sqrt ((1 - δ) / 2)
  have ha_sq : a ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ_pos)
  have hb_sq : b ^ 2 = (1 - δ) / 2 := Real.sq_sqrt (le_of_lt h1δ_pos)
  set ψ : Fin 3 → ℂ := ![(a : ℂ), (b : ℂ), (b : ℂ)]
  set Cψ : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ => ψ i
  set ρ₀ : Matrix (Fin 3) (Fin 3) ℂ := Cψ * Cψᴴ
  set X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(δ : ℂ), (((1 - δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)]
  have hρ₀_psd : ρ₀.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Cψ
  have hρ₀_tr : ρ₀.trace = 1 := by
    simp only [ρ₀, Cψ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.sum_univ_one, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    have : a * a + b * b + b * b = 1 := by nlinarith [ha_sq, hb_sq]
    rw [this, Complex.ofReal_one]
  have hρ₀_rank : ρ₀.rank ≤ 1 := by
    calc
      ρ₀.rank ≤ Cψ.rank := Matrix.rank_mul_le_left Cψ Cψᴴ
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width Cψ
      _ = 1 := by simp
  have hρ₀_00 : 0 < (ρ₀ 0 0).re := by
    simp only [ρ₀, Cψ, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_one, ψ, Matrix.cons_val_zero, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [ha_sq, hδ_pos]
  have hX_psd : X.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
    fin_cases i <;> (rw [Complex.le_def]; simp; linarith)
  have hX_tr : X.trace = 1 := by
    simp only [X, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ← Complex.ofReal_add]
    have : δ + (1 - δ) / 2 + (1 - δ) / 2 = 1 := by ring
    rw [this, Complex.ofReal_one]
  have hdiff_entry :
      (X - ρ₀) 0 0 = 0 ∧ (X - ρ₀) 1 1 = 0 ∧ (X - ρ₀) 2 2 = 0 ∧
      (X - ρ₀) 0 1 = -((a * b : ℝ) : ℂ) ∧ (X - ρ₀) 1 0 = -((a * b : ℝ) : ℂ) ∧
      (X - ρ₀) 0 2 = -((a * b : ℝ) : ℂ) ∧ (X - ρ₀) 2 0 = -((a * b : ℝ) : ℂ) ∧
      (X - ρ₀) 1 2 = -(((1 - δ) / 2 : ℝ) : ℂ) ∧ (X - ρ₀) 2 1 = -(((1 - δ) / 2 : ℝ) : ℂ) := by
    have haa : (a : ℂ) * (a : ℂ) = (δ : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith [ha_sq]
    have hbb : (b : ℂ) * (b : ℂ) = (((1 - δ) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith [hb_sq]
    have hρ_ij : ∀ i j : Fin 3, ρ₀ i j = ψ i * star (ψ j) := fun i j => by
      simp [ρ₀, Cψ, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [X, hρ_ij, ψ, haa]
    · simp [X, hρ_ij, ψ, hbb]
    · simp [X, hρ_ij, ψ, hbb]
    · simp [X, hρ_ij, ψ]
    · simp [X, hρ_ij, ψ, mul_comm]
    · simp [X, hρ_ij, ψ]
    · simp [X, hρ_ij, ψ, mul_comm]
    · simp [X, hρ_ij, ψ, hbb]
    · simp [X, hρ_ij, ψ, hbb]
  have hmeas_sq : ∑ μ : Fin 8, (cMeasurementMap flammia3POVM X μ - cMeasurementMap flammia3POVM ρ₀ μ) ^ 2 =
      (3 / 32 : ℝ) * (a * b) ^ 2 := by
    have hrew : ∀ μ : Fin 8,
        cMeasurementMap flammia3POVM X μ - cMeasurementMap flammia3POVM ρ₀ μ =
        cMeasurementMap flammia3POVM (X - ρ₀) μ := fun μ => (cMeasurementMap_sub _ _ _ μ).symm
    simp_rw [hrew]
    rcases flammia3_meas_eval (X - ρ₀) (hX_psd.1.sub hρ₀_psd.1) with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6⟩
    rcases hdiff_entry with ⟨h00, h11, h22, h01, _, h02, _, _, _⟩
    have hm0' : cMeasurementMap flammia3POVM (X - ρ₀) 0 = 0 := by rw [hm0, h00]; simp
    have hm1' : cMeasurementMap flammia3POVM (X - ρ₀) 1 = 0 := by rw [hm1, h11]; simp
    have hm2' : cMeasurementMap flammia3POVM (X - ρ₀) 2 = 0 := by rw [hm2, h22]; simp
    have hm3' : cMeasurementMap flammia3POVM (X - ρ₀) 3 = -(a * b) / 8 := by rw [hm3, h00, h11, h01]; simp; ring
    have hm4' : cMeasurementMap flammia3POVM (X - ρ₀) 4 = 0 := by rw [hm4, h00, h11, h01]; simp
    have hm5' : cMeasurementMap flammia3POVM (X - ρ₀) 5 = -(a * b) / 8 := by rw [hm5, h00, h22, h02]; simp; ring
    have hm6' : cMeasurementMap flammia3POVM (X - ρ₀) 6 = 0 := by rw [hm6, h00, h22, h02]; simp
    have hm7' : cMeasurementMap flammia3POVM (X - ρ₀) 7 = (a * b) / 4 := by
      have h7 := flammia3_meas_7 (X - ρ₀)
      have htr : (X - ρ₀).trace = 0 := by rw [Matrix.trace_sub, hX_tr, hρ₀_tr, sub_self]
      have herase : ∑ μ ∈ (Finset.univ.erase (7 : Fin 8)), cMeasurementMap flammia3POVM (X - ρ₀) μ =
          cMeasurementMap flammia3POVM (X - ρ₀) 0 + cMeasurementMap flammia3POVM (X - ρ₀) 1 +
          cMeasurementMap flammia3POVM (X - ρ₀) 2 + cMeasurementMap flammia3POVM (X - ρ₀) 3 +
          cMeasurementMap flammia3POVM (X - ρ₀) 4 + cMeasurementMap flammia3POVM (X - ρ₀) 5 +
          cMeasurementMap flammia3POVM (X - ρ₀) 6 := by
        have htot := Finset.add_sum_erase Finset.univ (fun μ : Fin 8 => cMeasurementMap flammia3POVM (X - ρ₀) μ)
          (Finset.mem_univ (7 : Fin 8))
        rw [Fin.sum_univ_eight] at htot
        linarith
      rw [h7, htr, Complex.zero_re, herase, hm0', hm1', hm2', hm3', hm4', hm5', hm6']; ring
    rw [Fin.sum_univ_eight, hm0', hm1', hm2', hm3', hm4', hm5', hm6', hm7']; ring
  set ε : ℝ := Real.sqrt δ
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr hδ_pos
  have hvec_le : vecNorm (fun μ => cMeasurementMap flammia3POVM X μ - cMeasurementMap flammia3POVM ρ₀ μ) ≤ ε := by
    unfold vecNorm
    rw [hmeas_sq]
    refine Real.sqrt_le_sqrt ?_
    have hab_sq : (a * b) ^ 2 = δ * ((1 - δ) / 2) := by rw [mul_pow, ha_sq, hb_sq]
    rw [hab_sq]; nlinarith
  have hfrob_ge : (1 - δ) / 2 ≤ cFrobNorm (X - ρ₀) := by
    unfold cFrobNorm
    have hsq_ge : ((1 - δ) / 2) ^ 2 ≤ cFrobNormSq (X - ρ₀) := by
      unfold cFrobNormSq
      have h1 : Complex.normSq ((X - ρ₀) 1 2) ≤ ∑ j : Fin 3, Complex.normSq ((X - ρ₀) 1 j) :=
        Finset.single_le_sum (f := fun j => Complex.normSq ((X - ρ₀) 1 j))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ 2)
      have h2 : ∑ j : Fin 3, Complex.normSq ((X - ρ₀) 1 j) ≤
          ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq ((X - ρ₀) i j) :=
        Finset.single_le_sum (f := fun i => ∑ j : Fin 3, Complex.normSq ((X - ρ₀) i j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ 1)
      rw [hdiff_entry.2.2.2.2.2.2.2.1, Complex.normSq_neg, Complex.normSq_ofReal] at h1
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq_ge
  have hCE_lt : CE * ε < (1 - δ) / 2 := by
    have hδ_le_ce : δ ≤ 1 / (64 * CE ^ 2 + 1) := min_le_right _ _
    have hsq_lt : (CE * ε) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hδ_pos)]
      have hpos_den : 0 < 64 * CE ^ 2 + 1 := by positivity
      have h1 : CE ^ 2 * δ ≤ CE ^ 2 * (1 / (64 * CE ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hδ_le_ce (sq_nonneg CE)
      have h2 : CE ^ 2 * (1 / (64 * CE ^ 2 + 1)) < 1 / 64 := by
        rw [mul_one_div, div_lt_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 64)]
        linarith
      linarith
    have hCEε_lt : CE * ε < 1 / 8 := by nlinarith [mul_pos hCE hε_pos]
    linarith
  exact ⟨ρ₀, X, ε, hρ₀_psd, hρ₀_tr, hρ₀_rank, hρ₀_00, hX_psd, hX_tr, hε_pos, hvec_le,
    lt_of_lt_of_le hCE_lt hfrob_ge⟩

/-- **Erratum `e002` (PDF p. 10, Appendix B.1 Eqs. (B1) & (B3))**:
1. Eq. (B1) sums `k = 0..r` (instead of `0..r - 1`) and `n = 1..d - 1` (instead of `k + 1..d - 1`),
   producing `(r + 1) * (2 * d - 1) + 1` elements instead of `(2 * d - r) * r + 1` for all `1 ≤ r ≤ d`.
2. The text preceding Eq. (B3) describes `k = 0, …, r - 1` as a "series of `r - 1` POVMs"
   (whereas `Fintype.card (Fin r) = r`, giving `0` when `r = 1`), and Eq. (B3) again sums `n = 1..d - 1`,
   giving `2 * d` elements instead of `2 * (d - k)` for every `k ≥ 1`. -/
public theorem erratum_e002_appendixB1_index_and_count_errors (d r k : ℕ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (hk1 : 1 ≤ k) (hkd : k < d) :
    ((r + 1) * (2 * d - 1) + 1 ≠ (2 * d - r) * r + 1) ∧
    (Fintype.card (Fin r) ≠ r - 1) ∧
    (1 + 2 * (d - 1) + 1 ≠ 2 * (d - k)) := by
  refine ⟨?_, by simp; omega, by omega⟩
  have h1 : (2 * d - r) * r + 2 * d ≤ (r + 1) * (2 * d - 1) + 1 := by
    zify [(show r ≤ 2 * d by omega), (show 1 ≤ 2 * d by omega)]
    nlinarith
  omega

/-- **Erratum `e003` (PDF pp. 11–12, Appendix B.2 Eqs. (B6)–(B8) & Algorithm 1)**:
1. Eq. (B6) indexes `i = 0, …, d - 2` for `M_i` containing `ρ_{i+2, i+2}`, which is out of bounds
   (`(d - 2) + 2 = d ∉ {0, …, d - 1}`), and Eq. (B7) indexes `i = 0, …, d - r - 1` for `M_i`
   containing `ρ_{i+r+1, i+r+1}`, which is out of bounds (`(d - r - 1) + r + 1 = d`).
2. Eq. (B8) prints `A_i` with diagonal endpoints `i + 1` and `i + r` but off-diagonal row index `i ≠ i + 1`,
   not a principal submatrix.
3. p. 11 claims Algorithm 1 "produces unique bases for `r ≤ d / 2`", which fails at `r = d / 2`
   (for every `d = 2 ^ m`, `m ≥ 1`): at `k = d / 2`, the `k`-th diagonal and `(d - k)`-th diagonal
   coincide (`k = d - k`), so the two half-vectors `v⃗^(1)(d/2)` and `v⃗^(2)(d/2)` contain the
   exact same index pairs `{(j, j + d/2) : j < d/2}`, generating duplicate bases. -/
public theorem erratum_e003_appendixB2_algorithm1_errors (d r m : ℕ)
    (hd2 : 2 ≤ d) (hr : r + 1 ≤ d) (hm : 1 ≤ m) :
    ((d - 2) + 2 = d) ∧
    ((d - r - 1) + r + 1 = d) ∧
    (∀ i : ℕ, i ≠ i + 1) ∧
    (let D := 2 ^ m; let k := D / 2;
      k = D - k ∧ ∀ j : ℕ, j < k → (j + k) % D = j + k ∧ ((j + k) + k) % D = j) := by
  refine ⟨by omega, by omega, fun i => by omega, ?_⟩
  intro D k
  have hD : D = 2 * k := by
    dsimp [D, k]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hpow, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  refine ⟨by omega, fun j hj => ?_⟩
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_⟩
  have hsum : (j + k) + k = j + D := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end QatlibQuantumMeasurement.Papers.StrictBound16
