module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.LocalExtr
public import QatlibQuantumMeasurement.Papers.LocalMLE11.LocalMaxLikelihood

@[expose] public section

open scoped ComplexOrder Matrix Topology

/-!
# Local-to-Global Landscape of Cholesky-Parameterized Quantum State MLE

Complete formalization of the main topological, algebraic, and convex-analytic
results of Douglas S. Gonçalves, Márcia A. Gomes-Ruggiero, Carlile Lavor,
Osvaldo Jiménez Farías, and P. H. Souto Ribeiro,
*Local solutions of Maximum Likelihood Estimation in Quantum State Tomography*,
arXiv:1103.3682v2:

* **Assumption A1 & Theorem IV.1** (`SatisfiesAssumptionA1`,
  `local_min_is_global_theoremIV1`): for any continuous surjective
  parameterization `x : D → Ω` onto a convex set `Ω` covered by homeomorphic
  strata `D_α ≃ₜ Ω`, every local minimizer of `f ∘ x` is a global minimizer.
* **Cholesky Factorization & Proposition IV.2** (`choleskyUpper`,
  `choleskyUpper_conjTranspose_mul_self`, `choleskyUpper_unique`,
  `choleskyUpper_continuousOn_posDef`, `rhoParam_satisfiesAssumptionA1_propIV2`):
  existence, uniqueness, and continuity of the upper-triangular Cholesky
  decomposition on arbitrary `d × d` complex positive-definite matrices,
  yielding the `2^d`-sign / norm-stratified homeomorphic cover `D_{α, s} ≃ₜ int(S)`
  for `ρ(T) = Tᴴ T / Tr(Tᴴ T)` on `ℝ^{d²}_{**}`.
* **Corollary A & Density / Infimum Equality** (`local_min_is_global_corollaryA`,
  `densityInterior_dense_in_densitySet`, `RStarStar_dense_in_RStar`,
  `csInf_densityInterior_eq_csInf_densitySet`): every local minimizer of
  `F(ρ(T))` over `ℝ^{d²}_{**}` is global for every convex `F` on `S`, and the
  interior infima coincide with the closed-set infima for continuous `F`.
* **Gaussian & Multinomial Convexity, 1-Qubit Formulas, and Scaling Gradient
  Decay** (Eqs. (15)–(17) and Sec. VI).
* **Confirmed Source Errata** (`erratum_eq5_transposed_index`,
  `erratum_eq10_index_collision`, `erratum_secV_ic_not_unique` with repaired
  `unique_min_of_strictConvexOn`).
-/

namespace QatlibQuantumMeasurement.Papers.LocalMLE11

/-! ## Section IV: Assumption A1 and Theorem IV.1 -/

/-- Assumption A1 (Sec. IV, p. 8 of arXiv:1103.3682v2): a parameterization
`x : D → E` into `Ω ⊆ E` admits a covering family `S α ⊆ D` (`⋃ α, S α = univ`)
such that each restriction `x|_{S α}` is a homeomorphism onto `Ω`. -/
public structure SatisfiesAssumptionA1 {D E : Type*} [TopologicalSpace D]
    [TopologicalSpace E] (x : D → E) (Ω : Set E) where
  Idx : Type*
  stratum : Idx → Set D
  cover : ∀ t : D, ∃ α : Idx, t ∈ stratum α
  homeo : ∀ α : Idx, (stratum α) ≃ₜ Ω
  homeo_eq : ∀ (α : Idx) (t : stratum α), ((homeo α t : Ω) : E) = x t.1

/-- Every map satisfying Assumption A1 lands in `Ω`. -/
public theorem SatisfiesAssumptionA1.mapsTo {D E : Type*} [TopologicalSpace D]
    [TopologicalSpace E] {x : D → E} {Ω : Set E}
    (hA1 : SatisfiesAssumptionA1 x Ω) (t : D) : x t ∈ Ω := by
  obtain ⟨α, hα⟩ := hA1.cover t
  have heq := hA1.homeo_eq α ⟨t, hα⟩
  rw [← heq]
  exact (hA1.homeo α ⟨t, hα⟩).2

/-- Every map satisfying Assumption A1 with a nonempty index type is surjective onto `Ω`. -/
public theorem SatisfiesAssumptionA1.surjective {D E : Type*} [TopologicalSpace D]
    [TopologicalSpace E] {x : D → E} {Ω : Set E}
    (hA1 : SatisfiesAssumptionA1 x Ω) (hα : Nonempty hA1.Idx) :
    ∀ y ∈ Ω, ∃ t : D, x t = y := by
  obtain ⟨α⟩ := hα
  intro y hy
  let t := (hA1.homeo α).symm ⟨y, hy⟩
  refine ⟨t.1, ?_⟩
  have h1 := hA1.homeo_eq α t
  have h2 : hA1.homeo α t = ⟨y, hy⟩ := (hA1.homeo α).apply_symm_apply ⟨y, hy⟩
  simpa [h2] using h1.symm

/-- **Theorem IV.1 (Sec. IV, p. 8 of arXiv:1103.3682v2)**: If `Ω` is convex,
`f` is convex on `Ω`, and `x : D → Ω` satisfies Assumption A1, then every local
minimizer `tHat : D` of `φ(t) = f(x(t))` is a global minimizer on `D`, and
`x(tHat)` minimizes `f` globally over `Ω`. -/
public theorem local_min_is_global_theoremIV1 {D E : Type*} [TopologicalSpace D]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {Ω : Set E} {f : E → ℝ} {x : D → E}
    (hΩ : Convex ℝ Ω) (hf : ConvexOn ℝ Ω f)
    (hA1 : SatisfiesAssumptionA1 x Ω)
    {tHat : D} (hloc : IsLocalMin (fun t => f (x t)) tHat) :
    (∀ y ∈ Ω, f (x tHat) ≤ f y) ∧ (∀ t : D, f (x tHat) ≤ f (x t)) := by
  have hglobalΩ : ∀ y ∈ Ω, f (x tHat) ≤ f y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨α, hα⟩ := hA1.cover tHat
    let e := hA1.homeo α
    have hxHat_mem : x tHat ∈ Ω := hA1.mapsTo tHat
    have hpath_mem : ∀ lam : Set.Icc (0 : ℝ) 1,
        lam.1 • y + (1 - lam.1) • x tHat ∈ Ω := fun lam =>
      hΩ hy hxHat_mem lam.2.1 (sub_nonneg.mpr lam.2.2) (by ring)
    let γ : Set.Icc (0 : ℝ) 1 → Ω := fun lam =>
      ⟨lam.1 • y + (1 - lam.1) • x tHat, hpath_mem lam⟩
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.smul continuous_const).add
        ((continuous_const.sub continuous_subtype_val).smul continuous_const)
    let ψ : Set.Icc (0 : ℝ) 1 → D := fun lam => (e.symm (γ lam)).1
    have hψ_cont : Continuous ψ :=
      continuous_subtype_val.comp (e.symm.continuous.comp hγ_cont)
    let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hγ0 : γ z0 = ⟨x tHat, hxHat_mem⟩ := by
      ext
      simp [γ, z0]
    have he_tHat : e ⟨tHat, hα⟩ = ⟨x tHat, hxHat_mem⟩ := by
      ext
      exact hA1.homeo_eq α ⟨tHat, hα⟩
    have hψ0 : ψ z0 = tHat := by
      change (e.symm (γ z0)).1 = tHat
      rw [hγ0, ← he_tHat, e.symm_apply_apply]
    have hmem_nhds : {t : D | f (x tHat) ≤ f (x t)} ∈ 𝓝 tHat := hloc
    have hpre : ψ ⁻¹' {t : D | f (x tHat) ≤ f (x t)} ∈ 𝓝 z0 := by
      have htend : Filter.Tendsto ψ (𝓝 z0) (𝓝 tHat) := by
        have hc := hψ_cont.continuousAt (x := z0)
        rw [ContinuousAt, hψ0] at hc
        exact hc
      exact htend hmem_nhds
    have hpre' : ψ ⁻¹' {t : D | f (x tHat) ≤ f (x t)} ∈
        Filter.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (𝓝 (0 : ℝ)) := by
      have hnhds : 𝓝 z0 = Filter.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (𝓝 (0 : ℝ)) :=
        nhds_subtype_eq_comap
      rwa [← hnhds]
    rw [Filter.mem_comap] at hpre'
    obtain ⟨U, hU_nhds, hU_sub⟩ := hpre'
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hU_nhds
    let lam0 : ℝ := min (δ / 2) (1 / 2)
    have hlam0_pos : 0 < lam0 := lt_min (half_pos hδ_pos) (by norm_num)
    have hlam0_le1 : lam0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hlam0_ball : lam0 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hlam0_in : (⟨lam0, hlam0_pos.le, hlam0_le1⟩ : Set.Icc (0 : ℝ) 1) ∈
        ψ ⁻¹' {t : D | f (x tHat) ≤ f (x t)} :=
      hU_sub (hδ_ball hlam0_ball)
    have hge : f (x tHat) ≤ f (x (ψ ⟨lam0, hlam0_pos.le, hlam0_le1⟩)) := hlam0_in
    have hxψ : x (ψ ⟨lam0, hlam0_pos.le, hlam0_le1⟩) =
        lam0 • y + (1 - lam0) • x tHat := by
      have h1 := (hA1.homeo_eq α (e.symm (γ ⟨lam0, hlam0_pos.le, hlam0_le1⟩))).symm
      have h2 : e (e.symm (γ ⟨lam0, hlam0_pos.le, hlam0_le1⟩)) =
          γ ⟨lam0, hlam0_pos.le, hlam0_le1⟩ := e.apply_symm_apply _
      calc x (ψ ⟨lam0, hlam0_pos.le, hlam0_le1⟩)
          = ((e (e.symm (γ ⟨lam0, hlam0_pos.le, hlam0_le1⟩)) : Ω) : E) := h1
        _ = ((γ ⟨lam0, hlam0_pos.le, hlam0_le1⟩ : Ω) : E) := by rw [h2]
        _ = lam0 • y + (1 - lam0) • x tHat := rfl
    rw [hxψ] at hge
    have hconv : f (lam0 • y + (1 - lam0) • x tHat) ≤
        lam0 * f y + (1 - lam0) * f (x tHat) :=
      hf.2 hy hxHat_mem hlam0_pos.le (sub_nonneg.mpr hlam0_le1) (by ring)
    have hstrict : lam0 * f y + (1 - lam0) * f (x tHat) < f (x tHat) := by
      nlinarith
    linarith
  exact ⟨hglobalΩ, fun t => hglobalΩ (x t) (hA1.mapsTo t)⟩

/-! ## Upper-Triangular Cholesky Space and Exact Recursive Cholesky Factorization -/

/-- Upper-triangular complex `d × d` matrices with real diagonal entries,
representing `T(t)` of Eq. (10) parameterized by `t ∈ ℝ^{d²}`. -/
public def IsUpperTriRealDiag {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, j < i → T i j = 0) ∧ (∀ i : Fin d, (T i i).im = 0)

/-- The punctured parameter space `ℝ^{d²}_{*}` of nonzero upper-triangular
matrices with real diagonal (Sec. III, p. 6). -/
public def RStar (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {T | IsUpperTriRealDiag T ∧ T ≠ 0}

/-- The open non-degenerate parameter space `ℝ^{d²}_{**}` of upper-triangular
matrices with real nonzero diagonal entries (Sec. IV, p. 9). -/
public def RStarStar (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {T | IsUpperTriRealDiag T ∧ ∀ i : Fin d, (T i i).re ≠ 0}

/-- The closed feasible set `S` of `d × d` density matrices (Eq. 7, p. 4). -/
public def densitySet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | IsDensity ρ}

/-- The relative interior `int(S)` of positive-definite density matrices
(Sec. IV, p. 9). -/
public def densityInterior (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | ρ.PosDef ∧ ρ.trace = 1}

public theorem densityInterior_subset_densitySet (d : ℕ) :
    densityInterior d ⊆ densitySet d := by
  intro ρ hρ
  exact ⟨hρ.1.isHermitian, hρ.1.posSemidef, hρ.2⟩

public theorem densitySet_convex (d : ℕ) : Convex ℝ (densitySet d) := by
  intro ρ hρ σ hσ a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  have hconv := isDensity_convex_combo hρ hσ ha ha1
  have hcomb : (a : ℂ) • ρ + ((1 - a : ℝ) : ℂ) • σ = a • ρ + (1 - a) • σ := by
    ext i j
    simp [Complex.real_smul]
  rw [hcomb] at hconv
  exact hconv

public theorem densityInterior_convex (d : ℕ) : Convex ℝ (densityInterior d) := by
  intro ρ hρ σ hσ a b ha hb hab
  have hcomb : (a : ℂ) • ρ + (b : ℂ) • σ = a • ρ + b • σ := by
    ext i j
    simp [Complex.real_smul]
  change (a • ρ + b • σ).PosDef ∧ (a • ρ + b • σ).trace = 1
  rw [← hcomb]
  refine ⟨?_, ?_⟩
  · have ha_or : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      linarith
    rcases ha_or with ha_pos | hb_pos
    · have h1 : ((a : ℂ) • ρ).PosDef := hρ.1.smul (by exact_mod_cast ha_pos)
      have h2 : ((b : ℂ) • σ).PosSemidef := hσ.1.posSemidef.smul (by simp [Complex.le_def, hb])
      exact h1.add_posSemidef h2
    · have h1 : ((a : ℂ) • ρ).PosSemidef := hρ.1.posSemidef.smul (by simp [Complex.le_def, ha])
      have h2 : ((b : ℂ) • σ).PosDef := hσ.1.smul (by exact_mod_cast hb_pos)
      rw [add_comm]
      exact h2.add_posSemidef h1
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hσ.2]
    simp only [smul_eq_mul, mul_one]
    exact_mod_cast hab

public theorem RStarStar_subset_RStar {d : ℕ} (hd : 0 < d) :
    RStarStar d ⊆ RStar d := by
  intro T hT
  refine ⟨hT.1, ?_⟩
  intro hzero
  have h := hT.2 ⟨0, hd⟩
  simp [hzero] at h

/-- First Schur complement of a `(d + 1) × (d + 1)` complex matrix with respect
to its `(0, 0)` pivot. -/
public noncomputable def firstSchur {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    A i.succ j.succ -
      (((A 0 0).re⁻¹ : ℝ) : ℂ) * (star (A 0 i.succ) * A 0 j.succ)

/-- The first Schur complement of a positive-definite Hermitian matrix is
positive definite. -/
public theorem firstSchur_posDef {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hA : A.PosDef) :
    (firstSchur A).PosDef := by
  have ha_pos : 0 < (A 0 0).re := by
    have h0 := hA.diag_pos (i := 0)
    exact (Complex.pos_iff.mp h0).1
  have ha_real : A 0 0 = ((A 0 0).re : ℂ) := by
    have him : 0 = (A 0 0).im := (Complex.pos_iff.mp (hA.diag_pos (i := 0))).2
    exact Complex.ext rfl (by simp [him])
  have hA_herm : ∀ i j, star (A i j) = A j i := fun i j => by
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  have hS_herm : (firstSchur A).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, firstSchur, star_sub, star_mul,
      Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    have h1 : (starRingEnd ℂ) (A j.succ i.succ) = A i.succ j.succ := hA_herm j.succ i.succ
    rw [h1]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS_herm, fun y hy => ?_⟩
  let a : ℝ := (A 0 0).re
  let b : Fin d → ℂ := fun j => A 0 j.succ
  let c0 : ℂ := -((a⁻¹ : ℝ) : ℂ) * (∑ j : Fin d, b j * y j)
  let x : Fin (d + 1) → ℂ := Fin.cons c0 y
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy
    ext i
    have := congrFun hx0 i.succ
    simpa [x] using this
  have hAx_pos : 0 < star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx_ne
  have hquad_eq : star x ⬝ᵥ (A *ᵥ x) = star y ⬝ᵥ (firstSchur A *ᵥ y) := by
    let s : ℂ := ∑ j : Fin d, b j * y j
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hmul0 : (A *ᵥ x) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
      rw [ha_real]
      change (a : ℂ) * (-((a⁻¹ : ℝ) : ℂ) * s) + s = 0
      rw [Complex.ofReal_inv]
      field_simp [ha_ne]
      ring
    have hmuli : ∀ i : Fin d, (A *ᵥ x) i.succ = (firstSchur A *ᵥ y) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ,
        firstSchur, sub_mul, Finset.sum_sub_distrib]
      have hAi0 : A i.succ 0 = star (b i) := (hA_herm 0 i.succ).symm
      rw [hAi0]
      have hterm : star (b i) * c0 =
          -∑ j : Fin d, (((a⁻¹ : ℝ) : ℂ) * (star (b i) * b j)) * y j := by
        dsimp only [c0]
        rw [← mul_assoc, mul_neg, neg_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hterm]
      ring
    simp only [dotProduct, Fin.sum_univ_succ, Pi.star_apply, x, Fin.cons_zero, Fin.cons_succ,
      hmul0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmuli i]
  rwa [← hquad_eq]

/-- Recursive upper-triangular Cholesky factor with nonnegative real diagonal
entries (strictly positive on positive-definite matrices). -/
public noncomputable def choleskyUpper :
    ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 0
  | _ + 1, A =>
      let r : ℝ := Real.sqrt (A 0 0).re
      let T' := choleskyUpper (firstSchur A)
      fun i j =>
        Fin.cases
          (Fin.cases (r : ℂ) (fun j' => ((r⁻¹ : ℝ) : ℂ) * A 0 j'.succ) j)
          (fun i' => Fin.cases 0 (fun j' => T' i' j') j)
          i

public theorem choleskyUpper_isUpperTriRealDiag :
    ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ), IsUpperTriRealDiag (choleskyUpper A)
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | d + 1, A => by
      have ih := choleskyUpper_isUpperTriRealDiag (firstSchur A)
      refine ⟨?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro hji
          exact absurd hji (Fin.not_lt_zero j)
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _
            simp [choleskyUpper]
          · intro hji'
            have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hji'
            simpa [choleskyUpper] using ih.1 i' j' hlt
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [choleskyUpper]
        · simpa [choleskyUpper] using ih.2 i'

public theorem choleskyUpper_diag_pos :
    ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}, A.PosDef →
      ∀ i : Fin d, 0 < (choleskyUpper A i i).re
  | 0, _, _, i => Fin.elim0 i
  | d + 1, A, hA, i => by
      have ha_pos : 0 < (A 0 0).re := (Complex.pos_iff.mp (hA.diag_pos (i := 0))).1
      have ih := choleskyUpper_diag_pos (firstSchur_posDef hA)
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [choleskyUpper, Fin.cases_zero, Complex.ofReal_re]
        exact Real.sqrt_pos.mpr ha_pos
      · simpa [choleskyUpper] using ih i'

/-- **Exact Cholesky factorization** (`A = Tᴴ T`) for every complex
positive-definite Hermitian matrix `A` of any dimension `d` (Sec. IV, p. 9). -/
public theorem choleskyUpper_conjTranspose_mul_self :
    ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}, A.PosDef →
      (choleskyUpper A)ᴴ * choleskyUpper A = A
  | 0, A, _ => by ext i; exact Fin.elim0 i
  | d + 1, A, hA => by
      have ha_pos : 0 < (A 0 0).re := (Complex.pos_iff.mp (hA.diag_pos (i := 0))).1
      have ha_real : A 0 0 = ((A 0 0).re : ℂ) := by
        have him : 0 = (A 0 0).im := (Complex.pos_iff.mp (hA.diag_pos (i := 0))).2
        exact Complex.ext rfl (by simp [him])
      have hA_herm : ∀ i j, star (A i j) = A j i := fun i j => by
        have := congrFun (congrFun hA.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using this
      let r : ℝ := Real.sqrt (A 0 0).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
      have hr_sq : r * r = (A 0 0).re := Real.mul_self_sqrt ha_pos.le
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have ih := choleskyUpper_conjTranspose_mul_self (firstSchur_posDef hA)
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [choleskyUpper, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul,
            Finset.sum_const_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
          rw [ha_real]
          exact_mod_cast hr_sq
        · simp only [choleskyUpper, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul,
            Finset.sum_const_zero, add_zero, Complex.star_def, Complex.conj_ofReal,
            Complex.ofReal_inv]
          field_simp [hr_ne]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [choleskyUpper, Fin.cases_zero, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, add_zero, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [show (starRingEnd ℂ) (A 0 i'.succ) = A i'.succ 0 from hA_herm 0 i'.succ,
            Complex.ofReal_inv]
          field_simp [hr_ne]
        · have hij : ∑ k : Fin d,
              (starRingEnd ℂ) (choleskyUpper (firstSchur A) k i') *
                choleskyUpper (firstSchur A) k j' =
              A i'.succ j'.succ -
                (((A 0 0).re⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by
            have h0 := congrFun (congrFun ih i') j'
            simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, firstSchur,
              Complex.star_def] using h0
          simp only [choleskyUpper, Fin.cases_zero, Fin.cases_succ, star_mul,
            Complex.star_def, Complex.conj_ofReal]
          rw [hij]
          have hrinv_sq : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (((A 0 0).re⁻¹ : ℝ) : ℂ) := by
            norm_cast
            rw [← mul_inv, hr_sq]
          have h1 : (starRingEnd ℂ) (A 0 i'.succ) * ((r⁻¹ : ℝ) : ℂ) *
                (((r⁻¹ : ℝ) : ℂ) * A 0 j'.succ) =
              (((A 0 0).re⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by
            calc (starRingEnd ℂ) (A 0 i'.succ) * ((r⁻¹ : ℝ) : ℂ) *
                  (((r⁻¹ : ℝ) : ℂ) * A 0 j'.succ)
                = (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) *
                    ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by ring
              _ = (((A 0 0).re⁻¹ : ℝ) : ℂ) *
                    ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by rw [hrinv_sq]
          change (starRingEnd ℂ) (A 0 i'.succ) * ((r⁻¹ : ℝ) : ℂ) *
                (((r⁻¹ : ℝ) : ℂ) * A 0 j'.succ) +
              (A i'.succ j'.succ -
                (((A 0 0).re⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ)) =
              A i'.succ j'.succ
          rw [h1]
          ring

/-- **Uniqueness of the positive-diagonal Cholesky factor** (Sec. IV, p. 9):
any upper-triangular `T` with strictly positive real diagonal satisfying
`Tᴴ T = A` equals `choleskyUpper A`. -/
public theorem choleskyUpper_unique :
    ∀ {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℂ},
      IsUpperTriRealDiag T → (∀ i : Fin d, 0 < (T i i).re) →
      Tᴴ * T = A → T = choleskyUpper A
  | 0, _, _, _, _, _ => by ext i; exact Fin.elim0 i
  | d + 1, A, T, hUT, hpos, hEq => by
      let t0 : ℝ := (T 0 0).re
      have hT00_real : T 0 0 = (t0 : ℂ) := Complex.ext rfl (by simp [t0, hUT.2 0])
      have hT_col0 : ∀ i' : Fin d, T i'.succ 0 = 0 := fun i' =>
        hUT.1 i'.succ 0 (Fin.succ_pos i')
      have hA00 : A 0 0 = ((t0 ^ 2 : ℝ) : ℂ) := by
        have h := congrFun (congrFun hEq.symm 0) 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hT_col0, star_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [h, hT00_real]
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      have hA00_re : (A 0 0).re = t0 ^ 2 := by
        have h := congrArg Complex.re hA00
        rw [Complex.ofReal_re] at h
        exact h
      have hr : Real.sqrt (A 0 0).re = t0 := by
        rw [hA00_re, Real.sqrt_sq (hpos 0).le]
      have hT00_ne : (t0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos 0).ne'
      have hrow0 : ∀ j' : Fin d, T 0 j'.succ = ((t0⁻¹ : ℝ) : ℂ) * A 0 j'.succ := by
        intro j'
        have h := congrFun (congrFun hEq.symm 0) j'.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hT_col0, star_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [h, hT00_real]
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
        field_simp [hT00_ne]
      let T' : Matrix (Fin d) (Fin d) ℂ := fun i' j' => T i'.succ j'.succ
      have hUT' : IsUpperTriRealDiag T' :=
        ⟨fun i' j' hji' => hUT.1 i'.succ j'.succ (Fin.succ_lt_succ_iff.mpr hji'),
         fun i' => hUT.2 i'.succ⟩
      have hpos' : ∀ i' : Fin d, 0 < (T' i' i').re := fun i' => hpos i'.succ
      have hEq' : T'ᴴ * T' = firstSchur A := by
        ext i' j'
        have h := congrFun (congrFun hEq i'.succ) j'.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ] at h
        change ∑ k : Fin d, star (T k.succ i'.succ) * T k.succ j'.succ = firstSchur A i' j'
        simp only [firstSchur]
        rw [hrow0 i', hrow0 j'] at h
        have hinv_sq :
            star (((t0⁻¹ : ℝ) : ℂ) * A 0 i'.succ) *
              (((t0⁻¹ : ℝ) : ℂ) * A 0 j'.succ) =
            (((A 0 0).re⁻¹ : ℝ) : ℂ) * (star (A 0 i'.succ) * A 0 j'.succ) := by
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          have hre : ((t0⁻¹ : ℝ) : ℂ) * ((t0⁻¹ : ℝ) : ℂ) =
              (((A 0 0).re⁻¹ : ℝ) : ℂ) := by
            norm_cast
            rw [hA00_re, sq, mul_inv]
          calc (starRingEnd ℂ) (A 0 i'.succ) * ((t0⁻¹ : ℝ) : ℂ) *
                (((t0⁻¹ : ℝ) : ℂ) * A 0 j'.succ)
              = (((t0⁻¹ : ℝ) : ℂ) * ((t0⁻¹ : ℝ) : ℂ)) *
                ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by ring
            _ = (((A 0 0).re⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (A 0 i'.succ) * A 0 j'.succ) := by
                rw [hre]
        rw [hinv_sq] at h
        exact eq_sub_of_add_eq' h
      have hT'_eq : T' = choleskyUpper (firstSchur A) :=
        choleskyUpper_unique hUT' hpos' hEq'
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [choleskyUpper, Fin.cases_zero, hr]
          exact hT00_real
        · simp only [choleskyUpper, Fin.cases_zero, Fin.cases_succ, hr]
          exact hrow0 j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [choleskyUpper, Fin.cases_succ, Fin.cases_zero]
          exact hT_col0 i'
        · simp only [choleskyUpper, Fin.cases_succ]
          exact congrFun (congrFun hT'_eq i') j'

/-- **Continuity of the Cholesky factorization** on the open cone of complex
positive-definite matrices (Sec. IV, p. 9, citing [20]). -/
public theorem choleskyUpper_continuousOn_posDef :
    ∀ {d : ℕ}, ContinuousOn (choleskyUpper (d := d)) {A | A.PosDef}
  | 0 => continuousOn_const
  | d + 1 => by
      have hA00_re_cont : Continuous fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ =>
          (A 0 0).re :=
        Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))
      have hA_entry_cont : ∀ i j : Fin (d + 1),
          Continuous fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ => A i j :=
        fun i j => (continuous_apply j).comp (continuous_apply i)
      have hSchur_cont : ContinuousOn (firstSchur (d := d)) {A | A.PosDef} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_matrix fun i j => ?_
        have hA00_sub : Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            (A.1 0 0).re :=
          hA00_re_cont.comp continuous_subtype_val
        have hinv : Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            ((A.1 0 0).re)⁻¹ :=
          hA00_sub.inv₀ fun A => (Complex.pos_iff.mp (A.2.diag_pos (i := 0))).1.ne'
        have hcoef : Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            (((A.1 0 0).re⁻¹ : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp hinv
        have hprod : Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            star (A.1 0 i.succ) * A.1 0 j.succ :=
          (continuous_star.comp ((hA_entry_cont 0 i.succ).comp continuous_subtype_val)).mul
            ((hA_entry_cont 0 j.succ).comp continuous_subtype_val)
        exact ((hA_entry_cont i.succ j.succ).comp continuous_subtype_val).sub (hcoef.mul hprod)
      have hT'_cont : ContinuousOn
          (fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ => choleskyUpper (firstSchur A))
          {A | A.PosDef} :=
        (choleskyUpper_continuousOn_posDef (d := d)).comp hSchur_cont
          (fun _ hA => firstSchur_posDef hA)
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_matrix fun i j => ?_
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · show Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            ((Real.sqrt (A.1 0 0).re : ℝ) : ℂ)
          exact Complex.continuous_ofReal.comp
            (Real.continuous_sqrt.comp (hA00_re_cont.comp continuous_subtype_val))
        · show Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            (((Real.sqrt (A.1 0 0).re)⁻¹ : ℝ) : ℂ) * A.1 0 j'.succ
          have hsqrt : Continuous
              fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
                Real.sqrt (A.1 0 0).re :=
            Real.continuous_sqrt.comp (hA00_re_cont.comp continuous_subtype_val)
          have hinv : Continuous
              fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
                (Real.sqrt (A.1 0 0).re)⁻¹ :=
            hsqrt.inv₀ fun A =>
              (Real.sqrt_pos.mpr (Complex.pos_iff.mp (A.2.diag_pos (i := 0))).1).ne'
          exact (Complex.continuous_ofReal.comp hinv).mul
            ((hA_entry_cont 0 j'.succ).comp continuous_subtype_val)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · show Continuous fun _ : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} => (0 : ℂ)
          exact continuous_const
        · show Continuous fun A : {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ // A.PosDef} =>
            choleskyUpper (firstSchur A.1) i' j'
          exact ((continuous_apply j').comp (continuous_apply i')).comp
            (continuousOn_iff_continuous_domRestrict.mp hT'_cont)

/-! ## Signed Cholesky Stratification and Proposition IV.2 -/

/-- Diagonal sign matrix `diag(±1)` associated with a `2^d` sign configuration
`s : Fin d → Bool` (true = `+1`, false = `-1`). -/
public def signDiag {d : ℕ} (s : Fin d → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => if s i then (1 : ℂ) else (-1 : ℂ)

/-- Real sign multiplier `±1` corresponding to `s i`. -/
public def signReal (b : Bool) : ℝ := if b then 1 else -1

public theorem signDiag_conjTranspose_mul_self {d : ℕ} (s : Fin d → Bool) :
    (signDiag s)ᴴ * signDiag s = 1 := by
  ext i j
  simp only [signDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    cases hs : s i <;> simp [hs]
  · simp [hij]

public theorem signDiag_mul_signDiag {d : ℕ} (s : Fin d → Bool) :
    signDiag s * signDiag s = 1 := by
  ext i j
  simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    cases s i <;> simp
  · simp [hij]

public theorem signDiag_mul_isUpperTriRealDiag {d : ℕ} (s : Fin d → Bool)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : IsUpperTriRealDiag T) :
    IsUpperTriRealDiag (signDiag s * T) := by
  refine ⟨?_, ?_⟩
  · intro i j hji
    simp only [signDiag, Matrix.diagonal_mul, hT.1 i j hji, mul_zero]
  · intro i
    simp only [signDiag, Matrix.diagonal_mul]
    cases s i <;> simp [hT.2 i]

/-- Every upper-triangular matrix `T ∈ ℝ^{d²}_{**}` with all diagonal entries
nonzero has injective action `T.mulVec`, hence `Tᴴ T` is strictly positive
definite and `Tr(Tᴴ T) > 0`. -/
public theorem upperTri_mulVec_injective {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T ∈ RStarStar d) : Function.Injective T.mulVec := by
  have hker : ∀ v : Fin d → ℂ, T *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hback : ∀ k : ℕ, ∀ i : Fin d, d - 1 - i.1 ≤ k → v i = 0 := by
      intro k
      induction k with
      | zero =>
          intro i hi
          have hlast : ∀ j : Fin d, i < j → False := by
            intro j hj
            omega
          have hrow := congrFun hv i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          have hsingle : (∑ j : Fin d, T i j * v j) = T i i * v i := by
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · rw [hT.1.1 i j hlt, zero_mul]
              · exact False.elim (hlast j hgt)
            · intro hi_mem
              exact absurd (Finset.mem_univ i) hi_mem
          rw [hsingle] at hrow
          have hTii_ne : T i i ≠ 0 := by
            intro h0
            exact hT.2 i (by simp [h0])
          exact (mul_eq_zero.mp hrow).resolve_left hTii_ne
      | succ k ih =>
          intro i hi
          have hrow := congrFun hv i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          have hsingle : (∑ j : Fin d, T i j * v j) = T i i * v i := by
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · rw [hT.1.1 i j hlt, zero_mul]
              · have hvj : v j = 0 := ih j (by omega)
                rw [hvj, mul_zero]
            · intro hi_mem
              exact absurd (Finset.mem_univ i) hi_mem
          rw [hsingle] at hrow
          have hTii_ne : T i i ≠ 0 := by
            intro h0
            exact hT.2 i (by simp [h0])
          exact (mul_eq_zero.mp hrow).resolve_left hTii_ne
    ext i
    exact hback (d - 1 - i.1) i le_rfl
  intro u v huv
  have hsub : T *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hsub)

public theorem gram_posDef_of_mem_RStarStar {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T ∈ RStarStar d) : (Tᴴ * T).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self T (upperTri_mulVec_injective hT)

public theorem gram_trace_re_pos_of_mem_RStarStar {d : ℕ} (hd : 0 < d)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T ∈ RStarStar d) :
    0 < ((Tᴴ * T).trace).re ∧ (Tᴴ * T).trace = (((Tᴴ * T).trace).re : ℂ) := by
  have hpd := gram_posDef_of_mem_RStarStar hT
  have hdiag_pos : ∀ i : Fin d, 0 < ((Tᴴ * T) i i).re ∧ 0 = ((Tᴴ * T) i i).im :=
    fun i => Complex.pos_iff.mp (hpd.diag_pos (i := i))
  have hre : 0 < ((Tᴴ * T).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => (hdiag_pos i).1) hne
  have him : ((Tᴴ * T).trace).im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (hdiag_pos i).2.symm
  exact ⟨hre, Complex.ext rfl (by simp [him])⟩

public theorem rhoParam_mem_densityInterior {d : ℕ} (hd : 0 < d)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T ∈ RStarStar d) :
    rhoParam T ∈ densityInterior d := by
  have hpd := gram_posDef_of_mem_RStarStar hT
  obtain ⟨htr_pos, htr_real⟩ := gram_trace_re_pos_of_mem_RStarStar hd hT
  have htr_ne : (Tᴴ * T).trace ≠ 0 := by
    rw [htr_real]
    exact Complex.ofReal_ne_zero.mpr htr_pos.ne'
  refine ⟨?_, rhoParam_trace T htr_ne⟩
  unfold rhoParam
  rw [htr_real, ← Complex.ofReal_inv]
  exact hpd.smul (by exact_mod_cast inv_pos.mpr htr_pos)

private theorem matrix_entry_continuous {m n : Type*} (i : m) (j : n) :
    Continuous fun M : Matrix m n ℂ => M i j :=
  (continuous_apply j).comp (continuous_apply i)

public theorem rhoParam_continuousOn_RStarStar {d : ℕ} (hd : 0 < d) :
    ContinuousOn (rhoParam (d := d)) (RStarStar d) := by
  have hgram : Continuous fun T : Matrix (Fin d) (Fin d) ℂ => Tᴴ * T :=
    continuous_matrix fun i j => by
      have heq : (fun T : Matrix (Fin d) (Fin d) ℂ => (Tᴴ * T) i j) =
          fun T => ∑ k : Fin d, star (T k i) * T k j := by
        funext T
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [heq]
      exact continuous_finsetSum Finset.univ fun k _ =>
        (continuous_star.comp (matrix_entry_continuous k i)).mul (matrix_entry_continuous k j)
  have htr : Continuous fun T : Matrix (Fin d) (Fin d) ℂ => (Tᴴ * T).trace :=
    continuous_finsetSum Finset.univ fun i _ =>
      (matrix_entry_continuous i i).comp hgram
  have hinv : ContinuousOn (fun T : Matrix (Fin d) (Fin d) ℂ => ((Tᴴ * T).trace)⁻¹)
      (RStarStar d) :=
    htr.continuousOn.inv₀ fun T hT => by
      obtain ⟨hpos, hreal⟩ := gram_trace_re_pos_of_mem_RStarStar hd hT
      rw [hreal]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hinv.smul hgram.continuousOn

/-- The stratum `D_{α, s}` of Proposition IV.2 (Sec. IV, p. 9): upper-triangular
matrices `T ∈ ℝ^{d²}_{**}` with Frobenius energy `Tr(Tᴴ T) = α > 0` and diagonal
sign configuration `s : Fin d → Bool`. -/
public def choleskyStratum (d : ℕ) (α : {a : ℝ // 0 < a}) (s : Fin d → Bool) :
    Set (RStarStar d) :=
  {T | ((T.1ᴴ * T.1).trace).re = α.1 ∧ ∀ i : Fin d, 0 < (T.1 i i).re ↔ s i = true}

/-- Explicit homeomorphism `D_{α, s} ≃ₜ int(S)` of Proposition IV.2 (Sec. IV, p. 9). -/
public noncomputable def choleskyStratumHomeo {d : ℕ} (hd : 0 < d)
    (α : {a : ℝ // 0 < a}) (s : Fin d → Bool) :
    (choleskyStratum d α s) ≃ₜ densityInterior d where
  toFun T := ⟨rhoParam T.1.1, rhoParam_mem_densityInterior hd T.1.2⟩
  invFun ρ := by
    let T0 := choleskyUpper ρ.1
    let T1 : Matrix (Fin d) (Fin d) ℂ := ((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * T0)
    have hT1_UT : IsUpperTriRealDiag T1 := by
      have hUT0 := signDiag_mul_isUpperTriRealDiag s (choleskyUpper_isUpperTriRealDiag ρ.1)
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · simp [T1]
        right
        exact hUT0.1 i j hji
      · simp [T1]
        right
        exact hUT0.2 i
    have hT1_diag : ∀ i : Fin d,
        (T1 i i).re = Real.sqrt α.1 * signReal (s i) * (T0 i i).re := by
      intro i
      simp only [T1, signDiag, signReal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
      cases s i <;> simp
    have hT1_mem : T1 ∈ RStarStar d := by
      refine ⟨hT1_UT, fun i => ?_⟩
      rw [hT1_diag i]
      have h1 : Real.sqrt α.1 ≠ 0 := (Real.sqrt_pos.mpr α.2).ne'
      have h2 : signReal (s i) ≠ 0 := by cases s i <;> norm_num [signReal]
      have h3 : (T0 i i).re ≠ 0 := (choleskyUpper_diag_pos ρ.2.1 i).ne'
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hT1_gram : T1ᴴ * T1 = (α.1 : ℂ) • ρ.1 := by
      have hchol := choleskyUpper_conjTranspose_mul_self ρ.2.1
      have hsqrt_sq : ((Real.sqrt α.1 : ℝ) : ℂ) * ((Real.sqrt α.1 : ℝ) : ℂ) = (α.1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt α.2.le
      calc T1ᴴ * T1
          = ((((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * T0))ᴴ) *
              (((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * T0)) := rfl
        _ = (((Real.sqrt α.1 : ℝ) : ℂ) * ((Real.sqrt α.1 : ℝ) : ℂ)) •
              (T0ᴴ * ((signDiag s)ᴴ * signDiag s) * T0) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
                Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (α.1 : ℂ) • (T0ᴴ * T0) := by
              rw [hsqrt_sq, signDiag_conjTranspose_mul_self, Matrix.mul_one]
        _ = (α.1 : ℂ) • ρ.1 := by rw [hchol]
    have hT1_stratum : (⟨T1, hT1_mem⟩ : RStarStar d) ∈ choleskyStratum d α s := by
      refine ⟨?_, ?_⟩
      · rw [hT1_gram, Matrix.trace_smul, ρ.2.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      · intro i
        rw [hT1_diag i]
        have h1 : 0 < Real.sqrt α.1 := Real.sqrt_pos.mpr α.2
        have h3 : 0 < (T0 i i).re := choleskyUpper_diag_pos ρ.2.1 i
        cases hsi : s i with
        | true =>
            simp only [signReal, ↓reduceIte, mul_one, iff_true]
            exact mul_pos h1 h3
        | false =>
            simp only [signReal, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, iff_false, not_lt]
            nlinarith [mul_pos h1 h3]
    exact ⟨⟨T1, hT1_mem⟩, hT1_stratum⟩
  left_inv T := by
    ext i j
    have hρ_def : rhoParam T.1.1 = ((α.1⁻¹ : ℝ) : ℂ) • (T.1.1ᴴ * T.1.1) := by
      obtain ⟨_, htr_real⟩ := gram_trace_re_pos_of_mem_RStarStar hd T.1.2
      unfold rhoParam
      rw [htr_real, T.2.1, Complex.ofReal_inv]
    let S : Matrix (Fin d) (Fin d) ℂ :=
      (((Real.sqrt α.1)⁻¹ : ℝ) : ℂ) • (signDiag s * T.1.1)
    have hS_UT : IsUpperTriRealDiag S := by
      have h1 := signDiag_mul_isUpperTriRealDiag s T.1.2.1
      refine ⟨fun a b hab => by simp [S, h1.1 a b hab], fun a => ?_⟩
      simp [S, h1.2 a]
    have hS_pos : ∀ a : Fin d, 0 < (S a a).re := by
      intro a
      have h1 : 0 < (Real.sqrt α.1)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr α.2)
      simp only [S, signDiag, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
      cases hsa : s a with
      | true =>
          have hpos_a : 0 < (T.1.1 a a).re := (T.2.2 a).mpr hsa
          simp only [↓reduceIte, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          exact mul_pos h1 hpos_a
      | false =>
          have hle_a : (T.1.1 a a).re ≤ 0 := not_lt.mp ((T.2.2 a).not.mpr (by simp [hsa]))
          have hneg_a : (T.1.1 a a).re < 0 := lt_of_le_of_ne hle_a (T.1.2.2 a)
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_neg,
            Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          nlinarith
    have hS_gram : Sᴴ * S = rhoParam T.1.1 := by
      rw [hρ_def]
      have hinv_sq : (((Real.sqrt α.1)⁻¹ : ℝ) : ℂ) * (((Real.sqrt α.1)⁻¹ : ℝ) : ℂ) =
          ((α.1⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt α.2.le]
      calc Sᴴ * S
          = ((((Real.sqrt α.1)⁻¹ : ℝ) : ℂ) * (((Real.sqrt α.1)⁻¹ : ℝ) : ℂ)) •
              (T.1.1ᴴ * ((signDiag s)ᴴ * signDiag s) * T.1.1) := by
                simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
                  Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = ((α.1⁻¹ : ℝ) : ℂ) • (T.1.1ᴴ * T.1.1) := by
              rw [hinv_sq, signDiag_conjTranspose_mul_self, Matrix.mul_one]
    have hS_eq : S = choleskyUpper (rhoParam T.1.1) :=
      choleskyUpper_unique hS_UT hS_pos hS_gram
    change ((((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * choleskyUpper (rhoParam T.1.1))) i j) =
      T.1.1 i j
    rw [← hS_eq]
    have hcancel :
        ((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * S) = T.1.1 := by
      simp only [S, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, signDiag_mul_signDiag,
        Matrix.one_mul]
      have h1 : ((Real.sqrt α.1 : ℝ) : ℂ) * (((Real.sqrt α.1)⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr α.2).ne'
      rw [h1, one_smul]
    exact congrFun (congrFun hcancel i) j
  right_inv ρ := by
    ext i j
    let T0 := choleskyUpper ρ.1
    let T1 : Matrix (Fin d) (Fin d) ℂ := ((Real.sqrt α.1 : ℝ) : ℂ) • (signDiag s * T0)
    have hT1_gram : T1ᴴ * T1 = (α.1 : ℂ) • ρ.1 := by
      have hchol := choleskyUpper_conjTranspose_mul_self ρ.2.1
      have hsqrt_sq : ((Real.sqrt α.1 : ℝ) : ℂ) * ((Real.sqrt α.1 : ℝ) : ℂ) = (α.1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt α.2.le
      calc T1ᴴ * T1
          = (((Real.sqrt α.1 : ℝ) : ℂ) * ((Real.sqrt α.1 : ℝ) : ℂ)) •
              (T0ᴴ * ((signDiag s)ᴴ * signDiag s) * T0) := by
                simp only [T1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
                  Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (α.1 : ℂ) • (T0ᴴ * T0) := by
              rw [hsqrt_sq, signDiag_conjTranspose_mul_self, Matrix.mul_one]
        _ = (α.1 : ℂ) • ρ.1 := by rw [hchol]
    have hα_ne : (α.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.2.ne'
    have hrho : rhoParam T1 = ρ.1 := by
      unfold rhoParam
      rw [hT1_gram, Matrix.trace_smul, ρ.2.2, smul_eq_mul, mul_one, smul_smul,
        inv_mul_cancel₀ hα_ne, one_smul]
    exact congrFun (congrFun hrho i) j
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (rhoParam_continuousOn_RStarStar hd).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun T => T.1.2)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hchol_cont : Continuous fun ρ : densityInterior d => choleskyUpper ρ.1 :=
      (choleskyUpper_continuousOn_posDef (d := d)).comp_continuous continuous_subtype_val
        (fun ρ => ρ.2.1)
    have hmul_cont : Continuous fun ρ : densityInterior d => signDiag s * choleskyUpper ρ.1 :=
      continuous_matrix fun i j => by
        have heq : (fun ρ : densityInterior d => (signDiag s * choleskyUpper ρ.1) i j) =
            fun ρ => ∑ k : Fin d, signDiag s i k * choleskyUpper ρ.1 k j := by
          funext ρ
          simp [Matrix.mul_apply]
        rw [heq]
        exact continuous_finsetSum Finset.univ fun k _ =>
          continuous_const.mul ((matrix_entry_continuous k j).comp hchol_cont)
    exact hmul_cont.const_smul ((Real.sqrt α.1 : ℝ) : ℂ)

/-- **Proposition IV.2 (Sec. IV, p. 9 of arXiv:1103.3682v2)**: For every
Hilbert-space dimension `d ≥ 1`, the Cholesky parameterization
`ρ : ℝ^{d²}_{**} → int(S)` satisfies Assumption A1 via the strata
`D_{α, s}` (`α > 0`, `s ∈ {±1}^d`). -/
public noncomputable def rhoParam_satisfiesAssumptionA1_propIV2 {d : ℕ} (hd : 0 < d) :
    SatisfiesAssumptionA1 (fun T : RStarStar d => rhoParam T.1) (densityInterior d) where
  Idx := {a : ℝ // 0 < a} × (Fin d → Bool)
  stratum p := choleskyStratum d p.1 p.2
  cover T := by
    obtain ⟨hpos, _⟩ := gram_trace_re_pos_of_mem_RStarStar hd T.2
    let α : {a : ℝ // 0 < a} := ⟨((T.1ᴴ * T.1).trace).re, hpos⟩
    let s : Fin d → Bool := fun i => decide (0 < (T.1 i i).re)
    refine ⟨(α, s), rfl, fun i => ?_⟩
    simp [s]
  homeo p := choleskyStratumHomeo hd p.1 p.2
  homeo_eq _ _ := rfl

/-! ## Section V: Corollary A, Density, and Infimum Equality -/

/-- **Corollary A (Sec. V, p. 10 of arXiv:1103.3682v2)**: For any convex
objective `F` on the density-matrix set `S`, every local minimizer
`T̂ ∈ ℝ^{d²}_{**}` of the parameterized problem `T ↦ F(ρ(T))` is a global
minimizer over `ℝ^{d²}_{**}`, and its image `ρ(T̂)` minimizes `F` globally over
`int(S)`. -/
public theorem local_min_is_global_corollaryA {d : ℕ} (hd : 0 < d)
    {F : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hF : ConvexOn ℝ (densitySet d) F)
    {T : RStarStar d} (hloc : IsLocalMin (fun X : RStarStar d => F (rhoParam X.1)) T) :
    (∀ ρ ∈ densityInterior d, F (rhoParam T.1) ≤ F ρ) ∧
    (∀ X : RStarStar d, F (rhoParam T.1) ≤ F (rhoParam X.1)) := by
  have hF_int : ConvexOn ℝ (densityInterior d) F :=
    hF.subset (densityInterior_subset_densitySet d) (densityInterior_convex d)
  exact local_min_is_global_theoremIV1 (densityInterior_convex d) hF_int
    (rhoParam_satisfiesAssumptionA1_propIV2 hd) hloc

/-- Maximally mixed state `I / d` lies in `int(S)` for every `d ≥ 1`. -/
public theorem maxMixed_mem_densityInterior {d : ℕ} (hd : 0 < d) :
    (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∈ densityInterior d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · exact Matrix.PosDef.one.smul (by exact_mod_cast inv_pos.mpr hd_pos)
  · simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast inv_mul_cancel₀ hd_pos.ne'

/-- Density of `int(S)` in `S` (Sec. V, p. 10): every density matrix `ρ ∈ S`
lies in the closure of `int(S)` via convex mixtures `(1 - t) ρ + t (I / d)`. -/
public theorem densityInterior_dense_in_densitySet {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ ∈ densitySet d) :
    ρ ∈ closure (densityInterior d) := by
  let μ : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1
  have hμ : μ ∈ densityInterior d := maxMixed_mem_densityInterior hd
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => (1 - t) • ρ + t • μ
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = ρ := by simp [γ]
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have htend : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 ρ) := by
      have hc := hγ_cont.continuousAt (x := (0 : ℝ))
      rwa [ContinuousAt, hγ0] at hc
    exact htend hU
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpre
  let t0 : ℝ := min (δ / 2) (1 / 2)
  have ht0_pos : 0 < t0 := lt_min (half_pos hδ_pos) (by norm_num)
  have ht0_le1 : t0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have ht0_ball : t0 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hγt0_mem : γ t0 ∈ densityInterior d := by
    have h1 : (((1 - t0 : ℝ) : ℂ) • ρ).PosSemidef :=
      hρ.2.1.smul (by simp [Complex.le_def]; linarith)
    have h2 : ((t0 : ℂ) • μ).PosDef :=
      hμ.1.smul (by exact_mod_cast ht0_pos)
    have hcomb : γ t0 = (t0 : ℂ) • μ + ((1 - t0 : ℝ) : ℂ) • ρ := by
      ext i j
      simp [γ, Complex.real_smul]
      ring
    rw [hcomb]
    refine ⟨h2.add_posSemidef h1, ?_⟩
    have htrμ : ((t0 : ℂ) • μ).trace = (t0 : ℂ) := by
      rw [Matrix.trace_smul, hμ.2, smul_eq_mul, mul_one]
    have htrρ : (((1 - t0 : ℝ) : ℂ) • ρ).trace = ((1 - t0 : ℝ) : ℂ) := by
      rw [Matrix.trace_smul, hρ.2.2, smul_eq_mul, mul_one]
    rw [Matrix.trace_add, htrμ, htrρ]
    push_cast
    ring
  exact ⟨γ t0, hδ_sub ht0_ball, hγt0_mem⟩

/-- Density of `ℝ^{d²}_{**}` in `ℝ^{d²}_{*}` (Sec. V, p. 10): every nonzero
upper-triangular matrix with real diagonal can be approximated arbitrarily
closely by one with all diagonal entries nonzero. -/
public theorem RStarStar_dense_in_RStar {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T ∈ RStar d) :
    T ∈ closure (RStarStar d) := by
  let D0 : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i => if (T i i).re = 0 then (1 : ℂ) else 0
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => T + (t : ℂ) • D0
  have hγ_cont : Continuous γ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hγ0 : γ 0 = T := by simp [γ]
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have htend : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 T) := by
      have hc := hγ_cont.continuousAt (x := (0 : ℝ))
      rwa [ContinuousAt, hγ0] at hc
    exact htend hU
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpre
  let t0 : ℝ := δ / 2
  have ht0_pos : 0 < t0 := half_pos hδ_pos
  have ht0_ball : t0 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
    exact half_lt_self hδ_pos
  have hγt0_mem : γ t0 ∈ RStarStar d := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hji
      simp [γ, D0, hT.1.1 i j hji, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
    · intro i
      by_cases h0 : (T i i).re = 0 <;> simp [γ, D0, h0, hT.1.2 i]
    · intro i
      by_cases h0 : (T i i).re = 0
      · simp [γ, D0, h0, ht0_pos.ne']
      · simp [γ, D0, h0]
  exact ⟨γ t0, hδ_sub ht0_ball, hγt0_mem⟩

/-- Infimum equality over `int(S)` and `S` (Sec. V, p. 10 display): for any
continuous `F` on `S`, `inf_{ρ ∈ S} F(ρ) = inf_{ρ ∈ int(S)} F(ρ)` whenever the
closed-set infimum is finite (bounded below). -/
public theorem csInf_densityInterior_eq_csInf_densitySet {d : ℕ} (hd : 0 < d)
    {F : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hF_cont : ContinuousOn F (densitySet d))
    (hF_bdd : BddBelow (F '' densitySet d)) :
    sInf (F '' densityInterior d) = sInf (F '' densitySet d) := by
  have hsub : densityInterior d ⊆ densitySet d := densityInterior_subset_densitySet d
  have hne_int : (F '' densityInterior d).Nonempty :=
    ⟨F ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1), _, maxMixed_mem_densityInterior hd, rfl⟩
  have hbdd_int : BddBelow (F '' densityInterior d) := hF_bdd.mono (Set.image_mono hsub)
  refine le_antisymm ?_ (csInf_le_csInf hF_bdd hne_int (Set.image_mono hsub))
  refine le_csInf (hne_int.mono (Set.image_mono hsub)) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont_at : ContinuousWithinAt F (densitySet d) ρ := hF_cont ρ hρ
  have hnhds_within : F ⁻¹' Metric.ball (F ρ) ε ∈ 𝓝[densitySet d] ρ :=
    hcont_at (Metric.ball_mem_nhds (F ρ) hε)
  rw [mem_nhdsWithin] at hnhds_within
  obtain ⟨U, hU_open, hρ_in, hU_sub⟩ := hnhds_within
  have hcl := mem_closure_iff_nhds.mp (densityInterior_dense_in_densitySet hd hρ) U
    (hU_open.mem_nhds hρ_in)
  obtain ⟨σ, hσ_U, hσ_int⟩ := hcl
  have hFdist : dist (F σ) (F ρ) < ε := hU_sub ⟨hσ_U, hsub hσ_int⟩
  have hFσ_le : F σ ≤ F ρ + ε := by
    rw [Real.dist_eq] at hFdist
    linarith [(abs_lt.mp hFdist).2]
  have hinf_le : sInf (F '' densityInterior d) ≤ F σ :=
    csInf_le hbdd_int ⟨σ, hσ_int, rfl⟩
  linarith

/-- Infimum equality over `ℝ^{d²}_{**}` and `ℝ^{d²}_{*}` (Sec. V, p. 10 display):
for any continuous `F` on `S`, `inf_{T ∈ ℝ^{d²}_{**}} F(ρ(T)) = inf_{T ∈ ℝ^{d²}_{*}} F(ρ(T))`. -/
public theorem csInf_RStarStar_eq_csInf_RStar {d : ℕ} (hd : 0 < d)
    {F : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hF_cont : ContinuousOn F (densitySet d))
    (hF_bdd : BddBelow (F '' densitySet d)) :
    sInf ((fun T => F (rhoParam T)) '' RStarStar d) =
    sInf ((fun T => F (rhoParam T)) '' RStar d) := by
  have himg_ss : (fun T => F (rhoParam T)) '' RStarStar d = F '' densityInterior d := by
    ext y
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨rhoParam T, rhoParam_mem_densityInterior hd hT, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      let e := choleskyStratumHomeo hd ⟨1, by norm_num⟩ (fun _ => true)
      let T := e.symm ⟨ρ, hρ⟩
      have hTeq : rhoParam T.1.1 = ρ :=
        congrArg Subtype.val (e.apply_symm_apply ⟨ρ, hρ⟩)
      exact ⟨T.1.1, T.1.2, by dsimp only; rw [hTeq]⟩
  have hsub_s : (fun T => F (rhoParam T)) '' RStar d ⊆ F '' densitySet d := by
    rintro _ ⟨T, hT, rfl⟩
    refine ⟨rhoParam T, ?_, rfl⟩
    have hpsd := gram_posSemidef T
    have htr_ne : (Tᴴ * T).trace ≠ 0 := by
      intro h0
      have hgram0 : Tᴴ * T = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hpsd).mp h0
      have hT0 : T = 0 := by
        ext i j
        have hdiag : (Tᴴ * T) j j = 0 := by rw [hgram0]; simp
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
        have hre : ∑ k : Fin d, Complex.normSq (T k j) = 0 := by
          have := congrArg Complex.re hdiag
          simp only [Complex.re_sum, Complex.zero_re] at this
          convert this using 2 with k _
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          ring
        have hki : Complex.normSq (T i j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hre i
            (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp hki
      exact hT.2 hT0
    have htr_pos : 0 < ((Tᴴ * T).trace).re ∧ (Tᴴ * T).trace = (((Tᴴ * T).trace).re : ℂ) := by
      have hnn := hpsd.trace_nonneg
      have him : ((Tᴴ * T).trace).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
      have hre_nn : 0 ≤ ((Tᴴ * T).trace).re := (Complex.nonneg_iff.mp hnn).1
      have hreal : (Tᴴ * T).trace = (((Tᴴ * T).trace).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      have hre_ne : ((Tᴴ * T).trace).re ≠ 0 := fun h0 =>
        htr_ne (by rw [hreal, h0, Complex.ofReal_zero])
      exact ⟨lt_of_le_of_ne hre_nn hre_ne.symm, hreal⟩
    refine ⟨?_, ?_, rhoParam_trace T htr_ne⟩
    · unfold rhoParam
      rw [htr_pos.2, ← Complex.ofReal_inv]
      exact (gram_isHermitian T).smul (Complex.conj_ofReal _)
    · unfold rhoParam
      rw [htr_pos.2, ← Complex.ofReal_inv]
      exact hpsd.smul (by simp [Complex.le_def]; exact htr_pos.1.le)
  have hne_ss : ((fun T => F (rhoParam T)) '' RStarStar d).Nonempty := by
    rw [himg_ss]
    exact ⟨F ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1), _, maxMixed_mem_densityInterior hd, rfl⟩
  have hbdd_s : BddBelow ((fun T => F (rhoParam T)) '' RStar d) := hF_bdd.mono hsub_s
  have hle1 : sInf (F '' densitySet d) ≤ sInf ((fun T => F (rhoParam T)) '' RStar d) :=
    csInf_le_csInf hF_bdd (hne_ss.mono (Set.image_mono (RStarStar_subset_RStar hd))) hsub_s
  have hle2 : sInf ((fun T => F (rhoParam T)) '' RStar d) ≤
      sInf ((fun T => F (rhoParam T)) '' RStarStar d) :=
    csInf_le_csInf hbdd_s hne_ss (Set.image_mono (RStarStar_subset_RStar hd))
  rw [himg_ss, csInf_densityInterior_eq_csInf_densitySet hd hF_cont hF_bdd] at hle2 ⊢
  exact le_antisymm hle1 hle2

/-! ## Gaussian and Multinomial Negative Log-Likelihood Convexity (Eq. 15, Sec. V) -/

/-- Scalar convexity of the Gaussian negative log-likelihood summand
`p ↦ (p - f)² / (2 p)` on `(0, ∞)` (Sec. III Eq. (15) & Sec. V p. 11). -/
public theorem gaussian_term_convexOn (f : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun p => (p - f) ^ 2 / (2 * p)) := by
  refine ⟨convex_Ioi 0, fun p hp q hq a b ha hb hab => ?_⟩
  have hp' : 0 < p := hp
  have hq' : 0 < q := hq
  have hm : 0 < a * p + b * q := by
    rcases lt_or_eq_of_le ha with ha_pos | ha0
    · have : 0 < a * p := mul_pos ha_pos hp'
      have : 0 ≤ b * q := mul_nonneg hb hq'.le
      linarith
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq'
  -- Algebraic identity:
  -- a*(p-f)^2/(2p) + b*(q-f)^2/(2q) - (ap+bq-f)^2/(2(ap+bq))
  -- = a*b*f^2*(p-q)^2 / (2*p*q*(a*p+b*q)) ≥ 0.
  have hdiff :
      a * ((p - f) ^ 2 / (2 * p)) + b * ((q - f) ^ 2 / (2 * q)) -
        ((a * p + b * q - f) ^ 2 / (2 * (a * p + b * q))) =
      a * b * f ^ 2 * (p - q) ^ 2 / (2 * p * q * (a * p + b * q)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    field_simp [hp'.ne', hq'.ne', hm.ne']
    ring
  have hnn : 0 ≤ a * b * f ^ 2 * (p - q) ^ 2 / (2 * p * q * (a * p + b * q)) := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- Matrix-domain convexity of the Gaussian negative log-likelihood Eq. (15)
`F(ρ) = ∑_μ (Tr(O_μ ρ) - f_μ)² / (2 Tr(O_μ ρ))` on the positive-probability
feasible region (Sec. V, p. 11). -/
public theorem gaussian_negLogLikelihood_convexOn {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Matrix (Fin d) (Fin d) ℂ) (f : ι → ℝ) :
    ConvexOn ℝ {ρ ∈ densitySet d | ∀ μ, 0 < ((O μ * ρ).trace).re}
      (fun ρ => ∑ μ, (((O μ * ρ).trace).re - f μ) ^ 2 / (2 * ((O μ * ρ).trace).re)) := by
  have hdom : Convex ℝ {ρ ∈ densitySet d | ∀ μ, 0 < ((O μ * ρ).trace).re} := by
    intro ρ hρ σ hσ a b ha hb hab
    refine ⟨densitySet_convex d hρ.1 hσ.1 ha hb hab, fun μ => ?_⟩
    have htr : ((O μ * (a • ρ + b • σ)).trace).re =
        a * ((O μ * ρ).trace).re + b * ((O μ * σ).trace).re := by
      simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.real_smul,
        Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr]
    rcases lt_or_eq_of_le ha with ha_pos | ha0
    · linarith [mul_pos ha_pos (hρ.2 μ), mul_nonneg hb (hσ.2 μ).le]
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hσ.2 μ
  refine ⟨hdom, fun ρ hρ σ hσ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have htr : ((O μ * (a • ρ + b • σ)).trace).re =
      a * ((O μ * ρ).trace).re + b * ((O μ * σ).trace).re := by
    simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.real_smul,
      Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr]
  simpa [smul_eq_mul] using (gaussian_term_convexOn (f μ)).2 (hρ.2 μ) (hσ.2 μ) ha hb hab

/-- Matrix-domain convexity of the multinomial negative log-likelihood
`F(ρ) = -∑_μ n_μ log Tr(O_μ ρ)` on the positive-probability feasible region
(Sec. II & Sec. V, p. 11). -/
public theorem multinomial_negLogLikelihood_convexOn {d : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Matrix (Fin d) (Fin d) ℂ) (n : ι → ℝ) (hn : ∀ μ, 0 ≤ n μ) :
    ConvexOn ℝ {ρ ∈ densitySet d | ∀ μ, 0 < ((O μ * ρ).trace).re}
      (fun ρ => -(∑ μ, n μ * Real.log ((O μ * ρ).trace).re)) := by
  have hdom : Convex ℝ {ρ ∈ densitySet d | ∀ μ, 0 < ((O μ * ρ).trace).re} := by
    intro ρ hρ σ hσ a b ha hb hab
    refine ⟨densitySet_convex d hρ.1 hσ.1 ha hb hab, fun μ => ?_⟩
    have htr : ((O μ * (a • ρ + b • σ)).trace).re =
        a * ((O μ * ρ).trace).re + b * ((O μ * σ).trace).re := by
      simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.real_smul,
        Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr]
    rcases lt_or_eq_of_le ha with ha_pos | ha0
    · linarith [mul_pos ha_pos (hρ.2 μ), mul_nonneg hb (hσ.2 μ).le]
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hσ.2 μ
  refine ⟨hdom, fun ρ hρ σ hσ a b ha hb hab => ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  have htr : ∀ μ, ((O μ * (a • ρ + (1 - a) • σ)).trace).re =
      (1 - a) * ((O μ * σ).trace).re + a * ((O μ * ρ).trace).re := by
    intro μ
    simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.real_smul,
      Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp_rw [htr]
  have hseg := negLogLikelihood_convex_segment n
    (fun μ => ((O μ * σ).trace).re) (fun μ => ((O μ * ρ).trace).re) hn hσ.2 hρ.2 ha ha1
  simp only [smul_eq_mul]
  linarith

/-! ## Single-Qubit Parameterized Matrix and Measurement Formulas (Eqs. 16–17) -/

/-- Upper-triangular 1-qubit Cholesky matrix `T(t₁, t₂, t₃, t₄)` of Eq. (10)
with `d = 2`. -/
public def oneQubitT (t₁ t₂ t₃ t₄ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t₁ : ℂ), (t₃ : ℂ) + Complex.I * (t₄ : ℂ);
     0, (t₂ : ℂ)]

/-- Eq. (16) (p. 6): explicit entries of the 1-qubit parameterized density
matrix `ρ(t) = T(t)ᴴ T(t) / Tr(T(t)ᴴ T(t))` and its trace `t₁² + t₂² + t₃² + t₄²`. -/
public theorem oneQubit_rhoParam_eq16 (t₁ t₂ t₃ t₄ : ℝ) :
    let T := oneQubitT t₁ t₂ t₃ t₄
    let normSq : ℝ := t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2
    (Tᴴ * T) =
      !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
         ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
           ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)] ∧
    (Tᴴ * T).trace = (normSq : ℂ) := by
  intro T normSq
  have hmul :
      Tᴴ * T =
        !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
           ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
             ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, oneQubitT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · ring
    · ring
    · ring
    · ring_nf; simp [Complex.I_sq]
  refine ⟨hmul, ?_⟩
  rw [hmul]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, normSq]
  push_cast
  ring

/-- Eq. (17) (p. 7): Born probabilities for the four polarization projectors
`|H⟩⟨H|, |V⟩⟨V|, |D⟩⟨D|, |R⟩⟨R|` on `ρ(t)`. -/
public theorem oneQubit_bornProbs_eq17 (t₁ t₂ t₃ t₄ : ℝ)
    (hne : t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 ≠ 0) :
    let ρ := rhoParam (oneQubitT t₁ t₂ t₃ t₄)
    let N : ℝ := t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2
    let pH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let pV : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let pD : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    let pR : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, (1 / 2 : ℂ)]
    ((pH * ρ).trace).re = t₁ ^ 2 / N ∧
    ((pV * ρ).trace).re = (t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) / N ∧
    ((pD * ρ).trace).re = (1 / 2) * (1 + 2 * t₁ * t₃ / N) ∧
    ((pR * ρ).trace).re = (1 / 2) * (1 - 2 * t₁ * t₄ / N) := by
  intro ρ N pH pV pD pR
  obtain ⟨hgram, htr⟩ := oneQubit_rhoParam_eq16 t₁ t₂ t₃ t₄
  have hρ : ρ = ((N⁻¹ : ℝ) : ℂ) • ((oneQubitT t₁ t₂ t₃ t₄)ᴴ * oneQubitT t₁ t₂ t₃ t₄) := by
    simp only [ρ, rhoParam, htr, Complex.ofReal_inv, N]
  rw [hρ, hgram]
  have h1 : ((pH * (((N⁻¹ : ℝ) : ℂ) •
      !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
         ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
           ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)])).trace).re = t₁ ^ 2 / N := by
    simp [pH, Matrix.trace, Fin.sum_univ_two, -Complex.ofReal_pow]
    ring
  have h2 : ((pV * (((N⁻¹ : ℝ) : ℂ) •
      !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
         ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
           ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)])).trace).re =
      (t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) / N := by
    simp [pV, Matrix.trace, Fin.sum_univ_two, -Complex.ofReal_pow]
    ring
  have h3 : ((pD * (((N⁻¹ : ℝ) : ℂ) •
      !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
         ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
           ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)])).trace).re =
      (1 / 2) * (1 + 2 * t₁ * t₃ / N) := by
    simp [pD, Matrix.trace, Fin.sum_univ_two, -Complex.ofReal_pow]
    have hN : N ≠ 0 := hne
    field_simp [hN]
    dsimp only [N]
    ring
  have h4 : ((pR * (((N⁻¹ : ℝ) : ℂ) •
      !![((t₁ ^ 2 : ℝ) : ℂ), ((t₁ * t₃ : ℝ) : ℂ) + Complex.I * ((t₁ * t₄ : ℝ) : ℂ);
         ((t₁ * t₃ : ℝ) : ℂ) - Complex.I * ((t₁ * t₄ : ℝ) : ℂ),
           ((t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℝ) : ℂ)])).trace).re =
      (1 / 2) * (1 - 2 * t₁ * t₄ / N) := by
    simp [pR, Matrix.trace, Fin.sum_univ_two, -Complex.ofReal_pow]
    have hN : N ≠ 0 := hne
    field_simp [hN]
    dsimp only [N]
    ring
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section VI: Scale-Invariance Gradient Vanishing (`‖∇F(ρ(c T))‖ = c⁻¹ ‖∇F(ρ(T))‖ → 0`) -/

/-- **Sec. VI scale-invariance gradient decay (p. 11)**: Because `ρ(c T) = ρ(T)`
is positively homogeneous of degree `0`, any differentiable composite
`g(T) = F(ρ(T))` satisfies `Df(c T) = c⁻¹ • Df(T)` for every `c > 0`, so its
gradient norm decays as `c⁻¹ ‖Df(T)‖ → 0` as `c → ∞` even at non-stationary
points. -/
public theorem scaleInvariant_fderiv_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hinv : ∀ (c : ℝ), 0 < c → ∀ x : E, g (c • x) = g x)
    {x : E} {L : E →L[ℝ] ℝ} (hL : HasFDerivAt g L x) :
    (∀ {c : ℝ}, 0 < c → HasFDerivAt g (c⁻¹ • L) (c • x)) ∧
    Filter.Tendsto (fun c : ℝ => ‖c⁻¹ • L‖) Filter.atTop (𝓝 0) := by
  have hderiv : ∀ {c : ℝ}, 0 < c → HasFDerivAt g (c⁻¹ • L) (c • x) := by
    intro c hc
    have hlin : HasFDerivAt (fun y : E => c⁻¹ • y)
        (c⁻¹ • ContinuousLinearMap.id ℝ E) (c • x) :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul c⁻¹
    have hcomp : HasFDerivAt (fun y : E => g (c⁻¹ • y))
        (L.comp (c⁻¹ • ContinuousLinearMap.id ℝ E)) (c • x) := by
      have hpt : c⁻¹ • (c • x) = x := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [← hpt] at hL
      exact hL.comp (c • x) hlin
    have heq_fn : (fun y : E => g (c⁻¹ • y)) = g := funext fun y => hinv c⁻¹ (inv_pos.mpr hc) y
    have heq_map : L.comp (c⁻¹ • ContinuousLinearMap.id ℝ E) = c⁻¹ • L := by
      ext v
      simp
    rw [heq_fn, heq_map] at hcomp
    exact hcomp
  refine ⟨hderiv, ?_⟩
  have hnorm : (fun c : ℝ => ‖c⁻¹ • L‖) = fun c : ℝ => |c⁻¹| * ‖L‖ := by
    funext c
    exact norm_smul c⁻¹ L
  rw [hnorm]
  have h0 : Filter.Tendsto (fun c : ℝ => |c⁻¹|) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun c : ℝ => c⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using h1.abs
  simpa using h0.mul_const ‖L‖

/-! ## Confirmed Source Errata in arXiv:1103.3682v2 -/

/-- **Confirmed Erratum `e001` (Sec. II.A, Eq. (5), p. 3)**:
The text prints `B_{νμ} = tr(O_μ Γ_ν)` with transposed indices for the linear
inversion system `B s = f` where `f_μ = tr(O_μ ρ) = ∑_ν S_ν tr(O_μ Γ_ν)`.
With an asymmetric `2 × 2` system (`B_{01} = 1, B_{10} = 0`), the transposed
matrix fails `Bᵀ s = f` while `B_{μν} = tr(O_μ Γ_ν)` satisfies `B s = f`. -/
public theorem erratum_eq5_transposed_index :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let s : Fin 2 → ℝ := ![0, 1]
    let f : Fin 2 → ℝ := ![1, 1]
    B *ᵥ s = f ∧ Bᵀ *ᵥ s ≠ f := by
  intro B s f
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [B, s, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    simp [B, s, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- **Confirmed Erratum `e002` (Sec. III, Eq. (10), p. 5)**:
Eq. (10) prints the `(d - 1, d)` entry of `T(t)` as `t_{3d - 1} + i t_{3d - 2}`,
which both reverses the real/imaginary index order (`3d - 2 < 3d - 1`) and
disagrees with the true upper-triangular parameter count `d²` for all `d ≥ 4`
(since `3d - 1 < d² - 1` for every `d ≥ 4`). -/
public theorem erratum_eq10_index_collision (d : ℕ) (hd : 4 ≤ d) :
    3 * d - 2 < 3 * d - 1 ∧ 3 * d - 1 < d ^ 2 - 1 := by
  constructor
  · omega
  · have hmul : 3 * d + 1 ≤ d * d := by nlinarith
    have hsq : d ^ 2 = d * d := sq d
    omega

/-- **Confirmed Erratum `e003` (Sec. V, p. 10) & Repair**:
1. Informational completeness of `{O_μ}` together with mere convexity of `F(ρ)`
   does *not* guarantee uniqueness of the minimizer of `min_{ρ ∈ S} F(ρ)`:
   even on `d = 2` with the informationally complete Pauli/projector set
   `{|H⟩⟨H|, |V⟩⟨V|, |D⟩⟨D|, |R⟩⟨R|}`, the constant convex objective `F(ρ) = 0`
   (and the multinomial objective with all counts `n_μ = 0`) attains its global
   minimum at two distinct density matrices `|0⟩⟨0| ≠ |1⟩⟨1|`.
2. Adding strict convexity of `F` on `S` repairs the uniqueness claim. -/
public theorem erratum_secV_ic_not_unique :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let F : Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun _ => 0
    ConvexOn ℝ (densitySet 2) F ∧
    ρ₀ ∈ densitySet 2 ∧ ρ₁ ∈ densitySet 2 ∧ ρ₀ ≠ ρ₁ ∧
    (∀ σ ∈ densitySet 2, F ρ₀ ≤ F σ) ∧
    (∀ σ ∈ densitySet 2, F ρ₁ ≤ F σ) := by
  intro ρ₀ ρ₁ F
  have hρ₀ : ρ₀ ∈ densitySet 2 := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀]
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀], fun x => ?_⟩
      simp only [ρ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
        add_zero, mul_zero, Pi.star_apply]
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    · simp [ρ₀, Matrix.trace, Fin.sum_univ_two]
  have hρ₁ : ρ₁ ∈ densitySet 2 := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁]
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁], fun x => ?_⟩
      simp only [ρ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
        zero_add, mul_zero, Pi.star_apply]
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    · simp [ρ₁, Matrix.trace, Fin.sum_univ_two]
  have hne : ρ₀ ≠ ρ₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [ρ₀, ρ₁] at h00
  exact ⟨convexOn_const 0 (densitySet_convex 2), hρ₀, hρ₁, hne,
    fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- Repaired uniqueness theorem for Sec. V (p. 10): if `F` is strictly convex
on `S`, then `min_{ρ ∈ S} F(ρ)` has at most one global minimizer. -/
public theorem unique_min_of_strictConvexOn {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hF : StrictConvexOn ℝ (densitySet d) F)
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ}
    (h1 : ρ₁ ∈ densitySet d) (h2 : ρ₂ ∈ densitySet d)
    (hmin1 : ∀ σ ∈ densitySet d, F ρ₁ ≤ F σ)
    (hmin2 : ∀ σ ∈ densitySet d, F ρ₂ ≤ F σ) :
    ρ₁ = ρ₂ := by
  by_contra hne
  have heq : F ρ₁ = F ρ₂ := le_antisymm (hmin1 ρ₂ h2) (hmin2 ρ₁ h1)
  have hmid_mem : (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂ ∈ densitySet d :=
    densitySet_convex d h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hF.2 h1 h2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hge := hmin1 _ hmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

end QatlibQuantumMeasurement.Papers.LocalMLE11
