module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde
public import QatlibQuantumMeasurement.Papers.RandUnitary09.UnitaryOrbit

/-!
# One-parameter unitary orbit dimension, PSI-completeness, and kicked-top symmetry

Formalization of the remaining analytic results of
"Random unitary maps for quantum state reconstruction"
(Seth T. Merkel, Carlos A. Riofrío, Steven T. Flammia, and Ivan H. Deutsch,
arXiv:0912.2101v1):

* **Sec. II, Eqs. (2)–(3) & Cartan obstruction (p. 2)**:
  The traceless diagonal Cartan subalgebra `D₀` has dimension `d - 1`, commutes with
  `U₀ = diag(e^{-i φ_j})`, and its trace-orthogonal subspace `B = {g ∈ D₀ | Tr(g O) = 0}` has
  `dim B ≥ d - 2` and annihilates the entire orbit `O_n`, proving strict informational
  incompleteness whenever `d > 2`.
* **Sec. II, Eqs. (3), (6)–(11) Exact orbit dimension & saturation (pp. 2–3)**:
  Universal upper bound `dim span {O_n} ≤ d² - d + 1`, necessity of Conditions 1 and 2 of Eq. (11),
  exact saturation `dim span {O_n} = d² - d + 1` (via Vandermonde linear independence of
  `O_0, …, O_{d²-d}`) under Conditions 1–3 modulo `2π`, vanishing unmeasured fraction
  `(d - 2) / (d² - 1) → 0` as `d → ∞`, and a concrete counterexample showing that Condition 3 of
  Eq. (11) requires distinctness modulo `2π` (not merely `φ_j - φ_k ≠ φ_{j'} - φ_{k'}` in `ℝ`).
* **Sec. III, Eqs. (14)–(15) ML recovery, covariance seminorm, qubit positivity, and pure-state
  PSI-completeness (pp. 4–5)**:
  Exact noiseless least-squares recovery Eq. (14), positive-semidefiniteness and triangle
  inequality of the covariance seminorm Eq. (15), qubit positivity uniqueness at `⟨σ_z⟩ = 1`,
  PSD `2 × 2` minor inequality `ρ_{ii} ρ_{jj} ≥ |ρ_{ij}|²`, pure-state equality, and explicit
  diagonal reconstruction `ρ_{ii} = (|ρ_{ij}| · |ρ_{ik}|) / |ρ_{jk}|` from measured off-diagonal
  elements.
* **Sec. IV, Eqs. (16)–(17) Quantum Kicked Top symmetry reduction (pp. 6–7)**:
  Block-diagonal parity-invariant orbit dimension bound `d² - d + 1 - 2 d_+ d_-`, giving rank `19`
  at `J = 3` (`d = 7, d_+ = 3, d_- = 4`) versus `43` for the symmetry-broken double kicked top.
-/

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

@[expose] public section

open scoped BigOperators Matrix
open Filter Topology

/-! ## Section 1: Cartan commutant obstruction and `dim B ≥ d - 2` (Eqs. 2–3) -/

/-- The diagonal unitary matrix `U₀ = diag(e^{-i φ_j})` of Eq. (4) of arXiv:0912.2101v1. -/
public noncomputable def diagU {d : ℕ} (φ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a => freqRatio (φ a)

/-- `diagU φ` is unitary: `U₀ U₀† = I` and `U₀† U₀ = I`. -/
public theorem diagU_unitary {d : ℕ} (φ : Fin d → ℝ) :
    diagU φ * (diagU φ)ᴴ = 1 ∧ (diagU φ)ᴴ * diagU φ = 1 := by
  have hunit : ∀ a : Fin d, freqRatio (φ a) * star (freqRatio (φ a)) = 1 := by
    intro a
    apply Complex.ext
    · simp only [freqRatio, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.one_re]
      have := Real.cos_sq_add_sin_sq (φ a)
      linarith [show Real.cos (φ a) * Real.cos (φ a) = Real.cos (φ a) ^ 2 by ring,
        show Real.sin (φ a) * Real.sin (φ a) = Real.sin (φ a) ^ 2 by ring]
    · simp [freqRatio, Complex.mul_im]; ring
  constructor
  · ext i j
    simp only [diagU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simpa only [↓reduceIte] using hunit i
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  · ext i j
    simp only [diagU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simpa only [↓reduceIte, mul_comm] using hunit i
      · intro k _ hki; simp [hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Every diagonal matrix commutes with `U₀ = diag(e^{-i φ_j})`: `U₀ g U₀† = g`. -/
public theorem diagU_comm_diagonal {d : ℕ} (φ : Fin d → ℝ) (v : Fin d → ℂ) :
    diagU φ * Matrix.diagonal v * (diagU φ)ᴴ = Matrix.diagonal v := by
  have hcomm : diagU φ * Matrix.diagonal v = Matrix.diagonal v * diagU φ := by
    simp only [diagU, Matrix.diagonal_mul_diagonal]
    congr 1; ext a; ring
  rw [hcomm, mul_assoc, (diagU_unitary φ).1, mul_one]

/-- The Cartan subalgebra of traceless diagonal matrices `D₀ = {diag(v) | ∑ v_j = 0}`
inside `Matrix (Fin d) (Fin d) ℂ` (Sec. II, p. 2 of arXiv:0912.2101v1). -/
public def cartanDiagSubspace (d : ℕ) : Submodule ℂ (Fin d → ℂ) :=
  LinearMap.ker
    ({ toFun := fun v : Fin d → ℂ => ∑ j : Fin d, v j
       map_add' := fun u v => by simp [Finset.sum_add_distrib]
       map_smul' := fun c v => by simp [Finset.mul_sum] } : (Fin d → ℂ) →ₗ[ℂ] ℂ)

/-- The trace-orthogonal commutant obstruction subspace
`B = {v ∈ D₀ | Tr(diag(v) O) = 0}` (Sec. II, Eq. (2)–(3), p. 2 of arXiv:0912.2101v1). -/
public def missingDiagSubspace {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (Fin d → ℂ) :=
  (cartanDiagSubspace d) ⊓
    LinearMap.ker
      ({ toFun := fun v : Fin d → ℂ => ∑ j : Fin d, v j * O j j
         map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } : (Fin d → ℂ) →ₗ[ℂ] ℂ)

/-- Every element `v ∈ B` gives a traceless diagonal matrix `g = diag(v)` that commutes with `U₀`
and is trace-orthogonal to the entire orbit `O_n` (Eq. (2) of arXiv:0912.2101v1). -/
public theorem missingDiag_trace_orbit_zero {d : ℕ} (φ : Fin d → ℝ)
    (O : Matrix (Fin d) (Fin d) ℂ) {v : Fin d → ℂ} (hv : v ∈ missingDiagSubspace O) (n : ℕ) :
    (Matrix.diagonal v).trace = 0 ∧
    (orbit (diagU φ) O n * Matrix.diagonal v).trace = 0 := by
  have hv1 : ∑ j : Fin d, v j = 0 := by
    have := hv.1
    simpa [cartanDiagSubspace] using this
  have hv2 : ∑ j : Fin d, v j * O j j = 0 := by
    have := hv.2
    simpa [missingDiagSubspace] using this
  have htr : (Matrix.diagonal v).trace = 0 := by
    simpa [Matrix.trace, Matrix.diag] using hv1
  have horth : (Matrix.diagonal v * O).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    trans ∑ j : Fin d, v j * O j j
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · exact hv2
  exact ⟨htr, trace_orbit_mul_eq_zero (diagU φ) O (Matrix.diagonal v)
    (diagU_comm_diagonal φ v) horth n⟩

/-- **Sec. II, Eq. (3) Cartan & missing-subspace dimension bounds (p. 2 of arXiv:0912.2101v1)**:
1. `dim D₀ = d - 1` for `d ≥ 1`,
2. `dim B ≥ d - 2` for `d ≥ 2`,
3. for every `d ≥ 3`, there exists a nonzero traceless operator `g = diag(v)` commuting with `U₀`
   and trace-orthogonal to every `O_n` (strict informational incompleteness). -/
public theorem cartan_and_missing_finrank {d : ℕ} (hd : 1 ≤ d)
    (O : Matrix (Fin d) (Fin d) ℂ) :
    Module.finrank ℂ (cartanDiagSubspace d) = d - 1 ∧
    d - 2 ≤ Module.finrank ℂ (missingDiagSubspace O) := by
  let fTrace : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ j : Fin d, v j
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let fO : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ j : Fin d, v j * O j j
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] }
  have hker1 : cartanDiagSubspace d = LinearMap.ker fTrace := by
    ext v; simp [cartanDiagSubspace, fTrace]
  have hker2 : missingDiagSubspace O = LinearMap.ker (fTrace.prod fO) := by
    ext v; simp [missingDiagSubspace, cartanDiagSubspace, fTrace, fO]
  have hsurj : Function.Surjective fTrace := by
    intro c
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨fun j => if j = i₀ then c else 0, ?_⟩
    simp [fTrace]
  have hrank1 : Module.finrank ℂ (LinearMap.range fTrace) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker fTrace
  rw [hrank1, Module.finrank_fin_fun] at hrn1
  have hdimD : Module.finrank ℂ (cartanDiagSubspace d) = d - 1 := by
    rw [hker1]; omega
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (fTrace.prod fO)
  rw [Module.finrank_fin_fun] at hrn2
  have hrange2 : Module.finrank ℂ (LinearMap.range (fTrace.prod fO)) ≤ 2 := by
    calc
      Module.finrank ℂ (LinearMap.range (fTrace.prod fO))
        ≤ Module.finrank ℂ (ℂ × ℂ) := Submodule.finrank_le _
      _ = 2 := by simp [Module.finrank_prod]
  have hdimB : d - 2 ≤ Module.finrank ℂ (missingDiagSubspace O) := by
    rw [hker2]; omega
  exact ⟨hdimD, hdimB⟩

/-- Strict informational incompleteness for every `d ≥ 3` (Sec. II, p. 2):
there exists a nonzero traceless diagonal matrix `g` orthogonal to every orbit operator `O_n`. -/
public theorem one_param_orbit_incomplete_of_three_le {d : ℕ} (hd : 3 ≤ d)
    (φ : Fin d → ℝ) (O : Matrix (Fin d) (Fin d) ℂ) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ (Matrix.diagonal v).trace = 0 ∧
      ∀ n : ℕ, (orbit (diagU φ) O n * Matrix.diagonal v).trace = 0 := by
  have hpos : 0 < Module.finrank ℂ (missingDiagSubspace O) := by
    have := (cartan_and_missing_finrank (by omega) O).2
    omega
  have hnt : Nontrivial (missingDiagSubspace O) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : missingDiagSubspace O)
  have hv0 : v ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨v, hv0, (missingDiag_trace_orbit_zero φ O hv 0).1,
    fun n => (missingDiag_trace_orbit_zero φ O hv n).2⟩

/-! ## Section 2: Exact orbit span dimension `dim A ≤ d² - d + 1` and Eq. (11) saturation -/

/-- Diagonal part `diagPart O = ∑_j O_{jj} |j⟩⟨j|` of an operator `O` (Eq. (6)). -/
public def diagPart {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => O j j

/-- The `1 + d(d - 1)` explicit generators of the orbit ambient subspace:
`diagPart O` together with the off-diagonal matrix units `E_{kj}` (`k ≠ j`). -/
public def offDiagIndex (d : ℕ) : Type := { p : Fin d × Fin d // p.1 ≠ p.2 }

noncomputable instance instFintypeOffDiagIndex (d : ℕ) : Fintype (offDiagIndex d) :=
  Subtype.fintype (fun p : Fin d × Fin d => p.1 ≠ p.2)

private theorem card_offDiagIndex (d : ℕ) : Fintype.card (offDiagIndex d) = d * d - d := by
  classical
  have h1 : Fintype.card { p : Fin d × Fin d // p.1 ≠ p.2 } =
      Fintype.card (Fin d × Fin d) - Fintype.card { p : Fin d × Fin d // p.1 = p.2 } :=
    Fintype.card_subtype_compl (fun p : Fin d × Fin d => p.1 = p.2)
  have hdiag : Fintype.card { p : Fin d × Fin d // p.1 = p.2 } = d := by
    refine (Fintype.card_congr
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h)
        right_inv := fun _ => rfl }).trans (Fintype.card_fin d)
  rw [hdiag, Fintype.card_prod, Fintype.card_fin] at h1
  exact h1

/-- Eq. (6) of arXiv:0912.2101v1 (p. 2): every orbit matrix `O_n` decomposes as
`O_n = diagPart O + ∑_{j ≠ k} e^{-in(φ_j - φ_k)} O_{kj} E_{kj}`. -/
public theorem orbit_eq6_decomp {d : ℕ} (φ : Fin d → ℝ) (O : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    orbit (diagU φ) O n =
      diagPart O +
        ∑ p : offDiagIndex d,
          ((eigenRatio φ (p.1.2, p.1.1)) ^ n * O p.1.1 p.1.2) •
            Matrix.single p.1.1 p.1.2 (1 : ℂ) := by
  ext k j
  rw [diagU, orbit_diagonal_entry]
  simp only [diagPart, Matrix.add_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hkj : k = j
  · subst hkj
    have hdiag_eig : eigenRatio φ (k, k) = 1 := by
      apply Complex.ext <;> simp [eigenRatio, freqRatio]
    rw [hdiag_eig, one_pow, one_mul]
    simp only [↓reduceIte]
    have hzero :
        ∑ p : offDiagIndex d,
          eigenRatio φ (p.1.2, p.1.1) ^ n * O p.1.1 p.1.2 *
            (if p.1.1 = k ∧ p.1.2 = k then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : ¬(p.1.1 = k ∧ p.1.2 = k) := fun ⟨h1, h2⟩ => p.2 (h1.trans h2.symm)
      simp [hne]
    rw [hzero, add_zero]
  · simp only [hkj, ↓reduceIte, zero_add]
    let p₀ : offDiagIndex d := ⟨(k, j), hkj⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro p _ hp
      have hne : ¬(p.1.1 = k ∧ p.1.2 = j) := by
        intro ⟨h1, h2⟩
        apply hp
        apply Subtype.ext
        exact Prod.ext h1 h2
      simp [hne]
    · intro h; exact (h (Finset.mem_univ p₀)).elim

private theorem finrank_span_range_le_card {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℂ V] (gen : ι → V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range gen)) ≤ Fintype.card ι := by
  classical
  have hr : Set.range gen = ↑(Finset.univ.image gen) := by simp
  rw [hr]
  exact (finrank_span_finset_le_card (Finset.univ.image gen)).trans Finset.card_image_le

/-- **Eq. (3) Universal Dimension Upper Bound (Sec. II, p. 2 of arXiv:0912.2101v1)**:
for EVERY dimension `d ≥ 1`, eigenphases `φ`, and observable `O`, the span `A = span {O_n}`
satisfies `dim A ≤ d² - d + 1`. -/
public theorem orbit_span_finrank_le {d : ℕ} (φ : Fin d → ℝ) (O : Matrix (Fin d) (Fin d) ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) ≤ d * d - d + 1 := by
  let gen : Option (offDiagIndex d) → Matrix (Fin d) (Fin d) ℂ
    | none => diagPart O
    | some p => Matrix.single p.1.1 p.1.2 (1 : ℂ)
  have hsub : Submodule.span ℂ (Set.range (orbit (diagU φ) O)) ≤
      Submodule.span ℂ (Set.range gen) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [orbit_eq6_decomp]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨none, rfl⟩) ?_
    refine Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨some p, rfl⟩)
  calc
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O)))
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range gen)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Option (offDiagIndex d)) := finrank_span_range_le_card gen
    _ = d * d - d + 1 := by rw [Fintype.card_option, card_offDiagIndex]

/-- Necessity of Eq. (11) Condition 1 (p. 3): if `O` has zero diagonal in the eigenbasis of `U₀`,
then `dim A ≤ d² - d` (strictly below the bound `d² - d + 1`). -/
public theorem orbit_span_finrank_le_of_diag_zero {d : ℕ} (φ : Fin d → ℝ)
    {O : Matrix (Fin d) (Fin d) ℂ} (hdiag : ∀ j, O j j = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) ≤ d * d - d := by
  let gen : offDiagIndex d → Matrix (Fin d) (Fin d) ℂ :=
    fun p => Matrix.single p.1.1 p.1.2 (1 : ℂ)
  have hd0 : diagPart O = 0 := by
    ext i j; simp [diagPart, Matrix.diagonal_apply, hdiag]
  have hsub : Submodule.span ℂ (Set.range (orbit (diagU φ) O)) ≤
      Submodule.span ℂ (Set.range gen) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [orbit_eq6_decomp, hd0, zero_add]
    refine Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  calc
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O)))
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range gen)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (offDiagIndex d) := finrank_span_range_le_card gen
    _ = d * d - d := card_offDiagIndex d

/-- **Eq. (11) Exact Saturation Theorem (Sec. II, Eqs. (7)–(11), pp. 2–3 of arXiv:0912.2101v1)**:
under Conditions 1–3 of Eq. (11) (in exponential/mod-`2π` form):
1. `∃ j₀, O j₀ j₀ ≠ 0`,
2. `∀ j ≠ k, O k j ≠ 0`,
3. the `d² - d + 1` nodes `x₀ = 1` and `x_{kj} = e^{-i(φ_j - φ_k)}` (`k ≠ j`) are pairwise distinct,
the first `d² - d + 1` orbit matrices `O_0, …, O_{d²-d}` are linearly independent over `ℂ` and
`dim span {O_n} = d² - d + 1` saturates Eq. (3) with equality! -/
public theorem orbit_eq11_saturation {d : ℕ} (φ : Fin d → ℝ) (O : Matrix (Fin d) (Fin d) ℂ)
    (h1 : ∃ j₀ : Fin d, O j₀ j₀ ≠ 0)
    (h2 : ∀ k j : Fin d, k ≠ j → O k j ≠ 0)
    (h3_ne1 : ∀ k j : Fin d, k ≠ j → eigenRatio φ (j, k) ≠ 1)
    (h3_inj : ∀ p q : offDiagIndex d,
      eigenRatio φ (p.1.2, p.1.1) = eigenRatio φ (q.1.2, q.1.1) → p = q) :
    LinearIndependent ℂ (fun n : Fin (d * d - d + 1) => orbit (diagU φ) O n.1) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) = d * d - d + 1 := by
  classical
  set m := d * d - d + 1
  have hcard : Fintype.card (Option (offDiagIndex d)) = m := by
    rw [Fintype.card_option, card_offDiagIndex]
  let e : Fin m ≃ Option (offDiagIndex d) := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin m → ℂ := fun r =>
    match e r with
    | none => 1
    | some p => eigenRatio φ (p.1.2, p.1.1)
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ heq
    apply e.injective
    cases hr1 : e r₁ with
    | none =>
      cases hr2 : e r₂ with
      | none => rfl
      | some p =>
        simp only [x, hr1, hr2] at heq
        exact (h3_ne1 p.1.1 p.1.2 p.2 heq.symm).elim
    | some p =>
      cases hr2 : e r₂ with
      | none =>
        simp only [x, hr1, hr2] at heq
        exact (h3_ne1 p.1.1 p.1.2 p.2 heq).elim
      | some q =>
        simp only [x, hr1, hr2] at heq
        exact congrArg some (h3_inj p q heq)
  have hdet : (Matrix.vandermonde x).det ≠ 0 := det_vandermonde_ne_zero x hx_inj
  have hlin : LinearIndependent ℂ (fun n : Fin m => orbit (diagU φ) O n.1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hVmul : Matrix.vandermonde x *ᵥ a = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      cases hr : e r with
      | none =>
        obtain ⟨j₀, hj₀⟩ := h1
        have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j₀ j₀) ha
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at htr
        have hdiag_eig : eigenRatio φ (j₀, j₀) = 1 := by
          apply Complex.ext <;> simp [eigenRatio, freqRatio]
        have hsum : (∑ n : Fin m, a n) * O j₀ j₀ = 0 := by
          rw [Finset.sum_mul]
          convert htr using 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [diagU, orbit_diagonal_entry, hdiag_eig, one_pow, one_mul]
        have hsum0 : ∑ n : Fin m, a n = 0 := (mul_eq_zero.mp hsum).resolve_right hj₀
        simpa [x, hr] using hsum0
      | some p =>
        have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M p.1.1 p.1.2) ha
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry
        have hsum : (∑ n : Fin m, (eigenRatio φ (p.1.2, p.1.1)) ^ (n : ℕ) * a n) *
            O p.1.1 p.1.2 = 0 := by
          rw [Finset.sum_mul]
          convert hentry using 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [diagU, orbit_diagonal_entry]; ring
        have hsum0 : ∑ n : Fin m, (eigenRatio φ (p.1.2, p.1.1)) ^ (n : ℕ) * a n = 0 :=
          (mul_eq_zero.mp hsum).resolve_right (h2 p.1.1 p.1.2 p.2)
        simpa [x, hr] using hsum0
    have ha0 : a = 0 := by
      have hunit : IsUnit (Matrix.vandermonde x).det := isUnit_iff_ne_zero.mpr hdet
      have hinv := congrArg (fun v => (Matrix.vandermonde x)⁻¹ *ᵥ v) hVmul
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    intro n
    exact congrFun ha0 n
  have hge : m ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) := by
    have hsub : Submodule.span ℂ (Set.range (fun n : Fin m => orbit (diagU φ) O n.1)) ≤
        Submodule.span ℂ (Set.range (orbit (diagU φ) O)) := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨n.1, rfl⟩
    have hspan_eq :
        Module.finrank ℂ (Submodule.span ℂ (Set.range (fun n : Fin m => orbit (diagU φ) O n.1))) =
          m := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    calc
      m = Module.finrank ℂ
            (Submodule.span ℂ (Set.range (fun n : Fin m => orbit (diagU φ) O n.1))) := hspan_eq.symm
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) :=
          Submodule.finrank_mono hsub
  exact ⟨hlin, le_antisymm (orbit_span_finrank_le φ O) hge⟩

/-- **Sec. II Asymptotic vanishing unmeasured fraction (pp. 2–3 of arXiv:0912.2101v1)**:
the unmeasured fraction of `su(d)` satisfies `(d - 2) / (d² - 1) → 0` as `d → ∞`. -/
public theorem missing_fraction_tendsto_zero :
    Tendsto (fun d : ℕ => ((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 1)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ d : ℕ in atTop,
      0 ≤ ((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 1) ∧
      ((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 1) ≤ 1 / (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hden : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · rw [div_le_div_iff₀ hden (by linarith : (0 : ℝ) < (d : ℝ))]
      nlinarith
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
    tendsto_one_div_atTop_nhds_zero_nat

/-- **Confirmed Clarification/Erratum `e001` witness on Eq. (11) Condition 3 (p. 3 of arXiv:0912.2101v1)**:
Eq. (11) writes `φ_j - φ_k ≠ φ_{j'} - φ_{k'}` without `mod 2π`. For `d = 2` with
`φ = ![0, 2π]`, all differences are nonzero (`φ_1 - φ_0 = 2π ≠ 0`, `φ_0 - φ_1 = -2π ≠ 0`),
yet `U₀ = I`, so `O_n = O` for every `n` and `dim span {O_n} ≤ 1 < 3 = 2² - 2 + 1`. -/
public theorem eq11_cond3_requires_mod_two_pi :
    let φ : Fin 2 → ℝ := ![0, 2 * Real.pi]
    φ 1 - φ 0 ≠ 0 ∧ φ 0 - φ 1 ≠ 0 ∧ φ 1 - φ 0 ≠ φ 0 - φ 1 ∧
    diagU φ = 1 ∧
    ∀ (O : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ), orbit (diagU φ) O n = O := by
  have hU : diagU (![0, 2 * Real.pi] : Fin 2 → ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [diagU, freqRatio, Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨?_, ?_, ?_, hU, ?_⟩
  · simp [Real.pi_ne_zero]
  · simp [Real.pi_ne_zero]
  · simp; linarith [Real.pi_pos]
  · intro O n
    rw [hU]
    induction n with
    | zero => rfl
    | succ n ih => simp [orbit_succ, ih]

/-! ## Section 3: ML recovery (Eq. 14), covariance seminorm (Eq. 15) & PSI-completeness -/

/-- **Sec. III, Eq. (14) (p. 4 of arXiv:0912.2101v1)**:
when the noiseless measurement vector is `M = N • (Õ *ᵥ r)` (`N ≠ 0`) and the covariance matrix
`C = Õᵀ Õ` is invertible, the least-squares ML estimator `r_ML = (1/N) C⁻¹ Õᵀ M` recovers `r`
exactly. -/
public theorem ml_noiseless_exact_eq14 {m k : ℕ}
    (Otilde : Matrix (Fin m) (Fin k) ℝ) {N : ℝ} (hN : N ≠ 0)
    (hC : IsUnit (Otildeᵀ * Otilde).det) (r : Fin k → ℝ) :
    let C := Otildeᵀ * Otilde
    let M := N • (Otilde *ᵥ r)
    N⁻¹ • (C⁻¹ *ᵥ (Otildeᵀ *ᵥ M)) = r := by
  simp only [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hN, one_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]

/-- Covariance quadratic form `‖v‖_C² = vᵀ (Õᵀ Õ) v` of Eq. (15) (Sec. III, p. 4). -/
public def covSeminormSq {m k : ℕ} (Otilde : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) : ℝ :=
  v ⬝ᵥ ((Otildeᵀ * Otilde) *ᵥ v)

/-- **Sec. III, Eq. (15) (p. 4 of arXiv:0912.2101v1)**:
1. `‖v‖_C² = ∑_n (Õ v)_n² ≥ 0`,
2. `‖v‖_C² = 0 ↔ Õ v = 0` (confirming it is a seminorm with nontrivial kernel whenever `Õ` is
   informationally incomplete),
3. `√(‖u + v‖_C²) ≤ √(‖u‖_C²) + √(‖v‖_C²)` (triangle inequality). -/
public theorem covSeminorm_properties_eq15 {m k : ℕ} (Otilde : Matrix (Fin m) (Fin k) ℝ)
    (u v : Fin k → ℝ) :
    covSeminormSq Otilde v = ∑ n : Fin m, (Otilde *ᵥ v) n ^ 2 ∧
    0 ≤ covSeminormSq Otilde v ∧
    (covSeminormSq Otilde v = 0 ↔ Otilde *ᵥ v = 0) ∧
    Real.sqrt (covSeminormSq Otilde (u + v)) ≤
      Real.sqrt (covSeminormSq Otilde u) + Real.sqrt (covSeminormSq Otilde v) := by
  have hsq : ∀ w : Fin k → ℝ, covSeminormSq Otilde w = ∑ n : Fin m, (Otilde *ᵥ w) n ^ 2 := by
    intro w
    simp only [covSeminormSq, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      sq]
    trans ∑ j : Fin k, ∑ n : Fin m, ∑ l : Fin k, w j * (Otilde n j * Otilde n l * w l)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      trans ∑ l : Fin k, ∑ n : Fin m, w j * (Otilde n j * Otilde n l * w l)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hnn : ∀ w : Fin k → ℝ, 0 ≤ covSeminormSq Otilde w := fun w => by
    rw [hsq w]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : covSeminormSq Otilde v = 0 ↔ Otilde *ᵥ v = 0 := by
    rw [hsq v, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    constructor
    · intro h; ext n; exact sq_eq_zero_iff.mp (h n (Finset.mem_univ n))
    · intro h n _; simp [h]
  have htri : Real.sqrt (covSeminormSq Otilde (u + v)) ≤
      Real.sqrt (covSeminormSq Otilde u) + Real.sqrt (covSeminormSq Otilde v) := by
    have hcs : (∑ n : Fin m, (Otilde *ᵥ u) n * (Otilde *ᵥ v) n) ^ 2 ≤
        (∑ n : Fin m, (Otilde *ᵥ u) n ^ 2) * (∑ n : Fin m, (Otilde *ᵥ v) n ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Otilde *ᵥ u) (Otilde *ᵥ v)
    have hdot_le : ∑ n : Fin m, (Otilde *ᵥ u) n * (Otilde *ᵥ v) n ≤
        Real.sqrt (covSeminormSq Otilde u) * Real.sqrt (covSeminormSq Otilde v) := by
      rw [← Real.sqrt_mul (hnn u), hsq u, hsq v]
      exact Real.le_sqrt_of_sq_le hcs
    have hsq_add : covSeminormSq Otilde (u + v) ≤
        (Real.sqrt (covSeminormSq Otilde u) + Real.sqrt (covSeminormSq Otilde v)) ^ 2 := by
      rw [hsq (u + v), add_sq, Real.sq_sqrt (hnn u), Real.sq_sqrt (hnn v), hsq u, hsq v]
      have hexp : ∑ n : Fin m, (Otilde *ᵥ (u + v)) n ^ 2 =
          (∑ n : Fin m, (Otilde *ᵥ u) n ^ 2) +
          2 * (∑ n : Fin m, (Otilde *ᵥ u) n * (Otilde *ᵥ v) n) +
          (∑ n : Fin m, (Otilde *ᵥ v) n ^ 2) := by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_sq, Finset.sum_add_distrib]
        have h2 : ∑ n : Fin m, 2 * (Otilde *ᵥ u) n * (Otilde *ᵥ v) n =
            2 * ∑ n : Fin m, (Otilde *ᵥ u) n * (Otilde *ᵥ v) n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h2]
      rw [hsq u, hsq v] at hdot_le
      rw [hexp]; linarith
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_add⟩
  exact ⟨hsq v, hnn v, hzero, htri⟩

/-- **Sec. III qubit positivity example (p. 4 of arXiv:0912.2101v1)**:
for a single-qubit Bloch vector `(r_x, r_y, r_z)` satisfying positivity `r_x² + r_y² + r_z² ≤ 1`,
measuring `⟨σ_z⟩ = r_z = 1` forces `r_x = 0` and `r_y = 0`, uniquely determining the state. -/
public theorem qubit_positivity_single_expectation {rx ry rz : ℝ}
    (hpos : rx ^ 2 + ry ^ 2 + rz ^ 2 ≤ 1) (hz : rz = 1) :
    rx = 0 ∧ ry = 0 := by
  subst hz
  have hsum : rx ^ 2 + ry ^ 2 ≤ 0 := by linarith
  have hx0 : rx ^ 2 = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry]
  have hy0 : ry ^ 2 = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry]
  exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩

/-- **Sec. III, p. 5 of arXiv:0912.2101v1 — PSD `2 × 2` principal minor inequality**:
for any positive semidefinite matrix `ρ = Aᴴ A`, every `2 × 2` principal minor satisfies
`ρ_{ii} ρ_{jj} - |ρ_{ij}|² ≥ 0`. -/
public theorem psd_two_by_two_minor_nonneg {d r : ℕ} (A : Matrix (Fin r) (Fin d) ℂ) (i j : Fin d) :
    let ρ := Aᴴ * A
    ‖ρ i j‖ ^ 2 ≤ (ρ i i).re * (ρ j j).re := by
  have hdiag : ∀ k : Fin d, ((Aᴴ * A) k k).re = ∑ l : Fin r, ‖A l k‖ ^ 2 := by
    intro k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hnorm_ij : ‖(Aᴴ * A) i j‖ ≤ ∑ l : Fin r, ‖A l i‖ * ‖A l j‖ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc
      ‖∑ l : Fin r, star (A l i) * A l j‖
        ≤ ∑ l : Fin r, ‖star (A l i) * A l j‖ := norm_sum_le _ _
      _ = ∑ l : Fin r, ‖A l i‖ * ‖A l j‖ := by
          refine Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_star]
  dsimp only
  rw [hdiag i, hdiag j]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun l => ‖A l i‖) (fun l => ‖A l j‖)
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_ij 2) hcs

/-- **Sec. III, p. 5 of arXiv:0912.2101v1 — Pure-state PSI-completeness & explicit diagonal
recovery formula**:
for any pure state `ρ = |ψ⟩⟨ψ|`:
1. every `2 × 2` principal minor vanishes: `ρ_{ii} ρ_{jj} = |ρ_{ij}|²`,
2. whenever `ψ_j ≠ 0` and `ψ_k ≠ 0`, the diagonal element `ρ_{ii} = |ψ_i|²` is explicitly
   recovered from the measured off-diagonal elements by `ρ_{ii} = (|ρ_{ij}| · |ρ_{ik}|) / |ρ_{jk}|`. -/
public theorem pure_state_psi_complete_recovery {d : ℕ} (ψ : Fin d → ℂ) (i j k : Fin d)
    (hj : ψ j ≠ 0) (hk : ψ k ≠ 0) :
    let ρ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => ψ a * star (ψ b)
    (ρ i i).re * (ρ j j).re = ‖ρ i j‖ ^ 2 ∧
    (ρ i i).re = (‖ρ i j‖ * ‖ρ i k‖) / ‖ρ j k‖ := by
  have hdiag : ∀ a : Fin d, (ψ a * star (ψ a)).re = ‖ψ a‖ ^ 2 := by
    intro a
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hoff : ∀ a b : Fin d, ‖ψ a * star (ψ b)‖ = ‖ψ a‖ * ‖ψ b‖ := fun a b => by
    rw [norm_mul, norm_star]
  constructor
  · simp only [Matrix.of_apply, hdiag, hoff]; ring
  · simp only [Matrix.of_apply, hdiag, hoff]
    have hnj : ‖ψ j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
    have hnk : ‖ψ k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    field_simp [hnj, hnk]

/-! ## Section 4: Quantum Kicked Top parity symmetry reduction (Sec. IV, pp. 6–7) -/

/-- **Sec. IV (pp. 6–7 of arXiv:0912.2101v1)**:
when `U₀` and `O` preserve a parity decomposition `H = H_+ ⊕ H_-` (`dim H_+ = d_+`, `dim H_- = d_-`,
`d = d_+ + d_-`), every orbit matrix `O_n` is block-diagonal (vanishing on the `2 d_+ d_-`
off-diagonal entries between `H_+` and `H_-`), so `dim span {O_n} ≤ d² - d + 1 - 2 d_+ d_-`.
At `J = 3` (`d = 7, d_+ = 3, d_- = 4`) this yields the exact covariance rank `19` (p. 6),
versus `43` for the symmetry-broken double kicked top Eq. (17) (p. 7). -/
public theorem parity_symmetric_orbit_finrank_le {d₁ d₂ : ℕ}
    (φ : Fin d₁ ⊕ Fin d₂ → ℝ) (O : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℂ)
    (hblock1 : ∀ a : Fin d₁, ∀ b : Fin d₂, O (Sum.inl a) (Sum.inr b) = 0)
    (hblock2 : ∀ b : Fin d₂, ∀ a : Fin d₁, O (Sum.inr b) (Sum.inl a) = 0) :
    let U := Matrix.diagonal fun x => freqRatio (φ x)
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit U O))) ≤
      (d₁ + d₂) * (d₁ + d₂) - (d₁ + d₂) + 1 - 2 * d₁ * d₂ := by
  let S : Type := Option ({ p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 } ⊕ { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 })
  let gen : S → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℂ
    | none => Matrix.diagonal fun x => O x x
    | some (Sum.inl p) => Matrix.single (Sum.inl p.1.1) (Sum.inl p.1.2) (1 : ℂ)
    | some (Sum.inr p) => Matrix.single (Sum.inr p.1.1) (Sum.inr p.1.2) (1 : ℂ)
  have hsub : Submodule.span ℂ (Set.range (orbit (Matrix.diagonal fun x => freqRatio (φ x)) O)) ≤
      Submodule.span ℂ (Set.range gen) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hdecomp : orbit (Matrix.diagonal fun x => freqRatio (φ x)) O n =
        gen none +
          (∑ p : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 },
            ((eigenRatio φ (Sum.inl p.1.2, Sum.inl p.1.1)) ^ n * O (Sum.inl p.1.1) (Sum.inl p.1.2)) •
              gen (some (Sum.inl p))) +
          (∑ p : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 },
            ((eigenRatio φ (Sum.inr p.1.2, Sum.inr p.1.1)) ^ n * O (Sum.inr p.1.1) (Sum.inr p.1.2)) •
              gen (some (Sum.inr p))) := by
      ext x y
      rw [orbit_diagonal_entry]
      simp only [gen, Matrix.add_apply, Matrix.diagonal_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          have h2 : ∑ p : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inr p.1.2, Sum.inr p.1.1) ^ n * O (Sum.inr p.1.1) (Sum.inr p.1.2) *
                (if Sum.inr p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inr p.1.2 = (Sum.inl b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          rw [h2, add_zero]
          by_cases hab : a = b
          · subst hab
            have he1 : eigenRatio φ (Sum.inl a, Sum.inl a) = 1 := by
              apply Complex.ext <;> simp [eigenRatio, freqRatio]
            rw [he1, one_pow, one_mul]
            simp only [↓reduceIte]
            have h1 : ∑ p : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 },
                eigenRatio φ (Sum.inl p.1.2, Sum.inl p.1.1) ^ n * O (Sum.inl p.1.1) (Sum.inl p.1.2) *
                  (if Sum.inl p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                      Sum.inl p.1.2 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              have : ¬(Sum.inl p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                  Sum.inl p.1.2 = (Sum.inl a : Fin d₁ ⊕ Fin d₂)) := by
                rintro ⟨h1, h2⟩; exact p.2 ((Sum.inl.inj h1).trans (Sum.inl.inj h2).symm)
              simp only [this, ↓reduceIte, mul_zero]
            rw [h1, add_zero]
          · have hne : (Sum.inl a : Fin d₁ ⊕ Fin d₂) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
            simp only [hne, ↓reduceIte, zero_add]
            let p₀ : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 } := ⟨(a, b), hab⟩
            rw [Finset.sum_eq_single p₀]
            · simp [p₀]
            · intro p _ hp
              have : ¬(Sum.inl p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                  Sum.inl p.1.2 = (Sum.inl b : Fin d₁ ⊕ Fin d₂)) := by
                rintro ⟨h1, h2⟩; apply hp; apply Subtype.ext; exact Prod.ext (Sum.inl.inj h1) (Sum.inl.inj h2)
              simp only [this, ↓reduceIte, mul_zero]
            · intro h; exact (h (Finset.mem_univ p₀)).elim
        | inr b =>
          rw [hblock1 a b, mul_zero]
          have h1 : ∑ p : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inl p.1.2, Sum.inl p.1.1) ^ n * O (Sum.inl p.1.1) (Sum.inl p.1.2) *
                (if Sum.inl p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inl p.1.2 = (Sum.inr b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          have h2 : ∑ p : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inr p.1.2, Sum.inr p.1.1) ^ n * O (Sum.inr p.1.1) (Sum.inr p.1.2) *
                (if Sum.inr p.1.1 = (Sum.inl a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inr p.1.2 = (Sum.inr b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          rw [h1, h2]; simp
      | inr a =>
        cases y with
        | inl b =>
          rw [hblock2 a b, mul_zero]
          have h1 : ∑ p : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inl p.1.2, Sum.inl p.1.1) ^ n * O (Sum.inl p.1.1) (Sum.inl p.1.2) *
                (if Sum.inl p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inl p.1.2 = (Sum.inl b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          have h2 : ∑ p : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inr p.1.2, Sum.inr p.1.1) ^ n * O (Sum.inr p.1.1) (Sum.inr p.1.2) *
                (if Sum.inr p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inr p.1.2 = (Sum.inl b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          rw [h1, h2]; simp
        | inr b =>
          have h1 : ∑ p : { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 },
              eigenRatio φ (Sum.inl p.1.2, Sum.inl p.1.1) ^ n * O (Sum.inl p.1.1) (Sum.inl p.1.2) *
                (if Sum.inl p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                    Sum.inl p.1.2 = (Sum.inr b : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp
          rw [h1, add_zero]
          by_cases hab : a = b
          · subst hab
            have he1 : eigenRatio φ (Sum.inr a, Sum.inr a) = 1 := by
              apply Complex.ext <;> simp [eigenRatio, freqRatio]
            rw [he1, one_pow, one_mul]
            simp only [↓reduceIte]
            have h2 : ∑ p : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 },
                eigenRatio φ (Sum.inr p.1.2, Sum.inr p.1.1) ^ n * O (Sum.inr p.1.1) (Sum.inr p.1.2) *
                  (if Sum.inr p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                      Sum.inr p.1.2 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              have : ¬(Sum.inr p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                  Sum.inr p.1.2 = (Sum.inr a : Fin d₁ ⊕ Fin d₂)) := by
                rintro ⟨h1, h2⟩; exact p.2 ((Sum.inr.inj h1).trans (Sum.inr.inj h2).symm)
              simp only [this, ↓reduceIte, mul_zero]
            rw [h2, add_zero]
          · have hne : (Sum.inr a : Fin d₁ ⊕ Fin d₂) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
            simp only [hne, ↓reduceIte, zero_add]
            let p₀ : { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 } := ⟨(a, b), hab⟩
            rw [Finset.sum_eq_single p₀]
            · simp [p₀]
            · intro p _ hp
              have : ¬(Sum.inr p.1.1 = (Sum.inr a : Fin d₁ ⊕ Fin d₂) ∧
                  Sum.inr p.1.2 = (Sum.inr b : Fin d₁ ⊕ Fin d₂)) := by
                rintro ⟨h1, h2⟩; apply hp; apply Subtype.ext; exact Prod.ext (Sum.inr.inj h1) (Sum.inr.inj h2)
              simp only [this, ↓reduceIte, mul_zero]
            · intro h; exact (h (Finset.mem_univ p₀)).elim
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨none, rfl⟩) ?_) ?_
    · refine Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (Sum.inl p), rfl⟩)
    · refine Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (Sum.inr p), rfl⟩)
  have hcardS : Fintype.card S = (d₁ + d₂) * (d₁ + d₂) - (d₁ + d₂) + 1 - 2 * d₁ * d₂ := by
    simp only [S, Fintype.card_option, Fintype.card_sum]
    have c1 : Fintype.card { p : Fin d₁ × Fin d₁ // p.1 ≠ p.2 } = d₁ * d₁ - d₁ := card_offDiagIndex d₁
    have c2 : Fintype.card { p : Fin d₂ × Fin d₂ // p.1 ≠ p.2 } = d₂ * d₂ - d₂ := card_offDiagIndex d₂
    rw [c1, c2]
    have hle1 : d₁ ≤ d₁ * d₁ := Nat.le_mul_self d₁
    have hle2 : d₂ ≤ d₂ * d₂ := Nat.le_mul_self d₂
    have hsq : (d₁ + d₂) * (d₁ + d₂) = d₁ * d₁ + 2 * d₁ * d₂ + d₂ * d₂ := by ring
    omega
  calc
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (Matrix.diagonal fun x => freqRatio (φ x)) O)))
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range gen)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card S := finrank_span_range_le_card gen
    _ = (d₁ + d₂) * (d₁ + d₂) - (d₁ + d₂) + 1 - 2 * d₁ * d₂ := hcardS

/-- Concrete spin-`J = 3` (`d = 7`) kicked-top rank counts (Sec. IV, pp. 6–7 of arXiv:0912.2101v1):
single kicked top with `3 + 4` parity subspaces gives rank `19`, while the symmetry-broken
double kicked top gives rank `43`. -/
public theorem kicked_top_spin3_rank_counts :
    (3 + 4) * (3 + 4) - (3 + 4) + 1 - 2 * 3 * 4 = 19 ∧
    7 * 7 - 7 + 1 = 43 := by
  omega

end

end QatlibQuantumMeasurement.Papers.RandUnitary09
