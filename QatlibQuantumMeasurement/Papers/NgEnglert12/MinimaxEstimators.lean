module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import QatlibQuantumMeasurement.Papers.NgEnglert12.MeanRisk

@[expose] public section

open scoped ComplexOrder Matrix BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-!
# A Simple Minimax Estimator for Quantum States

Complete formalization of Hui Khoon Ng and Berthold-Georg Englert,
*A simple minimax estimator for quantum states*, arXiv:1202.5136v1:

* **Part 1 — Fact 1 (Sec. 2.3–2.4, Eqs. 9, 14–18, App. A Eq. A.1)**: matrix-valued
  Hilbert–Schmidt squared error `tr[(ρ̂ - ρ)²]`, Hermiticity and physicality of the
  likelihood-weighted mean estimator, exact average-risk orthogonal decomposition
  (with corrected `+2` cross-term sign, erratum `e001`), Bayes optimality, and uniqueness
  for general probability priors `μ` (both matrix-valued and vector-valued versions).
* **Part 2 — Fact 2 (Sec. 2.5, Eq. 19, App. B Eqs. B.1–B.2)**: constant-risk Bayes
  estimators are minimax, and unique constant-risk Bayes estimators are uniquely minimax
  (recording the missing subscript `0` typo in Eq. B.2, erratum `e002`).
* **Part 3 — General SIC-POM & Qubit Tetrahedron Measurement (Sec. 2.1, 2.6, 3.1–3.2,
  Eqs. 1–5, 20–21, 26–30)**: dual frame operators `Λ_k`, biorthogonality, trace overlap
  Eq. (21), squared-error proportionality Eq. (20), classical and quantum purity bounds
  Eqs. (27)–(29), explicit `2 × 2` tetrahedral SIC-POM Eq. (26) with necessary and
  sufficient physicality bound `1/4 ≤ ∑ p_k² ≤ 1/3` Eq. (30) and strict full-rank
  characterization `∑ p_k² < 1/3`, plus confirmed errata `e003` (p. 14 footnote c
  factor-of-2 discrepancy between squared trace distance and `tr[(ρ̂ - ρ)²]`) and `e004`
  (Eq. 31 printing `Π_k` instead of `Λ_k`).
* **Part 4 — Classical `K`-Sided Die Minimax Theorem (Sec. 2.2–2.3, 2.6, Eqs. 6–8, 11–13,
  22–25)**: exact multinomial moments, exact MSE risk of the add-`β` estimator Eq. (13),
  uniqueness of the constant-risk parameter `β = √N / K` Eq. (22), stick-breaking
  construction of the Dirichlet prior `Dirichlet(α)` with exact polynomial moments proving
  add-`β` is the exact Bayes mean estimator Eqs. (11)–(13), end-to-end proof that `ρ̂_MM`
  Eq. (23) is the unique minimax estimator over all point estimators `Ŝ`, full-rank lower
  bound Eq. (24), purity bound Eq. (25), strict worst-case domination over ML for all
  `N ≥ 1, K ≥ 2`, and `O(1/√N)` convergence to ML with `Θ(1/N)` risk scaling.
* **Part 5 — Quantum Adaptation & Restricted Qubit Minimax Class `Ŝ_{ε_N}` (Sec. 3.3–3.4,
  Eqs. 32–39)**: unprojected purity bound Eq. (34) and proof of unphysicality for
  single-detector data, general `d`-dimensional maximally-mixed admixing Eq. (35), qubit
  physicality threshold Eq. (37), explicit admixing rates Eqs. (36) and (38), guaranteed
  physicality and strict full-rank lower bound `(1 - √(1 - 4ε))/2 > 0` for `ε ∈ (0, 1/4)`,
  and compactness/continuity existence of a restricted minimax parameter `ε_N^*` for Eq. (39).
-/

namespace QatlibQuantumMeasurement.Papers.NgEnglert12

set_option autoImplicit false

/-! ## Part 1: Matrix Hilbert–Schmidt Squared Error and Fact 1 (Eqs. 9, 14–18, App. A) -/

/-- A `n × n` complex density matrix: positive semidefinite with unit trace. -/
public def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Real Hilbert–Schmidt inner product `Re(tr(A B))` on complex square matrices. -/
public def hsInner {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : ℝ :=
  (A * B).trace.re

/-- Matrix squared error `tr[(ρ̂ - ρ)²]` (Eq. 18, App. A Eq. A.1). -/
public def sqErr {n : Type*} [Fintype n] (ρHat ρ : Matrix n n ℂ) : ℝ :=
  hsInner (ρHat - ρ) (ρHat - ρ)

/-- For Hermitian matrices, `tr(A²)` equals the sum of squared entry moduli `∑_{i,j} ‖A_{i,j}‖²`. -/
public theorem hsInner_self_eq_sum_normSq {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hsInner A A = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : A j i = star (A i j) := by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For a Hermitian matrix `A`, `tr(A²) ≥ 0`. -/
public theorem hsInner_self_nonneg {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    0 ≤ hsInner A A := by
  rw [hsInner_self_eq_sum_normSq hA]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For a Hermitian matrix `A`, `tr(A²) = 0` iff `A = 0`. -/
public theorem hsInner_self_eq_zero_iff {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hsInner A A = 0 ↔ A = 0 := by
  rw [hsInner_self_eq_sum_normSq hA]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro h
    subst h
    simp

/-- Symmetry of `hsInner`. -/
public theorem hsInner_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hsInner A B = hsInner B A := by
  unfold hsInner
  rw [Matrix.trace_mul_comm]

/-- Left linearity of `hsInner`. -/
public theorem hsInner_add_left {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    hsInner (A + B) C = hsInner A C + hsInner B C := by
  unfold hsInner
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

/-- Right linearity of `hsInner`. -/
public theorem hsInner_add_right {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    hsInner A (B + C) = hsInner A B + hsInner A C := by
  unfold hsInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

/-- Left subtraction for `hsInner`. -/
public theorem hsInner_sub_left {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    hsInner (A - B) C = hsInner A C - hsInner B C := by
  unfold hsInner
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

/-- Real scalar linearity of `hsInner` on the left. -/
public theorem hsInner_smul_left {n : Type*} [Fintype n] (c : ℝ) (A B : Matrix n n ℂ) :
    hsInner ((c : ℂ) • A) B = c * hsInner A B := by
  unfold hsInner
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Exact algebraic expansion of `tr[(ρ̂ - ρ)²]` around any reference matrix `M`.
Note the cross-term sign is `+2 tr[(M - ρ)(ρ̂ - M)] = +2 tr[(ρ - M)(M - ρ̂)]`
(recording erratum `e001`: Appendix A, p. 21 prints `-2` instead of `+2`). -/
public theorem sqErr_split {n : Type*} [Fintype n] (ρHat ρ M : Matrix n n ℂ) :
    sqErr ρHat ρ = sqErr M ρ + sqErr ρHat M + 2 * hsInner (M - ρ) (ρHat - M) := by
  unfold sqErr
  have h1 : ρHat - ρ = (M - ρ) + (ρHat - M) := by abel
  rw [h1, hsInner_add_left, hsInner_add_right, hsInner_add_right, hsInner_comm (ρHat - M) (M - ρ)]
  ring

/-- Counterexample showing Appendix A's printed `-2` sign in the split identity fails
(erratum `e001`, p. 21). -/
public theorem erratum_e001_appA_sign_false :
    let ρ : Matrix (Fin 1) (Fin 1) ℂ := !![0]
    let M : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let ρHat : Matrix (Fin 1) (Fin 1) ℂ := !![2]
    sqErr ρHat ρ ≠
      sqErr M ρ + sqErr ρHat M - 2 * hsInner (ρ - M) (M - ρHat) := by
  intro ρ M ρHat
  have h1 : sqErr ρHat ρ = 4 := by
    simp [sqErr, hsInner, ρHat, ρ, Matrix.trace]; norm_num
  have h2 : sqErr M ρ = 1 := by
    simp [sqErr, hsInner, M, ρ, Matrix.trace]
  have h3 : sqErr ρHat M = 1 := by
    simp [sqErr, hsInner, ρHat, M, Matrix.trace]; norm_num
  have h4 : hsInner (ρ - M) (M - ρHat) = 1 := by
    simp [hsInner, ρ, M, ρHat, Matrix.trace]; norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Nonnegativity of `sqErr` for Hermitian matrices. -/
public theorem sqErr_nonneg {n : Type*} [Fintype n] {ρHat ρ : Matrix n n ℂ}
    (hρHat : ρHat.IsHermitian) (hρ : ρ.IsHermitian) :
    0 ≤ sqErr ρHat ρ :=
  hsInner_self_nonneg (hρHat.sub hρ)

/-- `sqErr ρ̂ ρ = 0` iff `ρ̂ = ρ` for Hermitian matrices. -/
public theorem sqErr_eq_zero_iff {n : Type*} [Fintype n] {ρHat ρ : Matrix n n ℂ}
    (hρHat : ρHat.IsHermitian) (hρ : ρ.IsHermitian) :
    sqErr ρHat ρ = 0 ↔ ρHat = ρ := by
  rw [sqErr, hsInner_self_eq_zero_iff (hρHat.sub hρ), sub_eq_zero]

/-- Risk `R(ρ̂, ω)` of a matrix-valued point estimator `ρ̂ : D → Matrix n n ℂ` (Eq. 15). -/
public def matrixRisk {Ω D n : Type*} [Fintype D] [Fintype n]
    (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (ρHat : D → Matrix n n ℂ) (ω : Ω) : ℝ :=
  ∑ d : D, L d ω * sqErr (ρHat d) (state ω)

/-- Average risk `F(ρ̂, μ) = ∫ R(ρ̂, ω) dμ(ω)` under a prior measure `μ` (Eq. 16). -/
public noncomputable def matrixAvgRisk {Ω D n : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (ρHat : D → Matrix n n ℂ) : ℝ :=
  ∫ ω, matrixRisk L state ρHat ω ∂μ

/-- Marginal likelihood `Z(d) = ∫ L(d | ω) dμ(ω)` of data outcome `d`. -/
public noncomputable def marginalLikelihood {Ω D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : D → Ω → ℝ) (d : D) : ℝ :=
  ∫ ω, L d ω ∂μ

/-- Likelihood-weighted matrix mean estimator `ρ̂_ME[μ](d)` (Eq. 9). -/
public noncomputable def matrixMeanEstimator {Ω D n : Type*} [MeasurableSpace Ω]
    [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ) (d : D) : Matrix n n ℂ :=
  ((marginalLikelihood μ L d : ℂ)⁻¹) •
    Matrix.of (fun i j => ∫ ω, (L d ω : ℂ) * state ω i j ∂μ)

/-- Entrywise integral formula for the mean estimator. -/
public theorem matrixMeanEstimator_apply {Ω D n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ) (d : D) (i j : n) :
    matrixMeanEstimator μ L state d i j =
      ((marginalLikelihood μ L d : ℂ)⁻¹) * ∫ ω, (L d ω : ℂ) * state ω i j ∂μ := rfl

private theorem integral_conj_complex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℂ) (hf : Integrable f μ) :
    ∫ ω, starRingEnd ℂ (f ω) ∂μ = starRingEnd ℂ (∫ ω, f ω ∂μ) := by
  have h := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf
  simpa using h

/-- The matrix mean estimator is Hermitian whenever every `state ω` is Hermitian. -/
public theorem matrixMeanEstimator_isHermitian {Ω D n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (hH : ∀ ω, (state ω).IsHermitian)
    (d : D) (hint : ∀ i j, Integrable (fun ω => (L d ω : ℂ) * state ω i j) μ) :
    (matrixMeanEstimator μ L state d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matrixMeanEstimator_apply, star_mul', Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj_complex μ _ (hint j i)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hji : starRingEnd ℂ (state ω j i) = state ω i j := by
    have := congrFun (congrFun (hH ω) i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
  simp only [map_mul, Complex.conj_ofReal, hji]

/-- The matrix mean estimator `ρ̂_ME[μ](d)` (Eq. 9) is always a physical density matrix
whenever every `state ω` is a density matrix, `L d ω ≥ 0`, and `Z(d) > 0`. -/
public theorem matrixMeanEstimator_isDensityMatrix {Ω D n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (hL_nn : ∀ d ω, 0 ≤ L d ω)
    (hState : ∀ ω, IsDensityMatrix (state ω))
    (hint : ∀ d i j, Integrable (fun ω => (L d ω : ℂ) * state ω i j) μ)
    (d : D) (hZ : 0 < marginalLikelihood μ L d) :
    IsDensityMatrix (matrixMeanEstimator μ L state d) := by
  have hH : (matrixMeanEstimator μ L state d).IsHermitian :=
    matrixMeanEstimator_isHermitian μ L state (fun ω => (hState ω).1.isHermitian) d (hint d)
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_, ?_⟩
  · have hint_ij : ∀ i j : n,
        Integrable (fun ω => (L d ω : ℂ) * (star (x i) * (state ω i j * x j))) μ := by
      intro i j
      have h1 : (fun ω => (L d ω : ℂ) * (star (x i) * (state ω i j * x j))) =
          fun ω => (star (x i) * x j) * ((L d ω : ℂ) * state ω i j) := by
        ext ω; ring
      rw [h1]
      exact (hint d i j).const_mul _
    have hq : star x ⬝ᵥ (matrixMeanEstimator μ L state d *ᵥ x) =
        ((marginalLikelihood μ L d : ℂ)⁻¹) *
          ∫ ω, (L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x)) ∂μ := by
      have h1 : star x ⬝ᵥ (matrixMeanEstimator μ L state d *ᵥ x) =
          (marginalLikelihood μ L d : ℂ)⁻¹ *
            ∑ i : n, ∑ j : n,
              ∫ ω, (L d ω : ℂ) * (star (x i) * (state ω i j * x j)) ∂μ := by
        simp only [dotProduct, Matrix.mulVec, matrixMeanEstimator_apply, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : ∫ ω, (L d ω : ℂ) * (star (x i) * (state ω i j * x j)) ∂μ =
            (star (x i) * x j) * ∫ ω, (L d ω : ℂ) * state ω i j ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω => by ring)
        rw [hmul]
        ring
      rw [h1]
      congr 1
      have h2 : ∑ i : n, ∑ j : n,
            ∫ ω, (L d ω : ℂ) * (star (x i) * (state ω i j * x j)) ∂μ =
          ∑ i : n, ∫ ω, ∑ j : n, (L d ω : ℂ) * (star (x i) * (state ω i j * x j)) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => hint_ij i j]
      rw [h2, ← integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [hq]
    have hnn_ω : ∀ ω, 0 ≤ (L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x)) := fun ω =>
      mul_nonneg (Complex.nonneg_iff.mpr ⟨hL_nn d ω, rfl⟩)
        ((hState ω).1.dotProduct_mulVec_nonneg x)
    have him_ω : ∀ ω, ((L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))).im = 0 := fun ω =>
      (Complex.nonneg_iff.mp (hnn_ω ω)).2.symm
    have hre_ω : ∀ ω, 0 ≤ ((L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))).re := fun ω =>
      (Complex.nonneg_iff.mp (hnn_ω ω)).1
    have hreal_fn : (fun ω => (L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))) =
        fun ω => ((((L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))).re : ℝ) : ℂ) := by
      ext ω
      exact Complex.ext rfl (by simp [him_ω ω])
    have hreal_int : ∫ ω, (((L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))).re : ℂ) ∂μ =
        ((∫ ω, ((L d ω : ℂ) * (star x ⬝ᵥ (state ω *ᵥ x))).re ∂μ : ℝ) : ℂ) :=
      integral_ofReal
    rw [hreal_fn, hreal_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr hZ.le)
      (integral_nonneg hre_ω), rfl⟩
  · simp only [Matrix.trace, Matrix.diag_apply, matrixMeanEstimator_apply, ← Finset.mul_sum]
    rw [← integral_finsetSum Finset.univ fun i _ => hint d i i]
    have htr : (fun ω => ∑ i : n, (L d ω : ℂ) * state ω i i) = fun ω => (L d ω : ℂ) := by
      ext ω
      rw [← Finset.mul_sum]
      have h1 : ∑ i : n, state ω i i = 1 := (hState ω).2
      rw [h1, mul_one]
    have hL_int_C : (∫ ω, (L d ω : ℂ) ∂μ) = ((∫ ω, L d ω ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [htr, hL_int_C]
    have hZ_ne : (marginalLikelihood μ L d : ℂ) ≠ 0 := by
      exact_mod_cast hZ.ne'
    exact inv_mul_cancel₀ hZ_ne

/-- Orthogonal centering identity for the matrix mean estimator: for every data outcome `d`
with `Z(d) ≠ 0` and any matrix `B`,
`∫ L(d | ω) Re(tr((ρ̂_ME(d) - ρ(ω)) B)) dμ(ω) = 0`. -/
public theorem matrixMeanEstimator_orthogonal {Ω D n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (d : D) (hL_int : Integrable (L d) μ)
    (hint : ∀ i j, Integrable (fun ω => (L d ω : ℂ) * state ω i j) μ)
    (hZ : marginalLikelihood μ L d ≠ 0) (B : Matrix n n ℂ) :
    ∫ ω, L d ω * hsInner (matrixMeanEstimator μ L state d - state ω) B ∂μ = 0 := by
  set M := matrixMeanEstimator μ L state d
  have h1 : ∀ ω, L d ω * hsInner (M - state ω) B =
      (∑ i : n, ∑ j : n, ((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i).re := by
    intro ω
    unfold hsInner
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  simp_rw [h1]
  have hint_term : ∀ i j : n,
      Integrable (fun ω => (((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i).re) μ := by
    intro i j
    have hA : Integrable (fun ω => (L d ω : ℂ) * M i j) μ :=
      (Complex.ofRealCLM.integrable_comp hL_int).mul_const (M i j)
    have hB : Integrable (fun ω => ((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i) μ :=
      (hA.sub (hint i j)).mul_const (B j i)
    exact Complex.reCLM.integrable_comp hB
  simp only [Complex.re_sum]
  rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hint_term i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => hint_term i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hA : Integrable (fun ω => (L d ω : ℂ) * M i j) μ :=
    (Complex.ofRealCLM.integrable_comp hL_int).mul_const (M i j)
  have hB : Integrable (fun ω => ((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i) μ :=
    (hA.sub (hint i j)).mul_const (B j i)
  have hre := Complex.reCLM.integral_comp_comm hB
  change (∫ ω, Complex.reCLM (((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i) ∂μ) = 0
  rw [hre]
  have hzero : ∫ ω, ((L d ω : ℂ) * M i j - (L d ω : ℂ) * state ω i j) * B j i ∂μ = 0 := by
    have hL_int_C : (∫ ω, (L d ω : ℂ) ∂μ) = ((∫ ω, L d ω ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, integral_sub hA (hint i j), integral_mul_const, hL_int_C]
    have hZ_ne : (marginalLikelihood μ L d : ℂ) ≠ 0 := by exact_mod_cast hZ
    have hMij : (marginalLikelihood μ L d : ℂ) * M i j =
        ∫ ω, (L d ω : ℂ) * state ω i j ∂μ := by
      dsimp only [M]
      rw [matrixMeanEstimator_apply, ← mul_assoc, mul_inv_cancel₀ hZ_ne, one_mul]
    change ((marginalLikelihood μ L d : ℂ) * M i j -
      ∫ ω, (L d ω : ℂ) * state ω i j ∂μ) * B j i = 0
    rw [hMij, sub_self, zero_mul]
  rw [hzero]
  rfl

/-- **Fact 1 — Exact Average-Risk Decomposition (Sec. 2.4 Eq. 18, App. A Eq. A.1)**:
For any estimator `ρ̂ : D → Matrix n n ℂ`,
`F(ρ̂, μ) = F(ρ̂_ME[μ], μ) + ∑ d, Z(d) * tr[(ρ̂(d) - ρ̂_ME[μ](d))²]`. -/
public theorem matrixAvgRisk_decomposition {Ω D n : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (hL_int : ∀ d, Integrable (L d) μ)
    (hint_entry : ∀ d i j, Integrable (fun ω => (L d ω : ℂ) * state ω i j) μ)
    (hint_err_ME : ∀ d, Integrable (fun ω => L d ω * sqErr (matrixMeanEstimator μ L state d) (state ω)) μ)
    (hZ : ∀ d, marginalLikelihood μ L d ≠ 0)
    (ρHat : D → Matrix n n ℂ) :
    matrixAvgRisk μ L state ρHat =
      matrixAvgRisk μ L state (matrixMeanEstimator μ L state) +
        ∑ d : D, marginalLikelihood μ L d * sqErr (ρHat d) (matrixMeanEstimator μ L state d) := by
  set M := matrixMeanEstimator μ L state
  have hcross_int : ∀ d : D,
      Integrable (fun ω => 2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d))) μ := by
    intro d
    have hrew : (fun ω => L d ω * hsInner (M d - state ω) (ρHat d - M d)) =
        fun ω => ∑ i : n, ∑ j : n,
          (((L d ω : ℂ) * M d i j - (L d ω : ℂ) * state ω i j) * (ρHat d - M d) j i).re := by
      ext ω
      unfold hsInner
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.re_ofReal_mul]
      congr 1; ring
    have hrew2 : (fun ω => 2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d))) =
        fun ω => 2 * (∑ i : n, ∑ j : n,
          (((L d ω : ℂ) * M d i j - (L d ω : ℂ) * state ω i j) * (ρHat d - M d) j i).re) := by
      ext ω; rw [congrFun hrew ω]
    rw [hrew2]
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => ?_).const_mul 2
    have hA : Integrable (fun ω => (L d ω : ℂ) * M d i j) μ :=
      (Complex.ofRealCLM.integrable_comp (hL_int d)).mul_const (M d i j)
    exact Complex.reCLM.integrable_comp ((hA.sub (hint_entry d i j)).mul_const _)
  have hterm_eq : ∀ d ω,
      L d ω * sqErr (ρHat d) (state ω) =
        (L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) +
          2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d)) := by
    intro d ω
    rw [sqErr_split (ρHat d) (state ω) (M d)]
    ring
  have hint_d : ∀ d : D, Integrable (fun ω => L d ω * sqErr (ρHat d) (state ω)) μ := by
    intro d
    have hfn : (fun ω => L d ω * sqErr (ρHat d) (state ω)) =
        fun ω => (L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) +
          2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d)) := by
      ext ω; exact hterm_eq d ω
    rw [hfn]
    exact ((hint_err_ME d).add ((hL_int d).mul_const _)).add (hcross_int d)
  unfold matrixAvgRisk matrixRisk
  rw [integral_finsetSum Finset.univ fun d _ => hint_d d,
      integral_finsetSum Finset.univ fun d _ => hint_err_ME d,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfn : (fun ω => L d ω * sqErr (ρHat d) (state ω)) =
      fun ω => (L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) +
        2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d)) := by
    ext ω; exact hterm_eq d ω
  have h12 : Integrable (fun ω => L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) μ :=
    (hint_err_ME d).add ((hL_int d).mul_const _)
  calc ∫ ω, L d ω * sqErr (ρHat d) (state ω) ∂μ
      = ∫ ω, ((L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) +
          2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d))) ∂μ := by rw [hfn]
    _ = (∫ ω, (L d ω * sqErr (M d) (state ω) + L d ω * sqErr (ρHat d) (M d)) ∂μ) +
          ∫ ω, 2 * (L d ω * hsInner (M d - state ω) (ρHat d - M d)) ∂μ :=
        integral_add h12 (hcross_int d)
    _ = (∫ ω, L d ω * sqErr (M d) (state ω) ∂μ) +
          (∫ ω, L d ω * sqErr (ρHat d) (M d) ∂μ) +
          2 * ∫ ω, L d ω * hsInner (M d - state ω) (ρHat d - M d) ∂μ := by
        rw [integral_add (hint_err_ME d) ((hL_int d).mul_const _), integral_const_mul]
    _ = (∫ ω, L d ω * sqErr (M d) (state ω) ∂μ) +
          marginalLikelihood μ L d * sqErr (ρHat d) (M d) := by
        rw [matrixMeanEstimator_orthogonal μ L state d (hL_int d) (hint_entry d) (hZ d) (ρHat d - M d),
            mul_zero, add_zero, integral_mul_const]
        rfl

/-- **Fact 1 — Unique Bayes Optimality for Matrix Squared Error (Sec. 2.4 Eq. 18, App. A)**:
Under positive marginal likelihoods `Z(d) > 0`, the likelihood-weighted mean estimator
`ρ̂_ME[μ]` minimizes average risk over all Hermitian estimators, and is the unique minimizer. -/
public theorem fact1_matrix_uniqueBayes {Ω D n : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype n]
    (μ : Measure Ω) (L : D → Ω → ℝ) (state : Ω → Matrix n n ℂ)
    (hH_state : ∀ ω, (state ω).IsHermitian)
    (hL_int : ∀ d, Integrable (L d) μ)
    (hint_entry : ∀ d i j, Integrable (fun ω => (L d ω : ℂ) * state ω i j) μ)
    (hint_err_ME : ∀ d, Integrable (fun ω => L d ω * sqErr (matrixMeanEstimator μ L state d) (state ω)) μ)
    (hZ : ∀ d, 0 < marginalLikelihood μ L d)
    (ρHat : D → Matrix n n ℂ) (hH_est : ∀ d, (ρHat d).IsHermitian) :
    matrixAvgRisk μ L state (matrixMeanEstimator μ L state) ≤ matrixAvgRisk μ L state ρHat ∧
      (matrixAvgRisk μ L state ρHat = matrixAvgRisk μ L state (matrixMeanEstimator μ L state) ↔
        ρHat = matrixMeanEstimator μ L state) := by
  set M := matrixMeanEstimator μ L state
  have hHM : ∀ d, (M d).IsHermitian := fun d =>
    matrixMeanEstimator_isHermitian μ L state hH_state d (hint_entry d)
  have hdecomp := matrixAvgRisk_decomposition μ L state hL_int hint_entry hint_err_ME
    (fun d => (hZ d).ne') ρHat
  have hterm_nn : ∀ d : D, 0 ≤ marginalLikelihood μ L d * sqErr (ρHat d) (M d) := fun d =>
    mul_nonneg (hZ d).le (sqErr_nonneg (hH_est d) (hHM d))
  have hsum_nn : 0 ≤ ∑ d : D, marginalLikelihood μ L d * sqErr (ρHat d) (M d) :=
    Finset.sum_nonneg fun d _ => hterm_nn d
  refine ⟨by linarith [hdecomp, hsum_nn], ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ d : D, marginalLikelihood μ L d * sqErr (ρHat d) (M d) = 0 := by linarith
    funext d
    have hd0 : marginalLikelihood μ L d * sqErr (ρHat d) (M d) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm_nn k).mp hsum0 d (Finset.mem_univ d)
    have hsq0 : sqErr (ρHat d) (M d) = 0 := (mul_eq_zero.mp hd0).resolve_left (hZ d).ne'
    exact (sqErr_eq_zero_iff (hH_est d) (hHM d)).mp hsq0
  · intro heq
    subst heq
    rfl

/-! ### Vector-Valued Version of Fact 1 (for Probability-Simplex Estimators) -/

/-- Squared Euclidean error `∑_k (p̂_k - p_k)²` on `ℝ^K`. -/
public def vecSqErr {K : ℕ} (pHat p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (pHat k - p k) ^ 2

/-- Vector-valued risk `R(p̂, p) = ∑_d L(d | p) ∑_k (p̂(d)_k - p_k)²`. -/
public def vecRisk {D : Type*} [Fintype D] {K : ℕ}
    (L : D → (Fin K → ℝ) → ℝ) (pHat : D → Fin K → ℝ) (p : Fin K → ℝ) : ℝ :=
  ∑ d : D, L d p * vecSqErr (pHat d) p

/-- Vector-valued average risk `F(p̂, μ) = ∫ R(p̂, p) dμ(p)`. -/
public noncomputable def vecAvgRisk {D : Type*} [Fintype D] {K : ℕ}
    (μ : Measure (Fin K → ℝ)) (L : D → (Fin K → ℝ) → ℝ) (pHat : D → Fin K → ℝ) : ℝ :=
  ∫ p, vecRisk L pHat p ∂μ

/-- Vector-valued likelihood-weighted mean estimator (Eq. 11). -/
public noncomputable def vecMeanEstimator {D : Type*} {K : ℕ}
    (μ : Measure (Fin K → ℝ)) (L : D → (Fin K → ℝ) → ℝ) (d : D) (k : Fin K) : ℝ :=
  (∫ p, L d p * p k ∂μ) / marginalLikelihood μ L d

/-- **Fact 1 (Vector / Simplex Version, Sec. 2.4 & App. A)**:
Exact orthogonal decomposition and unique Bayes optimality of `vecMeanEstimator`. -/
public theorem fact1_vec_uniqueBayes {D : Type*} [Fintype D] {K : ℕ}
    (μ : Measure (Fin K → ℝ)) (L : D → (Fin K → ℝ) → ℝ)
    (hL_int : ∀ d, Integrable (L d) μ)
    (hLp_int : ∀ d k, Integrable (fun p => L d p * p k) μ)
    (hLpsq_int : ∀ d k, Integrable (fun p => L d p * (p k) ^ 2) μ)
    (hZ : ∀ d, 0 < marginalLikelihood μ L d)
    (pHat : D → Fin K → ℝ) :
    vecAvgRisk μ L pHat =
      vecAvgRisk μ L (vecMeanEstimator μ L) +
        ∑ d : D, marginalLikelihood μ L d * vecSqErr (pHat d) (vecMeanEstimator μ L d) ∧
    vecAvgRisk μ L (vecMeanEstimator μ L) ≤ vecAvgRisk μ L pHat ∧
    (vecAvgRisk μ L pHat = vecAvgRisk μ L (vecMeanEstimator μ L) ↔ pHat = vecMeanEstimator μ L) := by
  set M := vecMeanEstimator μ L
  have hint_sq : ∀ (q : D → Fin K → ℝ) (d : D),
      Integrable (fun p => L d p * vecSqErr (q d) p) μ := by
    intro q d
    have hrew : (fun p => L d p * vecSqErr (q d) p) =
        fun p => ∑ k : Fin K,
          ((q d k) ^ 2 * L d p - 2 * q d k * (L d p * p k) + L d p * (p k) ^ 2) := by
      ext p; unfold vecSqErr; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    exact (((hL_int d).const_mul _).sub ((hLp_int d k).const_mul _)).add (hLpsq_int d k)
  have hdecomp : vecAvgRisk μ L pHat =
      vecAvgRisk μ L M + ∑ d : D, marginalLikelihood μ L d * vecSqErr (pHat d) (M d) := by
    unfold vecAvgRisk vecRisk
    rw [integral_finsetSum Finset.univ fun d _ => hint_sq pHat d,
        integral_finsetSum Finset.univ fun d _ => hint_sq M d,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcross_term_int : ∀ k : Fin K,
        Integrable (fun p => 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k)) μ := fun k =>
      (((hL_int d).const_mul _).sub (hLp_int d k)).const_mul _
    have hcross_int : Integrable (fun p =>
        ∑ k : Fin K, 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k)) μ :=
      integrable_finsetSum Finset.univ fun k _ => hcross_term_int k
    have hcross_zero : ∫ p,
        ∑ k : Fin K, 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k) ∂μ = 0 := by
      rw [integral_finsetSum Finset.univ fun k _ => hcross_term_int k]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul, integral_sub ((hL_int d).const_mul _) (hLp_int d k),
          integral_const_mul]
      have hMk : M d k * marginalLikelihood μ L d = ∫ p, L d p * p k ∂μ := by
        dsimp only [M, vecMeanEstimator]
        exact div_mul_cancel₀ _ (hZ d).ne'
      change 2 * (pHat d k - M d k) * (M d k * marginalLikelihood μ L d - ∫ p, L d p * p k ∂μ) = 0
      rw [hMk, sub_self, mul_zero]
    have hrew : (fun p => L d p * vecSqErr (pHat d) p) =
        fun p => (L d p * vecSqErr (M d) p + L d p * vecSqErr (pHat d) (M d)) +
          ∑ k : Fin K, 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k) := by
      ext p
      unfold vecSqErr
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h12 : Integrable (fun p => L d p * vecSqErr (M d) p + L d p * vecSqErr (pHat d) (M d)) μ :=
      (hint_sq M d).add ((hL_int d).mul_const _)
    calc ∫ p, L d p * vecSqErr (pHat d) p ∂μ
        = ∫ p, ((L d p * vecSqErr (M d) p + L d p * vecSqErr (pHat d) (M d)) +
            ∑ k : Fin K, 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k)) ∂μ := by rw [hrew]
      _ = (∫ p, (L d p * vecSqErr (M d) p + L d p * vecSqErr (pHat d) (M d)) ∂μ) +
            ∫ p, ∑ k : Fin K, 2 * (pHat d k - M d k) * (M d k * L d p - L d p * p k) ∂μ :=
          integral_add h12 hcross_int
      _ = (∫ p, L d p * vecSqErr (M d) p ∂μ) +
            marginalLikelihood μ L d * vecSqErr (pHat d) (M d) := by
          rw [integral_add (hint_sq M d) ((hL_int d).mul_const _), hcross_zero, add_zero,
              integral_mul_const]
          rfl
  have hterm_nn : ∀ d : D, 0 ≤ marginalLikelihood μ L d * vecSqErr (pHat d) (M d) := fun d =>
    mul_nonneg (hZ d).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ d : D, marginalLikelihood μ L d * vecSqErr (pHat d) (M d) :=
    Finset.sum_nonneg fun d _ => hterm_nn d
  refine ⟨hdecomp, by linarith, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ d : D, marginalLikelihood μ L d * vecSqErr (pHat d) (M d) = 0 := by linarith
    funext d k
    have hd0 : marginalLikelihood μ L d * vecSqErr (pHat d) (M d) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum0 d (Finset.mem_univ d)
    have hsq0 : vecSqErr (pHat d) (M d) = 0 := (mul_eq_zero.mp hd0).resolve_left (hZ d).ne'
    have hk0 : (pHat d k - M d k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsq0 k (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  · intro heq
    subst heq
    rfl

/-! ## Part 2: Fact 2 — Constant-Risk Bayes ⇒ (Unique) Minimax (Sec. 2.5, Eq. 19, App. B) -/

/-- **Fact 2 (Existence / Minimaxity, Sec. 2.5 Eq. 19, App. B Eqs. B.1–B.2)**:
If `e₀` has constant risk `R₀` on a state set `S` and minimizes the `μ`-average risk
over an estimator class `Est` for a probability measure `μ` supported on `S`, then `e₀`
is minimax over `Est` (recording erratum `e002`: Eq. B.2 prints `R(ρ, ρ̂)` instead of
`R(ρ, ρ̂₀)` on the right-hand side). -/
public theorem fact2_constantRisk_bayes_isMinimax {Ω E : Type*} [MeasurableSpace Ω]
    (S : Set Ω) (hSne : S.Nonempty) (Est : Set E) (R : E → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ ω ∂μ, ω ∈ S)
    {e₀ : E} {R₀ : ℝ}
    (hconst : ∀ ω ∈ S, R e₀ ω = R₀)
    (hBayes : ∀ e ∈ Est, Integrable (R e) μ → ∫ ω, R e₀ ω ∂μ ≤ ∫ ω, R e ω ∂μ)
    {e : E} (he : e ∈ Est) (he_int : Integrable (R e) μ) (he_bdd : BddAbove (R e '' S)) :
    sSup (R e₀ '' S) ≤ sSup (R e '' S) := by
  have hSup0 : sSup (R e₀ '' S) = R₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hSne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      exact (hconst ω hω).le
    · rcases hSne with ⟨ω₀, hω₀⟩
      have hbdd0 : BddAbove (R e₀ '' S) := ⟨R₀, by rintro _ ⟨ω, hω, rfl⟩; exact (hconst ω hω).le⟩
      exact (hconst ω₀ hω₀).symm.le.trans (le_csSup hbdd0 ⟨ω₀, hω₀, rfl⟩)
  have hint0 : ∫ ω, R e₀ ω ∂μ = R₀ := by
    have hae : R e₀ =ᵐ[μ] fun _ => R₀ := hsupp.mono fun ω hω => hconst ω hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hle_sup : ∫ ω, R e ω ∂μ ≤ sSup (R e '' S) := by
    have hae : ∀ᵐ ω ∂μ, R e ω ≤ sSup (R e '' S) :=
      hsupp.mono fun ω hω => le_csSup he_bdd ⟨ω, hω, rfl⟩
    calc ∫ ω, R e ω ∂μ ≤ ∫ _, sSup (R e '' S) ∂μ :=
          integral_mono_ae he_int (integrable_const _) hae
      _ = sSup (R e '' S) := by rw [integral_const, probReal_univ, one_smul]
  rw [hSup0]
  calc R₀ = ∫ ω, R e₀ ω ∂μ := hint0.symm
    _ ≤ ∫ ω, R e ω ∂μ := hBayes e he he_int
    _ ≤ sSup (R e '' S) := hle_sup

/-- **Fact 2 (Unique Minimaxity, Sec. 2.5, App. B)**:
If in addition `e₀` is the *unique* Bayes estimator for `μ` inside `Est`, then `e₀` is the
*unique* minimax estimator inside `Est`: every distinct `e ∈ Est` has strictly larger
worst-case risk on `S`. -/
public theorem fact2_constantRisk_uniqueBayes_isUniqueMinimax {Ω E : Type*} [MeasurableSpace Ω]
    (S : Set Ω) (hSne : S.Nonempty) (Est : Set E) (R : E → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ ω ∂μ, ω ∈ S)
    {e₀ : E} {R₀ : ℝ}
    (hconst : ∀ ω ∈ S, R e₀ ω = R₀)
    (hUniqueBayes : ∀ e ∈ Est, e ≠ e₀ → Integrable (R e) μ →
      ∫ ω, R e₀ ω ∂μ < ∫ ω, R e ω ∂μ)
    {e : E} (he : e ∈ Est) (hne : e ≠ e₀) (he_int : Integrable (R e) μ)
    (he_bdd : BddAbove (R e '' S)) :
    sSup (R e₀ '' S) < sSup (R e '' S) := by
  have hSup0 : sSup (R e₀ '' S) = R₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hSne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      exact (hconst ω hω).le
    · rcases hSne with ⟨ω₀, hω₀⟩
      have hbdd0 : BddAbove (R e₀ '' S) := ⟨R₀, by rintro _ ⟨ω, hω, rfl⟩; exact (hconst ω hω).le⟩
      exact (hconst ω₀ hω₀).symm.le.trans (le_csSup hbdd0 ⟨ω₀, hω₀, rfl⟩)
  have hint0 : ∫ ω, R e₀ ω ∂μ = R₀ := by
    have hae : R e₀ =ᵐ[μ] fun _ => R₀ := hsupp.mono fun ω hω => hconst ω hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hle_sup : ∫ ω, R e ω ∂μ ≤ sSup (R e '' S) := by
    have hae : ∀ᵐ ω ∂μ, R e ω ≤ sSup (R e '' S) :=
      hsupp.mono fun ω hω => le_csSup he_bdd ⟨ω, hω, rfl⟩
    calc ∫ ω, R e ω ∂μ ≤ ∫ _, sSup (R e '' S) ∂μ :=
          integral_mono_ae he_int (integrable_const _) hae
      _ = sSup (R e '' S) := by rw [integral_const, probReal_univ, one_smul]
  rw [hSup0]
  calc R₀ = ∫ ω, R e₀ ω ∂μ := hint0.symm
    _ < ∫ ω, R e ω ∂μ := hUniqueBayes e he hne he_int
    _ ≤ sSup (R e '' S) := hle_sup

/-! ## Part 3: General SIC-POM and Qubit Tetrahedron Measurement (Eqs. 1–5, 20–21, 26–30) -/

/-- A symmetric informationally complete POM `{Π_k}_{k=1}^K` on `ℂ^d` in the unified
classical/quantum parameterization of Secs. 2.1 & 3.1 (Eqs. 1–5):
`K = d / t`, `w = (1 - t) / (d - t)`, `tr(Π_k) = t`, `tr(Π_k²) = t²`, `tr(Π_k Π_l) = t² w`
for `k ≠ l`, `Π_k ≥ 0`, and `∑ Π_k = 1`. -/
public structure IsSICPOMS {d K : ℕ} (t w : ℝ) (eff : Fin K → Matrix (Fin d) (Fin d) ℂ) : Prop where
  hd : 1 < d
  ht_pos : 0 < t
  ht_le : t ≤ 1
  hK_eq : (K : ℝ) * t = (d : ℝ)
  hw_eq : w = (1 - t) / ((d : ℝ) - t)
  hpsd : ∀ k, (eff k).PosSemidef
  hsum : ∑ k : Fin K, eff k = 1
  htrace : ∀ k, (eff k).trace = (t : ℂ)
  hsq : ∀ k, (eff k * eff k).trace = ((t ^ 2 : ℝ) : ℂ)
  hoff : ∀ k l, k ≠ l → (eff k * eff l).trace = ((t ^ 2 * w : ℝ) : ℂ)

/-- Dual frame operator `Λ_k = (1 / (t (d - 1))) [(K - 1) Π_k - (1 - t) I]` (Eq. 5). -/
public noncomputable def sicDualOp {d K : ℕ} (t : ℝ)
    (eff : Fin K → Matrix (Fin d) (Fin d) ℂ) (k : Fin K) : Matrix (Fin d) (Fin d) ℂ :=
  (((1 : ℝ) / (t * ((d : ℝ) - 1)) : ℝ) : ℂ) •
    ((((K : ℝ) - 1 : ℝ) : ℂ) • eff k - (((1 : ℝ) - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))

/-- State reconstructed from outcome probabilities via the SIC-POM dual frame (Eq. 4). -/
public noncomputable def sicState {d K : ℕ} (t : ℝ)
    (eff : Fin K → Matrix (Fin d) (Fin d) ℂ) (p : Fin K → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin K, (p k : ℂ) • sicDualOp t eff k

/-- Each dual operator `Λ_k` is Hermitian (Sec. 2.1, Eq. 5). -/
public theorem sicDualOp_isHermitian {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) (k : Fin K) :
    (sicDualOp t eff k).IsHermitian := by
  unfold sicDualOp
  have h1 : ((((K : ℝ) - 1 : ℝ) : ℂ) • eff k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (hS.hpsd k).isHermitian]
  have h2 : ((((1 : ℝ) - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (h1.sub h2)]

/-- Each dual operator `Λ_k` has unit trace `tr(Λ_k) = 1` (Sec. 2.1, Eq. 5). -/
public theorem sicDualOp_trace_one {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) (k : Fin K) :
    (sicDualOp t eff k).trace = 1 := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := hS.ht_pos.ne'
  unfold sicDualOp
  simp only [Matrix.trace_smul, Matrix.trace_sub, hS.htrace k, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  have hreal : (1 / (t * ((d : ℝ) - 1))) * (((K : ℝ) - 1) * t - (1 - t) * (d : ℝ)) = 1 := by
    have hK : (K : ℝ) * t = (d : ℝ) := hS.hK_eq
    field_simp [ht_ne, hd1_ne]
    nlinarith [hK]
  exact_mod_cast hreal

/-- Biorthogonality `tr(Π_k Λ_l) = δ_{kl}` (inverting Born's rule Eq. 2 ↔ Eq. 4). -/
public theorem sicDualOp_biorthogonal {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) (k l : Fin K) :
    (eff k * sicDualOp t eff l).trace = if k = l then 1 else 0 := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := hS.ht_pos.ne'
  have hdt_ne : (d : ℝ) - t ≠ 0 := by linarith [hS.ht_le]
  unfold sicDualOp
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_sub, hS.htrace k, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, hS.hsq k]
    have hreal : (1 / (t * ((d : ℝ) - 1))) * (((K : ℝ) - 1) * t ^ 2 - (1 - t) * t) = 1 := by
      have hK : (K : ℝ) * t = (d : ℝ) := hS.hK_eq
      field_simp [ht_ne, hd1_ne]
      nlinarith [hK]
    exact_mod_cast hreal
  · rw [ite_eq_right hkl, hS.hoff k l hkl]
    have hreal : (1 / (t * ((d : ℝ) - 1))) * (((K : ℝ) - 1) * (t ^ 2 * w) - (1 - t) * t) = 0 := by
      have hK : (K : ℝ) * t = (d : ℝ) := hS.hK_eq
      have hw : w * ((d : ℝ) - t) = 1 - t := by
        rw [hS.hw_eq]
        exact div_mul_cancel₀ _ hdt_ne
      have hnum : ((K : ℝ) - 1) * (t ^ 2 * w) - (1 - t) * t = 0 := by
        have h1 : ((K : ℝ) - 1) * t = (d : ℝ) - t := by linarith [hK]
        calc ((K : ℝ) - 1) * (t ^ 2 * w) - (1 - t) * t
            = t * (((K : ℝ) - 1) * t * w - (1 - t)) := by ring
          _ = t * (((d : ℝ) - t) * w - (1 - t)) := by rw [h1]
          _ = t * (w * ((d : ℝ) - t) - (1 - t)) := by ring
          _ = t * ((1 - t) - (1 - t)) := by rw [hw]
          _ = 0 := by ring
      rw [hnum, mul_zero]
    exact_mod_cast hreal

/-- **Eq. (21)**: Exact trace overlap of dual operators:
`tr(Λ_k Λ_l) = (1 / ((d - 1) t)) * ((t - 1) + δ_{kl} * (d / t - 1))`. -/
public theorem sicDualOp_trace_prod {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) (k l : Fin K) :
    (sicDualOp t eff k * sicDualOp t eff l).trace =
      (((1 / (((d : ℝ) - 1) * t)) *
        ((t - 1) + (if k = l then (1 : ℝ) else 0) * ((d : ℝ) / t - 1)) : ℝ) : ℂ) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := hS.ht_pos.ne'
  have h1 : sicDualOp t eff k * sicDualOp t eff l =
      (((1 : ℝ) / (t * ((d : ℝ) - 1)) : ℝ) : ℂ) •
        ((((K : ℝ) - 1 : ℝ) : ℂ) • (eff k * sicDualOp t eff l) -
          (((1 : ℝ) - t : ℝ) : ℂ) • sicDualOp t eff l) := by
    conv_lhs => arg 1; unfold sicDualOp
    simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [h1]
  simp only [Matrix.trace_smul, Matrix.trace_sub, sicDualOp_biorthogonal hS k l,
    sicDualOp_trace_one hS l, smul_eq_mul, mul_one]
  by_cases hkl : k = l
  · rw [ite_eq_left hkl, ite_eq_left hkl]
    have hreal : (1 / (t * ((d : ℝ) - 1))) * (((K : ℝ) - 1) * 1 - (1 - t)) =
        (1 / (((d : ℝ) - 1) * t)) * ((t - 1) + 1 * ((d : ℝ) / t - 1)) := by
      have hK : (K : ℝ) = (d : ℝ) / t := eq_div_of_mul_eq ht_ne hS.hK_eq
      rw [hK]
      field_simp [ht_ne, hd1_ne]
      ring
    exact_mod_cast hreal
  · rw [ite_eq_right hkl, ite_eq_right hkl]
    have hreal : (1 / (t * ((d : ℝ) - 1))) * (((K : ℝ) - 1) * 0 - (1 - t)) =
        (1 / (((d : ℝ) - 1) * t)) * ((t - 1) + 0 * ((d : ℝ) / t - 1)) := by
      field_simp [ht_ne, hd1_ne]
      ring
    exact_mod_cast hreal

/-- **Eq. (20)**: For any two normalized probability vectors `p̂, p` (`∑ p̂_k = ∑ p_k = 1`),
the matrix Hilbert–Schmidt squared error under a SIC-POM is strictly proportional to the
Euclidean squared probability error:
`tr[(ρ̂ - ρ)²] = ((d - t) / (t² (d - 1))) * ∑_k (p̂_k - p_k)²`. -/
public theorem sic_sqErr_eq {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) {pHat p : Fin K → ℝ}
    (hpHat : ∑ k : Fin K, pHat k = 1) (hp : ∑ k : Fin K, p k = 1) :
    sqErr (sicState t eff pHat) (sicState t eff p) =
      (((d : ℝ) - t) / (t ^ 2 * ((d : ℝ) - 1))) * vecSqErr pHat p := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := hS.ht_pos.ne'
  have hdiff : sicState t eff pHat - sicState t eff p =
      ∑ k : Fin K, ((pHat k - p k : ℝ) : ℂ) • sicDualOp t eff k := by
    unfold sicState
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sub, sub_smul]
  have hsum_diff : ∑ k : Fin K, (pHat k - p k) = 0 := by
    rw [Finset.sum_sub_distrib, hpHat, hp, sub_self]
  unfold sqErr hsInner
  rw [hdiff, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, sicDualOp_trace_prod hS,
    ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
  have hstep :
      ∑ k : Fin K, ∑ l : Fin K,
        (pHat k - p k) * (pHat l - p l) *
          ((1 / (((d : ℝ) - 1) * t)) *
            ((t - 1) + (if k = l then (1 : ℝ) else 0) * ((d : ℝ) / t - 1))) =
      (1 / (((d : ℝ) - 1) * t)) * (t - 1) *
        ((∑ k : Fin K, (pHat k - p k)) * (∑ l : Fin K, (pHat l - p l))) +
      (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * ∑ k : Fin K, (pHat k - p k) ^ 2 := by
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag : (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * (pHat k - p k) ^ 2 =
        ∑ l : Fin K, (if k = l then
          (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * ((pHat k - p k) * (pHat l - p l))
        else 0) := by
      rw [Finset.sum_ite_eq]
      simp [sq]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l <;> simp [hkl] <;> ring
  rw [hstep, hsum_diff, zero_mul, mul_zero, zero_add]
  unfold vecSqErr
  congr 1
  field_simp [ht_ne, hd1_ne]

/-- Exact purity `tr(ρ²)` of a SIC-POM state `ρ = ∑ p_k Λ_k` in terms of `∑ p_k²` (Sec. 3.2). -/
public theorem sic_purity_eq {d K : ℕ} {t w : ℝ} {eff : Fin K → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS t w eff) {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    (sicState t eff p * sicState t eff p).trace.re =
      (((d : ℝ) - t) / (t ^ 2 * ((d : ℝ) - 1))) * (∑ k : Fin K, (p k) ^ 2) -
        (1 - t) / (t * ((d : ℝ) - 1)) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := hS.ht_pos.ne'
  have hlhs : (sicState t eff p * sicState t eff p).trace.re =
      ∑ k : Fin K, ∑ l : Fin K,
        p k * p l *
          ((1 / (((d : ℝ) - 1) * t)) *
            ((t - 1) + (if k = l then (1 : ℝ) else 0) * ((d : ℝ) / t - 1))) := by
    unfold sicState
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, sicDualOp_trace_prod hS,
      ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
  rw [hlhs]
  have hstep :
      ∑ k : Fin K, ∑ l : Fin K,
        p k * p l *
          ((1 / (((d : ℝ) - 1) * t)) *
            ((t - 1) + (if k = l then (1 : ℝ) else 0) * ((d : ℝ) / t - 1))) =
      (1 / (((d : ℝ) - 1) * t)) * (t - 1) * ((∑ k : Fin K, p k) * (∑ l : Fin K, p l)) +
      (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * ∑ k : Fin K, (p k) ^ 2 := by
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag : (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * (p k) ^ 2 =
        ∑ l : Fin K, (if k = l then
          (1 / (((d : ℝ) - 1) * t)) * ((d : ℝ) / t - 1) * (p k * p l)
        else 0) := by
      rw [Finset.sum_ite_eq]
      simp [sq]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l <;> simp [hkl] <;> ring
  rw [hstep, hp, mul_one, mul_one]
  generalize ∑ k : Fin K, (p k) ^ 2 = S
  field_simp [ht_ne, hd1_ne]
  ring

/-- **Eq. (27)**: Cauchy–Schwarz lower bound `1 / K ≤ ∑_k p_k²` for every normalized vector
`∑ p_k = 1`, with equality iff `p_k = 1 / K` for all `k`. -/
public theorem sqSum_ge_inv_card {K : ℕ} (hK : 0 < K) {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) :
    (1 : ℝ) / (K : ℝ) ≤ ∑ k : Fin K, (p k) ^ 2 := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hvar : 0 ≤ ∑ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 =
      (∑ k : Fin K, (p k) ^ 2) - 1 / (K : ℝ) := by
    have h1 : ∀ k : Fin K, (p k - 1 / (K : ℝ)) ^ 2 =
        (p k) ^ 2 - (2 / (K : ℝ)) * p k + (1 / (K : ℝ)) ^ 2 := fun k => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKr.ne']
    ring
  linarith

/-- **Eq. (28)**: Classical probability simplex upper bound `∑ p_k² ≤ 1`. -/
public theorem sqSum_le_one_of_prob {K : ℕ} {p : Fin K → ℝ}
    (hp : IsProbabilityWeights p) :
    ∑ k : Fin K, (p k) ^ 2 ≤ 1 := by
  have hle : ∀ k : Fin K, (p k) ^ 2 ≤ p k := by
    intro k
    have hk1 : p k ≤ 1 := by
      have h1 : p k ≤ ∑ j : Fin K, p j :=
        Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ k)
      linarith [hp.2]
    nlinarith [hp.1 k, hk1]
  calc ∑ k : Fin K, (p k) ^ 2 ≤ ∑ k : Fin K, p k := Finset.sum_le_sum fun k _ => hle k
    _ = 1 := hp.2

/-- For a quantum SIC-POM (`t = 1/d`, `K = d²`, `w = 1/(d+1)`), the dual operator simplifies
to `Λ_k = d(d+1) Π_k - I` (Sec. 3.1), and any physical state (`tr(ρ²) ≤ 1`) satisfies
**Eq. (29)**: `1 / d² ≤ ∑ p_k² ≤ 2 / (d(d + 1))`. -/
public theorem quantum_sic_dual_and_bound_eq29 {d : ℕ} {eff : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS (1 / (d : ℝ)) (1 / ((d : ℝ) + 1)) eff) :
    (∀ k, sicDualOp (1 / (d : ℝ)) eff k =
      (((d : ℝ) * ((d : ℝ) + 1) : ℝ) : ℂ) • eff k - 1) ∧
    (∀ (p : Fin (d * d) → ℝ), ∑ k, p k = 1 →
      (sicState (1 / (d : ℝ)) eff p * sicState (1 / (d : ℝ)) eff p).trace.re =
        (d : ℝ) * ((d : ℝ) + 1) * (∑ k, (p k) ^ 2) - 1) ∧
    (∀ (p : Fin (d * d) → ℝ), ∑ k, p k = 1 →
      (sicState (1 / (d : ℝ)) eff p * sicState (1 / (d : ℝ)) eff p).trace.re ≤ 1 →
      (1 : ℝ) / ((d * d : ℕ) : ℝ) ≤ ∑ k, (p k) ^ 2 ∧
        ∑ k, (p k) ^ 2 ≤ 2 / ((d : ℝ) * ((d : ℝ) + 1))) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h1 : ∀ k, sicDualOp (1 / (d : ℝ)) eff k =
      (((d : ℝ) * ((d : ℝ) + 1) : ℝ) : ℂ) • eff k - 1 := by
    intro k
    unfold sicDualOp
    rw [smul_sub, smul_smul, smul_smul]
    have hc1 : (1 / ((1 / (d : ℝ)) * ((d : ℝ) - 1))) * (((d * d : ℕ) : ℝ) - 1) =
        (d : ℝ) * ((d : ℝ) + 1) := by
      push_cast
      field_simp [hd_pos.ne', hd1_ne]
      ring
    have hc2 : (1 / ((1 / (d : ℝ)) * ((d : ℝ) - 1))) * (1 - 1 / (d : ℝ)) = 1 := by
      field_simp [hd_pos.ne', hd1_ne]
    have hc1C : (((1 / ((1 / (d : ℝ)) * ((d : ℝ) - 1))) : ℝ) : ℂ) *
        ((((d * d : ℕ) : ℝ) - 1 : ℝ) : ℂ) = (((d : ℝ) * ((d : ℝ) + 1) : ℝ) : ℂ) := by
      exact_mod_cast hc1
    have hc2C : (((1 / ((1 / (d : ℝ)) * ((d : ℝ) - 1))) : ℝ) : ℂ) *
        ((1 - 1 / (d : ℝ) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hc2
    rw [hc1C, hc2C, one_smul]
  have h2 : ∀ (p : Fin (d * d) → ℝ), ∑ k, p k = 1 →
      (sicState (1 / (d : ℝ)) eff p * sicState (1 / (d : ℝ)) eff p).trace.re =
        (d : ℝ) * ((d : ℝ) + 1) * (∑ k, (p k) ^ 2) - 1 := by
    intro p hp
    rw [sic_purity_eq hS hp]
    have hA : ((d : ℝ) - 1 / (d : ℝ)) / ((1 / (d : ℝ)) ^ 2 * ((d : ℝ) - 1)) =
        (d : ℝ) * ((d : ℝ) + 1) := by
      field_simp [hd_pos.ne', hd1_ne]
      ring
    have hB : (1 - 1 / (d : ℝ)) / ((1 / (d : ℝ)) * ((d : ℝ) - 1)) = 1 := by
      field_simp [hd_pos.ne', hd1_ne]
    rw [hA, hB]
  refine ⟨h1, h2, fun p hp hpur => ?_⟩
  have hKpos : 0 < d * d := Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hS.hd) (Nat.lt_trans Nat.zero_lt_one hS.hd)
  refine ⟨sqSum_ge_inv_card hKpos hp, ?_⟩
  rw [h2 p hp] at hpur
  rw [le_div_iff₀ (mul_pos hd_pos hdp1_pos)]
  linarith

/-! ### Explicit Single-Qubit Tetrahedron SIC-POM (Sec. 3.1–3.2, Eqs. 26 & 30) -/

/-- Single-qubit Bloch density matrix `ρ(s) = (1/2)(I + s_x σ_x + s_y σ_y + s_z σ_z)`. -/
public noncomputable def qubitBloch (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (s 2 : ℂ)) / 2, ((s 0 : ℂ) - Complex.I * (s 1 : ℂ)) / 2;
     ((s 0 : ℂ) + Complex.I * (s 1 : ℂ)) / 2, (1 - (s 2 : ℂ)) / 2]

/-- Squared Euclidean norm `‖s‖² = s₀² + s₁² + s₂²` on `ℝ³`. -/
public def blochNormSq (s : Fin 3 → ℝ) : ℝ :=
  (s 0) ^ 2 + (s 1) ^ 2 + (s 2) ^ 2

/-- Hermiticity and unit trace of `qubitBloch s`. -/
public theorem qubitBloch_hermitian_trace (s : Fin 3 → ℝ) :
    (qubitBloch s).IsHermitian ∧ (qubitBloch s).trace = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> (simp [qubitBloch, Matrix.conjTranspose_apply]; try ring)
  · simp [qubitBloch, Matrix.trace, Fin.sum_univ_two]; ring

/-- Universal eigenvalue lower bound for any single-qubit Bloch matrix `ρ(s)`:
for every `v ∈ ℂ²`, `vᴴ ρ(s) v` is real and satisfies
`Re(vᴴ ρ(s) v) ≥ ((1 - √(‖s‖²)) / 2) * (‖v₀‖² + ‖v₁‖²)`. -/
public theorem qubitBloch_quad_lower_bound (s : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ (qubitBloch s *ᵥ v)).im = 0 ∧
    ((1 - Real.sqrt (blochNormSq s)) / 2) * (Complex.normSq (v 0) + Complex.normSq (v 1)) ≤
      (star v ⬝ᵥ (qubitBloch s *ᵥ v)).re := by
  have him : (star v ⬝ᵥ (qubitBloch s *ᵥ v)).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, qubitBloch, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]
    ring
  refine ⟨him, ?_⟩
  set r₀ : ℝ := Complex.normSq (v 0)
  set r₁ : ℝ := Complex.normSq (v 1)
  set u : ℝ := (star (v 0) * v 1).re
  set w : ℝ := (star (v 0) * v 1).im
  have hre : (star v ⬝ᵥ (qubitBloch s *ᵥ v)).re =
      ((1 + s 2) * r₀ + (1 - s 2) * r₁ + 2 * s 0 * u + 2 * s 1 * w) / 2 := by
    dsimp only [r₀, r₁, u, w]
    simp only [dotProduct, Matrix.mulVec, qubitBloch, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, Complex.mul_im, Complex.sub_im, Complex.add_im,
      Complex.div_ofNat_im]
    ring
  have huw : u ^ 2 + w ^ 2 = r₀ * r₁ := by
    have h1 : Complex.normSq (star (v 0) * v 1) = r₀ * r₁ := by
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    have h2 : Complex.normSq (star (v 0) * v 1) = u ^ 2 + w ^ 2 := by
      dsimp only [u, w]; rw [Complex.normSq_apply]; ring
    linarith
  have hcs : (s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w) ^ 2 ≤
      blochNormSq s * (r₀ + r₁) ^ 2 := by
    have hsum : (r₀ - r₁) ^ 2 + (2 * u) ^ 2 + (2 * w) ^ 2 = (r₀ + r₁) ^ 2 := by nlinarith [huw]
    have hlag :
        blochNormSq s * ((r₀ - r₁) ^ 2 + (2 * u) ^ 2 + (2 * w) ^ 2) -
          (s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w) ^ 2 =
        (s 2 * (2 * u) - s 0 * (r₀ - r₁)) ^ 2 +
          (s 2 * (2 * w) - s 1 * (r₀ - r₁)) ^ 2 +
          (s 0 * (2 * w) - s 1 * (2 * u)) ^ 2 := by
      unfold blochNormSq; ring
    rw [← hsum]
    nlinarith [sq_nonneg (s 2 * (2 * u) - s 0 * (r₀ - r₁)),
               sq_nonneg (s 2 * (2 * w) - s 1 * (r₀ - r₁)),
               sq_nonneg (s 0 * (2 * w) - s 1 * (2 * u))]
  have hnorm_nn : 0 ≤ blochNormSq s := by unfold blochNormSq; positivity
  have hr_nn : 0 ≤ r₀ + r₁ := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hsqrt_sq : (Real.sqrt (blochNormSq s) * (r₀ + r₁)) ^ 2 = blochNormSq s * (r₀ + r₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnorm_nn]
  have hlin : -(Real.sqrt (blochNormSq s) * (r₀ + r₁)) ≤
      s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w := by
    have habs : |s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w| ≤
        Real.sqrt (blochNormSq s) * (r₀ + r₁) := by
      have hrhs_nn : 0 ≤ Real.sqrt (blochNormSq s) * (r₀ + r₁) :=
        mul_nonneg (Real.sqrt_nonneg _) hr_nn
      nlinarith [sq_abs (s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w), hcs, hsqrt_sq,
                 abs_nonneg (s 2 * (r₀ - r₁) + 2 * s 0 * u + 2 * s 1 * w)]
    exact (abs_le.mp habs).1
  rw [hre]
  linarith

/-- Necessary and sufficient positivity condition for a single-qubit Bloch matrix:
`qubitBloch s` is positive semidefinite iff `‖s‖² ≤ 1`. -/
public theorem qubitBloch_posSemidef_iff (s : Fin 3 → ℝ) :
    (qubitBloch s).PosSemidef ↔ blochNormSq s ≤ 1 := by
  have hH := (qubitBloch_hermitian_trace s).1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hq⟩
    have hreal_quad : ∀ (v : Fin 2 → ℂ),
        (star v ⬝ᵥ (qubitBloch s *ᵥ v)).re =
          ((1 + s 2) / 2) * Complex.normSq (v 0) + ((1 - s 2) / 2) * Complex.normSq (v 1) +
            s 0 * ((star (v 0) * v 1).re) + s 1 * ((star (v 0) * v 1).im) := by
      intro v
      simp only [dotProduct, Matrix.mulVec, qubitBloch, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply, Complex.mul_im, Complex.sub_im, Complex.add_im,
        Complex.div_ofNat_im]
      ring
    have h0 : 0 ≤ (1 + s 2) / 2 := by
      have := (Complex.nonneg_iff.mp (hq ![1, 0])).1
      rw [hreal_quad] at this
      simpa using this
    have h1 : 0 ≤ (1 - s 2) / 2 := by
      have := (Complex.nonneg_iff.mp (hq ![0, 1])).1
      rw [hreal_quad] at this
      simpa using this
    by_cases h1pz : 1 + s 2 = 0
    · have hs2 : s 2 = -1 := by linarith
      have htest2 := (Complex.nonneg_iff.mp (hq ![((2 : ℝ) : ℂ), -((s 0 : ℂ) + Complex.I * (s 1 : ℂ))])).1
      rw [hreal_quad] at htest2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs2,
        Complex.normSq_apply, Complex.star_def, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im] at htest2
      unfold blochNormSq
      rw [hs2]
      nlinarith
    · have h1pz_pos : 0 < 1 + s 2 := lt_of_le_of_ne (by linarith) (Ne.symm h1pz)
      have htest := (Complex.nonneg_iff.mp
        (hq ![(-(s 0 : ℂ) + Complex.I * (s 1 : ℂ)), ((1 + s 2 : ℝ) : ℂ)])).1
      rw [hreal_quad] at htest
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at htest
      unfold blochNormSq
      nlinarith
  · intro hle
    refine ⟨hH, fun v => ?_⟩
    have ⟨him, hre_ge⟩ := qubitBloch_quad_lower_bound s v
    have hsqrt_le : Real.sqrt (blochNormSq s) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hle
    have hcoeff_nn : 0 ≤ (1 - Real.sqrt (blochNormSq s)) / 2 := by linarith
    have hv_nn : 0 ≤ Complex.normSq (v 0) + Complex.normSq (v 1) :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    exact Complex.nonneg_iff.mpr ⟨le_trans (mul_nonneg hcoeff_nn hv_nn) hre_ge, him.symm⟩

/-- Strict full-rank characterization for a single-qubit Bloch matrix:
if `‖s‖² < 1`, then `qubitBloch s` is strictly positive definite. -/
public theorem qubitBloch_posDef_of_lt_one {s : Fin 3 → ℝ} (hlt : blochNormSq s < 1) :
    (qubitBloch s).PosDef := by
  have hH := (qubitBloch_hermitian_trace s).1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv => ?_⟩
  have ⟨him, hre_ge⟩ := qubitBloch_quad_lower_bound s v
  have hsqrt_lt : Real.sqrt (blochNormSq s) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by unfold blochNormSq; positivity) hlt
  have hcoeff_pos : 0 < (1 - Real.sqrt (blochNormSq s)) / 2 := by linarith
  have hv_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
    by_contra hle
    push Not at hle
    have h0 : Complex.normSq (v 0) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (v 1)]) (Complex.normSq_nonneg _)
    have h1 : Complex.normSq (v 1) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (v 0)]) (Complex.normSq_nonneg _)
    apply hv
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
  have hre_pos : 0 < (star v ⬝ᵥ (qubitBloch s *ᵥ v)).re :=
    lt_of_lt_of_le (mul_pos hcoeff_pos hv_pos) hre_ge
  exact Complex.lt_def.mpr ⟨hre_pos, him.symm⟩

/-- Regular tetrahedron unit vectors `a_k ∈ ℝ³` (`k = 0, 1, 2, 3`, Eq. 26). -/
public noncomputable def tetraVec : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 / Real.sqrt 3
  | 0, 1 => 1 / Real.sqrt 3
  | 0, 2 => 1 / Real.sqrt 3
  | 1, 0 => 1 / Real.sqrt 3
  | 1, 1 => -(1 / Real.sqrt 3)
  | 1, 2 => -(1 / Real.sqrt 3)
  | 2, 0 => -(1 / Real.sqrt 3)
  | 2, 1 => 1 / Real.sqrt 3
  | 2, 2 => -(1 / Real.sqrt 3)
  | 3, 0 => -(1 / Real.sqrt 3)
  | 3, 1 => -(1 / Real.sqrt 3)
  | 3, 2 => 1 / Real.sqrt 3

/-- Tetrahedron SIC-POM effect operators `Π_k = (1/4)(I + a_k · σ) = (1/2) ρ(a_k)` (Eq. 26). -/
public noncomputable def tetraEffect (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • qubitBloch (tetraVec k)

/-- Geometric identities of the regular tetrahedron vectors (Sec. 3.1, Eq. 26):
`a_k · a_l = (4/3) δ_{kl} - 1/3`, `∑ a_k = 0`, and `(3/4) ∑ (a_k)_i (a_k)_j = δ_{ij}`. -/
public theorem tetraVec_identities :
    (∀ k l : Fin 4, ∑ i : Fin 3, tetraVec k i * tetraVec l i =
      (if k = l then (4 : ℝ) / 3 else 0) - 1 / 3) ∧
    (∀ i : Fin 3, ∑ k : Fin 4, tetraVec k i = 0) ∧
    (∀ i j : Fin 3, (3 / 4 : ℝ) * ∑ k : Fin 4, tetraVec k i * tetraVec k j =
      if i = j then 1 else 0) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, h3, one_div]
  refine ⟨?_, ?_, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_three, tetraVec] <;> nlinarith [hinv3]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_four, tetraVec]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, tetraVec] <;> nlinarith [hinv3]

/-- The explicit tetrahedron operators `tetraEffect` form a genuine single-qubit quantum
SIC-POM with `d = 2, K = 4, t = 1/2, w = 1/3` (Sec. 3.1, Eq. 26). -/
public theorem tetraEffect_isSIC : IsSICPOMS (1 / 2 : ℝ) (1 / 3 : ℝ) tetraEffect := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, h3, one_div]
  have htr_prod : ∀ s t : Fin 3 → ℝ,
      (qubitBloch s * qubitBloch t).trace =
        (((1 + (s 0 * t 0 + s 1 * t 1 + s 2 * t 2)) / 2 : ℝ) : ℂ) := by
    intro s t
    simp only [qubitBloch, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  refine
    { hd := by decide
      ht_pos := by norm_num
      ht_le := by norm_num
      hK_eq := by norm_num
      hw_eq := by norm_num
      hpsd := fun k => ?_
      hsum := ?_
      htrace := fun k => ?_
      hsq := fun k => ?_
      hoff := fun k l hkl => ?_ }
  · unfold tetraEffect
    have hnorm : blochNormSq (tetraVec k) ≤ 1 := by
      have hdot := tetraVec_identities.1 k k
      simp only [Fin.sum_univ_three, ↓reduceIte] at hdot
      unfold blochNormSq
      nlinarith
    exact ((qubitBloch_posSemidef_iff _).mpr hnorm).smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Fin.sum_univ_four, tetraEffect, qubitBloch, tetraVec]; ring)
  · unfold tetraEffect
    rw [Matrix.trace_smul, (qubitBloch_hermitian_trace _).2, smul_eq_mul, mul_one]
  · unfold tetraEffect
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, htr_prod]
    have hdot := tetraVec_identities.1 k k
    simp only [Fin.sum_univ_three, ↓reduceIte] at hdot
    have hreal : (1 / 2 : ℝ) * (1 / 2) * ((1 + (tetraVec k 0 * tetraVec k 0 +
        tetraVec k 1 * tetraVec k 1 + tetraVec k 2 * tetraVec k 2)) / 2) = (1 / 2) ^ 2 := by
      linarith
    exact_mod_cast hreal
  · unfold tetraEffect
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, htr_prod]
    have hdot := tetraVec_identities.1 k l
    simp only [Fin.sum_univ_three, ite_eq_right hkl] at hdot
    have hreal : (1 / 2 : ℝ) * (1 / 2) * ((1 + (tetraVec k 0 * tetraVec l 0 +
        tetraVec k 1 * tetraVec l 1 + tetraVec k 2 * tetraVec l 2)) / 2) = (1 / 2) ^ 2 * (1 / 3) := by
      linarith
    exact_mod_cast hreal

/-- Bloch vector reconstructed from 4 tetrahedral probabilities `p`:
`s_i(p) = 3 ∑_k p_k (a_k)_i` (Sec. 3.1–3.2). -/
public noncomputable def tetraBlochVec (p : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  3 * ∑ k : Fin 4, p k * tetraVec k i

/-- The tetrahedral SIC-POM state `sicState (1/2) tetraEffect p` equals
`qubitBloch (tetraBlochVec p)` whenever `∑ p_k = 1`, and its squared Bloch norm is
`‖s(p)‖² = 12 ∑ p_k² - 3` (Sec. 3.2, Eq. 30). -/
public theorem tetra_state_eq_bloch {p : Fin 4 → ℝ} (hp : ∑ k : Fin 4, p k = 1) :
    sicState (1 / 2 : ℝ) tetraEffect p = qubitBloch (tetraBlochVec p) ∧
    blochNormSq (tetraBlochVec p) = 12 * (∑ k : Fin 4, (p k) ^ 2) - 3 := by
  have hSIC2 : IsSICPOMS (1 / ((2 : ℕ) : ℝ)) (1 / (((2 : ℕ) : ℝ) + 1)) tetraEffect := by
    convert tetraEffect_isSIC using 1; norm_num
  have hdual : ∀ k : Fin 4, sicDualOp (1 / 2 : ℝ) tetraEffect k =
      ((6 : ℝ) : ℂ) • tetraEffect k - 1 := by
    intro k
    have hq := (quantum_sic_dual_and_bound_eq29 (d := 2) hSIC2).1 k
    simpa [show ((2 : ℝ) * ((2 : ℝ) + 1)) = 6 by norm_num] using hq
  have hmat : sicState (1 / 2 : ℝ) tetraEffect p = qubitBloch (tetraBlochVec p) := by
    unfold sicState
    simp_rw [hdual, tetraEffect, smul_smul]
    have h6half : (((6 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (3 : ℂ) := by norm_num
    simp_rw [h6half]
    have hpC : ∑ k : Fin 4, (p k : ℂ) = 1 := by exact_mod_cast hp
    simp only [Fin.sum_univ_four] at hpC
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, qubitBloch, tetraBlochVec]
    · linear_combination (1 / 2 : ℂ) * hpC
    · ring
    · ring
    · linear_combination (1 / 2 : ℂ) * hpC
  refine ⟨hmat, ?_⟩
  have hpur_sic : (sicState (1 / 2 : ℝ) tetraEffect p *
      sicState (1 / 2 : ℝ) tetraEffect p).trace.re =
      6 * (∑ k : Fin 4, (p k) ^ 2) - 1 := by
    have hq := (quantum_sic_dual_and_bound_eq29 (d := 2) hSIC2).2.1 p hp
    simpa [show ((2 : ℝ) * ((2 : ℝ) + 1)) = 6 by norm_num] using hq
  have hpur_bloch : (qubitBloch (tetraBlochVec p) *
      qubitBloch (tetraBlochVec p)).trace.re =
      (1 + blochNormSq (tetraBlochVec p)) / 2 := by
    unfold blochNormSq
    simp only [qubitBloch, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.div_ofNat_im]
    ring
  rw [hmat, hpur_bloch] at hpur_sic
  linarith

/-- Born rule inversion for the single-qubit tetrahedron SIC-POM (Eq. 26):
`p_k(s) = (1 + a_k · s) / 4` satisfies `∑ p_k = 1`, `tetraBlochVec p = s`,
`∑ p_k² = (3 + ‖s‖²) / 12`, and `p_k ≥ 0` whenever `‖s‖² ≤ 1`. -/
public noncomputable def tetraBornProb (s : Fin 3 → ℝ) (k : Fin 4) : ℝ :=
  (1 + ∑ i : Fin 3, tetraVec k i * s i) / 4

public theorem tetraBornProb_properties (s : Fin 3 → ℝ) :
    (∑ k : Fin 4, tetraBornProb s k = 1) ∧
    (tetraBlochVec (tetraBornProb s) = s) ∧
    (∑ k : Fin 4, (tetraBornProb s k) ^ 2 = (3 + blochNormSq s) / 12) ∧
    (blochNormSq s ≤ 1 → ∀ k : Fin 4, 0 ≤ tetraBornProb s k) := by
  have hsum_vec := tetraVec_identities.2.1
  have hcomp := tetraVec_identities.2.2
  have hsum1 : ∑ k : Fin 4, tetraBornProb s k = 1 := by
    unfold tetraBornProb
    have h0 := hsum_vec 0
    have h1 := hsum_vec 1
    have h2 := hsum_vec 2
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination (s 0 / 4) * h0 + (s 1 / 4) * h1 + (s 2 / 4) * h2
  have hbloch : tetraBlochVec (tetraBornProb s) = s := by
    funext i
    unfold tetraBlochVec tetraBornProb
    have hi_sum := hsum_vec i
    have hc0 := hcomp i 0
    have hc1 := hcomp i 1
    have hc2 := hcomp i 2
    fin_cases i
    · simp [Fin.sum_univ_four, Fin.sum_univ_three] at hi_sum hc0 hc1 hc2 ⊢
      linear_combination (3 / 4) * hi_sum + s 0 * hc0 + (3 / 4 * s 1) * hc1 + (3 / 4 * s 2) * hc2
    · simp [Fin.sum_univ_four, Fin.sum_univ_three] at hi_sum hc0 hc1 hc2 ⊢
      linear_combination (3 / 4) * hi_sum + (3 / 4 * s 0) * hc0 + s 1 * hc1 + (3 / 4 * s 2) * hc2
    · simp [Fin.sum_univ_four, Fin.sum_univ_three] at hi_sum hc0 hc1 hc2 ⊢
      linear_combination (3 / 4) * hi_sum + (3 / 4 * s 0) * hc0 + (3 / 4 * s 1) * hc1 + s 2 * hc2
  have hsq : ∑ k : Fin 4, (tetraBornProb s k) ^ 2 = (3 + blochNormSq s) / 12 := by
    have hst := (tetra_state_eq_bloch hsum1).2
    rw [hbloch] at hst
    linarith
  refine ⟨hsum1, hbloch, hsq, fun hle k => ?_⟩
  unfold tetraBornProb
  have hdot : (∑ i : Fin 3, tetraVec k i * s i) ^ 2 ≤ blochNormSq (tetraVec k) * blochNormSq s := by
    have hlag :
        blochNormSq (tetraVec k) * blochNormSq s - (∑ i : Fin 3, tetraVec k i * s i) ^ 2 =
        (tetraVec k 0 * s 1 - tetraVec k 1 * s 0) ^ 2 +
          (tetraVec k 0 * s 2 - tetraVec k 2 * s 0) ^ 2 +
          (tetraVec k 1 * s 2 - tetraVec k 2 * s 1) ^ 2 := by
      unfold blochNormSq
      simp only [Fin.sum_univ_three]
      ring
    nlinarith [sq_nonneg (tetraVec k 0 * s 1 - tetraVec k 1 * s 0),
               sq_nonneg (tetraVec k 0 * s 2 - tetraVec k 2 * s 0),
               sq_nonneg (tetraVec k 1 * s 2 - tetraVec k 2 * s 1)]
  have hnorm_ak : blochNormSq (tetraVec k) = 1 := by
    have hd := tetraVec_identities.1 k k
    simp only [Fin.sum_univ_three, ↓reduceIte] at hd
    unfold blochNormSq
    nlinarith
  rw [hnorm_ak, one_mul] at hdot
  have habs : |∑ i : Fin 3, tetraVec k i * s i| ≤ 1 := by
    nlinarith [sq_abs (∑ i : Fin 3, tetraVec k i * s i), hdot, hle,
               abs_nonneg (∑ i : Fin 3, tetraVec k i * s i)]
  linarith [(abs_le.mp habs).1]

/-- **Eq. (30) Necessary and Sufficient Physicality Condition for a Single Qubit**:
For any normalized vector `p : Fin 4 → ℝ` (`∑ p_k = 1`), the reconstructed state
`sicState (1/2) tetraEffect p` is a physical density matrix iff `∑ p_k² ≤ 1/3`
(and automatically `1/4 ≤ ∑ p_k²` and `∀ k, 0 ≤ p_k`). Moreover, it is strictly
full-rank (`PosDef`) whenever `∑ p_k² < 1/3`. -/
public theorem tetra_physical_iff_eq30 {p : Fin 4 → ℝ} (hp : ∑ k : Fin 4, p k = 1) :
    (IsDensityMatrix (sicState (1 / 2 : ℝ) tetraEffect p) ↔
      ∑ k : Fin 4, (p k) ^ 2 ≤ 1 / 3) ∧
    (∑ k : Fin 4, (p k) ^ 2 < 1 / 3 → (sicState (1 / 2 : ℝ) tetraEffect p).PosDef) := by
  have ⟨hmat, hnorm⟩ := tetra_state_eq_bloch hp
  rw [hmat]
  refine ⟨?_, fun hlt => qubitBloch_posDef_of_lt_one (by linarith)⟩
  unfold IsDensityMatrix
  rw [qubitBloch_posSemidef_iff, hnorm]
  constructor
  · intro h; linarith [h.1]
  · intro h; exact ⟨by linarith, (qubitBloch_hermitian_trace _).2⟩

/-- **Confirmed Erratum `e003` (p. 14, footnote c)**:
Footnote c claims that for a single qubit, the square of the trace distance equals the
squared error `tr[(ρ̂ - ρ)²]`. In fact, for `ρ̂ = qubitBloch ŝ` and `ρ = qubitBloch s`,
`tr[(ρ̂ - ρ)²] = (1/2) ‖ŝ - s‖²`, whereas the standard trace distance is
`D_tr(ρ̂, ρ) = (1/2) tr|ρ̂ - ρ| = (1/2) ‖ŝ - s‖`, so `D_tr² = (1/4) ‖ŝ - s‖²`:
the two differ by an exact factor of 2 (explicit witness `|0⟩⟨0|` vs `|1⟩⟨1|` gives
`sqErr = 2 ≠ 1 = D_tr²`). -/
public theorem erratum_e003_qubit_traceDist_sq_factor_two (sHat s : Fin 3 → ℝ) :
    sqErr (qubitBloch sHat) (qubitBloch s) =
      (1 / 2 : ℝ) * blochNormSq (fun i => sHat i - s i) ∧
    sqErr (qubitBloch sHat) (qubitBloch s) =
      2 * ((1 / 2 : ℝ) * Real.sqrt (blochNormSq (fun i => sHat i - s i))) ^ 2 ∧
    sqErr (qubitBloch ![0, 0, 1]) (qubitBloch ![0, 0, -1]) = 2 := by
  have hsq : sqErr (qubitBloch sHat) (qubitBloch s) =
      (1 / 2 : ℝ) * blochNormSq (fun i => sHat i - s i) := by
    unfold sqErr hsInner blochNormSq
    simp only [qubitBloch, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.add_im,
      Complex.mul_im, Complex.sub_im, Complex.div_ofNat_im]
    ring
  have hnn : 0 ≤ blochNormSq (fun i => sHat i - s i) := by unfold blochNormSq; positivity
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq, mul_pow, Real.sq_sqrt hnn]
    ring
  · have h2 := hsq
    have hval : sqErr (qubitBloch ![0, 0, 1]) (qubitBloch ![0, 0, -1]) =
        (1 / 2 : ℝ) * blochNormSq (fun i => (![0, 0, 1] : Fin 3 → ℝ) i - ![0, 0, -1] i) := by
      unfold sqErr hsInner blochNormSq
      simp only [qubitBloch, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
        Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.add_im,
        Complex.mul_im, Complex.sub_im, Complex.div_ofNat_im]
      ring
    rw [hval]
    unfold blochNormSq
    norm_num

/-- **Confirmed Erratum `e004` (p. 15, Eq. 31)**:
Eq. (31) prints `ρ̂_ME ≡ ∑_k (p̂_k)_ME Π_k` using the measurement effects `Π_k` instead of
the dual operators `Λ_k` of Eqs. (4) & (11). For the qubit tetrahedron SIC-POM,
`∑_k p_k Π_k` has Bloch vector `(1/3) s` and trace `1/2`, differing strictly from the
true density matrix `∑_k p_k Λ_k = ρ(s)` (witness at `s = (0, 0, 1)`). -/
public theorem erratum_e004_eq31_effect_vs_dual :
    let p := tetraBornProb ![0, 0, 1]
    (∑ k : Fin 4, (p k : ℂ) • tetraEffect k) ≠ sicState (1 / 2 : ℝ) tetraEffect p ∧
    (∑ k : Fin 4, (p k : ℂ) • tetraEffect k).trace = 1 / 2 := by
  intro p
  have hp1 : ∑ k : Fin 4, p k = 1 := (tetraBornProb_properties ![0, 0, 1]).1
  have htr_eff : (∑ k : Fin 4, (p k : ℂ) • tetraEffect k).trace = 1 / 2 := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, tetraEffect_isSIC.htrace, smul_eq_mul, ← Finset.sum_mul]
    have hpC : ∑ k : Fin 4, (p k : ℂ) = 1 := by exact_mod_cast hp1
    rw [hpC, one_mul]
    norm_num
  have htr_dual : (sicState (1 / 2 : ℝ) tetraEffect p).trace = 1 := by
    rw [(tetra_state_eq_bloch hp1).1]
    exact (qubitBloch_hermitian_trace _).2
  refine ⟨fun h => ?_, htr_eff⟩
  have hcontra : (1 / 2 : ℂ) = 1 := by rw [← htr_eff, h, htr_dual]
  norm_num at hcontra



/-! ## Part 4: Classical `K`-Sided Die, Stick-Breaking Dirichlet Prior, and Unique Minimax Theorem
(Sec. 2.2–2.3, 2.6, Eqs. 6–8, 11–13, 22–25) -/

/-- Outcome sequence `D_N = (c_1, …, c_N)` of `N` independent measurements on `K` detectors. -/
public abbrev ClickSeq (N K : ℕ) : Type := Fin N → Fin K

/-- Number of clicks `n_k(D)` in detector `k` (Sec. 2.1). -/
public def clickCount {N K : ℕ} (D : ClickSeq N K) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun l : Fin N => D l = k).card

/-- Relative frequency `ν_k(D) = n_k(D) / N` (Eq. 8). -/
public noncomputable def relFreq {N K : ℕ} (D : ClickSeq N K) (k : Fin K) : ℝ :=
  (clickCount D k : ℝ) / (N : ℝ)

/-- Sequence likelihood `L(D_N | p) = ∏_{l=1}^N p(c_l)` (Eq. 6). -/
public def multinomLik {N K : ℕ} (D : ClickSeq N K) (p : Fin K → ℝ) : ℝ :=
  ∏ l : Fin N, p (D l)

/-- Total click count equals `N`: `∑_k n_k(D) = N`. -/
public theorem sum_clickCount {N K : ℕ} (D : ClickSeq N K) :
    ∑ k : Fin K, clickCount D k = N := by
  unfold clickCount
  have hcard : ∑ k : Fin K, (Finset.univ.filter fun l : Fin N => D l = k).card =
      (Finset.univ : Finset (Fin N)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext l
      simp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      exact hne (hl₁.symm.trans hl₂)
  simpa using hcard

/-- Relative frequencies form a probability vector whenever `N ≥ 1`. -/
public theorem relFreq_isProbabilityWeights {N K : ℕ} (hN : 0 < N) (D : ClickSeq N K) :
    IsProbabilityWeights (relFreq D) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun k => div_nonneg (Nat.cast_nonneg _) hNr.le, ?_⟩
  unfold relFreq
  rw [← Finset.sum_div]
  have hsum : (∑ k : Fin K, (clickCount D k : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_clickCount D
  rw [hsum, div_self hNr.ne']

/-- **Eq. (6)**: Sequence likelihood equals the count-power product `∏_k p_k^{n_k}`. -/
public theorem multinomLik_eq_prod_pow {N K : ℕ} (D : ClickSeq N K) (p : Fin K → ℝ) :
    multinomLik D p = ∏ k : Fin K, (p k) ^ clickCount D k := by
  unfold multinomLik clickCount
  rw [← Finset.prod_fiberwise_of_maps_to (g := D) (t := (Finset.univ : Finset (Fin K)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  calc ∏ l ∈ Finset.univ.filter (fun l : Fin N => D l = k), p (D l)
      = ∏ _l ∈ Finset.univ.filter (fun l : Fin N => D l = k), p k := by
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [(Finset.mem_filter.mp hl).2]
    _ = (p k) ^ (Finset.univ.filter (fun l : Fin N => D l = k)).card := by
          rw [Finset.prod_const]

/-- Normalization of the multinomial sequence likelihood: `∑_{D ∈ D_N} L(D | p) = 1`. -/
public theorem sum_multinomLik_eq_one {N K : ℕ} {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    ∑ D : ClickSeq N K, multinomLik D p = 1 := by
  unfold multinomLik
  have hpi : (Finset.univ : Finset (ClickSeq N K)) =
      Fintype.piFinset (fun _ : Fin N => (Finset.univ : Finset (Fin K))) := by
    ext D; simp
  rw [hpi, Finset.sum_prod_piFinset]
  simp [hp]

/-- Single-coordinate marginal identity for `L(D | p)`:
`∑_{D ∈ D_N} L(D | p) · 1_{D l = k} = p_k`. -/
private theorem sum_multinomLik_indicator {N K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) (l₀ : Fin N) (k : Fin K) :
    ∑ D : ClickSeq N K, multinomLik D p * (if D l₀ = k then (1 : ℝ) else 0) = p k := by
  have hrew : ∀ D : ClickSeq N K,
      multinomLik D p * (if D l₀ = k then (1 : ℝ) else 0) =
        ∏ l : Fin N, (if l = l₀ then (if D l = k then p (D l) else 0) else p (D l)) := by
    intro D
    unfold multinomLik
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    have herase :
        ∏ l ∈ Finset.univ.erase l₀,
            (if l = l₀ then (if D l = k then p (D l) else 0) else p (D l)) =
          ∏ l ∈ Finset.univ.erase l₀, p (D l) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [herase, ite_eq_left rfl]
    by_cases h : D l₀ = k <;> simp [h]
  let g : Fin N → Fin K → ℝ := fun l j =>
    if l = l₀ then (if j = k then p j else 0) else p j
  have hrew' : ∀ D : ClickSeq N K,
      multinomLik D p * (if D l₀ = k then (1 : ℝ) else 0) = ∏ l : Fin N, g l (D l) :=
    hrew
  simp_rw [hrew']
  have hpi : (Finset.univ : Finset (ClickSeq N K)) =
      Fintype.piFinset (fun _ : Fin N => (Finset.univ : Finset (Fin K))) := by
    ext D; simp
  rw [hpi, Finset.sum_prod_piFinset Finset.univ g,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
  have hl0 : ∑ j : Fin K, g l₀ j = p k := by simp [g]
  have hrest : ∏ l ∈ Finset.univ.erase l₀, ∑ j : Fin K, g l j = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    simp [g, Finset.ne_of_mem_erase hl, hp]
  rw [hl0, hrest, mul_one]

/-- Pairwise indicator identity for distinct trials `l₁ ≠ l₂`:
`∑_{D ∈ D_N} L(D | p) · 1_{D l₁ = k} · 1_{D l₂ = k} = p_k²`. -/
private theorem sum_multinomLik_indicator_pair {N K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) {l₁ l₂ : Fin N} (hne : l₁ ≠ l₂) (k : Fin K) :
    ∑ D : ClickSeq N K,
      multinomLik D p * (if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0) =
      (p k) ^ 2 := by
  let g : Fin N → Fin K → ℝ := fun l j =>
    if l = l₁ ∨ l = l₂ then (if j = k then p j else 0) else p j
  have hrew : ∀ D : ClickSeq N K,
      multinomLik D p * (if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0) =
        ∏ l : Fin N, g l (D l) := by
    intro D
    unfold multinomLik
    have hmem2 : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
        ← Finset.mul_prod_erase (Finset.univ.erase l₁) _ hmem2,
        ← Finset.mul_prod_erase Finset.univ (fun l => g l (D l)) (Finset.mem_univ l₁),
        ← Finset.mul_prod_erase (Finset.univ.erase l₁) (fun l => g l (D l)) hmem2]
    have hrest :
        ∏ l ∈ (Finset.univ.erase l₁).erase l₂, g l (D l) =
          ∏ l ∈ (Finset.univ.erase l₁).erase l₂, p (D l) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have h2 : l ≠ l₂ := Finset.ne_of_mem_erase hl
      have h1 : l ≠ l₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      dsimp only [g]
      rw [ite_eq_right (by tauto)]
    rw [hrest]
    dsimp only [g]
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    by_cases h1 : D l₁ = k <;> by_cases h2 : D l₂ = k <;> simp [h1, h2]
  simp_rw [hrew]
  have hpi : (Finset.univ : Finset (ClickSeq N K)) =
      Fintype.piFinset (fun _ : Fin N => (Finset.univ : Finset (Fin K))) := by
    ext D; simp
  rw [hpi, Finset.sum_prod_piFinset]
  have hmem2 : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l₂⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
      ← Finset.mul_prod_erase (Finset.univ.erase l₁) _ hmem2]
  have hl1 : ∑ j : Fin K, g l₁ j = p k := by simp [g]
  have hl2 : ∑ j : Fin K, g l₂ j = p k := by simp [g]
  have hrest : ∏ l ∈ (Finset.univ.erase l₁).erase l₂, ∑ j : Fin K, g l j = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have h2 : l ≠ l₂ := Finset.ne_of_mem_erase hl
    have h1 : l ≠ l₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have hgl : ∀ j, g l j = p j := fun j => by dsimp only [g]; rw [ite_eq_right (by tauto)]
    simp_rw [hgl]
    exact hp
  rw [hl1, hl2, hrest, mul_one, sq]

/-- Exact multinomial first moment: `𝔼_p[n_k] = N p_k`. -/
public theorem multinom_mean_count {N K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) (k : Fin K) :
    ∑ D : ClickSeq N K, multinomLik D p * (clickCount D k : ℝ) = (N : ℝ) * p k := by
  have hcount : ∀ D : ClickSeq N K,
      (clickCount D k : ℝ) = ∑ l : Fin N, (if D l = k then (1 : ℝ) else 0) := by
    intro D; unfold clickCount; simp
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ l : Fin N,
      ∑ D : ClickSeq N K, multinomLik D p * (if D l = k then (1 : ℝ) else 0) = p k :=
    fun l => sum_multinomLik_indicator hp l k
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact multinomial second moment: `𝔼_p[n_k²] = N p_k + N (N - 1) p_k²`. -/
public theorem multinom_second_moment_count {N K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) (k : Fin K) :
    ∑ D : ClickSeq N K, multinomLik D p * (clickCount D k : ℝ) ^ 2 =
      (N : ℝ) * p k + (N : ℝ) * ((N : ℝ) - 1) * (p k) ^ 2 := by
  have hcount : ∀ D : ClickSeq N K,
      (clickCount D k : ℝ) ^ 2 =
        ∑ l₁ : Fin N, ∑ l₂ : Fin N,
          (if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0) := by
    intro D
    have h1 : (clickCount D k : ℝ) = ∑ l : Fin N, (if D l = k then (1 : ℝ) else 0) := by
      unfold clickCount; simp
    rw [sq, h1, Finset.sum_mul_sum]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ l₁ : Fin N,
      ∑ D : ClickSeq N K, ∑ l₂ : Fin N,
        multinomLik D p *
          ((if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0)) =
      p k + ((N : ℝ) - 1) * (p k) ^ 2 := by
    intro l₁
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₁)]
    have hdiag :
        ∑ D : ClickSeq N K, multinomLik D p *
          ((if D l₁ = k then (1 : ℝ) else 0) * (if D l₁ = k then (1 : ℝ) else 0)) = p k := by
      have hsq : ∀ D : ClickSeq N K,
          multinomLik D p *
            ((if D l₁ = k then (1 : ℝ) else 0) * (if D l₁ = k then (1 : ℝ) else 0)) =
          multinomLik D p * (if D l₁ = k then (1 : ℝ) else 0) := by
        intro D; by_cases h : D l₁ = k <;> simp [h]
      simp_rw [hsq]
      exact sum_multinomLik_indicator hp l₁ k
    have hoff :
        ∑ l₂ ∈ Finset.univ.erase l₁,
          ∑ D : ClickSeq N K, multinomLik D p *
            ((if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0)) =
        ((N : ℝ) - 1) * (p k) ^ 2 := by
      have hterm : ∀ l₂ ∈ Finset.univ.erase l₁,
          ∑ D : ClickSeq N K, multinomLik D p *
            ((if D l₁ = k then (1 : ℝ) else 0) * (if D l₂ = k then (1 : ℝ) else 0)) =
          (p k) ^ 2 := by
        intro l₂ hl₂
        have hne : l₁ ≠ l₂ := (Finset.ne_of_mem_erase hl₂).symm
        simp_rw [← mul_assoc]
        exact sum_multinomLik_indicator_pair hp hne k
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l₁),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN1 : 1 ≤ N := Fin.pos l₁
      rw [Nat.cast_sub hN1, Nat.cast_one]
    rw [hdiag, hoff]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Add-`β` estimator `p̂_{k, N}^{(β)}(D) = (n_k(D) + β) / (N + K β)` (Eq. 13). -/
public noncomputable def addBetaEst (N K : ℕ) (β : ℝ) (D : ClickSeq N K) (k : Fin K) : ℝ :=
  ((clickCount D k : ℝ) + β) / ((N : ℝ) + (K : ℝ) * β)

/-- Classical maximum-likelihood estimator `(p̂_k)_ML = ν_k = n_k / N` (Eq. 8). -/
public noncomputable def classicalMLE (N K : ℕ) : ClickSeq N K → Fin K → ℝ :=
  addBetaEst N K 0

/-- Exact MSE risk formula for the add-`β` estimator (Sec. 2.6):
`R(p̂^{(β)}, p) = ((N - K β²) + (K² β² - N) ∑ p_k²) / (N + K β)²`. -/
public theorem addBeta_risk_eq {N K : ℕ} (β : ℝ)
    (hden : (N : ℝ) + (K : ℝ) * β ≠ 0) {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    vecRisk multinomLik (addBetaEst N K β) p =
      (((N : ℝ) - (K : ℝ) * β ^ 2) + ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * ∑ k : Fin K, (p k) ^ 2) /
        ((N : ℝ) + (K : ℝ) * β) ^ 2 := by
  set C : ℝ := (N : ℝ) + (K : ℝ) * β
  unfold vecRisk vecSqErr addBetaEst
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ k : Fin K,
      ∑ D : ClickSeq N K, multinomLik D p * (((clickCount D k : ℝ) + β) / C - p k) ^ 2 =
        ((N : ℝ) * p k * (1 - p k) + β ^ 2 * (1 - (K : ℝ) * p k) ^ 2) / C ^ 2 := by
    intro k
    have hrew : ∀ D : ClickSeq N K,
        multinomLik D p * (((clickCount D k : ℝ) + β) / C - p k) ^ 2 =
        (1 / C ^ 2) *
          (multinomLik D p * (clickCount D k : ℝ) ^ 2 +
            2 * (β - C * p k) * (multinomLik D p * (clickCount D k : ℝ)) +
            (β - C * p k) ^ 2 * multinomLik D p) := by
      intro D
      field_simp [hden]
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        multinom_second_moment_count hp k, multinom_mean_count hp k,
        sum_multinomLik_eq_one hp]
    dsimp only [C]
    field_simp [hden]
    ring
  dsimp only [C] at hcoord
  simp_rw [hcoord, ← Finset.sum_div]
  congr 1
  have hsum_expand : ∀ k : Fin K,
      (N : ℝ) * p k * (1 - p k) + β ^ 2 * (1 - (K : ℝ) * p k) ^ 2 =
      ((N : ℝ) - 2 * (K : ℝ) * β ^ 2) * p k +
        ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * (p k) ^ 2 + β ^ 2 := fun k => by ring
  simp_rw [hsum_expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Eq. (22) Constant-Risk Uniqueness**: For `N ≥ 1`, `K ≥ 2`, and `β ≥ 0`, the add-`β`
estimator has constant MSE risk across the simplex `Δ_K` iff `β = √N / K`, in which case
the constant risk equals `(1 - 1 / K) / (√N + 1)²`. -/
public theorem addBeta_constantRisk_iff {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K) {β : ℝ} (hβ : 0 ≤ β) :
    (∃ R₀ : ℝ, ∀ p : Fin K → ℝ, IsProbabilityWeights p →
        vecRisk multinomLik (addBetaEst N K β) p = R₀) ↔
      β = Real.sqrt (N : ℝ) / (K : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hden : (N : ℝ) + (K : ℝ) * β ≠ 0 := by positivity
  constructor
  · rintro ⟨R₀, hR₀⟩
    -- Compare the uniform distribution p_unif (∑ p² = 1/K) and vertex e_0 (∑ p² = 1)
    let pUnif : Fin K → ℝ := fun _ => 1 / (K : ℝ)
    let pVert : Fin K → ℝ := fun k => if k = ⟨0, by omega⟩ then 1 else 0
    have hpU : IsProbabilityWeights pUnif := ⟨fun _ => by positivity, by
      simp [pUnif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hKpos.ne']⟩
    have hpV : IsProbabilityWeights pVert := ⟨fun k => by dsimp only [pVert]; split_ifs <;> norm_num, by
      simp [pVert]⟩
    have hU := hR₀ pUnif hpU
    have hV := hR₀ pVert hpV
    rw [addBeta_risk_eq β hden hpU.2] at hU
    rw [addBeta_risk_eq β hden hpV.2] at hV
    have hsqU : ∑ k : Fin K, (pUnif k) ^ 2 = 1 / (K : ℝ) := by
      simp only [pUnif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKpos.ne']
    have hsqV : ∑ k : Fin K, (pVert k) ^ 2 = 1 := by
      have : ∀ k : Fin K, (pVert k) ^ 2 = if k = ⟨0, by omega⟩ then 1 else 0 := fun k => by
        dsimp only [pVert]; split_ifs <;> norm_num
      simp_rw [this]
      simp
    rw [hsqU] at hU
    rw [hsqV] at hV
    have heq : (((N : ℝ) - (K : ℝ) * β ^ 2) + ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * (1 / (K : ℝ))) =
        (((N : ℝ) - (K : ℝ) * β ^ 2) + ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * 1) := by
      have h1 : (((N : ℝ) - (K : ℝ) * β ^ 2) + ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * (1 / (K : ℝ))) /
          ((N : ℝ) + (K : ℝ) * β) ^ 2 =
          (((N : ℝ) - (K : ℝ) * β ^ 2) + ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * 1) /
          ((N : ℝ) + (K : ℝ) * β) ^ 2 := hU.trans hV.symm
      exact (div_left_inj' (pow_ne_zero 2 hden)).mp h1
    have hdiff : ((K : ℝ) ^ 2 * β ^ 2 - (N : ℝ)) * (1 - 1 / (K : ℝ)) = 0 := by linarith
    have h1mK : 1 - 1 / (K : ℝ) ≠ 0 := by
      have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hKr
      linarith
    have hKβsq : ((K : ℝ) * β) ^ 2 = (N : ℝ) := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_right h1mK
      nlinarith
    have hKβ : (K : ℝ) * β = Real.sqrt (N : ℝ) := by
      rw [← hKβsq, Real.sqrt_sq (mul_nonneg hKpos.le hβ)]
    exact eq_div_of_mul_eq hKpos.ne' (by linarith)
  · intro hβeq
    refine ⟨(1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2, fun p hp => ?_⟩
    rw [addBeta_risk_eq β hden hp.2, hβeq]
    have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
    rw [div_pow, hsqN]
    have h1 : (K : ℝ) ^ 2 * ((N : ℝ) / (K : ℝ) ^ 2) - (N : ℝ) = 0 := by
      field_simp [hKpos.ne']; ring
    rw [h1, zero_mul, add_zero]
    field_simp [hKpos.ne', hsqN_pos.ne']
    rw [← hsqN, Real.sqrt_sq hsqN_pos.le]; ring

/-! ### Stick-Breaking Construction of the Dirichlet Probability Measure (Eqs. 11–13) -/

/-- Exact polynomial moment of the `Beta(α, β)` distribution on `(0, 1)`:
`∫ u, u^a * (1 - u)^b d(betaMeasure α β) = beta (a + α) (b + β) / beta α β`. -/
public theorem betaMeasure_poly_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (a b : ℕ) :
    ∫ u, (min (max u 0) 1) ^ a * (1 - min (max u 0) 1) ^ b ∂(betaMeasure α β) =
      beta ((a : ℝ) + α) ((b : ℝ) + β) / beta α β := by
  have haα : 0 < (a : ℝ) + α := by positivity
  have hbβ : 0 < (b : ℝ) + β := by positivity
  have hpdf_nn : ∀ x, 0 ≤ betaPDFReal α β x := fun x => by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 hα hβ).le
    · simp [betaPDFReal, h]
  unfold betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_betaPDFReal α β).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have htoReal : ∀ x, (ENNReal.ofReal (betaPDFReal α β x)).toReal = betaPDFReal α β x :=
    fun x => ENNReal.toReal_ofReal (hpdf_nn x)
  simp_rw [smul_eq_mul, htoReal]
  have hioo : ∀ x, betaPDFReal α β x * ((min (max x 0) 1) ^ a * (1 - min (max x 0) 1) ^ b) =
      (beta ((a : ℝ) + α) ((b : ℝ) + β) / beta α β) * betaPDFReal ((a : ℝ) + α) ((b : ℝ) + β) x := by
    intro x
    unfold betaPDFReal
    split_ifs with hx
    · have hclamp : min (max x 0) 1 = x := by
        rw [max_eq_left hx.1.le, min_eq_left hx.2.le]
      rw [hclamp]
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hp1 : x ^ (α - 1) * x ^ a = x ^ ((a : ℝ) + α - 1) := by
        rw [← Real.rpow_natCast x a, ← Real.rpow_add hx.1]
        congr 1; ring
      have hp2 : (1 - x) ^ (β - 1) * (1 - x) ^ b = (1 - x) ^ ((b : ℝ) + β - 1) := by
        rw [← Real.rpow_natCast (1 - x) b, ← Real.rpow_add hx1]
        congr 1; ring
      have hb_ne : beta ((a : ℝ) + α) ((b : ℝ) + β) ≠ 0 := (beta_pos haα hbβ).ne'
      have hb0_ne : beta α β ≠ 0 := (beta_pos hα hβ).ne'
      calc (1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ a * (1 - x) ^ b)
          = (1 / beta α β) * (x ^ (α - 1) * x ^ a) * ((1 - x) ^ (β - 1) * (1 - x) ^ b) := by ring
        _ = (1 / beta α β) * x ^ ((a : ℝ) + α - 1) * (1 - x) ^ ((b : ℝ) + β - 1) := by
            rw [hp1, hp2]
        _ = (beta ((a : ℝ) + α) ((b : ℝ) + β) / beta α β) *
              (1 / beta ((a : ℝ) + α) ((b : ℝ) + β) *
                x ^ ((a : ℝ) + α - 1) * (1 - x) ^ ((b : ℝ) + β - 1)) := by
            field_simp [hb_ne, hb0_ne]
    · ring
  simp_rw [hioo]
  rw [integral_const_mul]
  have hone : ∫ x, betaPDFReal ((a : ℝ) + α) ((b : ℝ) + β) x = 1 := by
    have hnn : ∀ x, 0 ≤ betaPDFReal ((a : ℝ) + α) ((b : ℝ) + β) x := fun x => by
      by_cases h : 0 < x ∧ x < 1
      · exact (betaPDFReal_pos h.1 h.2 haα hbβ).le
      · simp [betaPDFReal, h]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
      (stronglyMeasurable_betaPDFReal _ _).aestronglyMeasurable]
    change (∫⁻ x, betaPDF ((a : ℝ) + α) ((b : ℝ) + β) x).toReal = 1
    rw [lintegral_betaPDF_eq_one haα hbβ, ENNReal.toReal_one]
  rw [hone, mul_one]

/-- Stick-breaking map `ℝ × Δ_{m+1} → Δ_{m+2}` sending `(u, q)` to
`(clamp(u), (1 - clamp(u)) q_0, …, (1 - clamp(u)) q_m)`. -/
public def stickBreak {m : ℕ} (u : ℝ) (q : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (min (max u 0) 1) (fun j => (1 - min (max u 0) 1) * q j)

/-- Stick-breaking preserves the probability simplex pointwise for every `u ∈ ℝ`. -/
public theorem stickBreak_isProbabilityWeights {m : ℕ} (u : ℝ) {q : Fin (m + 1) → ℝ}
    (hq : IsProbabilityWeights q) :
    IsProbabilityWeights (stickBreak u q) := by
  have hu0 : 0 ≤ min (max u 0) 1 := le_min (le_max_right u 0) zero_le_one
  have hu1 : min (max u 0) 1 ≤ 1 := min_le_right _ _
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [stickBreak]
    · simp only [stickBreak, Fin.cons_succ]
      exact mul_nonneg (by linarith) (hq.1 j)
  · rw [Fin.sum_univ_succ]
    simp [stickBreak, ← Finset.mul_sum, hq.2]

/-- Measurability of `stickBreak`. -/
private theorem measurable_stickBreak (m : ℕ) :
    Measurable (fun x : ℝ × (Fin (m + 1) → ℝ) => stickBreak x.1 x.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [stickBreak, Fin.cons_zero]
    exact ((measurable_fst.max measurable_const).min measurable_const)
  · simp only [stickBreak, Fin.cons_succ]
    exact (measurable_const.sub ((measurable_fst.max measurable_const).min measurable_const)).mul
      ((measurable_pi_apply j).comp measurable_snd)

/-- Recursive stick-breaking construction of the `Dirichlet(α)` probability measure on
`Fin (m + 1) → ℝ` (for positive parameters `α : Fin (m + 1) → ℝ`). -/
public noncomputable def dirichletMeasure :
    (m : ℕ) → (Fin (m + 1) → ℝ) → Measure (Fin (m + 1) → ℝ)
  | 0, _ => Measure.dirac (fun _ => 1)
  | m + 1, α =>
      Measure.map (fun x : ℝ × (Fin (m + 1) → ℝ) => stickBreak x.1 x.2)
        ((betaMeasure (α 0) (∑ j : Fin (m + 1), α j.succ)).prod
          (dirichletMeasure m (fun j => α j.succ)))

/-- `dirichletMeasure m α` is a probability measure whenever every `α_k > 0`. -/
public theorem isProbabilityMeasure_dirichletMeasure :
    ∀ (m : ℕ) (α : Fin (m + 1) → ℝ), (∀ k, 0 < α k) →
      IsProbabilityMeasure (dirichletMeasure m α)
  | 0, _, _ => Measure.dirac.isProbabilityMeasure
  | m + 1, α, hα => by
      have hsum : 0 < ∑ j : Fin (m + 1), α j.succ :=
        Finset.sum_pos (fun j _ => hα j.succ) Finset.univ_nonempty
      have : IsProbabilityMeasure (betaMeasure (α 0) (∑ j : Fin (m + 1), α j.succ)) :=
        isProbabilityMeasureBeta (hα 0) hsum
      have : IsProbabilityMeasure (dirichletMeasure m (fun j => α j.succ)) :=
        isProbabilityMeasure_dirichletMeasure m (fun j => α j.succ) (fun j => hα j.succ)
      unfold dirichletMeasure
      exact ⟨by rw [Measure.map_apply_of_aemeasurable (measurable_stickBreak m).aemeasurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `dirichletMeasure m α` is supported almost everywhere on the probability simplex `Δ_{m+1}`. -/
public theorem dirichletMeasure_ae_simplex :
    ∀ (m : ℕ) (α : Fin (m + 1) → ℝ), (∀ k, 0 < α k) →
      ∀ᵐ p ∂(dirichletMeasure m α), IsProbabilityWeights p
  | 0, _, _ => by
      unfold dirichletMeasure
      have hmeas1 : MeasurableSet {p : Fin 1 → ℝ | IsProbabilityWeights p} := by
        have h1 : {p : Fin 1 → ℝ | IsProbabilityWeights p} =
            (⋂ i : Fin 1, {p : Fin 1 → ℝ | 0 ≤ p i}) ∩ {p : Fin 1 → ℝ | ∑ i : Fin 1, p i = 1} := by
          ext p; simp [IsProbabilityWeights]
        rw [h1]
        exact (MeasurableSet.iInter fun i : Fin 1 =>
          measurableSet_le measurable_const (measurable_pi_apply (a := i))).inter
          (measurableSet_eq_fun
            (Finset.measurable_sum Finset.univ fun (i : Fin 1) _ => measurable_pi_apply (a := i))
            measurable_const)
      rw [ae_dirac_iff hmeas1]
      exact ⟨fun _ => zero_le_one, by simp⟩
  | m + 1, α, hα => by
      have hsum : 0 < ∑ j : Fin (m + 1), α j.succ :=
        Finset.sum_pos (fun j _ => hα j.succ) Finset.univ_nonempty
      have : IsProbabilityMeasure (betaMeasure (α 0) (∑ j : Fin (m + 1), α j.succ)) :=
        isProbabilityMeasureBeta (hα 0) hsum
      have : IsProbabilityMeasure (dirichletMeasure m (fun j => α j.succ)) :=
        isProbabilityMeasure_dirichletMeasure m (fun j => α j.succ) (fun j => hα j.succ)
      have hmeas_set : MeasurableSet {p : Fin (m + 2) → ℝ | IsProbabilityWeights p} := by
        have h1 : {p : Fin (m + 2) → ℝ | IsProbabilityWeights p} =
            (⋂ i : Fin (m + 2), {p | 0 ≤ p i}) ∩ {p | ∑ i : Fin (m + 2), p i = 1} := by
          ext p; simp [IsProbabilityWeights]
        rw [h1]
        exact (MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const (measurable_pi_apply i)).inter
          (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
            measurable_const)
      unfold dirichletMeasure
      rw [ae_map_iff (measurable_stickBreak m).aemeasurable hmeas_set]
      have ih := dirichletMeasure_ae_simplex m (fun j => α j.succ) (fun j => hα j.succ)
      have hprod : ∀ᵐ x ∂((betaMeasure (α 0) (∑ j : Fin (m + 1), α j.succ)).prod
          (dirichletMeasure m (fun j => α j.succ))), IsProbabilityWeights x.2 :=
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ih
      exact hprod.mono fun x hx => stickBreak_isProbabilityWeights x.1 hx

/-- **Exact Dirichlet Polynomial Moment Formula**:
For every positive parameter vector `α : Fin (m + 1) → ℝ` and multi-index `n : Fin (m + 1) → ℕ`,
`∫ p, (∏_k p_k^{n_k}) d(Dirichlet(α)) = (Γ(∑ α_k) / Γ(∑ (n_k + α_k))) · ∏_k (Γ(n_k + α_k) / Γ(α_k))`. -/
public theorem dirichletMeasure_moment :
    ∀ (m : ℕ) (α : Fin (m + 1) → ℝ), (∀ k, 0 < α k) →
      ∀ (n : Fin (m + 1) → ℕ),
        ∫ p, (∏ k : Fin (m + 1), (p k) ^ (n k)) ∂(dirichletMeasure m α) =
          (Real.Gamma (∑ k : Fin (m + 1), α k) /
            Real.Gamma (∑ k : Fin (m + 1), ((n k : ℝ) + α k))) *
          ∏ k : Fin (m + 1), (Real.Gamma ((n k : ℝ) + α k) / Real.Gamma (α k))
  | 0, α, hα, n => by
      have hmeas : Measurable (fun p : Fin 1 → ℝ => ∏ k : Fin 1, (p k) ^ (n k)) :=
        Finset.measurable_prod Finset.univ fun k _ => (measurable_pi_apply k).pow_const _
      unfold dirichletMeasure
      rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty,
        Finset.prod_empty, Finset.sum_empty, mul_one, add_zero, one_pow]
      have h1 : Real.Gamma (α 0) ≠ 0 := (Real.Gamma_pos_of_pos (hα 0)).ne'
      have h2 : Real.Gamma ((n 0 : ℝ) + α 0) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity [hα 0])).ne'
      field_simp [h1, h2]
  | m + 1, α, hα, n => by
      set A_tail : ℝ := ∑ j : Fin (m + 1), α j.succ
      set N_tail : ℕ := ∑ j : Fin (m + 1), n j.succ
      have hA_tail : 0 < A_tail :=
        Finset.sum_pos (fun j _ => hα j.succ) Finset.univ_nonempty
      have : IsProbabilityMeasure (betaMeasure (α 0) A_tail) :=
        isProbabilityMeasureBeta (hα 0) hA_tail
      have : IsProbabilityMeasure (dirichletMeasure m (fun j => α j.succ)) :=
        isProbabilityMeasure_dirichletMeasure m (fun j => α j.succ) (fun j => hα j.succ)
      have hf_meas : Measurable (fun p : Fin (m + 2) → ℝ => ∏ k : Fin (m + 2), (p k) ^ (n k)) :=
        Finset.measurable_prod Finset.univ fun k _ => (measurable_pi_apply k).pow_const _
      unfold dirichletMeasure
      rw [integral_map (measurable_stickBreak m).aemeasurable hf_meas.aestronglyMeasurable]
      have hsplit : ∀ x : ℝ × (Fin (m + 1) → ℝ),
          ∏ k : Fin (m + 2), (stickBreak x.1 x.2 k) ^ (n k) =
            ((min (max x.1 0) 1) ^ (n 0) * (1 - min (max x.1 0) 1) ^ N_tail) *
              (∏ j : Fin (m + 1), (x.2 j) ^ (n j.succ)) := by
        intro x
        rw [Fin.prod_univ_succ]
        simp only [stickBreak, Fin.cons_zero, Fin.cons_succ, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        dsimp only [N_tail]
        ring
      simp_rw [hsplit]
      rw [MeasureTheory.integral_prod_mul
        (f := fun u : ℝ => (min (max u 0) 1) ^ (n 0) * (1 - min (max u 0) 1) ^ N_tail)
        (g := fun q : Fin (m + 1) → ℝ => ∏ j : Fin (m + 1), (q j) ^ (n j.succ))]
      rw [betaMeasure_poly_moment (hα 0) hA_tail (n 0) N_tail,
          dirichletMeasure_moment m (fun j => α j.succ) (fun j => hα j.succ) (fun j => n j.succ)]
      have hsum_α : ∑ k : Fin (m + 2), α k = α 0 + A_tail := by
        rw [Fin.sum_univ_succ]
      have hsum_nα : ∑ k : Fin (m + 2), ((n k : ℝ) + α k) =
          ((n 0 : ℝ) + α 0) + ((N_tail : ℝ) + A_tail) := by
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin (m + 1), ((n j.succ : ℝ) + α j.succ) = (N_tail : ℝ) + A_tail := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact_mod_cast rfl
        rw [htail]
      have hsum_tail_eq : ∑ j : Fin (m + 1), ((n j.succ : ℝ) + α j.succ) =
          (N_tail : ℝ) + A_tail := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact_mod_cast rfl
      rw [hsum_α, hsum_nα, hsum_tail_eq]
      conv_rhs => rw [Fin.prod_univ_succ]
      change (beta ((n 0 : ℝ) + α 0) ((N_tail : ℝ) + A_tail) / beta (α 0) A_tail) *
        ((Real.Gamma A_tail / Real.Gamma ((N_tail : ℝ) + A_tail)) *
          ∏ j : Fin (m + 1), (Real.Gamma ((n j.succ : ℝ) + α j.succ) / Real.Gamma (α j.succ))) = _
      unfold beta
      have hg1 : Real.Gamma (α 0) ≠ 0 := (Real.Gamma_pos_of_pos (hα 0)).ne'
      have hg2 : Real.Gamma A_tail ≠ 0 := (Real.Gamma_pos_of_pos hA_tail).ne'
      have hg3 : Real.Gamma (α 0 + A_tail) ≠ 0 :=
        (Real.Gamma_pos_of_pos (add_pos (hα 0) hA_tail)).ne'
      have hg4 : Real.Gamma ((N_tail : ℝ) + A_tail) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity [hA_tail])).ne'
      have hg5 : Real.Gamma ((n 0 : ℝ) + α 0 + ((N_tail : ℝ) + A_tail)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity [hα 0, hA_tail])).ne'
      field_simp [hg1, hg2, hg3, hg4, hg5]

/-- **Eqs. (11)–(13) Exact Dirichlet Posterior Mean**:
Under the symmetric Dirichlet prior `Dirichlet(β, …, β)` (`β > 0`), for every click sequence
`D_N` of `N` tosses of a `(m + 1)`-sided die:
1. the marginal likelihood `Z(D_N) = ∫ L(D_N | p) dμ_β(p)` is strictly positive;
2. the likelihood-weighted mean estimator `vecMeanEstimator μ_β L D_N k` equals the
   add-`β` estimator `(n_k(D_N) + β) / (N + (m + 1) β)` identically. -/
public theorem dirichlet_posterior_mean_eq_addBeta {N m : ℕ} {β : ℝ} (hβ : 0 < β) :
    let μ := dirichletMeasure m (fun _ => β)
    (∀ D : ClickSeq N (m + 1), 0 < marginalLikelihood μ multinomLik D) ∧
    vecMeanEstimator μ multinomLik = addBetaEst N (m + 1) β := by
  intro μ
  have hpos : ∀ k : Fin (m + 1), 0 < (fun _ : Fin (m + 1) => β) k := fun _ => hβ
  have hZ_eq : ∀ D : ClickSeq N (m + 1),
      marginalLikelihood μ multinomLik D =
        (Real.Gamma (((m + 1 : ℕ) : ℝ) * β) / Real.Gamma ((N : ℝ) + ((m + 1 : ℕ) : ℝ) * β)) *
        ∏ k : Fin (m + 1), (Real.Gamma ((clickCount D k : ℝ) + β) / Real.Gamma β) := by
    intro D
    unfold marginalLikelihood
    have hrew : (fun p : Fin (m + 1) → ℝ => multinomLik D p) =
        fun p => ∏ k : Fin (m + 1), (p k) ^ (clickCount D k) := by
      ext p; exact multinomLik_eq_prod_pow D p
    rw [hrew, dirichletMeasure_moment m (fun _ => β) hpos (clickCount D)]
    have hsum1 : ∑ _k : Fin (m + 1), β = ((m + 1 : ℕ) : ℝ) * β := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ k : Fin (m + 1), ((clickCount D k : ℝ) + β) =
        (N : ℝ) + ((m + 1 : ℕ) : ℝ) * β := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      congr 1
      exact_mod_cast sum_clickCount D
    rw [hsum1, hsum2]
  have hZ_pos : ∀ D : ClickSeq N (m + 1), 0 < marginalLikelihood μ multinomLik D := by
    intro D
    rw [hZ_eq D]
    have h1 : 0 < ((m + 1 : ℕ) : ℝ) * β := by positivity
    have h2 : 0 < (N : ℝ) + ((m + 1 : ℕ) : ℝ) * β := by positivity
    exact mul_pos
      (div_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
      (Finset.prod_pos fun k _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos hβ))
  refine ⟨hZ_pos, ?_⟩
  funext D k₀
  unfold vecMeanEstimator addBetaEst
  let n' : Fin (m + 1) → ℕ := fun k => if k = k₀ then clickCount D k + 1 else clickCount D k
  have hnum_rew : (fun p : Fin (m + 1) → ℝ => multinomLik D p * p k₀) =
      fun p => ∏ k : Fin (m + 1), (p k) ^ (n' k) := by
    ext p
    rw [multinomLik_eq_prod_pow D p,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun k => (p k) ^ (n' k)) (Finset.mem_univ k₀)]
    have herase : ∏ k ∈ Finset.univ.erase k₀, (p k) ^ (n' k) =
        ∏ k ∈ Finset.univ.erase k₀, (p k) ^ (clickCount D k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      dsimp only [n']
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [herase]
    dsimp only [n']
    rw [ite_eq_left rfl, pow_succ]
    ring
  rw [hnum_rew, dirichletMeasure_moment m (fun _ => β) hpos n', hZ_eq D]
  have hsum1 : ∑ _k : Fin (m + 1), β = ((m + 1 : ℕ) : ℝ) * β := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ k : Fin (m + 1), ((n' k : ℝ) + β) =
      ((N : ℝ) + ((m + 1 : ℕ) : ℝ) * β) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsn' : ∑ k : Fin (m + 1), (n' k : ℝ) = (N : ℝ) + 1 := by
      have hnat : ∑ k : Fin (m + 1), n' k = N + 1 := by
        rw [← Finset.add_sum_erase Finset.univ n' (Finset.mem_univ k₀)]
        have herase : ∑ k ∈ Finset.univ.erase k₀, n' k =
            ∑ k ∈ Finset.univ.erase k₀, clickCount D k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          dsimp only [n']; rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
        rw [herase]
        dsimp only [n']
        rw [ite_eq_left rfl]
        have htot := sum_clickCount D
        rw [← Finset.add_sum_erase Finset.univ (clickCount D) (Finset.mem_univ k₀)] at htot
        omega
      exact_mod_cast hnat
    rw [hsn']
    ring
  rw [hsum1, hsum2]
  have hprod_ratio :
      ∏ k : Fin (m + 1), (Real.Gamma ((n' k : ℝ) + β) / Real.Gamma β) =
        ((clickCount D k₀ : ℝ) + β) *
          ∏ k : Fin (m + 1), (Real.Gamma ((clickCount D k : ℝ) + β) / Real.Gamma β) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun k => Real.Gamma ((clickCount D k : ℝ) + β) / Real.Gamma β) (Finset.mem_univ k₀)]
    have herase : ∏ k ∈ Finset.univ.erase k₀, (Real.Gamma ((n' k : ℝ) + β) / Real.Gamma β) =
        ∏ k ∈ Finset.univ.erase k₀, (Real.Gamma ((clickCount D k : ℝ) + β) / Real.Gamma β) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      dsimp only [n']; rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [herase]
    dsimp only [n']
    rw [ite_eq_left rfl, Nat.cast_add, Nat.cast_one, add_right_comm,
        Real.Gamma_add_one (by positivity)]
    ring
  rw [hprod_ratio, Real.Gamma_add_one (by positivity)]
  have hg1 : Real.Gamma (((m + 1 : ℕ) : ℝ) * β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma ((N : ℝ) + ((m + 1 : ℕ) : ℝ) * β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hden : (N : ℝ) + ((m + 1 : ℕ) : ℝ) * β ≠ 0 := by positivity
  have hprod_ne : ∏ k : Fin (m + 1), (Real.Gamma ((clickCount D k : ℝ) + β) / Real.Gamma β) ≠ 0 :=
    (Finset.prod_pos fun k _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos hβ)).ne'
  field_simp [hg1, hg2, hden, hprod_ne]

/-- Minimax weights `a_N = 1 / (√N (1 + 1/√N)) = 1 / (√N + 1)` and
`b_N = 1 / (1 + 1/√N) = √N / (√N + 1)` (Eq. 23). -/
public noncomputable def aN (N : ℕ) : ℝ :=
  1 / (Real.sqrt (N : ℝ) * (1 + 1 / Real.sqrt (N : ℝ)))

public noncomputable def bN (N : ℕ) : ℝ :=
  1 / (1 + 1 / Real.sqrt (N : ℝ))

/-- Closed-form simplifications and normalization `a_N + b_N = 1` (Eq. 23). -/
public theorem aN_bN_properties {N : ℕ} (hN : 0 < N) :
    aN N = 1 / (Real.sqrt (N : ℝ) + 1) ∧
    bN N = Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) + 1) ∧
    aN N + bN N = 1 ∧
    0 < aN N ∧ 0 < bN N ∧ bN N < 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hs1 : 0 < Real.sqrt (N : ℝ) + 1 := by linarith
  have ha : aN N = 1 / (Real.sqrt (N : ℝ) + 1) := by
    unfold aN
    field_simp [hs.ne', hs1.ne']
  have hb : bN N = Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) + 1) := by
    unfold bN
    field_simp [hs.ne', hs1.ne']
  refine ⟨ha, hb, ?_, ?_, ?_, ?_⟩
  · rw [ha, hb]; field_simp [hs1.ne']; ring
  · rw [ha]; positivity
  · rw [hb]; positivity
  · rw [hb, div_lt_one hs1]; linarith

/-- Classical `K`-sided die minimax estimator `(p̂_k)_MM = (1/K) a_N + ν_k b_N` (Eq. 23). -/
public noncomputable def minimaxDieEst (N K : ℕ) (D : ClickSeq N K) (k : Fin K) : ℝ :=
  (1 / (K : ℝ)) * aN N + relFreq D k * bN N

/-- Equivalence between Eq. (23) and Eq. (13) at `β = √N / K`. -/
public theorem minimaxDieEst_eq_addBeta {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    minimaxDieEst N K = addBetaEst N K (Real.sqrt (N : ℝ) / (K : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
  have ⟨ha, hb, _, _, _, _⟩ := aN_bN_properties hN
  funext D k
  unfold minimaxDieEst addBetaEst relFreq
  rw [ha, hb]
  have hs1 : Real.sqrt (N : ℝ) + 1 ≠ 0 := by positivity
  have hden : (N : ℝ) + (K : ℝ) * (Real.sqrt (N : ℝ) / (K : ℝ)) ≠ 0 := by positivity
  field_simp [hNr.ne', hKr.ne', hs.ne', hs1, hden]
  rw [← hsq, Real.sqrt_sq hs.le]; ring

/-- **Main Theorem of Section 2.6 (Unique Minimax Estimator for the `K`-Sided Classical Die)**:
For every `N ≥ 1` and `K ≥ 1`, over the full class of ALL point estimators
`p̂ : ClickSeq N K → Fin K → ℝ`:
1. `minimaxDieEst N K` has constant MSE risk `(1 - 1 / K) / (√N + 1)²` on the simplex `Δ_K`;
2. `minimaxDieEst N K` is the **unique minimax estimator** on `Δ_K`: for every estimator
   `p̂ ≠ minimaxDieEst N K`, `sup_{p ∈ Δ_K} R(p̂_MM, p) < sup_{p ∈ Δ_K} R(p̂, p)`. -/
public theorem classicalDie_unique_minimax {N m : ℕ} (hN : 0 < N) :
    let K := m + 1
    let S : Set (Fin K → ℝ) := {p | IsProbabilityWeights p}
    (∀ p ∈ S, vecRisk multinomLik (minimaxDieEst N K) p =
      (1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2) ∧
    (∀ (pHat : ClickSeq N K → Fin K → ℝ), pHat ≠ minimaxDieEst N K →
      sSup (vecRisk multinomLik (minimaxDieEst N K) '' S) <
        sSup (vecRisk multinomLik pHat '' S)) := by
  intro K S
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  set β : ℝ := Real.sqrt (N : ℝ) / (K : ℝ)
  have hβ : 0 < β := div_pos hs hKpos
  have heq_add : minimaxDieEst N K = addBetaEst N K β :=
    minimaxDieEst_eq_addBeta hN (Nat.succ_pos m)
  have hconst : ∀ p ∈ S, vecRisk multinomLik (minimaxDieEst N K) p =
      (1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2 := by
    intro p hp
    rw [heq_add, addBeta_risk_eq β (by positivity) hp.2]
    have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    dsimp only [β]
    rw [div_pow, hsqN]
    have hzero : (K : ℝ) ^ 2 * ((N : ℝ) / (K : ℝ) ^ 2) - (N : ℝ) = 0 := by
      field_simp [hKpos.ne']; ring
    rw [hzero, zero_mul, add_zero]
    field_simp [hKpos.ne', hs.ne']
    rw [← hsqN, Real.sqrt_sq hs.le]; ring
  refine ⟨hconst, fun pHat hne => ?_⟩
  let μ := dirichletMeasure m (fun _ => β)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_dirichletMeasure m (fun _ => β) (fun _ => hβ)
  have hsupp : ∀ᵐ p ∂μ, p ∈ S :=
    dirichletMeasure_ae_simplex m (fun _ => β) (fun _ => hβ)
  have hSne : S.Nonempty := ⟨fun _ => 1 / (K : ℝ), fun _ => by positivity, by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hKpos.ne']⟩
  have hlik_bd : ∀ (D : ClickSeq N K) (p : Fin K → ℝ), p ∈ S → |multinomLik D p| ≤ 1 := by
    intro D p hp
    have h0 : 0 ≤ multinomLik D p := Finset.prod_nonneg fun l _ => hp.1 (D l)
    have h1 : multinomLik D p ≤ 1 := by
      unfold multinomLik
      exact (Finset.prod_induction (fun l : Fin N => p (D l)) (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
          (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by rw [one_mul])⟩)
        ⟨zero_le_one, le_rfl⟩
        (fun l _ => ⟨hp.1 (D l), by
          have := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ (D l))
          linarith [hp.2]⟩)).2
    rw [abs_of_nonneg h0]
    exact h1
  have hp_bd : ∀ k p, p ∈ S → |p k| ≤ 1 := by
    intro k p hp
    have h1 := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ k)
    rw [abs_of_nonneg (hp.1 k)]
    linarith [hp.2]
  have hL_meas : ∀ D : ClickSeq N K, Measurable (multinomLik D) := fun D =>
    Finset.measurable_prod Finset.univ fun l _ => measurable_pi_apply (D l)
  have hL_int : ∀ D : ClickSeq N K, Integrable (multinomLik D) μ := fun D =>
    Integrable.of_bound (hL_meas D).aestronglyMeasurable 1
      (hsupp.mono fun p hp => by simpa [Real.norm_eq_abs] using hlik_bd D p hp)
  have hLp_int : ∀ D k, Integrable (fun p => multinomLik D p * p k) μ := fun D k =>
    Integrable.of_bound ((hL_meas D).mul (measurable_pi_apply k)).aestronglyMeasurable 1
      (hsupp.mono fun p hp => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hlik_bd D p hp) (hp_bd k p hp) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hLpsq_int : ∀ D k, Integrable (fun p => multinomLik D p * (p k) ^ 2) μ := fun D k =>
    Integrable.of_bound ((hL_meas D).mul ((measurable_pi_apply k).pow_const 2)).aestronglyMeasurable 1
      (hsupp.mono fun p hp => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have h2 : |p k| ^ 2 ≤ 1 := by nlinarith [hp_bd k p hp, abs_nonneg (p k)]
        exact (mul_le_mul (hlik_bd D p hp) h2 (by positivity) zero_le_one).trans (by rw [one_mul]))
  have ⟨hZ_pos, hmean_eq⟩ := dirichlet_posterior_mean_eq_addBeta (N := N) (m := m) hβ
  have hmean_MM : vecMeanEstimator μ multinomLik = minimaxDieEst N K := by
    rw [heq_add]; exact hmean_eq
  have huniq : ∀ q : ClickSeq N K → Fin K → ℝ, q ≠ minimaxDieEst N K →
      Integrable (vecRisk multinomLik q) μ →
      ∫ p, vecRisk multinomLik (minimaxDieEst N K) p ∂μ <
        ∫ p, vecRisk multinomLik q p ∂μ := by
    intro q hqne _
    have ⟨_, hle, hiff⟩ := fact1_vec_uniqueBayes μ multinomLik hL_int hLp_int hLpsq_int hZ_pos q
    rw [hmean_MM] at hle hiff
    exact lt_of_le_of_ne hle fun heq => hqne (hiff.mp heq.symm)
  have hpHat_int : Integrable (vecRisk multinomLik pHat) μ := by
    unfold vecRisk vecSqErr
    refine integrable_finsetSum Finset.univ fun D _ => ?_
    have hrew : (fun p => multinomLik D p * ∑ k : Fin K, (pHat D k - p k) ^ 2) =
        fun p => ∑ k : Fin K,
          ((pHat D k) ^ 2 * multinomLik D p - 2 * pHat D k * (multinomLik D p * p k) +
            multinomLik D p * (p k) ^ 2) := by
      ext p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun k _ =>
      (((hL_int D).const_mul _).sub ((hLp_int D k).const_mul _)).add (hLpsq_int D k)
  have hpHat_bdd : BddAbove (vecRisk multinomLik pHat '' S) := by
    refine ⟨∑ D : ClickSeq N K, ∑ k : Fin K, (|pHat D k| + 1) ^ 2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    unfold vecRisk vecSqErr
    refine Finset.sum_le_sum fun D _ => ?_
    have hLle : multinomLik D p ≤ 1 := by
      have h0 : 0 ≤ multinomLik D p := Finset.prod_nonneg fun l _ => hp.1 (D l)
      linarith [abs_of_nonneg h0, hlik_bd D p hp]
    have hsq_le : ∑ k : Fin K, (pHat D k - p k) ^ 2 ≤ ∑ k : Fin K, (|pHat D k| + 1) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |pHat D k - p k| ≤ |pHat D k| + 1 := by
        calc |pHat D k - p k| ≤ |pHat D k| + |p k| := abs_sub _ _
          _ ≤ |pHat D k| + 1 := by linarith [hp_bd k p hp]
      nlinarith [sq_abs (pHat D k - p k), abs_nonneg (pHat D k - p k), abs_nonneg (pHat D k)]
    have hsum_nn : 0 ≤ ∑ k : Fin K, (pHat D k - p k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Finset.prod_nonneg (s := Finset.univ) fun l _ => hp.1 (D l)]
  exact fact2_constantRisk_uniqueBayes_isUniqueMinimax S hSne Set.univ
    (vecRisk multinomLik) μ hsupp hconst (fun q _ hqne hqi => huniq q hqne hqi)
    (Set.mem_univ pHat) hne hpHat_int hpHat_bdd

/-- **Eq. (24) Full-Rank Lower Bound**: For any finite `N ≥ 1`, any `K ≥ 1`, any click data
`D_N`, and any unit vector `ψ : Fin K → ℂ` (`∑ |ψ_k|² = 1`),
`⟨ψ|ρ̂_MM|ψ⟩ = (1/K) a_N + b_N ∑ ν_k |ψ_k|² ≥ (1/K) a_N > 0`. -/
public theorem minimaxDieEst_fullRank_eq24 {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (D : ClickSeq N K) (ψ : Fin K → ℂ) (hψ : ∑ k : Fin K, Complex.normSq (ψ k) = 1) :
    ∑ k : Fin K, minimaxDieEst N K D k * Complex.normSq (ψ k) =
      (1 / (K : ℝ)) * aN N + bN N * ∑ k : Fin K, relFreq D k * Complex.normSq (ψ k) ∧
    (1 / (K : ℝ)) * aN N ≤ ∑ k : Fin K, minimaxDieEst N K D k * Complex.normSq (ψ k) ∧
    0 < (1 / (K : ℝ)) * aN N := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ⟨_, _, _, ha_pos, hb_pos, _⟩ := aN_bN_properties hN
  have hrf := relFreq_isProbabilityWeights hN D
  have hEq : ∑ k : Fin K, minimaxDieEst N K D k * Complex.normSq (ψ k) =
      (1 / (K : ℝ)) * aN N + bN N * ∑ k : Fin K, relFreq D k * Complex.normSq (ψ k) := by
    unfold minimaxDieEst
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hψ, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hEq, ?_, by positivity⟩
  rw [hEq]
  have hnn : 0 ≤ bN N * ∑ k : Fin K, relFreq D k * Complex.normSq (ψ k) :=
    mul_nonneg hb_pos.le (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hrf.1 k) (Complex.normSq_nonneg _))
  linarith

/-- **Eq. (25) Purity Formula, Strict Upper Bound, and Attainment**:
`tr(ρ̂_MM²) = 1/K + b_N² (∑ ν_k² - 1/K) ≤ 1 - (1 - 1/K)(1 - b_N²) < 1`,
with equality whenever all `N` clicks fall in a single detector. -/
public theorem minimaxDieEst_purity_eq25 {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (D : ClickSeq N K) :
    ∑ k : Fin K, (minimaxDieEst N K D k) ^ 2 =
      1 / (K : ℝ) + (bN N) ^ 2 * ((∑ k : Fin K, (relFreq D k) ^ 2) - 1 / (K : ℝ)) ∧
    ∑ k : Fin K, (minimaxDieEst N K D k) ^ 2 ≤
      1 - (1 - 1 / (K : ℝ)) * (1 - (bN N) ^ 2) ∧
    1 - (1 - 1 / (K : ℝ)) * (1 - (bN N) ^ 2) < 1 ∧
    ((∃ k₀ : Fin K, ∀ l : Fin N, D l = k₀) →
      ∑ k : Fin K, (minimaxDieEst N K D k) ^ 2 =
        1 - (1 - 1 / (K : ℝ)) * (1 - (bN N) ^ 2)) := by
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ⟨_, _, hab, ha_pos, hb_pos, hb_lt1⟩ := aN_bN_properties hN
  have hrf := relFreq_isProbabilityWeights hN D
  have hEq : ∑ k : Fin K, (minimaxDieEst N K D k) ^ 2 =
      1 / (K : ℝ) + (bN N) ^ 2 * ((∑ k : Fin K, (relFreq D k) ^ 2) - 1 / (K : ℝ)) := by
    unfold minimaxDieEst
    have hexp : ∀ k : Fin K, ((1 / (K : ℝ)) * aN N + relFreq D k * bN N) ^ 2 =
        ((1 / (K : ℝ)) * aN N) ^ 2 + 2 * (1 / (K : ℝ)) * aN N * bN N * relFreq D k +
          (bN N) ^ 2 * (relFreq D k) ^ 2 := fun k => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hrf.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ha1 : aN N = 1 - bN N := by linarith
    rw [ha1]
    field_simp [hKpos.ne']
    ring
  have hle1 : ∑ k : Fin K, (relFreq D k) ^ 2 ≤ 1 := sqSum_le_one_of_prob hrf
  refine ⟨hEq, ?_, ?_, ?_⟩
  · rw [hEq]
    nlinarith [sq_nonneg (bN N)]
  · have h1mK : 0 < 1 - 1 / (K : ℝ) := by
      have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hKr
      linarith
    have h1mb : 0 < 1 - (bN N) ^ 2 := by nlinarith
    nlinarith
  · rintro ⟨k₀, hall⟩
    have hrf_eq : ∀ k : Fin K, relFreq D k = if k = k₀ then 1 else 0 := by
      intro k
      unfold relFreq clickCount
      by_cases hk : k = k₀
      · subst hk
        have hfilt : (Finset.univ.filter fun l : Fin N => D l = k) = Finset.univ := by
          ext l; simp [hall l]
        rw [ite_eq_left rfl, hfilt, Finset.card_univ, Fintype.card_fin, div_self hNr.ne']
      · have hfilt : (Finset.univ.filter fun l : Fin N => D l = k) = ∅ := by
          ext l; simp [hall l, Ne.symm hk]
        rw [ite_eq_right hk, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    have hsq1 : ∑ k : Fin K, (relFreq D k) ^ 2 = 1 := by
      have h1 : ∀ k : Fin K, (relFreq D k) ^ 2 = if k = k₀ then 1 else 0 := fun k => by
        rw [hrf_eq k]; split_ifs <;> norm_num
      simp_rw [h1]
      simp
    rw [hEq, hsq1]
    ring

/-- **Finite-Sample & Asymptotic Comparison between Classical Minimax and ML (Secs. 2.2 & 2.6)**:
1. Exact ML MSE risk: `R(p̂_ML, p) = (1 - ∑ p_k²) / N`, with worst-case risk `(1 - 1/K) / N`
   attained at the uniform distribution;
2. Strict finite-sample minimax advantage for all `N ≥ 1, K ≥ 2`:
   `R_MM = (1 - 1/K) / (√N + 1)² < (1 - 1/K) / N = max_p R(p̂_ML, p)` (4× smaller at `N = 1`);
3. Pointwise `O(1 / √N)` convergence to ML: `|p̂_MM(D)_k - ν_k| ≤ 1 / (√N + 1)`;
4. Matching `Θ(1 / N)` asymptotic risk rate: `N * R_MM → 1 - 1 / K` as `N → ∞`. -/
public theorem minimaxDie_vs_ML_and_asymptotics {K : ℕ} (hK : 2 ≤ K) :
    let S : Set (Fin K → ℝ) := {p | IsProbabilityWeights p}
    (∀ {N : ℕ}, 0 < N → ∀ {p : Fin K → ℝ}, p ∈ S →
      vecRisk multinomLik (classicalMLE N K) p = (1 - ∑ k : Fin K, (p k) ^ 2) / (N : ℝ)) ∧
    (∀ {N : ℕ}, 0 < N →
      sSup (vecRisk multinomLik (classicalMLE N K) '' S) = (1 - 1 / (K : ℝ)) / (N : ℝ) ∧
      (1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2 <
        sSup (vecRisk multinomLik (classicalMLE N K) '' S)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (D : ClickSeq N K) (k : Fin K),
      |minimaxDieEst N K D k - relFreq D k| ≤ 1 / (Real.sqrt (N : ℝ) + 1)) ∧
    Tendsto (fun N : ℕ => (N : ℝ) * ((1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2))
      atTop (𝓝 (1 - 1 / (K : ℝ))) := by
  intro S
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have h1mK : 0 < 1 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hKr
    linarith
  have hML : ∀ {N : ℕ} (hN : 0 < N) {p : Fin K → ℝ}, p ∈ S →
      vecRisk multinomLik (classicalMLE N K) p = (1 - ∑ k : Fin K, (p k) ^ 2) / (N : ℝ) := by
    intro N hN p hp
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    unfold classicalMLE
    rw [addBeta_risk_eq 0 (by simpa using hNr.ne') hp.2]
    field_simp [hNr.ne']
    ring
  refine ⟨hML, ?_, ?_, ?_⟩
  · intro N hN
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsup : sSup (vecRisk multinomLik (classicalMLE N K) '' S) =
        (1 - 1 / (K : ℝ)) / (N : ℝ) := by
      let pU : Fin K → ℝ := fun _ => 1 / (K : ℝ)
      have hpU : pU ∈ S := ⟨fun _ => by positivity, by
        simp [pU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hKpos.ne']⟩
      have hsqU : ∑ k : Fin K, (pU k) ^ 2 = 1 / (K : ℝ) := by
        simp only [pU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']
      have hbdd : BddAbove (vecRisk multinomLik (classicalMLE N K) '' S) := by
        refine ⟨(1 - 1 / (K : ℝ)) / (N : ℝ), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        rw [hML hN hp]
        have hlb := sqSum_ge_inv_card (by omega : 0 < K) hp.2
        exact div_le_div_of_nonneg_right (by linarith) hNr.le
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, ⟨pU, hpU, rfl⟩⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        rw [hML hN hp]
        have hlb := sqSum_ge_inv_card (by omega : 0 < K) hp.2
        exact div_le_div_of_nonneg_right (by linarith) hNr.le
      · have hval : vecRisk multinomLik (classicalMLE N K) pU = (1 - 1 / (K : ℝ)) / (N : ℝ) := by
          rw [hML hN hpU, hsqU]
        rw [← hval]
        exact le_csSup hbdd ⟨pU, hpU, rfl⟩
    refine ⟨hsup, ?_⟩
    rw [hsup]
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hgt : (N : ℝ) < (Real.sqrt (N : ℝ) + 1) ^ 2 := by
      have : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
      nlinarith [hsq]
    exact div_lt_div_of_pos_left h1mK hNr hgt
  · intro N hN D k
    have ⟨ha, hb, hab, ha_pos, _, _⟩ := aN_bN_properties hN
    have hrf := relFreq_isProbabilityWeights hN D
    have hrf_le1 : relFreq D k ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hrf.1 j) (Finset.mem_univ k)
      linarith [hrf.2]
    have hdiff : minimaxDieEst N K D k - relFreq D k =
        aN N * (1 / (K : ℝ) - relFreq D k) := by
      unfold minimaxDieEst
      have : bN N = 1 - aN N := by linarith
      rw [this]; ring
    rw [hdiff, abs_mul, abs_of_pos ha_pos, ha]
    have h1 : |1 / (K : ℝ) - relFreq D k| ≤ 1 := by
      have hK1 : 1 / (K : ℝ) ≤ 1 := by
        rw [div_le_one hKpos]; linarith
      rw [abs_le]
      constructor <;> linarith [hrf.1 k, hrf_le1, div_pos one_pos hKpos]
    calc 1 / (Real.sqrt (N : ℝ) + 1) * |1 / (K : ℝ) - relFreq D k|
        ≤ 1 / (Real.sqrt (N : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (Real.sqrt (N : ℝ) + 1) := mul_one _
  · have hrew : (fun N : ℕ => (N : ℝ) * ((1 - 1 / (K : ℝ)) / (Real.sqrt (N : ℝ) + 1) ^ 2)) =ᶠ[atTop]
        fun N : ℕ => (1 - 1 / (K : ℝ)) * (1 / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
      have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
      have hs1 : Real.sqrt (N : ℝ) + 1 ≠ 0 := by positivity
      have h1s : 1 + 1 / Real.sqrt (N : ℝ) ≠ 0 := by positivity
      field_simp [hs.ne', hs1, h1s]
      nlinarith [hsq]
    rw [tendsto_congr' hrew]
    have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv0 : Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hden1 : Tendsto (fun N : ℕ => (1 + 1 / Real.sqrt (N : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hinv0).pow 2
    have hrat : Tendsto (fun N : ℕ => 1 / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2) atTop (𝓝 1) := by
      simpa [one_div] using hden1.inv₀ (by norm_num)
    simpa using tendsto_const_nhds.mul hrat

/-! ## Part 5: Quantum Adaptation and Restricted Qubit Minimax Family `Ŝ_{ε_N}`
(Sec. 3.3–3.4, Eqs. 32–39) -/

/-- Unprojected quantum estimator probabilities `p̂_{k,0} = (1 / d²) a_N + ν_k b_N` (Eq. 32). -/
public noncomputable def quantumUnprojProbs (N d : ℕ) (D : ClickSeq N (d * d))
    (k : Fin (d * d)) : ℝ :=
  minimaxDieEst N (d * d) D k

/-- **Eq. (34)**: Upper bound on `p̂_0² = ∑ p̂_{k,0}²` and proof that for every quantum
dimension `d ≥ 2` and every finite `N ≥ 1`, single-detector click data violates the
necessary quantum physicality constraint `p̂_0² ≤ 2 / (d(d + 1))` (Eq. 29). -/
public theorem quantumUnproj_bound_and_unphysical_eq34 {N d : ℕ} (hN : 0 < N) (hd : 2 ≤ d)
    (D : ClickSeq N (d * d)) :
    ∑ k : Fin (d * d), (quantumUnprojProbs N d D k) ^ 2 ≤
      (2 / ((d : ℝ) * ((d : ℝ) + 1))) *
        (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          ((((d : ℝ) + 1) ^ 2) / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 - 1)) ∧
    2 / ((d : ℝ) * ((d : ℝ) + 1)) <
      (2 / ((d : ℝ) * ((d : ℝ) + 1))) *
        (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          ((((d : ℝ) + 1) ^ 2) / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 - 1)) ∧
    (∃ D_unphys : ClickSeq N (d * d),
      2 / ((d : ℝ) * ((d : ℝ) + 1)) <
        ∑ k : Fin (d * d), (quantumUnprojProbs N d D_unphys k) ^ 2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hK2 : 2 ≤ d * d := by nlinarith
  have ⟨_, hle25, _, heq25⟩ := minimaxDieEst_purity_eq25 hN hK2 D
  have hident :
      1 - (1 - 1 / ((d * d : ℕ) : ℝ)) * (1 - (bN N) ^ 2) =
      (2 / ((d : ℝ) * ((d : ℝ) + 1))) *
        (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          ((((d : ℝ) + 1) ^ 2) / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 - 1)) := by
    unfold bN
    push_cast
    have h1s : 1 + 1 / Real.sqrt (N : ℝ) ≠ 0 := by positivity
    field_simp [hd_pos.ne', hdp1_pos.ne', h1s]
    ring
  have hgt : 2 / ((d : ℝ) * ((d : ℝ) + 1)) <
      (2 / ((d : ℝ) * ((d : ℝ) + 1))) *
        (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          ((((d : ℝ) + 1) ^ 2) / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 - 1)) := by
    have h1s_le2 : 1 + 1 / Real.sqrt (N : ℝ) ≤ 2 := by
      have h1le : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
      have : 1 / Real.sqrt (N : ℝ) ≤ 1 := by rw [div_le_one hs]; exact h1le
      linarith
    have hratio_gt1 : 1 < ((d : ℝ) + 1) ^ 2 / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 := by
      rw [one_lt_div (by positivity)]
      have hpos_r : 0 < 1 + 1 / Real.sqrt (N : ℝ) := by positivity
      have hlt_b : 1 + 1 / Real.sqrt (N : ℝ) < (d : ℝ) + 1 := by linarith
      nlinarith
    have hfactor : 0 < (((d : ℝ) - 1) / (2 * (d : ℝ))) *
        ((((d : ℝ) + 1) ^ 2) / (1 + 1 / Real.sqrt (N : ℝ)) ^ 2 - 1) :=
      mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
    have hpre : 0 < 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by positivity
    nlinarith
  refine ⟨by rw [← hident]; exact hle25, hgt, ?_⟩
  let k0 : Fin (d * d) := ⟨0, by nlinarith⟩
  let D0 : ClickSeq N (d * d) := fun _ => k0
  refine ⟨D0, ?_⟩
  have hD0 := (minimaxDieEst_purity_eq25 hN hK2 D0).2.2.2 ⟨k0, fun _ => rfl⟩
  unfold quantumUnprojProbs
  rw [hD0, hident]
  exact hgt

/-- **Eq. (35)**: Admixing the maximally mixed state `I / d` into `ρ̂_0 = ∑ p_{k,0} Λ_k`:
`p̂_k(λ) = (1 - λ) p_{k,0} + λ / d²` and `ρ̂(λ) = (1 - λ) ρ̂_0 + (λ / d) I`. -/
public noncomputable def admixProbs {d : ℕ} (p₀ : Fin (d * d) → ℝ) (lam : ℝ)
    (k : Fin (d * d)) : ℝ :=
  (1 - lam) * p₀ k + lam / ((d * d : ℕ) : ℝ)

public theorem admixState_eq_eq35 {d : ℕ} {eff : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ}
    (hS : IsSICPOMS (1 / (d : ℝ)) (1 / ((d : ℝ) + 1)) eff)
    {p₀ : Fin (d * d) → ℝ} (hp₀ : ∑ k, p₀ k = 1) (lam : ℝ) :
    (∑ k : Fin (d * d), admixProbs p₀ lam k = 1) ∧
    sicState (1 / (d : ℝ)) eff (admixProbs p₀ lam) =
      (((1 - lam : ℝ) : ℂ)) • sicState (1 / (d : ℝ)) eff p₀ +
        (((lam / (d : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hS.hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdd_ne : ((d * d : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
  have hsum1 : ∑ k : Fin (d * d), admixProbs p₀ lam k = 1 := by
    unfold admixProbs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp₀,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdd_ne]
    ring
  refine ⟨hsum1, ?_⟩
  have hdual := (quantum_sic_dual_and_bound_eq29 hS).1
  have hsum_dual : ∑ k : Fin (d * d), sicDualOp (1 / (d : ℝ)) eff k =
      ((d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp_rw [hdual, Finset.sum_sub_distrib, ← Finset.smul_sum, hS.hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i j
    change (((d : ℝ) * ((d : ℝ) + 1) : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j -
      ((d * d : ℕ) • (1 : Matrix (Fin d) (Fin d) ℂ) i j) = ((d : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, nsmul_eq_mul, mul_one]
      push_cast; ring
    · simp only [Matrix.one_apply_ne hij, mul_zero, smul_zero, sub_self]
  unfold sicState admixProbs
  have hsplit : ∀ k : Fin (d * d),
      (((1 - lam) * p₀ k + lam / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) • sicDualOp (1 / (d : ℝ)) eff k =
      ((1 - lam : ℝ) : ℂ) • ((p₀ k : ℂ) • sicDualOp (1 / (d : ℝ)) eff k) +
      ((lam / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) • sicDualOp (1 / (d : ℝ)) eff k := by
    intro k
    rw [Complex.ofReal_add, add_smul, Complex.ofReal_mul, mul_smul]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_dual, smul_smul]
  congr 2
  have hreal : (lam / ((d * d : ℕ) : ℝ)) * (d : ℝ) = lam / (d : ℝ) := by
    push_cast; field_simp [hd_pos.ne']
  exact_mod_cast hreal

/-- **Eq. (37)**: Single-qubit physicality threshold `(Σ ν²)_phy = 1/4 + 1 / (12 b_N²)`. -/
public noncomputable def sigmaNuSqPhy (N : ℕ) : ℝ :=
  1 / 4 + 1 / (12 * (bN N) ^ 2)

/-- Threshold characterization for the unprojected qubit estimator (Eq. 37):
`ρ̂_0` is physical iff `∑ ν_k² ≤ (Σ ν²)_phy`. -/
public theorem qubit_unproj_physical_iff_eq37 {N : ℕ} (hN : 0 < N) (D : ClickSeq N 4) :
    IsDensityMatrix (sicState (1 / 2 : ℝ) tetraEffect (quantumUnprojProbs N 2 D)) ↔
      ∑ k : Fin 4, (relFreq D k) ^ 2 ≤ sigmaNuSqPhy N := by
  have ⟨_, _, hab, _, hb_pos, _⟩ := aN_bN_properties hN
  have hrf := relFreq_isProbabilityWeights hN D
  have hp_sum : ∑ k : Fin 4, quantumUnprojProbs N 2 D k = 1 := by
    unfold quantumUnprojProbs minimaxDieEst
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, hrf.2]
    push_cast; linarith
  rw [(tetra_physical_iff_eq30 hp_sum).1]
  have hpur := (minimaxDieEst_purity_eq25 hN (by decide : 2 ≤ 4) D).1
  unfold quantumUnprojProbs sigmaNuSqPhy
  have h4 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
  have hpur' : ∑ k : Fin 4, (minimaxDieEst N 4 D k) ^ 2 =
      1 / 4 + (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4) := by
    simpa [h4] using hpur
  rw [hpur']
  have hb2 : 0 < (bN N) ^ 2 := sq_pos_of_pos hb_pos
  have h12b2 : 0 < 12 * (bN N) ^ 2 := by positivity
  constructor
  · intro h
    have hmul : 12 * (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4) ≤ 1 := by linarith
    have hdiv : (∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4 ≤ 1 / (12 * (bN N) ^ 2) :=
      (le_div_iff₀ h12b2).mpr (by linarith)
    linarith
  · intro h
    have hdiv : (∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4 ≤ 1 / (12 * (bN N) ^ 2) := by linarith
    have hmul := (le_div_iff₀ h12b2).mp hdiv
    linarith

/-- **Eqs. (36) & (38)**: Continuous admixing weight `λ(N, ε, D) ∈ [0, 1]` for the
restricted single-qubit estimator family `Ŝ_{ε}` (`ε ∈ [0, 1/4]`):
- `λ = 0` whenever `(b_N)² (∑ ν_k² - 1/4) ≤ (1 - 4ε) / 12` (equivalently `p̂_0² ≤ (1 - ε)/3`);
- otherwise `λ = 1 - √(((1 - 4ε) / 12) / (b_N² (∑ ν_k² - 1/4)))`, which solves Eq. (38)
  `(1 - λ)² b_N² (∑ ν_k² - 1/4) = (1 - 4ε) / 12` exactly.
Setting `ε = 0` recovers Eq. (36). -/
public noncomputable def qubitAdmixRate (N : ℕ) (ε : ℝ) (D : ClickSeq N 4) : ℝ :=
  let excess : ℝ := (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4)
  let cap : ℝ := (1 - 4 * ε) / 12
  if excess ≤ cap then 0 else 1 - Real.sqrt (cap / excess)

/-- Probability vector of the restricted single-qubit estimator `ρ̂_ε ∈ Ŝ_ε` (Eqs. 35, 36, 38). -/
public noncomputable def qubitAdmixProbs (N : ℕ) (ε : ℝ) (D : ClickSeq N 4) : Fin 4 → ℝ :=
  admixProbs (quantumUnprojProbs N 2 D) (qubitAdmixRate N ε D)

/-- Density-matrix estimator `ρ̂_ε(D) = ∑_k p̂_k(ε, D) Λ_k` (Eqs. 35–38). -/
public noncomputable def qubitAdmixState (N : ℕ) (ε : ℝ) (D : ClickSeq N 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  sicState (1 / 2 : ℝ) tetraEffect (qubitAdmixProbs N ε D)

/-- **Exact Saturation, Physicality, and Strict Full-Rank Eigenvalue Lower Bound for `Ŝ_ε`
(Sec. 3.3–3.4, Eqs. 35–38)**:
For every `N ≥ 1`, every `ε ∈ [0, 1/4]`, and every click sequence `D`:
1. `∑_k p̂_k(ε, D) = 1`;
2. `∑_k p̂_k(ε, D)² = min(p̂_0², (1 - ε)/3) ≤ (1 - ε)/3 ≤ 1/3`, satisfying Eq. (38) with
   exact equality whenever `p̂_0² > (1 - ε)/3`;
3. `ρ̂_ε(D)` is always a physical single-qubit density matrix;
4. whenever `0 < ε ≤ 1/4`, `ρ̂_ε(D)` is strictly full-rank (`PosDef`), with every unit
   vector `v ∈ ℂ²` satisfying `⟨v|ρ̂_ε(D)|v⟩ ≥ (1 - √(1 - 4ε)) / 2 > 0`. -/
public theorem qubitAdmixState_physical_and_fullRank_eq38 {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (D : ClickSeq N 4) :
    (∑ k : Fin 4, qubitAdmixProbs N ε D k = 1) ∧
    (∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 ≤ (1 - ε) / 3) ∧
    ((1 - ε) / 3 < ∑ k : Fin 4, (quantumUnprojProbs N 2 D k) ^ 2 →
      (1 - qubitAdmixRate N ε D) ^ 2 * (bN N) ^ 2 *
        ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4) = (1 - 4 * ε) / 12 ∧
      ∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 = (1 - ε) / 3) ∧
    IsDensityMatrix (qubitAdmixState N ε D) ∧
    (0 < ε → (qubitAdmixState N ε D).PosDef ∧
      ∀ v : Fin 2 → ℂ,
        ((1 - Real.sqrt (1 - 4 * ε)) / 2) * (Complex.normSq (v 0) + Complex.normSq (v 1)) ≤
          (star v ⬝ᵥ (qubitAdmixState N ε D *ᵥ v)).re) := by
  have ⟨_, _, hab, _, hb_pos, _⟩ := aN_bN_properties hN
  have hrf := relFreq_isProbabilityWeights hN D
  have hp0_sum : ∑ k : Fin 4, quantumUnprojProbs N 2 D k = 1 := by
    unfold quantumUnprojProbs minimaxDieEst
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, hrf.2]
    push_cast; linarith
  have hsum1 : ∑ k : Fin 4, qubitAdmixProbs N ε D k = 1 := by
    unfold qubitAdmixProbs admixProbs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp0_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  set lam : ℝ := qubitAdmixRate N ε D
  set excess : ℝ := (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4)
  set cap : ℝ := (1 - 4 * ε) / 12
  have hcap_nn : 0 ≤ cap := by dsimp only [cap]; linarith
  have hexcess_nn : 0 ≤ excess := by
    have hlb := sqSum_ge_inv_card (by decide : 0 < 4) hrf.2
    have : (0 : ℝ) ≤ (∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4 := by norm_num at hlb; linarith
    exact mul_nonneg (sq_nonneg _) this
  have hp0_sq : ∑ k : Fin 4, (quantumUnprojProbs N 2 D k) ^ 2 = 1 / 4 + excess := by
    have h25 := (minimaxDieEst_purity_eq25 hN (by decide : 2 ≤ 4) D).1
    unfold quantumUnprojProbs
    dsimp only [excess]
    simpa [show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num] using h25
  have hadmix_sq : ∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 =
      1 / 4 + (1 - lam) ^ 2 * excess := by
    unfold qubitAdmixProbs admixProbs
    change ∑ k : Fin 4, ((1 - lam) * quantumUnprojProbs N 2 D k + lam / ((2 * 2 : ℕ) : ℝ)) ^ 2 = _
    have hexp : ∀ k : Fin 4,
        ((1 - lam) * quantumUnprojProbs N 2 D k + lam / ((2 * 2 : ℕ) : ℝ)) ^ 2 =
        (1 - lam) ^ 2 * (quantumUnprojProbs N 2 D k) ^ 2 +
          2 * (1 - lam) * (lam / 4) * quantumUnprojProbs N 2 D k + (lam / 4) ^ 2 := by
      intro k; push_cast; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hp0_sq, hp0_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq_le : ∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 ≤ (1 - ε) / 3 := by
    rw [hadmix_sq]
    dsimp only [lam, qubitAdmixRate]
    split_ifs with hle
    · change excess ≤ (1 - 4 * ε) / 12 at hle; linarith
    · push Not at hle
      have hex_pos : 0 < excess := lt_of_le_of_lt hcap_nn hle
      have h1mlam : 1 - (1 - Real.sqrt (cap / excess)) = Real.sqrt (cap / excess) := by ring
      rw [h1mlam, Real.sq_sqrt (div_nonneg hcap_nn hex_pos.le),
          div_mul_cancel₀ cap hex_pos.ne']
      dsimp only [cap]; linarith
  have hsat : (1 - ε) / 3 < ∑ k : Fin 4, (quantumUnprojProbs N 2 D k) ^ 2 →
      (1 - lam) ^ 2 * (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4) =
        (1 - 4 * ε) / 12 ∧
      ∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 = (1 - ε) / 3 := by
    intro hgt
    have hnotle : ¬ excess ≤ cap := by
      dsimp only [cap]; linarith [hp0_sq]
    have hex_pos : 0 < excess := lt_of_le_of_lt hcap_nn (lt_of_not_ge hnotle)
    have hlam_eq : lam = 1 - Real.sqrt (cap / excess) := by
      dsimp only [lam, qubitAdmixRate]; rw [ite_eq_right hnotle]
    have hsq_eq : (1 - lam) ^ 2 * excess = cap := by
      rw [hlam_eq]
      have : 1 - (1 - Real.sqrt (cap / excess)) = Real.sqrt (cap / excess) := by ring
      rw [this, Real.sq_sqrt (div_nonneg hcap_nn hex_pos.le), div_mul_cancel₀ cap hex_pos.ne']
    refine ⟨by dsimp only [excess, cap] at hsq_eq; linarith, ?_⟩
    rw [hadmix_sq, hsq_eq]
    dsimp only [cap]; linarith
  have hphys : IsDensityMatrix (qubitAdmixState N ε D) := by
    unfold qubitAdmixState
    exact (tetra_physical_iff_eq30 hsum1).1.mpr (by linarith)
  refine ⟨hsum1, hsq_le, hsat, hphys, fun hε_pos => ?_⟩
  have hlt13 : ∑ k : Fin 4, (qubitAdmixProbs N ε D k) ^ 2 < 1 / 3 := by linarith
  refine ⟨(tetra_physical_iff_eq30 hsum1).2 hlt13, fun v => ?_⟩
  have ⟨hmat, hnorm⟩ := tetra_state_eq_bloch hsum1
  unfold qubitAdmixState
  rw [hmat]
  have hnorm_le : blochNormSq (tetraBlochVec (qubitAdmixProbs N ε D)) ≤ 1 - 4 * ε := by
    linarith [hnorm, hsq_le]
  have hsqrt_le : Real.sqrt (blochNormSq (tetraBlochVec (qubitAdmixProbs N ε D))) ≤
      Real.sqrt (1 - 4 * ε) := Real.sqrt_le_sqrt hnorm_le
  have hq := (qubitBloch_quad_lower_bound (tetraBlochVec (qubitAdmixProbs N ε D)) v).2
  have hv_nn : 0 ≤ Complex.normSq (v 0) + Complex.normSq (v 1) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hstep : ((1 - Real.sqrt (1 - 4 * ε)) / 2) * (Complex.normSq (v 0) + Complex.normSq (v 1)) ≤
      ((1 - Real.sqrt (blochNormSq (tetraBlochVec (qubitAdmixProbs N ε D)))) / 2) *
        (Complex.normSq (v 0) + Complex.normSq (v 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hv_nn
  exact hstep.trans hq

/-- **Eq. (39) Existence of a Restricted Minimax Parameter `ε_N^* ∈ [0, 1/4]`**:
For every sample size `N ≥ 1`, let `B = {s ∈ ℝ³ | ‖s‖² ≤ 1}` be the compact Bloch ball of
all physical single-qubit states and `R_qubit(ε, s) = 6 · vecRisk multinomLik (qubitAdmixProbs N ε) (tetraBornProb s)`
be the exact matrix MSE risk `∑_D L(D | ρ(s)) tr[(ρ̂_ε(D) - ρ(s))²]` (via Eq. 20).
Then the worst-case risk `M(ε) = sSup {R_qubit(ε, s) | s ∈ B}` is continuous on `[0, 1/4]`
and attains its global minimum at some restricted minimax parameter `ε_N^* ∈ [0, 1/4]`. -/
public theorem qubitAdmix_restricted_minimax_exists_eq39 {N : ℕ} (hN : 0 < N) :
    let B : Set (Fin 3 → ℝ) := {s | blochNormSq s ≤ 1}
    let Rq : ℝ → (Fin 3 → ℝ) → ℝ := fun ε s =>
      6 * vecRisk multinomLik (qubitAdmixProbs N ε) (tetraBornProb s)
    (∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ s ∈ B,
      Rq ε s = matrixRisk (fun D s' => multinomLik D (tetraBornProb s'))
        qubitBloch (qubitAdmixState N ε) s) ∧
    ∃ ε_opt ∈ Set.Icc (0 : ℝ) (1 / 4),
      ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4),
        sSup (Rq ε_opt '' B) ≤ sSup (Rq ε '' B) := by
  intro B Rq
  have hRq_eq : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ s ∈ B,
      Rq ε s = matrixRisk (fun D s' => multinomLik D (tetraBornProb s'))
        qubitBloch (qubitAdmixState N ε) s := by
    intro ε hε s _
    dsimp only [Rq]
    unfold vecRisk matrixRisk qubitAdmixState
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hp_sum := (qubitAdmixState_physical_and_fullRank_eq38 hN hε.1 hε.2 D).1
    have hs_sum := (tetraBornProb_properties s).1
    have hs_mat : sicState (1 / 2 : ℝ) tetraEffect (tetraBornProb s) = qubitBloch s := by
      rw [(tetra_state_eq_bloch hs_sum).1, (tetraBornProb_properties s).2.1]
    have h20 := sic_sqErr_eq tetraEffect_isSIC hp_sum hs_sum
    rw [hs_mat] at h20
    have h6 : ((((2 : ℕ) : ℝ) - 1 / 2) / ((1 / 2 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) - 1))) = 6 := by norm_num
    rw [h6] at h20
    rw [h20]; ring
  refine ⟨hRq_eq, ?_⟩
  -- Define a globally continuous version of `qubitAdmixRate` that agrees on `[0, 1/4]`
  let rateCont : ℝ → ClickSeq N 4 → ℝ := fun ε D =>
    let excess : ℝ := (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4)
    if excess ≤ 0 then 0 else 1 - Real.sqrt (min 1 (max 0 (((1 - 4 * ε) / 12) / excess)))
  have hrate_eq : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ D : ClickSeq N 4,
      rateCont ε D = qubitAdmixRate N ε D := by
    intro ε hε D
    dsimp only [rateCont, qubitAdmixRate]
    set excess : ℝ := (bN N) ^ 2 * ((∑ k : Fin 4, (relFreq D k) ^ 2) - 1 / 4)
    have hcap_nn : 0 ≤ (1 - 4 * ε) / 12 := by linarith [hε.2]
    by_cases hex : excess ≤ 0
    · rw [ite_eq_left hex, ite_eq_left (le_trans hex hcap_nn)]
    · push Not at hex
      rw [ite_eq_right (not_le.mpr hex)]
      have hdiv_nn : 0 ≤ ((1 - 4 * ε) / 12) / excess := div_nonneg hcap_nn hex.le
      rw [max_eq_right hdiv_nn]
      by_cases hle : excess ≤ (1 - 4 * ε) / 12
      · rw [ite_eq_left hle]
        have hge1 : 1 ≤ ((1 - 4 * ε) / 12) / excess := (one_le_div hex).mpr hle
        rw [min_eq_left hge1, Real.sqrt_one, sub_self]
      · rw [ite_eq_right hle]
        push Not at hle
        have hlt1 : ((1 - 4 * ε) / 12) / excess ≤ 1 := (div_le_one hex).mpr hle.le
        rw [min_eq_right hlt1]
  have hrate_cont : ∀ D : ClickSeq N 4, Continuous (fun ε : ℝ => rateCont ε D) := by
    intro D
    dsimp only [rateCont]
    split_ifs
    · exact continuous_const
    · fun_prop
  let RqCont : ℝ → (Fin 3 → ℝ) → ℝ := fun ε s =>
    6 * vecRisk multinomLik (fun D => admixProbs (quantumUnprojProbs N 2 D) (rateCont ε D))
      (tetraBornProb s)
  have hRqCont_eq : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ s : Fin 3 → ℝ, RqCont ε s = Rq ε s := by
    intro ε hε s
    dsimp only [RqCont, Rq]
    congr 1
    unfold vecRisk vecSqErr qubitAdmixProbs
    refine Finset.sum_congr rfl fun D _ => ?_
    dsimp only
    rw [hrate_eq ε hε D]
  have hRqCont_cont : Continuous (Function.uncurry RqCont) := by
    unfold Function.uncurry
    dsimp only [RqCont]
    unfold vecRisk vecSqErr admixProbs multinomLik tetraBornProb
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun D _ => ?_)
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd Finset.univ fun l _ => ?_
      refine (continuous_const.add (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul ((continuous_apply i).comp continuous_snd))).div_const 4
    · refine continuous_finsetSum Finset.univ fun k _ => ?_
      have h1 : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
          (1 - rateCont p.1 D) * quantumUnprojProbs N 2 D k +
            rateCont p.1 D / ((2 * 2 : ℕ) : ℝ)) :=
        ((continuous_const.sub ((hrate_cont D).comp continuous_fst)).mul continuous_const).add
          (((hrate_cont D).comp continuous_fst).div_const _)
      have h2 : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
          (1 + ∑ i : Fin 3, tetraVec k i * p.2 i) / 4) :=
        (continuous_const.add (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp continuous_snd))).div_const 4
      exact (h1.sub h2).pow 2
  have hB_compact : IsCompact B := by
    have hclosed : IsClosed B := by
      have hcont : Continuous blochNormSq := by
        unfold blochNormSq
        fun_prop
      exact isClosed_le hcont continuous_const
    have hsub : B ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have hi : (s i) ^ 2 ≤ 1 := by
        have hs' : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 ≤ 1 := hs
        match i with
        | 0 => nlinarith [hs', sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
        | 1 => nlinarith [hs', sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
        | 2 => nlinarith [hs', sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
      nlinarith [sq_abs (s i), abs_nonneg (s i)]
    exact (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset hclosed hsub
  have hSup_cont : Continuous (fun ε : ℝ => sSup (RqCont ε '' B)) :=
    hB_compact.continuous_sSup hRqCont_cont
  have hIcc_ne : (Set.Icc (0 : ℝ) (1 / 4)).Nonempty := ⟨0, le_rfl, by norm_num⟩
  rcases isCompact_Icc.exists_isMinOn hIcc_ne hSup_cont.continuousOn with ⟨ε_opt, hε_opt, hmin⟩
  refine ⟨ε_opt, hε_opt, fun ε hε => ?_⟩
  have heq1 : Rq ε_opt '' B = RqCont ε_opt '' B := by
    ext y; simp only [Set.mem_image]
    exact exists_congr fun s => and_congr_right fun _ => by rw [hRqCont_eq ε_opt hε_opt s]
  have heq2 : Rq ε '' B = RqCont ε '' B := by
    ext y; simp only [Set.mem_image]
    exact exists_congr fun s => and_congr_right fun _ => by rw [hRqCont_eq ε hε s]
  rw [heq1, heq2]
  exact hmin hε

end QatlibQuantumMeasurement.Papers.NgEnglert12
