module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Qatlib.Foundations.Information.States.MixedFidelity.TraceNormRankBound
public import QatlibQuantumMeasurement.Concepts.FiniteEvent
public import QatlibQuantumMeasurement.Papers.ParamQST24.InducedNormsAndRecovery

@[expose] public section

/-!
# Tomography of Parametrized Quantum States: Support Identification & Applications

Formalization of Sections VI–VII and Appendices B–E of
F. J. Schreiber, J. Eisert, and J. J. Meyer,
*Tomography of parametrized quantum states*, arXiv:2407.12916v1
(PRX Quantum 6, 020346 (2025), DOI `10.1103/prxquantum.6.020346`):

1. **Section 1 — Support Identification (`Sec. VI`, `Apps. B–C`, `Lemma 15`, `Thms. 14, 16, 17`,
   `Erratum e002`)**:
   - Orthonormal Pauli Hilbert–Schmidt identities (`Eqs. 86–89`, plus the explicit `2^{-n}`
     factor separating unit-operator-norm Pauli strings from Eq. 86's `√(4^n)`-scaled basis).
   - `Lemma 15` (`Eqs. 102–104`): Parseval / Hölder coefficient bound `|c_k(O)| ≤ B` and
     `|c_k^#(P)| ≤ 1 + κ`.
   - `Theorem 14` (`Eqs. 99–100`): Support-separation guarantee from Hilbert–Schmidt norm gap.
   - Measure-theoretic Hoeffding concentration via `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`,
     square-root perturbation `|√a - √b| ≤ √|a - b|` (`Eq. B6`), repaired `Theorem 16`
     (`L ≥ ((1 + κ)^4 / (2 ε^4)) log(2 D / δ)`), and **Confirmed Erratum `e002`** refuting
     both the un-squared `(1 + κ)^2` in `Eqs. (106)/(B4)` and the missing factor of `4` in
     `Eq. (B2)` via an explicit two-point Rademacher counterexample.
   - Flatness-constant bounds (`Eq. 116`) and `Theorem 17` (`Eqs. 118, C1–C7`).
2. **Section 2 — NMR Sub-Gaussian Fourier Sparsity (`Sec. VII`, `App. D`, `Lemmas 18–19`,
   `Eqs. 120, D1–D19`)**:
   - `Lemma 18` (`Eqs. D3–D8`): Singularity-free operator proof via `Matrix.traceNorm` and
     `traceNorm_sq_le_rank_hilbertSchmidt` that
     `‖Π ρ Π'‖₁ ≤ √(min(rank Π, rank Π') · ‖Π ρ Π‖₁ · ‖Π' ρ Π'‖₁)`.
   - Exact NMR Fourier expansion `Eq. (120)` and `Lemma 19` (`Eqs. D11–D19`): universal
     unimodal Gaussian-sum bound, exact `Eq. (D17)` tail bound
     `γ_{ℓ₁} ≤ 16 · 2^{n/2} τ π σ² exp(-(R - 1)² / (8 σ²))` for all `σ > 0, R ≥ 2`, and
     sufficient cutoff `Eq. (D18)`.
3. **Section 3 — Fermionic Chebyshev–Bessel Expansion (`Sec. VII`, `App. E`, `Lemmas 20–21`,
   `Erratum e003`, `Eqs. 143–151, E1–E15`)**:
   - Chebyshev orthonormality (`Eqs. E1–E6`) via Mathlib's `Polynomial.Chebyshev.Orthogonality`.
   - Integral Bessel function `besselJ` (`Eq. E11`), parity `J_k(-ω) = (-1)^k J_k(ω)` (`Eq. E13`),
     exact Chebyshev coefficients (`Eqs. E8–E12`), power-series and Poisson-integral identities,
     exact `Eq. (E15)` bound `|J_k(ω)| ≤ (|ω|/2)^k / k!`, Stirling lower bound `k! ≥ (k/e)^k`,
     and `Lemma 21` (`Eq. E14`).
   - Exact Jacobi–Anger / Chebyshev expansion `exp(-i ω t) = ∑_{k=0}^∞ (-i)^k ξ_k J_k(ω) T̃_k(t)`
     and **Confirmed Erratum `e003`** proving that the printed `Eq. (143)/(E7)` series drops
     `(-1)^k` and converges to `exp(+i ω t)` instead of `exp(-i ω t)` (witnessed at `k = 1, ω = 1`).
   - Fermionic geometric tail bound `Eqs. (149)–(150)`.
-/

namespace QatlibQuantumMeasurement.Papers.ParamQST24

open Matrix MeasureTheory ProbabilityTheory Polynomial Polynomial.Chebyshev Classical
open scoped Matrix ComplexOrder BigOperators NNReal

set_option autoImplicit false

/-! ## Section 1: Support Identification (Sec. VI & Appendices B–C) -/

section SupportIdentification

/-- Hilbert–Schmidt squared norm `‖A‖₂² = Tr(Aᴴ A).re = ∑_{i,j} ‖A_{ij}‖²`. -/
public noncomputable def hsNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Aᴴ * A).trace).re

/-- Hilbert–Schmidt norm `‖A‖₂ = √(Tr(Aᴴ A).re)`. -/
public noncomputable def hsNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

theorem hsNormSq_eq_sum_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq A = ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2 := by
  simp only [hsNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm]
  have hmul : star (A j i) * A j i = ((Complex.normSq (A j i) : ℝ) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj (A j i)
  rw [hmul, Complex.ofReal_re]

theorem hsNormSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Pauli Hilbert–Schmidt expectation identity (Sec. VI, Eqs. 86–89, p. 13)**:
1. For any Hilbert–Schmidt orthonormal basis `{E_l}_{l ∈ ι}` (`Tr(E_lᴴ E_m) = δ_{lm}`,
   `card ι = D > 0`), the rescaled basis `B_l = √D · E_l` satisfies `c_l := Tr(B_lᴴ α) = √D a_l`,
   `D⁻¹ ∑_l ‖c_l‖² = ‖α‖₂²`, and `D⁻¹ ∑_l ‖c_l‖^p = D^{p/2 - 1} ∑_l ‖a_l‖^p` (Eqs. 87–89).
2. For standard unit-operator-norm `n`-qubit Pauli strings `P_l` with `Tr(P_lᴴ P_m) = 2^n δ_{lm}`
   and `|ι| = 4^n`, uniform averaging yields `4^{-n} ∑_l ‖Tr(P_lᴴ α)‖² = 2^{-n} ‖α‖₂²`. -/
public theorem pauli_hilbert_schmidt_identity_eq89 {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι)
    (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (horth : ∀ l m : ι, ((E l)ᴴ * E m).trace = if l = m then 1 else 0)
    (a : ι → ℂ) :
    let D : ℝ := Fintype.card ι
    let α : Matrix (Fin d) (Fin d) ℂ := ∑ l : ι, a l • E l
    let B : ι → Matrix (Fin d) (Fin d) ℂ := fun l => ((Real.sqrt D : ℝ) : ℂ) • E l
    (∀ l : ι, ((B l)ᴴ * α).trace = ((Real.sqrt D : ℝ) : ℂ) * a l) ∧
    (hsNormSq α = ∑ l : ι, ‖a l‖ ^ 2) ∧
    (D⁻¹ * ∑ l : ι, ‖((B l)ᴴ * α).trace‖ ^ 2 = hsNormSq α) ∧
    (∀ n : ℕ, (Fintype.card ι : ℝ) = (4 : ℝ) ^ n →
      let P : ι → Matrix (Fin d) (Fin d) ℂ := fun l => (((Real.sqrt (2 ^ n : ℝ)) : ℝ) : ℂ) • E l
      ((4 : ℝ) ^ n)⁻¹ * ∑ l : ι, ‖((P l)ᴴ * α).trace‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ * hsNormSq α) := by
  intro D α B
  have hDpos : 0 < D := Nat.cast_pos.mpr hι
  have hcoeff : ∀ l : ι, ((E l)ᴴ * α).trace = a l := by
    intro l
    simp only [α, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, horth]
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hml; simp [Ne.symm hml]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hBcoeff : ∀ l : ι, ((B l)ᴴ * α).trace = ((Real.sqrt D : ℝ) : ℂ) * a l := by
    intro l
    simp only [B, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, hcoeff l]
  have hHS : hsNormSq α = ∑ l : ι, ‖a l‖ ^ 2 := by
    have hC : (αᴴ * α).trace = ((∑ l : ι, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
      simp only [α, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, horth]
      calc ∑ m : ι, a m * ∑ l : ι, star (a l) * (if l = m then (1 : ℂ) else 0)
          = ∑ m : ι, a m * star (a m) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              congr 1
              rw [Finset.sum_eq_single m]
              · simp
              · intro l _ hlm; simp [hlm]
              · intro hm; exact absurd (Finset.mem_univ m) hm
        _ = ((∑ l : ι, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
              simp only [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Complex.sq_norm]
              exact Complex.mul_conj (a l)
    rw [hsNormSq, hC, Complex.ofReal_re]
  have hEq89 : D⁻¹ * ∑ l : ι, ‖((B l)ᴴ * α).trace‖ ^ 2 = hsNormSq α := by
    simp_rw [hBcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hDpos.le, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hDpos.ne',
      one_mul, hHS]
  refine ⟨hBcoeff, hHS, hEq89, fun n _ => ?_⟩
  intro P
  have hPcoeff : ∀ l : ι, ((P l)ᴴ * α).trace = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * a l := by
    intro l
    simp only [P, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, hcoeff l]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp_rw [hPcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt h2n_pos.le, ← Finset.mul_sum, ← mul_assoc, hHS]
  have h42 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h42]
  field_simp [h2n_pos.ne']

/-- **Lemma 15 (Coefficient bound, Sec. VI, Eqs. 102–104, p. 14)**:
For any probability measure `μ`, finite `L²(μ)`-orthonormal basis `{φ_k}_{k ∈ Λ}`, and
parameterized signal `f(x) = ∑_k c_k φ_k(x)` bounded by `|f(x)| ≤ B` (`B ≥ 0`), Parseval's
identity gives `∑_k ‖c_k‖² ≤ B²`, hence `‖c_k‖ ≤ B`; when `B = 1` and `‖c_k^# - c_k‖ ≤ κ`,
`‖c_k^#‖ ≤ 1 + κ`. -/
public theorem holder_coeff_bound_lemma15 {Ω Λ : Type*}
    [MeasurableSpace Ω] [Fintype Λ] [DecidableEq Λ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Λ → Ω → ℂ)
    (hint : ∀ j k : Λ, Integrable (fun x => star (φ j x) * φ k x) μ)
    (horth : ∀ j k : Λ, ∫ x, star (φ j x) * φ k x ∂μ = if j = k then 1 else 0)
    (c : Λ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x : Ω, ‖∑ k : Λ, c k * φ k x‖ ≤ B) :
    (∑ k : Λ, ‖c k‖ ^ 2 ≤ B ^ 2) ∧
    (∀ k : Λ, ‖c k‖ ≤ B) ∧
    (∀ (cSharp : Λ → ℂ) (κ : ℝ), B = 1 → (∀ k, ‖cSharp k - c k‖ ≤ κ) →
      ∀ k : Λ, ‖cSharp k‖ ≤ 1 + κ) := by
  have hpt : ∀ x : Ω, ((‖∑ k : Λ, c k * φ k x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Λ, ∑ k : Λ, (star (c j) * c k) * (star (φ j x) * φ k x) := by
    intro x
    rw [Complex.sq_norm]
    have hsq : ((Complex.normSq (∑ k : Λ, c k * φ k x) : ℝ) : ℂ) =
        star (∑ j : Λ, c j * φ j x) * (∑ k : Λ, c k * φ k x) := by
      simpa [mul_comm] using (Complex.mul_conj (∑ k : Λ, c k * φ k x)).symm
    rw [hsq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul']; ring
  have hint_term : ∀ j k : Λ,
      Integrable (fun x => (star (c j) * c k) * (star (φ j x) * φ k x)) μ :=
    fun j k => (hint j k).const_mul _
  have hint_C : ∫ x, ((‖∑ k : Λ, c k * φ k x‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∑ k : Λ, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun k _ => hint_term j k))]
    calc ∑ j : Λ, ∫ x, ∑ k : Λ, (star (c j) * c k) * (star (φ j x) * φ k x) ∂μ
        = ∑ j : Λ, ∑ k : Λ, ∫ x, (star (c j) * c k) * (star (φ j x) * φ k x) ∂μ := by
            refine Finset.sum_congr rfl fun j _ =>
              integral_finsetSum Finset.univ (fun k _ => hint_term j k)
      _ = ∑ j : Λ, ∑ k : Λ, (star (c j) * c k) * (if j = k then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul, horth j k]
      _ = ∑ j : Λ, star (c j) * c j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ((∑ k : Λ, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.sq_norm]
            simpa [mul_comm] using Complex.mul_conj (c j)
  have hint_R : Integrable (fun x => ‖∑ k : Λ, c k * φ k x‖ ^ 2) μ := by
    have hint_C_int : Integrable (fun x => ((‖∑ k : Λ, c k * φ k x‖ ^ 2 : ℝ) : ℂ)) μ := by
      simp_rw [hpt]
      exact integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun k _ => hint_term j k
    exact hint_C_int.re.congr (ae_of_all _ fun x => Complex.ofReal_re _)
  have hparseval : ∑ k : Λ, ‖c k‖ ^ 2 = ∫ x, ‖∑ k : Λ, c k * φ k x‖ ^ 2 ∂μ := by
    have hof : ((∫ x, ‖∑ k : Λ, c k * φ k x‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((∑ k : Λ, ‖c k‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := μ)
        (f := fun x => ‖∑ k : Λ, c k * φ k x‖ ^ 2)).symm.trans hint_C
    exact (Complex.ofReal_injective hof).symm
  have hsum_le : ∑ k : Λ, ‖c k‖ ^ 2 ≤ B ^ 2 := by
    rw [hparseval]
    calc ∫ x, ‖∑ k : Λ, c k * φ k x‖ ^ 2 ∂μ
        ≤ ∫ _x : Ω, B ^ 2 ∂μ := by
          refine integral_mono hint_R (integrable_const (B ^ 2)) fun x => ?_
          have hx := hbound x
          nlinarith [norm_nonneg (∑ k : Λ, c k * φ k x)]
      _ = B ^ 2 := by simp
  have hsingle : ∀ k : Λ, ‖c k‖ ≤ B := by
    intro k
    have hk2 : ‖c k‖ ^ 2 ≤ B ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ k)).trans hsum_le
    exact le_of_sq_le_sq hk2 hB
  refine ⟨hsum_le, hsingle, fun cSharp κ hB1 hdiff k => ?_⟩
  have hck : ‖c k‖ ≤ 1 := hB1 ▸ hsingle k
  calc ‖cSharp k‖ = ‖(cSharp k - c k) + c k‖ := by ring_nf
    _ ≤ ‖cSharp k - c k‖ + ‖c k‖ := norm_add_le _ _
    _ ≤ κ + 1 := add_le_add (hdiff k) hck
    _ = 1 + κ := add_comm _ _

/-- **Theorem 14 (Support identification separation guarantee, Sec. VI, Eqs. 99–100, p. 14)**:
Let `w : ι → ℝ` be a finite probability distribution over observables (`w p ≥ 0, ∑ w p = 1`).
If `‖c_k^#(p) - c_k(p)‖ ≤ (D₁ / √s) σ(p) + D₂ η` for every `p, k`, and the exact `L²(w)`
norms `αNorm k = √(∑ w p ‖c_k(p)‖²)` satisfy the gap
`αNorm k - αNorm k' ≥ 2 ε + (2 D₁ / √s) √(∑ w p σ(p)²) + 2 D₂ η` for all `k ∈ S, k' ∉ S`,
then the recovered `L²(w)` norms `X k = √(∑ w p ‖c_k^#(p)‖²)` satisfy `X k - X k' ≥ 2 ε`. -/
public theorem support_separation_theorem14 {ι Λ : Type*} [Fintype ι] [Fintype Λ]
    (w : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (hwsum : ∑ p : ι, w p = 1)
    (c cSharp : Λ → ι → ℂ) (σ : ι → ℝ) (hσ : ∀ p, 0 ≤ σ p)
    {s : ℕ} {D₁ D₂ η ε : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hη : 0 ≤ η)
    (hrec : ∀ p k, ‖cSharp k p - c k p‖ ≤ (D₁ / Real.sqrt s) * σ p + D₂ * η)
    (S : Finset Λ)
    (hgap : ∀ k ∈ S, ∀ k' ∈ Sᶜ,
      Real.sqrt (∑ p : ι, w p * ‖c k p‖ ^ 2) - Real.sqrt (∑ p : ι, w p * ‖c k' p‖ ^ 2) ≥
        2 * ε + (2 * D₁ / Real.sqrt s) * Real.sqrt (∑ p : ι, w p * σ p ^ 2) + 2 * D₂ * η) :
    ∀ k ∈ S, ∀ k' ∈ Sᶜ,
      Real.sqrt (∑ p : ι, w p * ‖cSharp k p‖ ^ 2) -
        Real.sqrt (∑ p : ι, w p * ‖cSharp k' p‖ ^ 2) ≥ 2 * ε := by
  have htri : ∀ (f g : ι → ℝ), (∀ p, 0 ≤ f p) → (∀ p, 0 ≤ g p) →
      Real.sqrt (∑ p : ι, w p * (f p + g p) ^ 2) ≤
        Real.sqrt (∑ p : ι, w p * f p ^ 2) + Real.sqrt (∑ p : ι, w p * g p ^ 2) := by
    intro f g hf hg
    let u : ι → ℂ := fun p => ((Real.sqrt (w p) * f p : ℝ) : ℂ)
    let v : ι → ℂ := fun p => ((Real.sqrt (w p) * g p : ℝ) : ℂ)
    have hu : vecL2Norm u = Real.sqrt (∑ p : ι, w p * f p ^ 2) := by
      unfold vecL2Norm vecL2NormSq; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw p)]
    have hv : vecL2Norm v = Real.sqrt (∑ p : ι, w p * g p ^ 2) := by
      unfold vecL2Norm vecL2NormSq; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw p)]
    have huv : vecL2Norm (u + v) = Real.sqrt (∑ p : ι, w p * (f p + g p) ^ 2) := by
      unfold vecL2Norm vecL2NormSq; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have hadd : (u + v) p = ((Real.sqrt (w p) * (f p + g p) : ℝ) : ℂ) := by
        simp only [Pi.add_apply, u, v]; push_cast; ring
      rw [hadd, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw p)]
    rw [← hu, ← hv, ← huv]
    exact vecL2Norm_add_le u v
  have herr_bound : ∀ k : Λ,
      Real.sqrt (∑ p : ι, w p * ‖cSharp k p - c k p‖ ^ 2) ≤
        (D₁ / Real.sqrt s) * Real.sqrt (∑ p : ι, w p * σ p ^ 2) + D₂ * η := by
    intro k
    have h1 : ∑ p : ι, w p * ‖cSharp k p - c k p‖ ^ 2 ≤
        ∑ p : ι, w p * ((D₁ / Real.sqrt s) * σ p + D₂ * η) ^ 2 := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
      have hp := hrec p k
      nlinarith [norm_nonneg (cSharp k p - c k p),
        mul_nonneg (div_nonneg hD₁ (Real.sqrt_nonneg (s : ℝ))) (hσ p), mul_nonneg hD₂ hη]
    have h2 := (Real.sqrt_le_sqrt h1).trans
      (htri (fun p => (D₁ / Real.sqrt s) * σ p) (fun _ => D₂ * η)
        (fun p => mul_nonneg (div_nonneg hD₁ (Real.sqrt_nonneg _)) (hσ p))
        (fun _ => mul_nonneg hD₂ hη))
    have hterm1 : Real.sqrt (∑ p : ι, w p * ((D₁ / Real.sqrt s) * σ p) ^ 2) =
        (D₁ / Real.sqrt s) * Real.sqrt (∑ p : ι, w p * σ p ^ 2) := by
      have hfac : ∑ p : ι, w p * ((D₁ / Real.sqrt s) * σ p) ^ 2 =
          (D₁ / Real.sqrt s) ^ 2 * ∑ p : ι, w p * σ p ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hD₁ (Real.sqrt_nonneg _))]
    have hterm2 : Real.sqrt (∑ p : ι, w p * (D₂ * η) ^ 2) = D₂ * η := by
      rw [← Finset.sum_mul, hwsum, one_mul, Real.sqrt_sq (mul_nonneg hD₂ hη)]
    rwa [hterm1, hterm2] at h2
  have hpert : ∀ k : Λ,
      |Real.sqrt (∑ p : ι, w p * ‖cSharp k p‖ ^ 2) -
        Real.sqrt (∑ p : ι, w p * ‖c k p‖ ^ 2)| ≤
        (D₁ / Real.sqrt s) * Real.sqrt (∑ p : ι, w p * σ p ^ 2) + D₂ * η := by
    intro k
    have hup : Real.sqrt (∑ p : ι, w p * ‖cSharp k p‖ ^ 2) ≤
        Real.sqrt (∑ p : ι, w p * ‖c k p‖ ^ 2) +
        Real.sqrt (∑ p : ι, w p * ‖cSharp k p - c k p‖ ^ 2) := by
      have hle : ∑ p : ι, w p * ‖cSharp k p‖ ^ 2 ≤
          ∑ p : ι, w p * (‖c k p‖ + ‖cSharp k p - c k p‖) ^ 2 := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        have htr : ‖cSharp k p‖ ≤ ‖c k p‖ + ‖cSharp k p - c k p‖ := by
          calc ‖cSharp k p‖ = ‖c k p + (cSharp k p - c k p)‖ := by ring_nf
            _ ≤ ‖c k p‖ + ‖cSharp k p - c k p‖ := norm_add_le _ _
        nlinarith [norm_nonneg (cSharp k p), norm_nonneg (c k p), norm_nonneg (cSharp k p - c k p)]
      exact (Real.sqrt_le_sqrt hle).trans
        (htri (fun p => ‖c k p‖) (fun p => ‖cSharp k p - c k p‖)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    have hlo : Real.sqrt (∑ p : ι, w p * ‖c k p‖ ^ 2) ≤
        Real.sqrt (∑ p : ι, w p * ‖cSharp k p‖ ^ 2) +
        Real.sqrt (∑ p : ι, w p * ‖cSharp k p - c k p‖ ^ 2) := by
      have hle : ∑ p : ι, w p * ‖c k p‖ ^ 2 ≤
          ∑ p : ι, w p * (‖cSharp k p‖ + ‖cSharp k p - c k p‖) ^ 2 := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        have htr : ‖c k p‖ ≤ ‖cSharp k p‖ + ‖cSharp k p - c k p‖ := by
          calc ‖c k p‖ = ‖cSharp k p - (cSharp k p - c k p)‖ := by ring_nf
            _ ≤ ‖cSharp k p‖ + ‖cSharp k p - c k p‖ := norm_sub_le _ _
        nlinarith [norm_nonneg (cSharp k p), norm_nonneg (c k p), norm_nonneg (cSharp k p - c k p)]
      exact (Real.sqrt_le_sqrt hle).trans
        (htri (fun p => ‖cSharp k p‖) (fun p => ‖cSharp k p - c k p‖)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    have he := herr_bound k
    rw [abs_le]
    constructor <;> linarith
  intro k hk k' hk'
  have hg := hgap k hk k' hk'
  have hp1 := (abs_le.mp (hpert k)).1
  have hp2 := (abs_le.mp (hpert k')).2
  have h2d : 2 * D₁ / Real.sqrt s = 2 * (D₁ / Real.sqrt s) := by ring
  rw [h2d] at hg
  linarith

/-- Square-root perturbation inequality (Appendix B, Eq. B6, p. 27):
`|√a - √b| ≤ √|a - b|` for all `a, b ≥ 0`. -/
public theorem sqrt_abs_sub_le_eqB6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    rw [sq_abs]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      have hs : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
      have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 =
          a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      have h2 : a ≤ Real.sqrt a * Real.sqrt b := by
        calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
          _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      have hs : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
      have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 =
          a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      have h2 : b ≤ Real.sqrt a * Real.sqrt b := by
        calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
          _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
      linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Measure-theoretic two-sided Hoeffding inequality on `[a, b]`**:
For independent random variables `X_1, …, X_M` bounded a.s. in `[a, b]` (`a < b`),
`P(|(1/M) ∑ X_i - (1/M) ∑ E[X_i]| ≥ ε) ≤ 2 exp(-2 M ε² / (b - a)²)`. -/
public theorem hoeffding_two_sided_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {a b ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    (X : Fin M → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) :
    μ.real {ω | ε ≤ |(M : ℝ)⁻¹ * ∑ i : Fin M, X i ω - (M : ℝ)⁻¹ * ∑ i : Fin M, μ[X i]|} ≤
      2 * Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = (b - a) ^ 2 / 4 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
    ring
  have hsubG_pos : ∀ i : Fin M, HasSubgaussianMGF (fun ω => X i ω - μ[X i]) c μ :=
    fun i => hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
  have hsubG_neg : ∀ i : Fin M, HasSubgaussianMGF (fun ω => -(X i ω - μ[X i])) c μ :=
    fun i => (hsubG_pos i).neg
  have hind_pos : iIndepFun (fun i ω => X i ω - μ[X i]) μ := by
    simpa [Function.comp_def] using
      hind.comp (fun i (x : ℝ) => x - μ[X i]) (fun _ => measurable_id.sub measurable_const)
  have hind_neg : iIndepFun (fun i ω => -(X i ω - μ[X i])) μ := by
    simpa [Function.comp_def] using
      hind.comp (fun i (x : ℝ) => -(x - μ[X i])) (fun _ => (measurable_id.sub measurable_const).neg)
  have htail_pos : μ.real {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, (X i ω - μ[X i])} ≤
      Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos (s := Finset.univ)
      (fun i _ => hsubG_pos i) (mul_nonneg hMpos.le hε)
    have hexp : -((M : ℝ) * ε) ^ 2 / (2 * ∑ _i : Fin M, (c : ℝ)) =
        -2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hMpos.ne', hba]; ring
    rw [NNReal.coe_sum, hexp] at h1
    exact h1
  have htail_neg : μ.real {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, -(X i ω - μ[X i])} ≤
      Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg (s := Finset.univ)
      (fun i _ => hsubG_neg i) (mul_nonneg hMpos.le hε)
    have hexp : -((M : ℝ) * ε) ^ 2 / (2 * ∑ _i : Fin M, (c : ℝ)) =
        -2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hMpos.ne', hba]; ring
    rw [NNReal.coe_sum, hexp] at h1
    exact h1
  have hcover : {ω | ε ≤ |(M : ℝ)⁻¹ * ∑ i : Fin M, X i ω - (M : ℝ)⁻¹ * ∑ i : Fin M, μ[X i]|} ⊆
      {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, (X i ω - μ[X i])} ∪
      {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, -(X i ω - μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hdiff : (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω - (M : ℝ)⁻¹ * ∑ i : Fin M, μ[X i] =
        (M : ℝ)⁻¹ * ∑ i : Fin M, (X i ω - μ[X i]) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hMpos)] at hω
    have hmul : (M : ℝ) * ε ≤ |∑ i : Fin M, (X i ω - μ[X i])| := by
      have h := mul_le_mul_of_nonneg_left hω hMpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at h
    rcases le_abs.mp hmul with h1 | h2
    · exact Or.inl h1
    · right
      rwa [Finset.sum_neg_distrib]
  calc μ.real {ω | ε ≤ |(M : ℝ)⁻¹ * ∑ i : Fin M, X i ω - (M : ℝ)⁻¹ * ∑ i : Fin M, μ[X i]|}
      ≤ μ.real ({ω | (M : ℝ) * ε ≤ ∑ i : Fin M, (X i ω - μ[X i])} ∪
          {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, -(X i ω - μ[X i])}) :=
        measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ μ.real {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, (X i ω - μ[X i])} +
          μ.real {ω | (M : ℝ) * ε ≤ ∑ i : Fin M, -(X i ω - μ[X i])} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) := add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-2 * (M : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- **Repaired Theorem 16 (Support identification sample complexity, Sec. VI & App. B)**:
For `D` index coordinates `k : Fin D` and `L` independent samples `Y_{k,l} = |c_k^#(P_l)|² ∈ [0, (1 + κ)²]`
with empirical square-root mean `X̂_k = √(L⁻¹ ∑_l Y_{k,l})` and population mean `X_k = √(L⁻¹ ∑_l E[Y_{k,l}])`,
taking `L ≥ ((1 + κ)^4 / (2 ε^4)) log(2 D / δ)` guarantees `P(∃ k, |X̂_k - X_k| > ε) ≤ δ`. -/
public theorem support_identification_hoeffding_theorem16_repaired {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hδ : 0 < δ)
    (Y : Fin D → Fin L → Ω → ℝ)
    (hm : ∀ k l, Measurable (Y k l))
    (hind : ∀ k, iIndepFun (Y k) μ)
    (hb : ∀ k l, ∀ᵐ ω ∂μ, Y k l ω ∈ Set.Icc 0 ((1 + κ) ^ 2))
    (hL_bound : Real.log (2 * (D : ℝ) / δ) * ((1 + κ) ^ 4 / (2 * ε ^ 4)) ≤ (L : ℝ)) :
    μ.real {ω | ∃ k : Fin D,
      ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
        Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|} ≤ δ := by
  have h1κ : 0 < 1 + κ := by linarith
  have h1κ2 : 0 < (1 + κ) ^ 2 := sq_pos_of_pos h1κ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hper : ∀ k : Fin D,
      μ.real {ω | ε ^ 2 ≤ |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω -
          (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]|} ≤ δ / (D : ℝ) := by
    intro k
    have hhoef := hoeffding_two_sided_Icc μ hL h1κ2 (sq_nonneg ε) (Y k) (hm k) (hind k) (hb k)
    have hexp_le : 2 * Real.exp (-2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2) ≤ δ / (D : ℝ) := by
      have harg : -2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2 ≤ -Real.log (2 * (D : ℝ) / δ) := by
        have hpos_coeff : 0 < 2 * ε ^ 4 / (1 + κ) ^ 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hL_bound hpos_coeff.le
        have hleft : Real.log (2 * (D : ℝ) / δ) * ((1 + κ) ^ 4 / (2 * ε ^ 4)) *
            (2 * ε ^ 4 / (1 + κ) ^ 4) = Real.log (2 * (D : ℝ) / δ) := by
          field_simp [hε.ne', h1κ.ne']
        have hright : (L : ℝ) * (2 * ε ^ 4 / (1 + κ) ^ 4) =
            2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2 := by
          ring
        have hneg : -2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2 =
            -(2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2) := by ring
        linarith
      calc 2 * Real.exp (-2 * (L : ℝ) * (ε ^ 2) ^ 2 / ((1 + κ) ^ 2 - 0) ^ 2)
          ≤ 2 * Real.exp (-Real.log (2 * (D : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
        _ = 2 * (2 * (D : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) hDpos) hδ)]
        _ = δ / (D : ℝ) := by
            field_simp [hDpos.ne', hδ.ne']
    exact hhoef.trans hexp_le
  have hYnn : ∀ k : Fin D, ∀ᵐ ω ∂μ,
      0 ≤ (L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω ∧ 0 ≤ (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l] := by
    intro k
    have hmean_nn : 0 ≤ (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l] := by
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (Finset.sum_nonneg fun l _ => ?_)
      exact integral_nonneg_of_ae ((hb k l).mono fun ω hω => hω.1)
    have hall : ∀ᵐ ω ∂μ, ∀ l : Fin L, 0 ≤ Y k l ω := by
      rw [ae_all_iff]
      exact fun l => (hb k l).mono fun ω hω => hω.1
    exact hall.mono fun ω hω =>
      ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (Finset.sum_nonneg fun l _ => hω l), hmean_nn⟩
  have hbad_ae : ∀ k : Fin D,
      μ.real {ω | ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
          Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|} ≤ δ / (D : ℝ) := by
    intro k
    have hsub : {ω | ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
        Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|} ≤ᵐ[μ]
      {ω | ε ^ 2 ≤ |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω - (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]|} := by
      filter_upwards [hYnn k] with ω ⟨h1, h2⟩ hlt
      have hsq := sqrt_abs_sub_le_eqB6 h1 h2
      have hlt_rt : ε < Real.sqrt |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω -
          (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]| := lt_of_lt_of_le hlt hsq
      have hsq_le : ε ^ 2 ≤ (Real.sqrt |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω -
          (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]|) ^ 2 := by
        nlinarith [Real.sqrt_nonneg |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω -
          (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]|]
      rwa [Real.sq_sqrt (abs_nonneg _)] at hsq_le
    have hmono : μ.real {ω | ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
        Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|} ≤
      μ.real {ω | ε ^ 2 ≤ |(L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω - (L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l]|} := by
      unfold Measure.real
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    exact hmono.trans (hper k)
  have hunion := QatlibQuantumMeasurement.Concepts.FiniteEvent.measureReal_le_sum_of_cover μ
    {ω | ∃ k : Fin D, ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
      Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|}
    (fun k => {ω | ε < |Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, Y k l ω) -
      Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L, μ[Y k l])|})
    (fun ω hω => by simpa [Set.mem_iUnion] using hω)
    (fun _ => δ / (D : ℝ)) hbad_ae
  have hsum : ∑ _k : Fin D, δ / (D : ℝ) = δ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hDpos.ne']
  exact hunion.trans_eq hsum

/-- **Confirmed Erratum `e002` (Theorem 16, Algorithm 3, and Appendix B Eqs. 106, B2, B4, pp. 14 & 26)**:
1. In Theorem 16 / Eqs. (106) and (B4), the printed sample threshold
   `log(2D/δ) · (1 + κ)² / (2 ε⁴)` fails to square the range bound `(1 + κ)²` and is strictly
   smaller than the true Hoeffding threshold `log(2D/δ) · (1 + κ)^4 / (2 ε⁴)` for every `κ > 0`
   (by a factor of `(1 + κ)²`, e.g., 4× at `κ = 1`).
2. In Theorem B.1 Eq. (B2) for `|X_i| ≤ B` (interval `[-B, B]` of width `2B`), the printed
   threshold `log(2/δ) · B² / (2 ε²)` misses a factor of `4` compared to the true Hoeffding
   bound `log(2/δ) · 2 B² / ε²`. Concretely, for a single symmetric Rademacher variable
   `X₁ ∈ {-1, +1}` (`M = 1, B = 1, ε = 9/10, δ = 1/2`), `M = 1` satisfies printed Eq. (B2)
   (`log(2 / (1/2)) · 1² / (2 · (9/10)²) < 1`), yet `P(|X₁ - 0| ≤ 9/10) = 0 < 1/2 = 1 - δ`. -/
public theorem hoeffding_erratum_e002 :
    (∀ {D : ℕ} {κ ε δ : ℝ}, 1 ≤ D → 0 < κ → 0 < ε → 0 < δ → δ < 1 →
      Real.log (2 * (D : ℝ) / δ) * ((1 + κ) ^ 2 / (2 * ε ^ 4)) <
        Real.log (2 * (D : ℝ) / δ) * ((1 + κ) ^ 4 / (2 * ε ^ 4))) ∧
    (∀ {B ε δ : ℝ}, 0 < B → 0 < ε → 0 < δ → δ < 1 →
      4 * (Real.log (2 / δ) * (B ^ 2 / (2 * ε ^ 2))) =
        Real.log (2 / δ) * (2 * B ^ 2 / ε ^ 2)) ∧
    (Real.log (2 / (1 / 2 : ℝ)) * ((1 : ℝ) ^ 2 / (2 * (9 / 10 : ℝ) ^ 2)) < (1 : ℝ) ∧
      ((Finset.univ.filter fun b : Bool => |(if b then (1 : ℝ) else -1) - 0| ≤ 9 / 10).card : ℝ) / 2 <
        1 - 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D κ ε δ hD hκ hε hδ0 hδ1
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    have harg : 1 < 2 * (D : ℝ) / δ := by
      rw [one_lt_div hδ0]; linarith
    have hlog : 0 < Real.log (2 * (D : ℝ) / δ) := Real.log_pos harg
    refine mul_lt_mul_of_pos_left ?_ hlog
    rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * ε ^ 4)]
    have h1 : 1 < (1 + κ) ^ 2 := by nlinarith
    have h2 : 0 < (1 + κ) ^ 2 := by positivity
    nlinarith
  · intro B ε δ _ hε _ _
    field_simp [hε.ne']
    ring
  · constructor
    · have h4 : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
      rw [h4, Real.log_four_eq]
      linarith [Real.log_two_lt_d9]
    · have hcard : (Finset.univ.filter fun b : Bool =>
          |(if b then (1 : ℝ) else -1) - 0| ≤ 9 / 10) = ∅ := by
        ext b
        cases b <;> norm_num
      rw [hcard]
      norm_num

/-- Flatness constant `β(v) = ‖v‖₂ / (√d ‖v‖_∞)` (Sec. VI, Eq. 116, p. 16). -/
public noncomputable def flatnessConst {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  vecL2Norm v / (Real.sqrt d * sSup (Set.range fun l : Fin d => ‖v l‖))

/-- **Flatness constant bounds (Sec. VI, Eq. 116, p. 16)**:
For every nonzero vector `v : Fin d → ℂ` (`d > 0`), `1 / √d ≤ β(v) ≤ 1`, with `β(v) = 1`
for flat vectors (`∀ l, ‖v l‖ = c > 0`) and `β(v) = 1 / √d` for 1-sparse vectors. -/
public theorem flatness_bounds_eq116 {d : ℕ} (hd : 0 < d) {v : Fin d → ℂ} (hv : v ≠ 0) :
    let m : ℝ := sSup (Set.range fun l : Fin d => ‖v l‖)
    0 < m ∧
    (∀ l : Fin d, ‖v l‖ ≤ m) ∧
    1 / Real.sqrt d ≤ flatnessConst v ∧
    flatnessConst v ≤ 1 := by
  intro m
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hbdd : BddAbove (Set.range fun l : Fin d => ‖v l‖) := (Set.finite_range _).bddAbove
  have hle_m : ∀ l : Fin d, ‖v l‖ ≤ m := fun l => le_csSup hbdd ⟨l, rfl⟩
  have hm_pos : 0 < m := by
    obtain ⟨l0, hl0⟩ : ∃ l0 : Fin d, v l0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    exact lt_of_lt_of_le (norm_pos_iff.mpr hl0) (hle_m l0)
  have hm_le_l2 : m ≤ vecL2Norm v := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    refine csSup_le (Set.range_nonempty _) ?_
    rintro r ⟨l, rfl⟩
    rw [vecL2Norm]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ l))
  have hl2_le : vecL2Norm v ≤ Real.sqrt d * m := by
    rw [vecL2Norm, ← Real.sqrt_sq hm_pos.le, ← Real.sqrt_mul hdpos.le]
    refine Real.sqrt_le_sqrt ?_
    unfold vecL2NormSq
    calc ∑ l : Fin d, ‖v l‖ ^ 2 ≤ ∑ _l : Fin d, m ^ 2 :=
          Finset.sum_le_sum fun l _ => sq_le_sq' (by linarith [norm_nonneg (v l)]) (hle_m l)
      _ = (d : ℝ) * m ^ 2 := by simp
  refine ⟨hm_pos, hle_m, ?_, ?_⟩
  · unfold flatnessConst
    change 1 / Real.sqrt d ≤ vecL2Norm v / (Real.sqrt d * m)
    rw [div_le_div_iff₀ hsqrt_pos (mul_pos hsqrt_pos hm_pos)]
    nlinarith
  · unfold flatnessConst
    change vecL2Norm v / (Real.sqrt d * m) ≤ 1
    rw [div_le_one (mul_pos hsqrt_pos hm_pos)]
    exact hl2_le

/-- **Theorem 17 (Flatness-parameterized support identification, Sec. VI & App. C, Eqs. 118, C1–C7)**:
Under Assumption 1 (`c_k^#(B_l) = (c_k(B_l) + n_k(B_l)) χ_{k,l}` with `χ_{k,l} ∈ {0, 1}` and
`χ_{k,l} = 1` whenever `|c_k(B_l) + n_k(B_l)| > max_{k' ∈ S̄} |c_{k'}(B_l) + n_{k'}(B_l)|`),
if `β_c, β_n > 0` lower-bound the flatness constants on `S̄` and
`min_{k ∈ S} (‖α_k‖₂ - ‖γ_k‖₂) - (1 + 1/β_c) max_{k' ∈ S̄} ‖α_{k'}‖₂ - (1 + 1/β_n) max_{k' ∈ S̄} ‖γ_{k'}‖₂ ≥ 2 ε`,
then `min_{k ∈ S} X_k - max_{k' ∈ S̄} X_{k'} ≥ 2 ε`. -/
public theorem flatness_support_theorem17 {d : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (hd : 0 < d) (S : Finset Λ)
    (c n : Λ → Fin d → ℂ)
    (χ : Λ → Fin d → ℝ)
    (hχ01 : ∀ k l, 0 ≤ χ k l ∧ χ k l ≤ 1)
    (hAssump1 : ∀ k ∈ S, ∀ l : Fin d,
      (∀ k' ∈ Sᶜ, ‖c k' l + n k' l‖ < ‖c k l + n k l‖) → χ k l = 1)
    {βc βn Mc Mn ε : ℝ} (hβc : 0 < βc) (hβn : 0 < βn)
    (hMc : ∀ k' ∈ Sᶜ, Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l‖ ^ 2) ≤ Mc)
    (hMn : ∀ k' ∈ Sᶜ, Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k' l‖ ^ 2) ≤ Mn)
    (hflat_c : ∀ k' ∈ Sᶜ, ∀ l : Fin d,
      ‖c k' l‖ ≤ βc⁻¹ * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, ‖c k' j‖ ^ 2))
    (hflat_n : ∀ k' ∈ Sᶜ, ∀ l : Fin d,
      ‖n k' l‖ ≤ βn⁻¹ * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, ‖n k' j‖ ^ 2))
    (hgap : ∀ k ∈ S,
      (Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l‖ ^ 2) -
        Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k l‖ ^ 2)) -
      (1 + βc⁻¹) * Mc - (1 + βn⁻¹) * Mn ≥ 2 * ε) :
    ∀ k ∈ S, ∀ k' ∈ Sᶜ,
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l) -
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2 * χ k' l) ≥ 2 * ε := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hdpos.le
  have htri_avg : ∀ (u v : Fin d → ℂ),
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖u l + v l‖ ^ 2) ≤
        Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖u l‖ ^ 2) +
        Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖v l‖ ^ 2) := by
    intro u v
    have h1 := vecL2Norm_add_le u v
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (d : ℝ)⁻¹)
    rw [mul_add] at hmul
    simpa only [vecL2Norm, vecL2NormSq, Pi.add_apply, ← Real.sqrt_mul hinv_nn] using hmul
  have hupper : ∀ k' ∈ Sᶜ,
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2 * χ k' l) ≤ Mc + Mn := by
    intro k' hk'
    have h1 : (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2 * χ k' l ≤
        (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hinv_nn
      calc ‖c k' l + n k' l‖ ^ 2 * χ k' l ≤ ‖c k' l + n k' l‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hχ01 k' l).2 (sq_nonneg _)
        _ = ‖c k' l + n k' l‖ ^ 2 := mul_one _
    calc Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2 * χ k' l)
        ≤ Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l + n k' l‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k' l‖ ^ 2) +
          Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k' l‖ ^ 2) := htri_avg (c k') (n k')
      _ ≤ Mc + Mn := add_le_add (hMc k' hk') (hMn k' hk')
  have hlower : ∀ k ∈ S, Sᶜ.Nonempty →
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l‖ ^ 2) -
      Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k l‖ ^ 2) -
      βc⁻¹ * Mc - βn⁻¹ * Mn ≤
        Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l) := by
    intro k hk ⟨k0', hk0'⟩
    set B : ℝ := βc⁻¹ * Mc + βn⁻¹ * Mn
    have hB_ge : ∀ l : Fin d, ∀ k' ∈ Sᶜ, ‖c k' l + n k' l‖ ≤ B := by
      intro l k' hk'
      calc ‖c k' l + n k' l‖ ≤ ‖c k' l‖ + ‖n k' l‖ := norm_add_le _ _
        _ ≤ βc⁻¹ * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, ‖c k' j‖ ^ 2) +
            βn⁻¹ * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, ‖n k' j‖ ^ 2) :=
          add_le_add (hflat_c k' hk' l) (hflat_n k' hk' l)
        _ ≤ βc⁻¹ * Mc + βn⁻¹ * Mn :=
          add_le_add (mul_le_mul_of_nonneg_left (hMc k' hk') (inv_nonneg.mpr hβc.le))
            (mul_le_mul_of_nonneg_left (hMn k' hk') (inv_nonneg.mpr hβn.le))
    have hB0 : 0 ≤ B :=
      (norm_nonneg (c k0' ⟨0, hd⟩ + n k0' ⟨0, hd⟩)).trans (hB_ge ⟨0, hd⟩ k0' hk0')
    have hpt : ∀ l : Fin d,
        ‖c k l + n k l‖ ^ 2 - B ^ 2 ≤ ‖c k l + n k l‖ ^ 2 * χ k l := by
      intro l
      by_cases hgt : ∀ k' ∈ Sᶜ, ‖c k' l + n k' l‖ < ‖c k l + n k l‖
      · rw [hAssump1 k hk l hgt, mul_one]
        nlinarith [sq_nonneg B]
      · push Not at hgt
        obtain ⟨k', hk', hle⟩ := hgt
        have hleB : ‖c k l + n k l‖ ≤ B := hle.trans (hB_ge l k' hk')
        have hsub : ‖c k l + n k l‖ ^ 2 - B ^ 2 ≤ 0 := by
          nlinarith [norm_nonneg (c k l + n k l)]
        exact hsub.trans (mul_nonneg (sq_nonneg _) (hχ01 k l).1)
    set A : ℝ := Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2)
    have hA_ge_tri : Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l‖ ^ 2) -
        Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k l‖ ^ 2) ≤ A := by
      have h1 : Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l‖ ^ 2) ≤
          A + Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖n k l‖ ^ 2) := by
        have ht := htri_avg (fun l => c k l + n k l) (fun l => -n k l)
        have hneg : ∑ l : Fin d, ‖-n k l‖ ^ 2 = ∑ l : Fin d, ‖n k l‖ ^ 2 := by simp
        have hsum : ∑ l : Fin d, ‖(c k l + n k l) + -n k l‖ ^ 2 = ∑ l : Fin d, ‖c k l‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => by ring_nf
        rw [hsum, hneg] at ht
        exact ht
      linarith
    have hsum_avg : A ^ 2 - B ^ 2 ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l := by
      rw [Real.sq_sqrt (mul_nonneg hinv_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      have h1 : (d : ℝ)⁻¹ * ∑ l : Fin d, (‖c k l + n k l‖ ^ 2 - B ^ 2) ≤
          (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpt l) hinv_nn
      have h2 : (d : ℝ)⁻¹ * ∑ l : Fin d, (‖c k l + n k l‖ ^ 2 - B ^ 2) =
          (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 - B ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul]
      linarith
    have hAB : A - B ≤ Real.sqrt ((d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l) := by
      by_cases hle : A ≤ B
      · exact (sub_nonpos.mpr hle).trans (Real.sqrt_nonneg _)
      · push Not at hle
        have hsq : (A - B) ^ 2 ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, ‖c k l + n k l‖ ^ 2 * χ k l := by
          have : (A - B) ^ 2 ≤ A ^ 2 - B ^ 2 := by nlinarith
          exact this.trans hsum_avg
        exact Real.le_sqrt_of_sq_le hsq
    linarith
  intro k hk k' hk'
  have hg := hgap k hk
  have hu := hupper k' hk'
  have hl := hlower k hk ⟨k', hk'⟩
  linarith

end SupportIdentification

/-! ## Section 2: Applications — NMR Sub-Gaussian Sparsity (Sec. VII & App. D) -/

section NMRSubGaussianSparsity

private theorem trace_posSemidef_mul_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A * B).trace).re ≤ (A.trace).re * (B.trace).re := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ :=
    hA.isHermitian.spectral_theorem
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * B * U
  have hC_psd : C.PosSemidef := hB.conjTranspose_mul_mul_same U
  have htrAB : (A * B).trace = ∑ i : Fin d, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) * C i i := by
    calc (A * B).trace
        = (U * (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * (Uᴴ * B))).trace := by
            conv_lhs => rw [hspec]
            simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * (Uᴴ * B) * U).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * C).trace := by
            simp [C, Matrix.mul_assoc]
      _ = ∑ i : Fin d, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) * C i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  have hC_diag_nn : ∀ i : Fin d, 0 ≤ (C i i).re := by
    intro i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single i 1)
    have hre : 0 ≤ (star (Pi.single i (1 : ℂ)) ⬝ᵥ C.mulVec (Pi.single i 1)).re :=
      (Complex.le_def.mp hq).1
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ C.mulVec (Pi.single i 1) = C i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at hre
  have htrC : (C.trace).re = (B.trace).re := by
    have hU_mul : U * Uᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
    have h1 : C.trace = B.trace := by
      calc (Uᴴ * B * U).trace = (U * (Uᴴ * B)).trace := Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * B).trace := by rw [Matrix.mul_assoc]
        _ = B.trace := by rw [hU_mul, Matrix.one_mul]
    rw [h1]
  have htrA : (A.trace).re = ∑ i : Fin d, hA.isHermitian.eigenvalues i := by
    have hsum := congr_arg Complex.re hA.isHermitian.sum_eigenvalues_eq_trace
    simpa [Complex.re_sum] using hsum.symm
  have hC_le_tr : ∀ i : Fin d, (C i i).re ≤ (B.trace).re := by
    intro i
    rw [← htrC]
    change (C i i).re ≤ (∑ j : Fin d, C j j).re
    rw [Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => hC_diag_nn j) (Finset.mem_univ i)
  have hreAB : ((A * B).trace).re = ∑ i : Fin d, hA.isHermitian.eigenvalues i * (C i i).re := by
    rw [htrAB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  rw [hreAB, htrA, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hC_le_tr i) (hA.eigenvalues_nonneg i)

private theorem traceNorm_posSemidef_eq_re_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : A.traceNorm = (A.trace).re := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA.isHermitian]
  calc ∑ i : Fin d, |hA.isHermitian.eigenvalues i|
      = ∑ i : Fin d, hA.isHermitian.eigenvalues i :=
        Finset.sum_congr rfl fun i _ => abs_of_nonneg (hA.eigenvalues_nonneg i)
    _ = (A.trace).re := by
        have htr := congr_arg Complex.re hA.isHermitian.sum_eigenvalues_eq_trace
        simpa [Complex.re_sum] using htr

/-- **Lemma 18 (Orthogonal-projector off-diagonal trace-norm bound, App. D, Eqs. D3–D8, pp. 28–29)**:
For any two orthogonal projectors `P, P'` (`Pᴴ = P, P² = P`) and any positive semidefinite
operator `ρ`,
`‖P ρ P'‖₁ ≤ √(min(rank P, rank P') · ‖P ρ P‖₁ · ‖P' ρ P'‖₁)`
(proved directly via `Matrix.traceNorm` and `S = √ρ`, without requiring invertibility of `P' ρ P'`). -/
public theorem projector_offdiag_traceNorm_lemma18 {d : ℕ}
    {P P' ρ : Matrix (Fin d) (Fin d) ℂ}
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hP'_herm : P'.IsHermitian) (hP'_idem : P' * P' = P')
    (hρ : ρ.PosSemidef) :
    (P * ρ * P').traceNorm ≤
      Real.sqrt ((min P.rank P'.rank : ℝ) * (P * ρ * P).traceNorm * (P' * ρ * P').traceNorm) := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let Dsqrt : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hρ.isHermitian.eigenvalues i) : ℝ) : ℂ))
  let S : Matrix (Fin d) (Fin d) ℂ := U * Dsqrt * Uᴴ
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j
    simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hS_herm : Sᴴ = S := by
    simp [S, Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  have hS_sq : S * S = ρ := by
    have hD2 : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
      ext i j
      simp only [Dsqrt, Matrix.mul_diagonal, Matrix.diagonal_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
      · simp [h]
    calc S * S = U * (Dsqrt * ((Uᴴ * U) * Dsqrt)) * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᴴ := by rw [hU_mul', Matrix.one_mul]
      _ = ρ := by rw [hD2]; exact hρ.isHermitian.spectral_theorem.symm
  let A : Matrix (Fin d) (Fin d) ℂ := (S * P) * (S * P)ᴴ
  let B : Matrix (Fin d) (Fin d) ℂ := (S * P') * (S * P')ᴴ
  have hA_psd : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (S * P)
  have hB_psd : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (S * P')
  have hPρP_psd : (P * ρ * P).PosSemidef := by
    have heq : P * ρ * P = Pᴴ * ρ * P := by rw [hP_herm.eq]
    rw [heq]; exact hρ.conjTranspose_mul_mul_same P
  have hP'ρP'_psd : (P' * ρ * P').PosSemidef := by
    have heq : P' * ρ * P' = P'ᴴ * ρ * P' := by rw [hP'_herm.eq]
    rw [heq]; exact hρ.conjTranspose_mul_mul_same P'
  have hA_eq : A = S * P * S := by
    calc A = S * P * (P * S) := by
          dsimp only [A]
          rw [Matrix.conjTranspose_mul, hP_herm.eq, hS_herm]
      _ = S * (P * P) * S := by simp [Matrix.mul_assoc]
      _ = S * P * S := by rw [hP_idem]
  have hB_eq : B = S * P' * S := by
    calc B = S * P' * (P' * S) := by
          dsimp only [B]
          rw [Matrix.conjTranspose_mul, hP'_herm.eq, hS_herm]
      _ = S * (P' * P') * S := by simp [Matrix.mul_assoc]
      _ = S * P' * S := by rw [hP'_idem]
  have htrA : (A.trace).re = (P * ρ * P).traceNorm := by
    rw [traceNorm_posSemidef_eq_re_trace hPρP_psd, hA_eq]
    congr 1
    calc (S * P * S).trace = (S * (S * P)).trace := Matrix.trace_mul_comm _ _
      _ = ((S * S) * P).trace := by rw [← Matrix.mul_assoc S S P]
      _ = (ρ * P).trace := by rw [hS_sq]
      _ = (ρ * (P * P)).trace := by rw [hP_idem]
      _ = (P * (ρ * P)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (P * ρ * P).trace := by rw [Matrix.mul_assoc]
  have htrB : (B.trace).re = (P' * ρ * P').traceNorm := by
    rw [traceNorm_posSemidef_eq_re_trace hP'ρP'_psd, hB_eq]
    congr 1
    calc (S * P' * S).trace = (S * (S * P')).trace := Matrix.trace_mul_comm _ _
      _ = ((S * S) * P').trace := by rw [← Matrix.mul_assoc S S P']
      _ = (ρ * P').trace := by rw [hS_sq]
      _ = (ρ * (P' * P')).trace := by rw [hP'_idem]
      _ = (P' * (ρ * P')).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (P' * ρ * P').trace := by rw [Matrix.mul_assoc]
  have hHS_eq : (((P * ρ * P')ᴴ * (P * ρ * P')).trace).re = ((A * B).trace).re := by
    congr 1
    have h1 : (P * ρ * P')ᴴ * (P * ρ * P') = P' * ρ * P * ρ * P' := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP'_herm.eq, hρ.isHermitian.eq,
        hP_herm.eq]
      calc P' * (ρ * P) * (P * ρ * P') = P' * ρ * (P * P) * ρ * P' := by simp [Matrix.mul_assoc]
        _ = P' * ρ * P * ρ * P' := by rw [hP_idem]
    have hLHS : (P' * ρ * P * ρ * P').trace = (P * ρ * P' * ρ).trace := by
      calc (P' * ρ * P * ρ * P').trace
          = (P' * (P' * ρ * P * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((P' * P') * (ρ * P * ρ)).trace := by simp [Matrix.mul_assoc]
        _ = (P' * (ρ * (P * ρ))).trace := by rw [hP'_idem]; simp [Matrix.mul_assoc]
        _ = ((P * ρ) * (P' * ρ)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P' * ρ) (P * ρ)]
        _ = (P * ρ * P' * ρ).trace := by simp [Matrix.mul_assoc]
    have hRHS : (A * B).trace = (P * ρ * P' * ρ).trace := by
      rw [hA_eq, hB_eq]
      calc (S * P * S * (S * P' * S)).trace
          = (S * (P * (S * S) * P' * S)).trace := by simp [Matrix.mul_assoc]
        _ = (P * (S * S) * P' * S * S).trace := Matrix.trace_mul_comm S _
        _ = (P * (S * S) * P' * (S * S)).trace := by simp [Matrix.mul_assoc]
        _ = (P * ρ * P' * ρ).trace := by rw [hS_sq]
    rw [h1, hLHS, hRHS]
  have hrank_le : ((P * ρ * P').rank : ℝ) ≤ (min P.rank P'.rank : ℝ) := by
    have h1 : (P * ρ * P').rank ≤ P.rank := by
      rw [Matrix.mul_assoc]
      exact Matrix.rank_mul_le_left P (ρ * P')
    have h2 : (P * ρ * P').rank ≤ P'.rank :=
      Matrix.rank_mul_le_right (P * ρ) P'
    exact_mod_cast le_min h1 h2
  have hAB_le : (((P * ρ * P')ᴴ * (P * ρ * P')).trace).re ≤
      (P * ρ * P).traceNorm * (P' * ρ * P').traceNorm := by
    rw [hHS_eq, ← htrA, ← htrB]
    exact trace_posSemidef_mul_le hA_psd hB_psd
  have htr_sq := Qatlib.Foundations.MixedFidelity.TraceNormRankBound.traceNorm_sq_le_rank_hilbertSchmidt
    (P * ρ * P')
  have hHS_nn : 0 ≤ (((P * ρ * P')ᴴ * (P * ρ * P')).trace).re :=
    hsNormSq_nonneg (P * ρ * P')
  have hprod_le : (P * ρ * P').traceNorm ^ 2 ≤
      (min P.rank P'.rank : ℝ) * (P * ρ * P).traceNorm * (P' * ρ * P').traceNorm := by
    calc (P * ρ * P').traceNorm ^ 2
        ≤ ((P * ρ * P').rank : ℝ) * (((P * ρ * P')ᴴ * (P * ρ * P')).trace).re := htr_sq
      _ ≤ (min P.rank P'.rank : ℝ) * ((P * ρ * P).traceNorm * (P' * ρ * P').traceNorm) :=
          mul_le_mul hrank_le hAB_le hHS_nn (by positivity)
      _ = (min P.rank P'.rank : ℝ) * (P * ρ * P).traceNorm * (P' * ρ * P').traceNorm :=
          (mul_assoc _ _ _).symm
  exact Real.le_sqrt_of_sq_le hprod_le

/-- **NMR Hamiltonian Fourier series expansion (Sec. VII Eq. 120 & App. D Eq. D1, pp. 16 & 28)**:
For integer energy levels `e ∈ {0, …, E_max}` with orthogonal eigenspace projectors `P_e`
and unitary evolution `U(t) = ∑_e e^{-i e t} P_e`,
`U(t) ρ_0 U(t)ᴴ = ∑_{k = -E_max}^{E_max} e^{i k t} α_k` where
`α_k = ∑_{e, e' : e' - e = k} P_e ρ_0 P_{e'}`. -/
public theorem nmr_fourier_expansion_eq120 {d : ℕ} (Emax : ℕ)
    (P : Fin (Emax + 1) → Matrix (Fin d) (Fin d) ℂ)
    (hP_herm : ∀ e, (P e).IsHermitian)
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    let U : Matrix (Fin d) (Fin d) ℂ :=
      ∑ e : Fin (Emax + 1), Complex.exp (-Complex.I * (e.1 : ℂ) * (t : ℂ)) • P e
    let α : ℤ → Matrix (Fin d) (Fin d) ℂ := fun k =>
      ∑ e : Fin (Emax + 1), ∑ e' : Fin (Emax + 1),
        if ((e'.1 : ℤ) - (e.1 : ℤ)) = k then P e * ρ₀ * P e' else 0
    U * ρ₀ * Uᴴ =
      ∑ k ∈ Finset.Icc (-(Emax : ℤ)) (Emax : ℤ), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) • α k := by
  intro U α
  have hUdag : Uᴴ = ∑ e' : Fin (Emax + 1), Complex.exp (Complex.I * (e'.1 : ℂ) * (t : ℂ)) • P e' := by
    simp only [U, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (hP_herm _).eq]
    refine Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_assoc]
  have hLHS : U * ρ₀ * Uᴴ = ∑ e : Fin (Emax + 1), ∑ e' : Fin (Emax + 1),
      Complex.exp (Complex.I * (((e'.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (t : ℂ)) • (P e * ρ₀ * P e') := by
    rw [hUdag]
    simp only [U, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hLHS]
  simp only [α, Finset.smul_sum, smul_ite, smul_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hmem : ((e'.1 : ℤ) - (e.1 : ℤ)) ∈ Finset.Icc (-(Emax : ℤ)) (Emax : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : (e.1 : ℤ) ≤ (Emax : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp e.2)
    have h2 : (e'.1 : ℤ) ≤ (Emax : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp e'.2)
    omega
  rw [Finset.sum_eq_single ((e'.1 : ℤ) - (e.1 : ℤ))]
  · simp
  · intro k _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

private theorem unimodal_gaussian_finset_sum_le {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (S : Finset ℤ) :
    ∑ e ∈ S, Real.exp (-((e : ℝ) - c) ^ 2 / (2 * σ ^ 2)) ≤ 1 + Real.sqrt (2 * Real.pi) * σ := by
  let g : ℝ → ℝ := fun x => Real.exp (-(x - c) ^ 2 / (2 * σ ^ 2))
  let m : ℤ := ⌊c⌋
  have hm_le : (m : ℝ) ≤ c := Int.floor_le c
  have hlt_m1 : c < (m : ℝ) + 1 := Int.lt_floor_add_one c
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun _ => (Real.exp_pos _).le
  have hg_le1 : ∀ x : ℝ, g x ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hg_inc : ∀ x y : ℝ, x ≤ y → y ≤ c → g x ≤ g y := by
    intro x y hxy hyc
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hg_dec : ∀ x y : ℝ, c ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hcx hxy
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hg_int : Integrable g volume := by
    have hshift : Integrable (fun x : ℝ => Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))
    have hcomp := hshift.comp_sub_right c
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    dsimp only [g, Function.comp_apply]
    congr 1; ring
  have hg_tot : ∫ x : ℝ, g x = Real.sqrt (2 * Real.pi) * σ := by
    have hsub : ∫ x : ℝ, g x = ∫ x : ℝ, Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) := by
      have h1 : (fun x : ℝ => g x) = fun x => Real.exp (-(2 * σ ^ 2)⁻¹ * (x - c) ^ 2) := by
        funext x; dsimp only [g]; congr 1; ring
      rw [h1, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2)) c]
    rw [hsub, integral_gaussian ((2 * σ ^ 2)⁻¹)]
    rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  let Sleft := S.filter fun e => e ≤ m - 1
  let Sright := S.filter fun e => m + 2 ≤ e
  let Smid := S.filter fun e => e = m ∨ e = m + 1
  have hpart : ∑ e ∈ S, g e = (∑ e ∈ Sleft, g e) + (∑ e ∈ Smid, g e) + (∑ e ∈ Sright, g e) := by
    have h1 : S = (Sleft ∪ Smid) ∪ Sright := by
      ext e
      simp only [Sleft, Smid, Sright, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        by_cases h1 : e ≤ m - 1
        · exact Or.inl (Or.inl ⟨he, h1⟩)
        · by_cases h2 : m + 2 ≤ e
          · exact Or.inr ⟨he, h2⟩
          · exact Or.inl (Or.inr ⟨he, by omega⟩)
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint Sleft Smid := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Sleft, Smid, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Sleft ∪ Smid) Sright := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Sleft, Smid, Sright, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hleft_le : ∑ e ∈ Sleft, g e ≤ ∫ x in Set.Iic (m : ℝ), g x := by
    have hstep : ∀ e ∈ Sleft, g e ≤ ∫ x in Set.Ioc (e : ℝ) ((e : ℝ) + 1), g x := by
      intro e he
      have hem : (e : ℝ) + 1 ≤ c := by
        have : e ≤ m - 1 := (Finset.mem_filter.mp he).2
        have : (e : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : e + 1 ≤ m)
        linarith
      calc g e = ∫ _x in Set.Ioc (e : ℝ) ((e : ℝ) + 1), g e := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
            simp
        _ ≤ ∫ x in Set.Ioc (e : ℝ) ((e : ℝ) + 1), g x := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
              measurableSet_Ioc fun x hx => hg_inc e x (le_of_lt hx.1) (hx.2.trans hem)
    have hsum_le : ∑ e ∈ Sleft, g e ≤ ∑ e ∈ Sleft, ∫ x in Set.Ioc (e : ℝ) ((e : ℝ) + 1), g x :=
      Finset.sum_le_sum hstep
    have hdisj : Set.PairwiseDisjoint (Sleft : Set ℤ) (fun e => Set.Ioc (e : ℝ) ((e : ℝ) + 1)) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
        linarith [hxa.2, hxb.1]
      · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
        linarith [hxb.2, hxa.1]
    have hunion : (⋃ e ∈ Sleft, Set.Ioc (e : ℝ) ((e : ℝ) + 1)) ⊆ Set.Iic (m : ℝ) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨e, he, hxe⟩
      have : e ≤ m - 1 := (Finset.mem_filter.mp he).2
      have : (e : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : e + 1 ≤ m)
      exact hxe.2.trans this
    calc ∑ e ∈ Sleft, g e
        ≤ ∑ e ∈ Sleft, ∫ x in Set.Ioc (e : ℝ) ((e : ℝ) + 1), g x := hsum_le
      _ = ∫ x in ⋃ e ∈ Sleft, Set.Ioc (e : ℝ) ((e : ℝ) + 1), g x :=
          (integral_biUnion_finset Sleft (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hg_int.integrableOn)).symm
      _ ≤ ∫ x in Set.Iic (m : ℝ), g x :=
          setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn)
            (Filter.Eventually.of_forall hunion)
  have hright_le : ∑ e ∈ Sright, g e ≤ ∫ x in Set.Ioi ((m : ℝ) + 1), g x := by
    have hstep : ∀ e ∈ Sright, g e ≤ ∫ x in Set.Ioc ((e : ℝ) - 1) (e : ℝ), g x := by
      intro e he
      have hem : c ≤ (e : ℝ) - 1 := by
        have : m + 2 ≤ e := (Finset.mem_filter.mp he).2
        have : (m : ℝ) + 1 ≤ (e : ℝ) - 1 := by exact_mod_cast (by omega : m + 1 ≤ e - 1)
        linarith
      calc g e = ∫ _x in Set.Ioc ((e : ℝ) - 1) (e : ℝ), g e := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
            simp
        _ ≤ ∫ x in Set.Ioc ((e : ℝ) - 1) (e : ℝ), g x := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
              measurableSet_Ioc fun x hx => hg_dec x e (hem.trans (le_of_lt hx.1)) hx.2
    have hsum_le : ∑ e ∈ Sright, g e ≤ ∑ e ∈ Sright, ∫ x in Set.Ioc ((e : ℝ) - 1) (e : ℝ), g x :=
      Finset.sum_le_sum hstep
    have hdisj : Set.PairwiseDisjoint (Sright : Set ℤ) (fun e => Set.Ioc ((e : ℝ) - 1) (e : ℝ)) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast (by omega : a ≤ b - 1)
        linarith [hxa.2, hxb.1]
      · have : (b : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (by omega : b ≤ a - 1)
        linarith [hxb.2, hxa.1]
    have hunion : (⋃ e ∈ Sright, Set.Ioc ((e : ℝ) - 1) (e : ℝ)) ⊆ Set.Ioi ((m : ℝ) + 1) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨e, he, hxe⟩
      have : m + 2 ≤ e := (Finset.mem_filter.mp he).2
      have : (m : ℝ) + 1 ≤ (e : ℝ) - 1 := by exact_mod_cast (by omega : m + 1 ≤ e - 1)
      exact lt_of_le_of_lt this hxe.1
    calc ∑ e ∈ Sright, g e
        ≤ ∑ e ∈ Sright, ∫ x in Set.Ioc ((e : ℝ) - 1) (e : ℝ), g x := hsum_le
      _ = ∫ x in ⋃ e ∈ Sright, Set.Ioc ((e : ℝ) - 1) (e : ℝ), g x :=
          (integral_biUnion_finset Sright (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hg_int.integrableOn)).symm
      _ ≤ ∫ x in Set.Ioi ((m : ℝ) + 1), g x :=
          setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn)
            (Filter.Eventually.of_forall hunion)
  have hmid_le : ∑ e ∈ Smid, g e ≤ 1 + ∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g x := by
    have hsub : Smid ⊆ {m, m + 1} := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with rfl | rfl <;> simp
    have hle2 : ∑ e ∈ Smid, g e ≤ g m + g (m + 1) := by
      calc ∑ e ∈ Smid, g e ≤ ∑ e ∈ ({m, m + 1} : Finset ℤ), g e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _
        _ = g m + g (m + 1) := by
            rw [Finset.sum_pair (by omega : m ≠ m + 1)]; push_cast; rfl
    have hmin_le : min (g m) (g ((m : ℝ) + 1)) ≤ ∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g x := by
      calc min (g m) (g ((m : ℝ) + 1))
          = ∫ _x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), min (g m) (g ((m : ℝ) + 1)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp
        _ ≤ ∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g x := by
              refine setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
                measurableSet_Ioc fun x hx => ?_
              rcases le_total x c with hxc | hcx
              · exact (min_le_left _ _).trans (hg_inc m x (le_of_lt hx.1) hxc)
              · exact (min_le_right _ _).trans (hg_dec x ((m : ℝ) + 1) hcx hx.2)
    have hmax_le : max (g m) (g ((m : ℝ) + 1)) ≤ 1 := max_le (hg_le1 _) (hg_le1 _)
    have hsum_mm : g m + g ((m : ℝ) + 1) = max (g m) (g ((m : ℝ) + 1)) + min (g m) (g ((m : ℝ) + 1)) := by
      rcases le_total (g m) (g ((m : ℝ) + 1)) with h | h
      · rw [max_eq_right h, min_eq_left h, add_comm]
      · rw [max_eq_left h, min_eq_right h]
    linarith
  have hsplit_int : (∫ x in Set.Iic (m : ℝ), g x) + (∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g x) +
      (∫ x in Set.Ioi ((m : ℝ) + 1), g x) = ∫ x : ℝ, g x := by
    have h1 : (∫ x in Set.Iic (m : ℝ), g x) + (∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g x) =
        ∫ x in Set.Iic ((m : ℝ) + 1), g x := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Iic.mp h1, h2.1])
        measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
      have hset : Set.Iic (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m : ℝ) + 1) = Set.Iic ((m : ℝ) + 1) := by
        ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro (h | ⟨_, h⟩) <;> linarith
        · intro h; rcases le_or_gt x (m : ℝ) with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h', h⟩
      rw [hset]
    rw [h1, ← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    have huniv : Set.Iic ((m : ℝ) + 1) ∪ Set.Ioi ((m : ℝ) + 1) = Set.univ := Set.Iic_union_Ioi
    rw [huniv, setIntegral_univ]
  linarith

private theorem traceNorm_finset_sum_le {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Lemma 19 (NMR sub-Gaussian Fourier tail bound, Sec. VII & App. D, Eqs. D11–D19, pp. 17 & 29–30)**:
For an `n`-qubit NMR Hamiltonian `H = ∑_{e=0}^{E_max} e Π_e` (`dim = 2^n`) and a state `ρ_0`
with sub-Gaussian energy distribution `Tr(ρ_0 Π_e) ≤ τ exp(-(e - e_0)² / (2 σ²))` (`σ > 0, τ ≥ 0`):
1. For every `R : ℕ`, the Fourier tail `∑_{|k| > R} ‖α_k‖₁` satisfies the universal bound
   `≤ 2 · 2^{n/2} τ (1 + √(2π) σ) √(2π) σ exp(-R² / (8 σ²))`;
2. For every `R ≥ 2` and ALL `σ > 0`, it satisfies the paper's exact Eq. (D17) bound
   `≤ 16 · 2^{n/2} τ π σ² exp(-(R - 1)² / (8 σ²))`;
3. For any `γ > 0`, choosing `R ≥ 2` with
   `R ≥ 1 + √(8 σ² log(2^{n/2 + 4} τ π σ² / γ))` (Eq. D18) guarantees `∑_{|k| > R} ‖α_k‖₁ ≤ γ`. -/
public theorem nmr_subgaussian_tail_lemma19 {n Emax R : ℕ}
    (P : Fin (Emax + 1) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hP_herm : ∀ e, (P e).IsHermitian) (hP_idem : ∀ e, P e * P e = P e)
    {ρ₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ σ e₀ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ)
    (hsubG : ∀ e : Fin (Emax + 1),
      (P e * ρ₀ * P e).traceNorm ≤ τ * Real.exp (-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) :
    let α : ℤ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun k =>
      ∑ e : Fin (Emax + 1), ∑ e' : Fin (Emax + 1),
        if ((e'.1 : ℤ) - (e.1 : ℤ)) = k then P e * ρ₀ * P e' else 0
    let tail : ℝ := ∑ k ∈ (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < |k|),
      (α k).traceNorm
    tail ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
        (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) ∧
    (2 ≤ R → tail ≤ 16 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.pi * σ ^ 2 *
        Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2))) ∧
    (∀ γ : ℝ, 0 < γ → 2 ≤ R →
      1 + Real.sqrt (8 * σ ^ 2 * Real.log ((2 : ℝ) ^ ((n : ℝ) / 2 + 4) * τ * Real.pi * σ ^ 2 / γ)) ≤
        (R : ℝ) →
      tail ≤ γ) := by
  intro α tail
  have h2n_sqrt : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hα_bound : ∀ k : ℤ,
      (α k).traceNorm ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
        Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
    intro k
    have h1 : (α k).traceNorm ≤ ∑ e : Fin (Emax + 1), ∑ e' : Fin (Emax + 1),
        if ((e'.1 : ℤ) - (e.1 : ℤ)) = k then (P e * ρ₀ * P e').traceNorm else 0 := by
      dsimp only [α]
      refine (traceNorm_finset_sum_le Finset.univ _).trans (Finset.sum_le_sum fun e _ => ?_)
      refine (traceNorm_finset_sum_le Finset.univ _).trans (Finset.sum_le_sum fun e' _ => ?_)
      split_ifs
      · exact le_rfl
      · simp [Matrix.traceNorm_zero]
    have hpair : ∀ e e' : Fin (Emax + 1), ((e'.1 : ℤ) - (e.1 : ℤ)) = k →
        (P e * ρ₀ * P e').traceNorm ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * τ *
          Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
      intro e e' hek
      have h18 := projector_offdiag_traceNorm_lemma18 (hP_herm e) (hP_idem e) (hP_herm e')
        (hP_idem e') hρ₀
      have hrank : (min (P e).rank (P e').rank : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        have hle : (P e).rank ≤ 2 ^ n := by
          simpa using Matrix.rank_le_height (P e)
        exact_mod_cast (min_le_left _ _).trans hle
      have hnn1 : 0 ≤ (P e * ρ₀ * P e).traceNorm := Matrix.traceNorm_nonneg _
      have hnn2 : 0 ≤ (P e' * ρ₀ * P e').traceNorm := Matrix.traceNorm_nonneg _
      have he'_val : (e'.1 : ℝ) = (e.1 : ℝ) + (k : ℝ) := by
        have : (e'.1 : ℤ) = (e.1 : ℤ) + k := by omega
        exact_mod_cast this
      have hexp_split :
          (-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2)) + (-((e'.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2)) =
            2 * (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) +
            2 * (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
        rw [he'_val]; ring
      have hprod : (min (P e).rank (P e').rank : ℝ) *
          (P e * ρ₀ * P e).traceNorm * (P e' * ρ₀ * P e').traceNorm ≤
          ((2 ^ n : ℕ) : ℝ) * (τ * Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
            Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) ^ 2 := by
        have hsub1 := hsubG e
        have hsub2 := hsubG e'
        have hmul_sub : (P e * ρ₀ * P e).traceNorm * (P e' * ρ₀ * P e').traceNorm ≤
            (τ * Real.exp (-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) *
            (τ * Real.exp (-((e'.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul hsub1 hsub2 hnn2 (mul_nonneg hτ (Real.exp_pos _).le)
        have hsq_eq : (τ * Real.exp (-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) *
            (τ * Real.exp (-((e'.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) =
            (τ * Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
              Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) ^ 2 := by
          calc (τ * Real.exp (-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) *
                (τ * Real.exp (-((e'.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2)))
              = τ ^ 2 * Real.exp ((-((e.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2)) +
                  (-((e'.1 : ℝ) - e₀) ^ 2 / (2 * σ ^ 2))) := by rw [Real.exp_add]; ring
            _ = τ ^ 2 * Real.exp (2 * (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) +
                  2 * (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) := by rw [hexp_split]
            _ = (τ * Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
                  Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) ^ 2 := by
                rw [Real.exp_add, show 2 * (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) =
                  (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) +
                  (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) by ring,
                  show 2 * (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) =
                  (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) + (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) by ring,
                  Real.exp_add, Real.exp_add]; ring
        rw [mul_assoc]
        exact mul_le_mul hrank (hmul_sub.trans_eq hsq_eq) (mul_nonneg hnn1 hnn2) (by positivity)
      calc (P e * ρ₀ * P e').traceNorm
          ≤ Real.sqrt ((min (P e).rank (P e').rank : ℝ) *
              (P e * ρ₀ * P e).traceNorm * (P e' * ρ₀ * P e').traceNorm) := h18
        _ ≤ Real.sqrt (((2 ^ n : ℕ) : ℝ) *
              (τ * Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
                Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ *
              Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) *
              Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), h2n_sqrt,
              Real.sqrt_sq (mul_nonneg (mul_nonneg hτ (Real.exp_pos _).le) (Real.exp_pos _).le)]
            ring
    have hinner : ∀ e : Fin (Emax + 1),
        (∑ e' : Fin (Emax + 1), if ((e'.1 : ℤ) - (e.1 : ℤ)) = k then (P e * ρ₀ * P e').traceNorm else 0) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) *
          Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) := by
      intro e
      by_cases hex : ∃ e' : Fin (Emax + 1), ((e'.1 : ℤ) - (e.1 : ℤ)) = k
      · obtain ⟨e0', he0'⟩ := hex
        rw [Finset.sum_eq_single e0']
        · simp only [he0', ↓reduceIte]
          linarith [hpair e e0' he0']
        · intro e' _ hne
          have hne_k : ((e'.1 : ℤ) - (e.1 : ℤ)) ≠ k := by
            intro heq; apply hne; apply Fin.ext; omega
          simp [hne_k]
        · intro hnot; exact absurd (Finset.mem_univ e0') hnot
      · push Not at hex
        have hz : ∑ e' : Fin (Emax + 1),
            (if ((e'.1 : ℤ) - (e.1 : ℤ)) = k then (P e * ρ₀ * P e').traceNorm else 0) = 0 :=
          Finset.sum_eq_zero fun e' _ => by simp [hex e']
        rw [hz]
        positivity
    have hsum_e : ∑ e : Fin (Emax + 1),
        Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) ≤
        1 + Real.sqrt (2 * Real.pi) * σ := by
      have hinj : Function.Injective (fun e : Fin (Emax + 1) => (e.1 : ℤ)) := fun a b h => by
        apply Fin.ext; dsimp at h; exact_mod_cast h
      have himg : ∑ e : Fin (Emax + 1),
          Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) =
        ∑ z ∈ Finset.univ.image (fun e : Fin (Emax + 1) => (e.1 : ℤ)),
          Real.exp (-((z : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        refine Finset.sum_congr rfl fun e _ => by norm_cast
      rw [himg]
      exact unimodal_gaussian_finset_sum_le hσ (e₀ - (k : ℝ) / 2) _
    calc (α k).traceNorm
        ≤ ∑ e : Fin (Emax + 1), (2 : ℝ) ^ ((n : ℝ) / 2) * τ *
            Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) *
            Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) :=
          h1.trans (Finset.sum_le_sum fun e _ => hinner e)
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) *
            ∑ e : Fin (Emax + 1), Real.exp (-((e.1 : ℝ) - (e₀ - (k : ℝ) / 2)) ^ 2 / (2 * σ ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) *
            (1 + Real.sqrt (2 * Real.pi) * σ) :=
          mul_le_mul_of_nonneg_left hsum_e (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by ring
  -- Bound the outer sum ∑_{|k| > R} exp(-k^2 / (8 σ^2))
  let Spos := (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < k)
  let Sneg := (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => k < -(R : ℤ))
  have houter_split :
      ∑ k ∈ (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < |k|),
        Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) =
      2 * ∑ k ∈ Spos, Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
    have hunion : (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < |k|) =
        Spos ∪ Sneg := by
      ext k; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hk, hlt⟩
        rcases lt_or_ge k 0 with h | h
        · right; exact ⟨hk, by rw [abs_of_neg h] at hlt; omega⟩
        · left; exact ⟨hk, by rw [abs_of_nonneg h] at hlt; omega⟩
      · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
        · exact ⟨hk, by rw [abs_of_pos (by omega)]; omega⟩
        · exact ⟨hk, by rw [abs_of_neg (by omega)]; omega⟩
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have hneg_eq : ∑ k ∈ Sneg, Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) =
        ∑ k ∈ Spos, Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := by
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb
        refine ⟨-b, ?_, by omega⟩
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_Icc] at hb ⊢; omega
      · intro k _; simp
    rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
  have hSpos_int : ∑ k ∈ Spos, Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) ≤
      Real.sqrt (2 * Real.pi) * σ * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := by
    let hfun : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / (8 * σ ^ 2))
    have hh_int : Integrable hfun volume := by
      have h1 := integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * σ ^ 2))
      refine h1.congr (ae_of_all _ fun x => ?_)
      dsimp only [hfun]; congr 1; ring
    have hstep : ∀ k ∈ Spos, hfun k ≤ ∫ x in Set.Ioc ((k : ℝ) - 1) (k : ℝ), hfun x := by
      intro k hk
      have hkR : (R : ℝ) ≤ (k : ℝ) - 1 := by
        have : (R : ℤ) < k := (Finset.mem_filter.mp hk).2
        exact_mod_cast (by omega : (R : ℤ) ≤ k - 1)
      calc hfun k = ∫ _x in Set.Ioc ((k : ℝ) - 1) (k : ℝ), hfun k := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp
        _ ≤ ∫ x in Set.Ioc ((k : ℝ) - 1) (k : ℝ), hfun x := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hh_int.integrableOn
              measurableSet_Ioc fun x hx => ?_
            refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
            have hx0 : 0 ≤ x := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ)), hx.1]
            nlinarith [hx.2]
    have hdisj : Set.PairwiseDisjoint (Spos : Set ℤ) (fun k => Set.Ioc ((k : ℝ) - 1) (k : ℝ)) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast (by omega : a ≤ b - 1)
        linarith [hxa.2, hxb.1]
      · have : (b : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (by omega : b ≤ a - 1)
        linarith [hxb.2, hxa.1]
    have hunion : (⋃ k ∈ Spos, Set.Ioc ((k : ℝ) - 1) (k : ℝ)) ⊆ Set.Ioi (R : ℝ) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨k, hk, hxk⟩
      have : (R : ℤ) < k := (Finset.mem_filter.mp hk).2
      have : (R : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : (R : ℤ) ≤ k - 1)
      exact lt_of_le_of_lt this hxk.1
    have hIoi : ∫ x in Set.Ioi (R : ℝ), hfun x ≤
        Real.sqrt (2 * Real.pi) * σ * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := by
      have hdom : ∀ x ∈ Set.Ioi (R : ℝ),
          hfun x ≤ Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) *
            Real.exp (-(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2) := by
        intro x hx
        have hRx : (R : ℝ) < x := Set.mem_Ioi.mp hx
        have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : (R : ℝ) ^ 2 + (x - (R : ℝ)) ^ 2 ≤ x ^ 2 := by nlinarith
        have h1 : -(R : ℝ) ^ 2 / (8 * σ ^ 2) + -(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2 =
            -((R : ℝ) ^ 2 + (x - (R : ℝ)) ^ 2) / (8 * σ ^ 2) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) *
          Real.exp (-(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2)) (Set.Ioi (R : ℝ)) volume := by
        have h1 := (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * σ ^ 2))).comp_sub_right (R : ℝ)
        exact (h1.const_mul _).integrableOn
      calc ∫ x in Set.Ioi (R : ℝ), hfun x
          ≤ ∫ x in Set.Ioi (R : ℝ), Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) *
              Real.exp (-(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2) :=
            setIntegral_mono_on hh_int.integrableOn hdom_int measurableSet_Ioi hdom
        _ = Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) *
              ∫ x in Set.Ioi (R : ℝ), Real.exp (-(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2) :=
            integral_const_mul _ _
        _ = Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) *
              ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * σ ^ 2)⁻¹ * u ^ 2) := by
            congr 1
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
            have hfn : Set.indicator (Set.Ioi (R : ℝ))
                (fun x : ℝ => Real.exp (-(8 * σ ^ 2)⁻¹ * (x - (R : ℝ)) ^ 2)) =
                fun x : ℝ => Set.indicator (Set.Ioi (0 : ℝ))
                  (fun u : ℝ => Real.exp (-(8 * σ ^ 2)⁻¹ * u ^ 2)) (x - (R : ℝ)) := by
              funext x
              by_cases hx : (R : ℝ) < x
              · have hx0 : (0 : ℝ) < x - (R : ℝ) := sub_pos.mpr hx
                simp [Set.indicator_of_mem, hx, hx0]
              · have hx0 : ¬ (0 : ℝ) < x - (R : ℝ) := by linarith
                simp [Set.indicator_of_notMem, hx, hx0]
            rw [hfn]
            exact integral_sub_right_eq_self _ (R : ℝ)
        _ = Real.sqrt (2 * Real.pi) * σ * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := by
            rw [integral_gaussian_Ioi ((8 * σ ^ 2)⁻¹), div_inv_eq_mul,
              show Real.pi * (8 * σ ^ 2) = (2 * Real.sqrt (2 * Real.pi) * σ) ^ 2 by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
              Real.sqrt_sq (by positivity)]
            ring
    calc ∑ k ∈ Spos, hfun k
        ≤ ∑ k ∈ Spos, ∫ x in Set.Ioc ((k : ℝ) - 1) (k : ℝ), hfun x := Finset.sum_le_sum hstep
      _ = ∫ x in ⋃ k ∈ Spos, Set.Ioc ((k : ℝ) - 1) (k : ℝ), hfun x :=
          (integral_biUnion_finset Spos (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hh_int.integrableOn)).symm
      _ ≤ ∫ x in Set.Ioi (R : ℝ), hfun x :=
          setIntegral_mono_set hh_int.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hunion)
      _ ≤ Real.sqrt (2 * Real.pi) * σ * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := hIoi
  have hpart1 : tail ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
      (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := by
    calc tail
        ≤ ∑ k ∈ (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < |k|),
            (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
              Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) :=
          Finset.sum_le_sum fun k _ => hα_bound k
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            ∑ k ∈ (Finset.Icc (-(Emax : ℤ)) (Emax : ℤ)).filter (fun k => (R : ℤ) < |k|),
              Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2)) := (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            (2 * ∑ k ∈ Spos, Real.exp (-(k : ℝ) ^ 2 / (8 * σ ^ 2))) := by rw [houter_split]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            (2 * (Real.sqrt (2 * Real.pi) * σ * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSpos_int (by norm_num)) (by positivity)
      _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := by ring
  have hpart2 : 2 ≤ R → tail ≤ 16 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.pi * σ ^ 2 *
      Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) := by
    intro hR2
    have hRreal : (2 : ℝ) ≤ (R : ℝ) := Nat.ofNat_le_cast.mpr hR2
    have hsq_diff : -((R : ℝ) ^ 2) / (8 * σ ^ 2) =
        -((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2) + (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) := by ring
    have hcoeff_bound : 2 * (1 + Real.sqrt (2 * Real.pi) * σ) * (Real.sqrt (2 * Real.pi) * σ) *
        Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) ≤ 16 * Real.pi * σ ^ 2 := by
      have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hprod_eq : 2 * (1 + Real.sqrt (2 * Real.pi) * σ) * (Real.sqrt (2 * Real.pi) * σ) =
          2 * Real.sqrt (2 * Real.pi) * σ + 4 * Real.pi * σ ^ 2 := by
        nlinarith [hsq2pi]
      rw [hprod_eq]
      have h2R1 : (3 : ℝ) ≤ 2 * (R : ℝ) - 1 := by linarith
      have hexp_le1 : Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have hexp_inv : Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) ≤ 8 * σ ^ 2 / 3 := by
        have hpos_x : 0 < (2 * (R : ℝ) - 1) / (8 * σ ^ 2) := by positivity
        have hle_exp : (2 * (R : ℝ) - 1) / (8 * σ ^ 2) ≤ Real.exp ((2 * (R : ℝ) - 1) / (8 * σ ^ 2)) :=
          by linarith [Real.add_one_le_exp ((2 * (R : ℝ) - 1) / (8 * σ ^ 2))]
        have h1 : Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) =
            (Real.exp ((2 * (R : ℝ) - 1) / (8 * σ ^ 2)))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        rw [h1]
        calc (Real.exp ((2 * (R : ℝ) - 1) / (8 * σ ^ 2)))⁻¹
            ≤ ((2 * (R : ℝ) - 1) / (8 * σ ^ 2))⁻¹ := inv_anti₀ hpos_x hle_exp
          _ = 8 * σ ^ 2 / (2 * (R : ℝ) - 1) := by rw [inv_div]
          _ ≤ 8 * σ ^ 2 / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2R1
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hterm1 : (2 * Real.sqrt (2 * Real.pi) * σ) *
          Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) ≤ 12 * Real.pi * σ ^ 2 := by
        rcases le_or_gt (1 / 2 : ℝ) σ with hσ_big | hσ_small
        · have h1 : 2 * Real.sqrt (2 * Real.pi) ≤ 6 * Real.pi := by
            have hsq : (2 * Real.sqrt (2 * Real.pi)) ^ 2 ≤ (6 * Real.pi) ^ 2 := by
              rw [mul_pow, hsq2pi]; nlinarith [hpi3]
            exact le_of_sq_le_sq hsq (by positivity)
          calc (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2))
              ≤ (2 * Real.sqrt (2 * Real.pi) * σ) * 1 :=
                mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
            _ = 2 * Real.sqrt (2 * Real.pi) * σ := mul_one _
            _ ≤ 6 * Real.pi * σ := by nlinarith
            _ ≤ 12 * Real.pi * σ ^ 2 := by
                have hσ_sq : σ ≤ 2 * σ ^ 2 := by nlinarith
                nlinarith [hpi3]
        · have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ Real.pi := by
            have hsq : Real.sqrt (2 * Real.pi) ^ 2 ≤ Real.pi ^ 2 := by rw [hsq2pi]; nlinarith [hpi3]
            exact le_of_sq_le_sq hsq Real.pi_pos.le
          calc (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2))
              ≤ (2 * Real.sqrt (2 * Real.pi) * σ) * (8 * σ ^ 2 / 3) :=
                mul_le_mul_of_nonneg_left hexp_inv (by positivity)
            _ = (16 / 3) * (Real.sqrt (2 * Real.pi) * σ) * σ ^ 2 := by ring
            _ ≤ (16 / 3) * (Real.pi * (1 / 2)) * σ ^ 2 := by
                have hmul : Real.sqrt (2 * Real.pi) * σ ≤ Real.pi * (1 / 2) :=
                  mul_le_mul hsqrt_le hσ_small.le hσ.le Real.pi_pos.le
                nlinarith [sq_nonneg σ]
            _ ≤ 12 * Real.pi * σ ^ 2 := by nlinarith [hpi3, sq_nonneg σ]
      have hterm2 : (4 * Real.pi * σ ^ 2) * Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2)) ≤
          4 * Real.pi * σ ^ 2 := by
        calc (4 * Real.pi * σ ^ 2) * Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2))
            ≤ (4 * Real.pi * σ ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ = 4 * Real.pi * σ ^ 2 := mul_one _
      linarith
    calc tail
        ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (1 + Real.sqrt (2 * Real.pi) * σ) *
            (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(R : ℝ) ^ 2 / (8 * σ ^ 2)) := hpart1
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * τ *
            (2 * (1 + Real.sqrt (2 * Real.pi) * σ) * (Real.sqrt (2 * Real.pi) * σ) *
              Real.exp (-(2 * (R : ℝ) - 1) / (8 * σ ^ 2))) *
            Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) := by
          rw [hsq_diff, Real.exp_add]; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * τ * (16 * Real.pi * σ ^ 2) *
            Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoeff_bound (by positivity)) (Real.exp_pos _).le
      _ = 16 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.pi * σ ^ 2 *
            Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) := by ring
  refine ⟨hpart1, hpart2, fun γ hγ hR2 hR_thresh => ?_⟩
  by_cases hτ0 : τ = 0
  · have h := hpart2 hR2
    rw [hτ0] at h
    simp only [mul_zero, zero_mul] at h
    exact h.trans hγ.le
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have hpow16 : (2 : ℝ) ^ ((n : ℝ) / 2 + 4) = 16 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num; ring
    set A : ℝ := 16 * (2 : ℝ) ^ ((n : ℝ) / 2) * τ * Real.pi * σ ^ 2
    have hApos : 0 < A := by positivity
    have hsub : Real.sqrt (8 * σ ^ 2 * Real.log (A / γ)) ≤ (R : ℝ) - 1 := by
      have hAeq : (2 : ℝ) ^ ((n : ℝ) / 2 + 4) * τ * Real.pi * σ ^ 2 / γ = A / γ := by
        rw [hpow16]
      rw [hAeq] at hR_thresh; linarith
    have hsq_R : 8 * σ ^ 2 * Real.log (A / γ) ≤ ((R : ℝ) - 1) ^ 2 := by
      by_cases hlog : 0 ≤ Real.log (A / γ)
      · have hmul : 0 ≤ 8 * σ ^ 2 * Real.log (A / γ) := mul_nonneg (by positivity) hlog
        have h1 : Real.sqrt (8 * σ ^ 2 * Real.log (A / γ)) ^ 2 ≤ ((R : ℝ) - 1) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * σ ^ 2 * Real.log (A / γ))]) hsub
        rwa [Real.sq_sqrt hmul] at h1
      · push Not at hlog
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog.le).trans (sq_nonneg _)
    have hexp_le : Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) ≤ γ / A := by
      have harg : -((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2) ≤ -Real.log (A / γ) := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        linarith
      calc Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2))
          ≤ Real.exp (-Real.log (A / γ)) := Real.exp_le_exp.mpr harg
        _ = (A / γ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hApos hγ)]
        _ = γ / A := inv_div A γ
    calc tail ≤ A * Real.exp (-((R : ℝ) - 1) ^ 2 / (8 * σ ^ 2)) := hpart2 hR2
      _ ≤ A * (γ / A) := mul_le_mul_of_nonneg_left hexp_le hApos.le
      _ = γ := mul_div_cancel₀ γ hApos.ne'

end NMRSubGaussianSparsity

/-! ## Section 3: Applications — Fermionic Chebyshev–Bessel Expansion (Sec. VII & App. E) -/

section FermionicChebyshevBessel

/-- Normalization factor `ξ_k = 1` for `k = 0`, `√2` for `k ≥ 1` (Appendix E, Eqs. E5–E6). -/
public noncomputable def chebXi (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

/-- Normalized Chebyshev function `T̃_k(t) = ξ_k T_k(t)` (Appendix E, Eqs. E5–E6). -/
public noncomputable def chebNormT (k : ℕ) (t : ℝ) : ℝ :=
  chebXi k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t

/-- Integral definition of the `k`-th Bessel function of the first kind (Appendix E, Eq. E11, p. 32):
`J_k(ω) = ((-i)^k / π) ∫_0^π cos(k τ) exp(i ω cos τ) dτ`. -/
public noncomputable def besselJ (k : ℕ) (ω : ℝ) : ℂ :=
  ((-Complex.I) ^ k / (Real.pi : ℂ)) *
    ∫ τ in (0 : ℝ)..Real.pi,
      ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ))

/-- **Chebyshev orthonormality (Appendix E, Eqs. E1–E6, p. 31)**:
1. `T_k(cos τ) = cos(k τ)` (Eq. E1);
2. Under the probability measure `μ̃ = (1/π) measureT` (`dμ̃(t) = dt / (π √(1 - t²))`), the
   normalized Chebyshev polynomials `T̃_k(t) = ξ_k T_k(t)` satisfy
   `(1/π) ∫ T̃_k(t) T̃_l(t) d measureT = δ_{kl}`. -/
public theorem chebyshev_orthonormality_eqE2_E6 :
    (∀ (k : ℕ) (τ : ℝ), (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos τ) = Real.cos (k * τ)) ∧
    (∀ k l : ℕ,
      (Real.pi)⁻¹ * ∫ t, chebNormT k t * chebNormT l t ∂Polynomial.Chebyshev.measureT =
        if k = l then 1 else 0) := by
  constructor
  · intro k τ
    simp [Polynomial.Chebyshev.T_real_cos]
  · intro k l
    have hpull : ∫ t, chebNormT k t * chebNormT l t ∂Polynomial.Chebyshev.measureT =
        chebXi k * chebXi l *
          ∫ t, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t *
            (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval t ∂Polynomial.Chebyshev.measureT := by
      have hfn : (fun t => chebNormT k t * chebNormT l t) =
          fun t => (chebXi k * chebXi l) *
            ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval t) := by
        funext t; unfold chebNormT; ring
      rw [hfn, integral_const_mul]
    rw [hpull]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [chebXi, ↓reduceIte, Int.natCast_zero,
          Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
        field_simp [Real.pi_pos.ne']
      · simp only [chebXi, hk0, ↓reduceIte]
        rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hk0,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [Real.pi_pos.ne']
    · simp only [hkl, ↓reduceIte]
      rw [Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkl]
      ring

/-- **Bessel parity identity (Appendix E, Eq. E13, p. 32)**:
`J_k(-ω) = (-1)^k J_k(ω)`. -/
public theorem besselJ_neg_eqE13 (k : ℕ) (ω : ℝ) :
    besselJ k (-ω) = (-1 : ℂ) ^ k * besselJ k ω := by
  unfold besselJ
  have hsub : ∫ τ in (0 : ℝ)..Real.pi,
      ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)) =
      (-1 : ℂ) ^ k * ∫ τ in (0 : ℝ)..Real.pi,
      ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ => ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)))
      Real.pi (a := 0) (b := Real.pi)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hcos_shift : Real.cos ((k : ℝ) * (Real.pi - τ)) = (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * τ) := by
      rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
    have hcos_pi : Real.cos (Real.pi - τ) = -Real.cos τ := Real.cos_pi_sub τ
    rw [hcos_shift, hcos_pi,
      show Complex.I * ((-ω : ℝ) : ℂ) * ((-Real.cos τ : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * (Real.cos τ : ℂ) by push_cast; ring]
    push_cast
    ring
  rw [hsub]
  ring

/-- **Exact Chebyshev expansion coefficients of `exp(-i ω t)` (Appendix E, Eqs. E8–E13, pp. 31–32)**:
`c̃_k = (1/π) ∫ T̃_k(t) exp(-i ω t) d measureT = i^k ξ_k J_k(-ω) = (-i)^k ξ_k J_k(ω)`. -/
public theorem chebyshev_exp_coeff_eqE8_E12 (k : ℕ) (ω : ℝ) :
    ((Real.pi : ℂ)⁻¹) * ∫ t, ((chebNormT k t : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
        ∂Polynomial.Chebyshev.measureT =
      Complex.I ^ k * (chebXi k : ℂ) * besselJ k (-ω) ∧
    Complex.I ^ k * (chebXi k : ℂ) * besselJ k (-ω) =
      (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω := by
  have h1 : ((Real.pi : ℂ)⁻¹) *
      ∫ t, ((chebNormT k t : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
        ∂Polynomial.Chebyshev.measureT =
      Complex.I ^ k * (chebXi k : ℂ) * besselJ k (-ω) := by
    have hre : ∫ t, chebNormT k t * Real.cos (ω * t) ∂Polynomial.Chebyshev.measureT =
        chebXi k * ∫ τ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * τ) * Real.cos (ω * Real.cos τ) := by
      rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
      simp_rw [chebNormT, Polynomial.Chebyshev.T_real_cos, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    have him : ∫ t, chebNormT k t * (-Real.sin (ω * t)) ∂Polynomial.Chebyshev.measureT =
        chebXi k * ∫ τ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * τ) * (-Real.sin (ω * Real.cos τ)) := by
      rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
      simp_rw [chebNormT, Polynomial.Chebyshev.T_real_cos, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    have hcont_re : ContinuousOn (fun t : ℝ => chebNormT k t * Real.cos (ω * t)) (Set.Icc (-1) 1) := by
      unfold chebNormT; fun_prop
    have hcont_im : ContinuousOn (fun t : ℝ => chebNormT k t * (-Real.sin (ω * t))) (Set.Icc (-1) 1) := by
      unfold chebNormT; fun_prop
    have hint_re : Integrable (fun t => chebNormT k t * Real.cos (ω * t)) Polynomial.Chebyshev.measureT :=
      Polynomial.Chebyshev.integrable_measureT hcont_re
    have hint_im : Integrable (fun t => chebNormT k t * (-Real.sin (ω * t))) Polynomial.Chebyshev.measureT :=
      Polynomial.Chebyshev.integrable_measureT hcont_im
    have hsplit_t : (fun t : ℝ => ((chebNormT k t : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
        fun t => ((chebNormT k t * Real.cos (ω * t) : ℝ) : ℂ) +
          Complex.I * ((chebNormT k t * (-Real.sin (ω * t)) : ℝ) : ℂ) := by
      funext t
      have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
          (Real.cos (ω * t) : ℂ) + Complex.I * (-Real.sin (ω * t) : ℂ) := by
        rw [show -Complex.I * (ω : ℂ) * (t : ℂ) = (((-(ω * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
    have hsplit_τ : (fun τ : ℝ => ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ))) =
        fun τ => ((Real.cos ((k : ℝ) * τ) * Real.cos (ω * Real.cos τ) : ℝ) : ℂ) +
          Complex.I * ((Real.cos ((k : ℝ) * τ) * (-Real.sin (ω * Real.cos τ)) : ℝ) : ℂ) := by
      funext τ
      have hexp : Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)) =
          (Real.cos (ω * Real.cos τ) : ℂ) + Complex.I * (-Real.sin (ω * Real.cos τ) : ℂ) := by
        rw [show Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ) =
            (((-(ω * Real.cos τ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
    have hLHS_int : ∫ t, ((chebNormT k t : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
        ∂Polynomial.Chebyshev.measureT =
        (chebXi k : ℂ) * ∫ τ in (0 : ℝ)..Real.pi,
          ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)) := by
      have hL : ∫ t, ((chebNormT k t : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
          ∂Polynomial.Chebyshev.measureT =
          ((∫ t, chebNormT k t * Real.cos (ω * t) ∂Polynomial.Chebyshev.measureT : ℝ) : ℂ) +
          Complex.I *
            ((∫ t, chebNormT k t * (-Real.sin (ω * t)) ∂Polynomial.Chebyshev.measureT : ℝ) : ℂ) := by
        rw [hsplit_t,
          MeasureTheory.integral_add (f := fun t => ((chebNormT k t * Real.cos (ω * t) : ℝ) : ℂ))
            (g := fun t => Complex.I * ((chebNormT k t * (-Real.sin (ω * t)) : ℝ) : ℂ))
            hint_re.ofReal (hint_im.ofReal.const_mul Complex.I),
          integral_const_mul,
          show ∫ a, ((chebNormT k a * Real.cos (ω * a) : ℝ) : ℂ) ∂Polynomial.Chebyshev.measureT =
              ((∫ t, chebNormT k t * Real.cos (ω * t) ∂Polynomial.Chebyshev.measureT : ℝ) : ℂ) from
            Complex.ofRealCLM.integral_comp_comm hint_re,
          show ∫ a, ((chebNormT k a * (-Real.sin (ω * a)) : ℝ) : ℂ) ∂Polynomial.Chebyshev.measureT =
              ((∫ t, chebNormT k t * (-Real.sin (ω * t)) ∂Polynomial.Chebyshev.measureT : ℝ) : ℂ) from
            Complex.ofRealCLM.integral_comp_comm hint_im]
      have hR : ∫ τ in (0 : ℝ)..Real.pi,
            ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)) =
          ((∫ τ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * τ) * Real.cos (ω * Real.cos τ) : ℝ) : ℂ) +
          Complex.I *
            ((∫ τ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * τ) * (-Real.sin (ω * Real.cos τ)) : ℝ) : ℂ) := by
        rw [hsplit_τ,
          intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
            (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      rw [hL, hR, hre, him]
      push_cast; ring
    rw [hLHS_int, besselJ]
    have hIpow : Complex.I ^ k * (-Complex.I) ^ k = 1 := by
      rw [← mul_pow]; simp
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    calc (Real.pi : ℂ)⁻¹ * ((chebXi k : ℂ) *
            ∫ τ in (0 : ℝ)..Real.pi, ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)))
        = (Complex.I ^ k * (-Complex.I) ^ k) * ((Real.pi : ℂ)⁻¹ * ((chebXi k : ℂ) *
            ∫ τ in (0 : ℝ)..Real.pi, ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ)))) := by
          rw [hIpow, one_mul]
      _ = Complex.I ^ k * (chebXi k : ℂ) *
            ((-Complex.I) ^ k / (Real.pi : ℂ) *
            ∫ τ in (0 : ℝ)..Real.pi, ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (Real.cos τ : ℂ))) := by
          field_simp [hpi_ne]
  have h2 : Complex.I ^ k * (chebXi k : ℂ) * besselJ k (-ω) =
      (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω := by
    rw [besselJ_neg_eqE13]
    have hmul : Complex.I ^ k * (-1 : ℂ) ^ k = (-Complex.I) ^ k := by
      rw [← mul_pow]; ring
    calc Complex.I ^ k * (chebXi k : ℂ) * ((-1 : ℂ) ^ k * besselJ k ω)
        = (Complex.I ^ k * (-1 : ℂ) ^ k) * (chebXi k : ℂ) * besselJ k ω := by ring
      _ = (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω := by rw [hmul]
  exact ⟨h1, h2⟩

private theorem wallis_sin_cos_integral_ratio (k r : ℕ) :
    ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * r) =
      (∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k)) *
      (((2 * r).factorial : ℝ) / ((4 : ℝ) ^ r * (r.factorial : ℝ))) *
      ((k.factorial : ℝ) / ((k + r).factorial : ℝ)) := by
  induction r generalizing k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ r ih =>
    have hsplit : ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * (r + 1)) =
        (∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * r)) -
        (∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * (k + 1)) * Real.cos τ ^ (2 * r)) := by
      have hpt : ∀ τ : ℝ, Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * (r + 1)) =
          Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * r) -
          Real.sin τ ^ (2 * (k + 1)) * Real.cos τ ^ (2 * r) := by
        intro τ
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega,
          pow_add, pow_add, Real.cos_sq']
        ring
      simp_rw [hpt]
      exact intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    rw [hsplit, ih k, ih (k + 1)]
    have hsin_succ : ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by
      rw [integral_sin_pow_even (n := k + 1), integral_sin_pow_even (n := k),
        Finset.prod_range_succ]
      ring
    rw [hsin_succ]
    have hfac1 : ((2 * (r + 1)).factorial : ℝ) =
        (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) * ((2 * r).factorial : ℝ) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac3 : ((k + (r + 1)).factorial : ℝ) = ((k : ℝ) + (r : ℝ) + 1) * ((k + r).factorial : ℝ) := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac4 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac5 : ((k + 1 + r).factorial : ℝ) = ((k : ℝ) + (r : ℝ) + 1) * ((k + r).factorial : ℝ) := by
      rw [show k + 1 + r = (k + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, hfac3, hfac4, hfac5, pow_succ]
    have hkr_ne : ((k : ℝ) + (r : ℝ) + 1) ≠ 0 := by positivity
    have h2k2_ne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hkrf_ne : ((k + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4r_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hkr_ne, h2k2_ne, hr1_ne, hrf_ne, hkrf_ne, h4r_ne]
    ring

private theorem integral_cos_mul_cos_pow_zero_pi (k m : ℕ) :
    (Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..Real.pi,
      ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m =
    if k ≤ m ∧ Even (m - k) then
      (((m.choose ((m - k) / 2) : ℕ) : ℂ) / (2 : ℂ) ^ m)
    else 0 := by
  have hint_exp : ∀ n : ℤ,
      ∫ τ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (n : ℂ) * (τ : ℂ)) +
          Complex.exp (-Complex.I * (n : ℂ) * (τ : ℂ))) =
        if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
    intro n
    have hcos : ∀ τ : ℝ, Complex.exp (Complex.I * (n : ℂ) * (τ : ℂ)) +
        Complex.exp (-Complex.I * (n : ℂ) * (τ : ℂ)) = ((2 * Real.cos ((n : ℝ) * τ) : ℝ) : ℂ) := by
      intro τ
      rw [show Complex.I * (n : ℂ) * (τ : ℂ) = (((n : ℝ) * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -Complex.I * (n : ℂ) * (τ : ℂ) = ((-((n : ℝ) * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp; ring
    simp_rw [hcos, intervalIntegral.integral_ofReal]
    by_cases hn : n = 0
    · subst hn; simp [mul_comm]
    · simp only [hn, ↓reduceIte]
      have hderiv : ∫ τ in (0 : ℝ)..Real.pi, 2 * Real.cos ((n : ℝ) * τ) = 0 := by
        have hF : ∀ τ ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (fun x : ℝ => (2 / (n : ℝ)) * Real.sin ((n : ℝ) * x))
              (2 * Real.cos ((n : ℝ) * τ)) τ := by
          intro τ _
          have h1 := ((Real.hasDerivAt_sin ((n : ℝ) * τ)).comp τ
            ((hasDerivAt_id τ).const_mul (n : ℝ))).const_mul (2 / (n : ℝ))
          have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
          have hval : (2 / (n : ℝ)) * (Real.cos ((n : ℝ) * τ) * (n : ℝ)) =
              2 * Real.cos ((n : ℝ) * τ) := by
            field_simp [hn']
          simpa only [Function.comp_def, mul_one, hval] using h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
        have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := by
          simp [Real.sin_int_mul_pi]
        simp [hsin_pi]
      rw [hderiv]; simp
  have hcos_exp : ∀ τ : ℝ, ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m =
      (1 / (2 : ℂ) ^ (m + 1)) * ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℂ) *
        (Complex.exp (Complex.I * (((m : ℤ) - 2 * (j : ℤ) + (k : ℤ) : ℤ) : ℂ) * (τ : ℂ)) +
         Complex.exp (Complex.I * (((m : ℤ) - 2 * (j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (τ : ℂ))) := by
    intro τ
    have hc1 : ((Real.cos τ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (τ : ℂ)) + Complex.exp (-Complex.I * (τ : ℂ))) / 2 := by
      rw [show Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I by ring,
        show -Complex.I * (τ : ℂ) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp; ring
    have hck : ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) +
          Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) / 2 := by
      rw [show Complex.I * (k : ℂ) * (τ : ℂ) = (((k : ℝ) * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -Complex.I * (k : ℂ) * (τ : ℂ) = ((-((k : ℝ) * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp; ring
    rw [hc1, div_pow, add_pow, hck]
    rw [show ((Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) +
          Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) / 2) *
          ((∑ j ∈ Finset.range (m + 1), Complex.exp (Complex.I * (τ : ℂ)) ^ j *
            Complex.exp (-Complex.I * (τ : ℂ)) ^ (m - j) * (m.choose j : ℂ)) / 2 ^ m) =
        (1 / (2 : ℂ) ^ (m + 1)) * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
          ((Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) +
            Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) *
            (Complex.exp (Complex.I * (τ : ℂ)) ^ j * Complex.exp (-Complex.I * (τ : ℂ)) ^ (m - j))) by
      rw [div_mul_div_comm, ← pow_succ', Finset.mul_sum, Finset.mul_sum, div_eq_mul_inv, mul_comm _ ((2 : ℂ) ^ (m + 1))⁻¹,
        one_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring]
    congr 1
    -- Flip index j ↦ m - j so the exponent is m - 2j instead of 2j - m
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    have hsub2 : m - (m - j) = j := by omega
    rw [hsub1, hsub2, Nat.choose_symm hjm]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1
      have hcast : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub hjm
      rw [hcast]; push_cast; ring
    · congr 1
      have hcast : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub hjm
      rw [hcast]; push_cast; ring
  have hcos_pair : ∀ τ : ℝ, ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m =
      (1 / (2 : ℂ) ^ (m + 1)) * ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℂ) *
        (Complex.exp (Complex.I * (((m : ℤ) - 2 * (j : ℤ) + (k : ℤ) : ℤ) : ℂ) * (τ : ℂ)) +
         Complex.exp (-Complex.I * (((m : ℤ) - 2 * (j : ℤ) + (k : ℤ) : ℤ) : ℂ) * (τ : ℂ))) := by
    intro τ
    rw [hcos_exp τ]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    rw [hsub1, Nat.choose_symm hjm]
    congr 1
    congr 1
    have hcast : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := Int.ofNat_sub hjm
    have hcastC : (((m : ℤ) - 2 * ((m - j : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℂ) =
        -(((m : ℤ) - 2 * (j : ℤ) + (k : ℤ) : ℤ) : ℂ) := by
      rw [hcast]; push_cast; ring
    rw [hcastC]; ring
  simp_rw [hcos_pair]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, hint_exp]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hcancel : (Real.pi : ℂ)⁻¹ * ((1 / (2 : ℂ) ^ (m + 1)) *
        ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℂ) *
          if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) =
        (1 / (2 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1),
          if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then ((m.choose j : ℕ) : ℂ) else 0 := by
      have hrewrite : ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℂ) *
            (if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) =
          (2 * (Real.pi : ℂ)) * ∑ j ∈ Finset.range (m + 1),
            if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then ((m.choose j : ℕ) : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hrewrite, pow_succ]
      field_simp [hpi_ne]
    rw [hcancel]
    split_ifs with hcond
    · obtain ⟨hkm, r, hr⟩ := hcond
      have hr_eq : (m - k) / 2 = r := by omega
      set j₀ : ℕ := m - r
      have hj₀_mem : j₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hiff : ∀ j ∈ Finset.range (m + 1),
          ((m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0) ↔ j = j₀ := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        omega
      have hsum_eq : ∑ j ∈ Finset.range (m + 1),
            (if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then ((m.choose j : ℕ) : ℂ) else 0) =
          ((m.choose j₀ : ℕ) : ℂ) := by
        calc ∑ j ∈ Finset.range (m + 1),
              (if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then ((m.choose j : ℕ) : ℂ) else 0)
            = ∑ j ∈ Finset.range (m + 1),
                if j = j₀ then ((m.choose j : ℕ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [hiff j hj]
          _ = ((m.choose j₀ : ℕ) : ℂ) := by simp [hj₀_mem]
      rw [hsum_eq, show m.choose j₀ = m.choose r from Nat.choose_symm (by omega), hr_eq]
      ring
    · have hsum_zero : ∑ j ∈ Finset.range (m + 1),
            (if (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) = 0 then ((m.choose j : ℕ) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : (m : ℤ) - 2 * (j : ℤ) + (k : ℤ) ≠ 0 := by
          intro heq
          apply hcond
          refine ⟨by omega, m - j, by omega⟩
        simp [hne]
      rw [hsum_zero, mul_zero]
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi

private theorem integral_sin_pow_two_mul_pos (k : ℕ) :
    0 < ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by
  have hcont : Continuous (fun τ : ℝ => Real.sin τ ^ (2 * k)) := by fun_prop
  have hnonneg : ∀ τ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ Real.sin τ ^ (2 * k) := fun τ _ => by
    rw [pow_mul]; positivity
  have hpos_mid : 0 < Real.sin (Real.pi / 2) ^ (2 * k) := by
    rw [Real.sin_pi_div_two, one_pow]; norm_num
  exact intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn hnonneg
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpos_mid⟩

private theorem integral_sin_pow_mul_cos_pow_odd_zero (k r : ℕ) :
    ∫ τ in (0 : ℝ)..Real.pi, Real.cos τ ^ (2 * r + 1) * Real.sin τ ^ (2 * k) = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ => Real.cos τ ^ (2 * r + 1) * Real.sin τ ^ (2 * k)) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero] at hcomp
  have hneg : ∫ τ in (0 : ℝ)..Real.pi,
        Real.cos (Real.pi - τ) ^ (2 * r + 1) * Real.sin (Real.pi - τ) ^ (2 * k) =
      -(∫ τ in (0 : ℝ)..Real.pi, Real.cos τ ^ (2 * r + 1) * Real.sin τ ^ (2 * k)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [Real.cos_pi_sub, Real.sin_pi_sub, pow_succ, pow_mul, neg_sq]
    ring
  linarith

private theorem summable_pow_div_factorial_real (x : ℝ) :
    Summable fun m : ℕ => x ^ m / (m.factorial : ℝ) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  exact h.summable

private theorem besselJ_term_summable_norm (k : ℕ) (ω : ℝ) :
    Summable fun r : ℕ =>
      ‖((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r)‖ := by
  have hdom : Summable fun r : ℕ =>
      (|ω| / 2) ^ k * (((|ω| / 2) ^ 2) ^ r / (r.factorial : ℝ)) :=
    (summable_pow_div_factorial_real ((|ω| / 2) ^ 2)).mul_left ((|ω| / 2) ^ k)
  refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
  have hnorm_eq :
      ‖((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r)‖ =
      (|ω| / 2) ^ (k + 2 * r) / ((r.factorial : ℝ) * ((k + r).factorial : ℝ)) := by
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    ring
  rw [hnorm_eq, pow_add, pow_mul]
  have hkr1 : (1 : ℝ) ≤ ((k + r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + r)
  have hrf : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hkrf : (0 : ℝ) < ((k + r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + r))
  have hnum_nn : 0 ≤ (|ω| / 2) ^ k * ((|ω| / 2) ^ 2) ^ r := by positivity
  calc (|ω| / 2) ^ k * ((|ω| / 2) ^ 2) ^ r / ((r.factorial : ℝ) * ((k + r).factorial : ℝ))
      ≤ (|ω| / 2) ^ k * ((|ω| / 2) ^ 2) ^ r / ((r.factorial : ℝ) * 1) := by
        gcongr
    _ = (|ω| / 2) ^ k * (((|ω| / 2) ^ 2) ^ r / (r.factorial : ℝ)) := by ring

/-- **Power-series and Poisson-integral representations of `J_k(ω)` (Appendix E, Eqs. E11–E15)**:
1. `J_k(ω) = ∑_{r=0}^∞ ((-1)^r / (r! (k+r)!)) (ω/2)^{k + 2r}`;
2. Poisson's integral representation:
   `J_k(ω) = ((ω/2)^k / (k! ∫_0^π sin^{2k} τ dτ)) ∫_0^π exp(i ω cos τ) sin^{2k} τ dτ`. -/
public theorem besselJ_hasSum_and_poisson_eq (k : ℕ) (ω : ℝ) :
    HasSum (fun r : ℕ =>
      ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r)) (besselJ k ω) ∧
    besselJ k ω =
      ((ω : ℂ) / 2) ^ k / (((k.factorial : ℂ)) *
        ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ)) *
        ∫ τ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) := by
  have hterm_sum : Summable (fun r : ℕ =>
      ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r)) :=
    (besselJ_term_summable_norm k ω).of_norm
  -- Helper: expand `∫_0^π g(τ) exp(i ω cos τ) dτ = ∑' m, ∫_0^π g(τ) (i ω cos τ)^m / m! dτ`
  have hexpand : ∀ (g : ℝ → ℂ), Continuous g → (∀ τ, ‖g τ‖ ≤ 1) →
      ∫ τ in (0 : ℝ)..Real.pi, g τ * Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) =
      ∑' m : ℕ, ∫ τ in (0 : ℝ)..Real.pi,
        g τ * ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ)) := by
    intro g hg hg1
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
    let F : ℕ → ℝ → ℂ := fun m τ =>
      g τ * ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ))
    have hF_point : ∀ τ : ℝ,
        g τ * Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) = ∑' m : ℕ, F m τ := by
      intro τ
      have hexp : HasSum (fun m : ℕ =>
          (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ))
          (Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) _
      exact (hexp.mul_left (g τ)).tsum_eq.symm
    have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := fun m =>
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi).1
    have hF_norm_le : ∀ m : ℕ, ∫ τ, ‖F m τ‖ ∂μ ≤ Real.pi * (|ω| ^ m / (m.factorial : ℝ)) := by
      intro m
      have hpt : ∀ τ : ℝ, ‖F m τ‖ ≤ |ω| ^ m / (m.factorial : ℝ) := by
        intro τ
        dsimp only [F]
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_natCast]
        have hcos1 : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
        have hpow_le : (|ω| * |Real.cos τ|) ^ m ≤ |ω| ^ m := by
          calc (|ω| * |Real.cos τ|) ^ m ≤ (|ω| * 1) ^ m := by gcongr
            _ = |ω| ^ m := by rw [mul_one]
        calc ‖g τ‖ * ((|ω| * |Real.cos τ|) ^ m / (m.factorial : ℝ))
            ≤ 1 * (|ω| ^ m / (m.factorial : ℝ)) := by gcongr; exact hg1 τ
          _ = |ω| ^ m / (m.factorial : ℝ) := one_mul _
      have hconst_int : MeasureTheory.Integrable (fun _ : ℝ => |ω| ^ m / (m.factorial : ℝ)) μ :=
        MeasureTheory.integrable_const _
      calc ∫ τ, ‖F m τ‖ ∂μ
          ≤ ∫ _ : ℝ, (|ω| ^ m / (m.factorial : ℝ)) ∂μ :=
            MeasureTheory.integral_mono (hF_int m).norm hconst_int hpt
        _ = (μ Set.univ).toReal * (|ω| ^ m / (m.factorial : ℝ)) := by
            rw [MeasureTheory.integral_const, smul_eq_mul]; rfl
        _ = Real.pi * (|ω| ^ m / (m.factorial : ℝ)) := by
            rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal Real.pi_pos.le]
    have hF_sum : Summable fun m : ℕ => ∫ τ, ‖F m τ‖ ∂μ :=
      ((summable_pow_div_factorial_real |ω|).mul_left Real.pi).of_nonneg_of_le
        (fun m => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hF_norm_le
    have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have htsum_eq : ∫ τ, (∑' m : ℕ, F m τ) ∂μ = ∑' m : ℕ, ∫ τ, F m τ ∂μ := hhas.tsum_eq.symm
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, hF_point]
    exact htsum_eq
  -- Part 1: power series of `besselJ k ω`
  have hpart1_eq : besselJ k ω =
      ∑' r : ℕ, ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r) := by
    unfold besselJ
    rw [hexpand (fun τ => ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ)) (by fun_prop) (fun τ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)]
    rw [← tsum_mul_left]
    have hsimp_m : ∀ m : ℕ,
        ((-Complex.I) ^ k / (Real.pi : ℂ)) * ∫ τ in (0 : ℝ)..Real.pi,
          ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
            ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ)) =
        if k ≤ m ∧ Even (m - k) then
          ((-1 : ℂ) ^ ((m - k) / 2) /
            ((((m - k) / 2).factorial : ℂ) * ((k + (m - k) / 2).factorial : ℂ))) *
            ((ω : ℂ) / 2) ^ m
        else 0 := by
      intro m
      have hpull : ∫ τ in (0 : ℝ)..Real.pi,
          ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) *
            ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ)) =
          ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) *
            ∫ τ in (0 : ℝ)..Real.pi,
              ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [mul_pow]; ring
      rw [hpull]
      have hrearr : ((-Complex.I) ^ k / (Real.pi : ℂ)) *
            (((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) *
              ∫ τ in (0 : ℝ)..Real.pi,
                ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m) =
          ((-Complex.I) ^ k * (Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..Real.pi,
              ((Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) * ((Real.cos τ : ℝ) : ℂ) ^ m) := by ring
      rw [hrearr, integral_cos_mul_cos_pow_zero_pi k m]
      split_ifs with hcond
      · obtain ⟨hkm, r, hr⟩ := hcond
        have hr_eq : (m - k) / 2 = r := by omega
        have hm_eq : m = k + 2 * r := by omega
        have hkr_sub : m - r = k + r := by omega
        rw [hr_eq]
        have hchoose : ((m.choose r : ℕ) : ℂ) * ((r.factorial : ℂ) * ((k + r).factorial : ℂ)) =
            (m.factorial : ℂ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial (show r ≤ m by omega)
          rw [hkr_sub, mul_assoc] at hnat
          exact_mod_cast hnat
        have hpowI : (-Complex.I) ^ k * Complex.I ^ m = (-1 : ℂ) ^ r := by
          rw [hm_eq, pow_add, ← mul_assoc, ← mul_pow, show (-Complex.I) * Complex.I = 1 by
            rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow, one_mul, pow_mul, Complex.I_sq]
        have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hrf_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hkrf_ne : ((k + r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))
        rw [mul_pow, div_pow]
        calc ((-Complex.I) ^ k * (Complex.I ^ m * (ω : ℂ) ^ m) / (m.factorial : ℂ)) *
              ((m.choose r : ℂ) / (2 : ℂ) ^ m)
            = (((-Complex.I) ^ k * Complex.I ^ m) * ((m.choose r : ℂ) / (m.factorial : ℂ))) *
                ((ω : ℂ) ^ m / (2 : ℂ) ^ m) := by ring
          _ = ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
                ((ω : ℂ) ^ m / (2 : ℂ) ^ m) := by
              rw [hpowI]
              congr 1
              rw [← mul_div_assoc, div_eq_div_iff hmf_ne (mul_ne_zero hrf_ne hkrf_ne)]
              linear_combination ((-1 : ℂ) ^ r) * hchoose
      · ring
    simp_rw [hsimp_m]
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => k + 2 * r.1) ?_ ?_ ?_
    · intro r₁ r₂ h; apply Subtype.ext; dsimp at h; omega
    · intro m hm
      rw [Function.mem_support] at hm
      by_cases hcond : k ≤ m ∧ Even (m - k)
      · obtain ⟨hkm, r, hr⟩ := hcond
        have hr_ne : ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
            ((ω : ℂ) / 2) ^ (k + 2 * r) ≠ 0 := by
          intro hzero
          apply hm
          split_ifs
          · rw [show (m - k) / 2 = r by omega, show m = k + 2 * r by omega]
            exact hzero
          · rfl
        exact ⟨⟨r, hr_ne⟩, by dsimp; omega⟩
      · exfalso; apply hm; simp [hcond]
    · intro r
      split_ifs with hcond
      · rw [show (k + 2 * r.1 - k) / 2 = r.1 by omega]
      · exfalso; exact hcond ⟨by omega, r.1, by omega⟩
  -- Part 2: Poisson integral equals the exact same power series
  have hpart2_eq :
      ((ω : ℂ) / 2) ^ k / (((k.factorial : ℂ)) *
        ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ)) *
        ∫ τ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) =
      ∑' r : ℕ, ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
        ((ω : ℂ) / 2) ^ (k + 2 * r) := by
    have hcomm : ∫ τ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) =
        ∫ τ in (0 : ℝ)..Real.pi,
          ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) :=
      intervalIntegral.integral_congr fun τ _ => mul_comm _ _
    rw [hcomm, hexpand (fun τ => ((Real.sin τ ^ (2 * k) : ℝ) : ℂ)) (by fun_prop) (fun τ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one τ))]
    rw [← tsum_mul_left]
    have hsin_pos : 0 < ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) :=
      integral_sin_pow_two_mul_pos k
    have hsin_ne : ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    have hsimp_m : ∀ m : ℕ,
        ((ω : ℂ) / 2) ^ k / (((k.factorial : ℂ)) *
          ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..Real.pi,
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ)) =
        if Even m then
          ((-1 : ℂ) ^ (m / 2) /
            (((m / 2).factorial : ℂ) * ((k + m / 2).factorial : ℂ))) *
            ((ω : ℂ) / 2) ^ (k + m)
        else 0 := by
      intro m
      have hpull : ∫ τ in (0 : ℝ)..Real.pi,
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) ^ m / (m.factorial : ℂ)) =
          ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((∫ τ in (0 : ℝ)..Real.pi, Real.cos τ ^ m * Real.sin τ ^ (2 * k) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        push_cast; rw [mul_pow]; ring
      rw [hpull]
      by_cases hm : Even m
      · simp only [hm, ↓reduceIte]
        obtain ⟨r, hr⟩ := hm
        have hm_eq : m = 2 * r := by omega
        rw [hm_eq, show (2 * r) / 2 = r by omega]
        have hwallis : ((∫ τ in (0 : ℝ)..Real.pi,
              Real.cos τ ^ (2 * r) * Real.sin τ ^ (2 * k) : ℝ) : ℂ) =
            ((((2 * r).factorial : ℂ) / ((4 : ℂ) ^ r * (r.factorial : ℂ))) *
              ((k.factorial : ℂ) / ((k + r).factorial : ℂ))) *
              ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ) := by
          have hw := wallis_sin_cos_integral_ratio k r
          have hreal : ∫ τ in (0 : ℝ)..Real.pi, Real.cos τ ^ (2 * r) * Real.sin τ ^ (2 * k) =
              ((((2 * r).factorial : ℝ) / ((4 : ℝ) ^ r * (r.factorial : ℝ))) *
                ((k.factorial : ℝ) / ((k + r).factorial : ℝ))) *
                ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by
            have hcomm' : ∫ τ in (0 : ℝ)..Real.pi, Real.cos τ ^ (2 * r) * Real.sin τ ^ (2 * k) =
                ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) * Real.cos τ ^ (2 * r) :=
              intervalIntegral.integral_congr fun τ _ => mul_comm _ _
            rw [hcomm', hw]; ring
          rw [hreal]; push_cast; rfl
        rw [hwallis]
        have hpowI : Complex.I ^ (2 * r) = (-1 : ℂ) ^ r := by rw [pow_mul, Complex.I_sq]
        have h4r : (4 : ℂ) ^ r = (2 : ℂ) ^ (2 * r) := by rw [pow_mul]; norm_num
        have h2rf_ne : ((2 * r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrf_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hkrf_ne : ((k + r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2r_ne : (2 : ℂ) ^ (2 * r) ≠ 0 := by positivity
        rw [mul_pow, hpowI, h4r, pow_add, div_pow, div_pow]
        field_simp [hsin_ne, h2rf_ne, hrf_ne, hkf_ne, hkrf_ne, h2r_ne]
      · simp only [hm, ↓reduceIte]
        have hodd : ∃ r, m = 2 * r + 1 := by
          rcases Nat.even_or_odd m with he | ho
          · exact absurd he hm
          · exact ho
        obtain ⟨r, rfl⟩ := hodd
        rw [integral_sin_pow_mul_cos_pow_odd_zero k r]
        simp
    simp_rw [hsimp_m]
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => 2 * r.1) ?_ ?_ ?_
    · intro r₁ r₂ h; apply Subtype.ext; dsimp at h; omega
    · intro m hm
      rw [Function.mem_support] at hm
      by_cases he : Even m
      · obtain ⟨r, hr⟩ := he
        have hr_ne : ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
            ((ω : ℂ) / 2) ^ (k + 2 * r) ≠ 0 := by
          intro hzero
          apply hm
          split_ifs
          · rw [show m / 2 = r by omega, show m = 2 * r by omega]
            exact hzero
          · rfl
        exact ⟨⟨r, hr_ne⟩, by dsimp; omega⟩
      · exfalso; apply hm; simp [he]
    · intro r
      split_ifs with he
      · rw [show (2 * r.1) / 2 = r.1 by omega]
      · exfalso; exact he ⟨r.1, by omega⟩
  exact ⟨hpart1_eq ▸ hterm_sum.hasSum, hpart1_eq.trans hpart2_eq.symm⟩

/-- **Bessel bound Eq. (E15), Stirling factorial lower bound, and Lemma 21 (Eq. E14, pp. 18 & 32)**:
1. `‖J_k(ω)‖ ≤ (1 / k!) · (|ω| / 2)^k` (Eq. E15) for all `k : ℕ, ω : ℝ`;
2. `(k / e)^k ≤ k!` for all `k : ℕ`;
3. `‖J_k(ω)‖ ≤ (e |ω| / (2 k))^k` for all `k ≥ 1, ω : ℝ` (Lemma 21, Eq. E14). -/
public theorem besselJ_bound_eqE15_and_stirling_lemma21 :
    (∀ (k : ℕ) (ω : ℝ), ‖besselJ k ω‖ ≤ (1 / (k.factorial : ℝ)) * (|ω| / 2) ^ k) ∧
    (∀ k : ℕ, ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ)) ∧
    (∀ (k : ℕ) (ω : ℝ), 1 ≤ k → ‖besselJ k ω‖ ≤ (Real.exp 1 * |ω| / (2 * (k : ℝ))) ^ k) := by
  have heqE15 : ∀ (k : ℕ) (ω : ℝ), ‖besselJ k ω‖ ≤ (1 / (k.factorial : ℝ)) * (|ω| / 2) ^ k := by
    intro k ω
    rw [(besselJ_hasSum_and_poisson_eq k ω).2]
    have hsin_pos : 0 < ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) :=
      integral_sin_pow_two_mul_pos k
    have hint_norm :
        ‖∫ τ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
            ((Real.sin τ ^ (2 * k) : ℝ) : ℂ)‖ ≤
        ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by
      calc ‖∫ τ in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
              ((Real.sin τ ^ (2 * k) : ℝ) : ℂ)‖
          ≤ ∫ τ in (0 : ℝ)..Real.pi,
              ‖Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
                ((Real.sin τ ^ (2 * k) : ℝ) : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
        _ = ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by
            refine intervalIntegral.integral_congr fun τ _ => ?_
            rw [norm_mul, show Complex.I * (ω : ℂ) * (Real.cos τ : ℂ) =
              (((ω * Real.cos τ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by rw [pow_mul]; positivity)]
    have hpre_norm :
        ‖((ω : ℂ) / 2) ^ k / (((k.factorial : ℂ)) *
          ((∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) : ℝ) : ℂ))‖ =
        (|ω| / 2) ^ k / ((k.factorial : ℝ) * ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k)) := by
      rw [norm_div, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
        norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsin_pos]
    rw [norm_mul, hpre_norm]
    calc (|ω| / 2) ^ k / ((k.factorial : ℝ) * ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k)) *
          ‖∫ τ in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (ω : ℂ) * (Real.cos τ : ℂ)) *
              ((Real.sin τ ^ (2 * k) : ℝ) : ℂ)‖
        ≤ (|ω| / 2) ^ k / ((k.factorial : ℝ) * ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k)) *
            ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ ^ (2 * k) := by gcongr
      _ = (1 / (k.factorial : ℝ)) * (|ω| / 2) ^ k := by
          field_simp [hsin_pos.ne']
  have hstirling : ∀ k : ℕ, ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    intro k
    have hterm_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hsingle.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
    have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_pow] at hterm_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 := (div_le_iff₀ hkf).mp hterm_le
    linarith
  refine ⟨heqE15, hstirling, fun k ω hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hinv_le : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    have h1 := hstirling k
    have hpos_lhs : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
    calc (1 : ℝ) / (k.factorial : ℝ)
        ≤ 1 / ((k : ℝ) / Real.exp 1) ^ k := one_div_le_one_div_of_le hpos_lhs h1
      _ = (Real.exp 1 / (k : ℝ)) ^ k := by
          rw [div_pow, div_pow, one_div_div]
  calc ‖besselJ k ω‖
      ≤ (1 / (k.factorial : ℝ)) * (|ω| / 2) ^ k := heqE15 k ω
    _ ≤ (Real.exp 1 / (k : ℝ)) ^ k * (|ω| / 2) ^ k := by gcongr
    _ = (Real.exp 1 * |ω| / (2 * (k : ℝ))) ^ k := by rw [← mul_pow]; congr 1; ring

/-- **Repaired Chebyshev–Bessel (Jacobi–Anger) expansion (Lemma 20, Eq. 143, Eqs. E7–E13) and
Confirmed Erratum `e003`**:
1. Repaired expansion for `exp(-i ω t)` on `t ∈ [-1, 1]`:
   `exp(-i ω t) = ∑_{k=0}^∞ (-i)^k ξ_k J_k(ω) T̃_k(t)` (with `(-i)^k`, NOT `i^k`).
2. The printed series `∑_{k=0}^∞ i^k ξ_k J_k(ω) T̃_k(t)` actually converges to `exp(+i ω t)`.
3. **Confirmed Erratum `e003`**: At `ω = 1, t = 1`, `exp(+i) ≠ exp(-i)`, and for `k = 1, ω = 1`,
   `J_1(1) ≠ 0`, so the printed `k = 1` coefficient `i √2 J_1(1)` strictly differs from the
   true coefficient `(-i) √2 J_1(1)`. -/
public theorem chebyshev_expansion_lemma20_and_erratum_e003 :
    (∀ (ω : ℝ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasSum (fun k : ℕ =>
        (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ))
        (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))) ∧
    (∀ (ω : ℝ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasSum (fun k : ℕ =>
        Complex.I ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ))
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) ∧
    (Complex.exp (Complex.I * (1 : ℂ) * (1 : ℂ)) ≠
      Complex.exp (-Complex.I * (1 : ℂ) * (1 : ℂ)) ∧
      besselJ 1 1 ≠ 0 ∧
      Complex.I ^ 1 * (chebXi 1 : ℂ) * besselJ 1 1 ≠
        (-Complex.I) ^ 1 * (chebXi 1 : ℂ) * besselJ 1 1) := by
  have hrepaired : ∀ (ω : ℝ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasSum (fun k : ℕ =>
        (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ))
        (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by
    intro ω t ht
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
    set u : ℂ := -Complex.I * ((ω : ℂ) / 2) * Complex.exp (Complex.I * (θ : ℂ))
    set v : ℂ := -Complex.I * ((ω : ℂ) / 2) * Complex.exp (-Complex.I * (θ : ℂ))
    have huv : u + v = -Complex.I * (ω : ℂ) * (t : ℂ) := by
      have hsum_exp : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
          2 * (t : ℂ) := by
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          hcosθ]
        ring
      calc u + v = -Complex.I * ((ω : ℂ) / 2) *
            (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by ring
        _ = -Complex.I * ((ω : ℂ) / 2) * (2 * (t : ℂ)) := by rw [hsum_exp]
        _ = -Complex.I * (ω : ℂ) * (t : ℂ) := by ring
    let fu : ℕ → ℂ := fun a => u ^ a / (a.factorial : ℂ)
    let fv : ℕ → ℂ := fun b => v ^ b / (b.factorial : ℂ)
    have hu_has : HasSum fu (Complex.exp u) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) u
    have hv_has : HasSum fv (Complex.exp v) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) v
    have hu_norm : Summable fun a : ℕ => ‖fu a‖ := by
      have h : (fun a : ℕ => ‖fu a‖) = fun a : ℕ => ‖u‖ ^ a / (a.factorial : ℝ) := by
        funext a; simp [fu]
      rw [h]; exact summable_pow_div_factorial_real ‖u‖
    have hv_norm : Summable fun b : ℕ => ‖fv b‖ := by
      have h : (fun b : ℕ => ‖fv b‖) = fun b : ℕ => ‖v‖ ^ b / (b.factorial : ℝ) := by
        funext b; simp [fv]
      rw [h]; exact summable_pow_div_factorial_real ‖v‖
    let F : ℕ × ℕ → ℂ := fun p => fu p.1 * fv p.2
    have hF_sum : Summable F :=
      summable_mul_of_summable_norm (f := fu) (g := fv) hu_norm hv_norm
    have hF_has : HasSum F (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by
      have htsum : ∑' p : ℕ × ℕ, F p = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
        rw [← huv, Complex.exp_add, ← hu_has.tsum_eq, ← hv_has.tsum_eq]
        exact (tsum_mul_tsum_of_summable_norm (f := fu) (g := fv) hu_norm hv_norm).symm
      rw [← htsum]
      exact hF_sum.hasSum
    let g : ℕ × ℕ → ℕ := fun p => max p.1 p.2 - min p.1 p.2
    have hfib := hF_has.tsum_fiberwise g
    -- Identify each fiber sum with `(-I)^k * ξ_k * J_k(ω) * T̃_k(t)`
    have hfib_eq : ∀ k : ℕ,
        (∑' p : g ⁻¹' {k}, F p) =
          (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ) := by
      intro k
      have hT_eval : (chebNormT k t : ℂ) = (chebXi k : ℂ) * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
        unfold chebNormT
        rw [← hcosθ, chebyshev_orthonormality_eqE2_E6.1 k θ]
        push_cast; rfl
      have hJ_tsum := (besselJ_hasSum_and_poisson_eq k ω).1.tsum_eq
      -- Helper formula for `F (r + k, r)` and `F (r, r + k)`
      have hF_pos : ∀ r : ℕ, F (r + k, r) =
          ((-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
            (((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
              ((ω : ℂ) / 2) ^ (k + 2 * r)) := by
        intro r
        dsimp only [F, fu, fv, u, v]
        rw [mul_pow (-Complex.I * ((ω : ℂ) / 2)) (Complex.exp (Complex.I * (θ : ℂ))) (r + k),
          mul_pow (-Complex.I * ((ω : ℂ) / 2)) (Complex.exp (-Complex.I * (θ : ℂ))) r,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp_mul : Complex.exp (((r + k : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp ((r : ℂ) * (-Complex.I * (θ : ℂ))) =
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hpow_uv : (-Complex.I * ((ω : ℂ) / 2)) ^ (r + k) * (-Complex.I * ((ω : ℂ) / 2)) ^ r =
            (-Complex.I) ^ k * (-1 : ℂ) ^ r * ((ω : ℂ) / 2) ^ (k + 2 * r) := by
          rw [← pow_add, show r + k + r = k + 2 * r by omega, mul_pow, pow_add, pow_mul,
            show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
        have hfac : ((r + k).factorial : ℂ) = ((k + r).factorial : ℂ) := by rw [add_comm]
        calc ((-Complex.I * ((ω : ℂ) / 2)) ^ (r + k) *
                Complex.exp (((r + k : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) /
                ((r + k).factorial : ℂ)) *
              ((-Complex.I * ((ω : ℂ) / 2)) ^ r *
                Complex.exp ((r : ℂ) * (-Complex.I * (θ : ℂ))) / (r.factorial : ℂ))
            = (((-Complex.I * ((ω : ℂ) / 2)) ^ (r + k) * (-Complex.I * ((ω : ℂ) / 2)) ^ r) *
                (Complex.exp (((r + k : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) *
                  Complex.exp ((r : ℂ) * (-Complex.I * (θ : ℂ))))) /
                ((r.factorial : ℂ) * ((r + k).factorial : ℂ)) := by ring
          _ = ((-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
                (((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
                  ((ω : ℂ) / 2) ^ (k + 2 * r)) := by
              rw [hpow_uv, hexp_mul, hfac]; ring
      have hF_neg : ∀ r : ℕ, F (r, r + k) =
          ((-Complex.I) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) *
            (((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
              ((ω : ℂ) / 2) ^ (k + 2 * r)) := by
        intro r
        dsimp only [F, fu, fv, u, v]
        rw [mul_pow (-Complex.I * ((ω : ℂ) / 2)) (Complex.exp (Complex.I * (θ : ℂ))) r,
          mul_pow (-Complex.I * ((ω : ℂ) / 2)) (Complex.exp (-Complex.I * (θ : ℂ))) (r + k),
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp_mul : Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp (((r + k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) =
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hpow_uv : (-Complex.I * ((ω : ℂ) / 2)) ^ r * (-Complex.I * ((ω : ℂ) / 2)) ^ (r + k) =
            (-Complex.I) ^ k * (-1 : ℂ) ^ r * ((ω : ℂ) / 2) ^ (k + 2 * r) := by
          rw [← pow_add, show r + (r + k) = k + 2 * r by omega, mul_pow, pow_add, pow_mul,
            show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
        have hfac : ((r + k).factorial : ℂ) = ((k + r).factorial : ℂ) := by rw [add_comm]
        calc ((-Complex.I * ((ω : ℂ) / 2)) ^ r *
                Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ))) / (r.factorial : ℂ)) *
              ((-Complex.I * ((ω : ℂ) / 2)) ^ (r + k) *
                Complex.exp (((r + k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) /
                ((r + k).factorial : ℂ))
            = (((-Complex.I * ((ω : ℂ) / 2)) ^ r * (-Complex.I * ((ω : ℂ) / 2)) ^ (r + k)) *
                (Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ))) *
                  Complex.exp (((r + k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))))) /
                ((r.factorial : ℂ) * ((r + k).factorial : ℂ)) := by ring
          _ = ((-Complex.I) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) *
                (((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((k + r).factorial : ℂ))) *
                  ((ω : ℂ) / 2) ^ (k + 2 * r)) := by
              rw [hpow_uv, hexp_mul, hfac]; ring
      by_cases hk0 : k = 0
      · subst hk0
        let e0 : ℕ ≃ g ⁻¹' {(0 : ℕ)} :=
          { toFun := fun r => ⟨(r, r), by simp [g]⟩
            invFun := fun p => p.1.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨a, b⟩, hp⟩ => by
              simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hp
              have hab : a = b := by omega
              subst hab; rfl }
        rw [← Equiv.tsum_eq e0]
        have hsimp : (fun r : ℕ => F (e0 r).1) = fun r : ℕ =>
            ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((0 + r).factorial : ℂ))) *
              ((ω : ℂ) / 2) ^ (0 + 2 * r) := by
          funext r
          simpa [e0] using hF_pos r
        rw [hsimp, hJ_tsum, hT_eval]
        simp [chebXi]
      · let ek : ℕ ⊕ ℕ ≃ g ⁻¹' {k} :=
          { toFun := Sum.elim
              (fun r => ⟨(r + k, r), by simp only [Set.mem_preimage, Set.mem_singleton_iff, g]; omega⟩)
              (fun r => ⟨(r, r + k), by simp only [Set.mem_preimage, Set.mem_singleton_iff, g]; omega⟩)
            invFun := fun p => if p.1.2 ≤ p.1.1 then Sum.inl p.1.2 else Sum.inr p.1.1
            left_inv := fun x => by
              cases x with
              | inl r => simp
              | inr r =>
                have hnot : ¬ (r + k ≤ r) := by omega
                simp [hnot]
            right_inv := fun ⟨⟨a, b⟩, hp⟩ => by
              simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hp
              by_cases hba : b ≤ a
              · rw [max_eq_left hba, min_eq_right hba] at hp
                simp only [hba, ↓reduceIte, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq]
                exact ⟨by omega, trivial⟩
              · have hab : a ≤ b := by omega
                rw [max_eq_right hab, min_eq_left hab] at hp
                simp only [hba, ↓reduceIte, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq]
                exact ⟨trivial, by omega⟩ }
        rw [← Equiv.tsum_eq ek]
        have hsum_ek : Summable (fun x : ℕ ⊕ ℕ => F (ek x).1) :=
          (Equiv.summable_iff ek).mpr (hF_sum.subtype _)
        rw [Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => F (ek x).1)
          (hsum_ek.comp_injective Sum.inl_injective)
          (hsum_ek.comp_injective Sum.inr_injective)]
        have hinl : (∑' r : ℕ, F (ek (Sum.inl r)).1) =
            ((-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) * besselJ k ω := by
          simp_rw [ek, Equiv.coe_fn_mk, Sum.elim_inl, hF_pos, tsum_mul_left, hJ_tsum]
        have hinr : (∑' r : ℕ, F (ek (Sum.inr r)).1) =
            ((-Complex.I) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * besselJ k ω := by
          simp_rw [ek, Equiv.coe_fn_mk, Sum.elim_inr, hF_neg, tsum_mul_left, hJ_tsum]
        rw [hinl, hinr, hT_eval]
        have hcos_k : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
            2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
          rw [show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
            show -Complex.I * (k : ℂ) * (θ : ℂ) = ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I]
          simp; ring
        have hxi_sq : (chebXi k : ℂ) * (chebXi k : ℂ) = 2 := by
          simp only [chebXi, hk0, ↓reduceIte]
          norm_cast
          exact Real.mul_self_sqrt (by norm_num)
        calc ((-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) * besselJ k ω +
              ((-Complex.I) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * besselJ k ω
            = (-Complex.I) ^ k *
                (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
                  Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * besselJ k ω := by ring
          _ = (-Complex.I) ^ k * (2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) * besselJ k ω := by
              rw [hcos_k]
          _ = (-Complex.I) ^ k * ((chebXi k : ℂ) * (chebXi k : ℂ)) *
                ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) * besselJ k ω := by
              rw [hxi_sq]; ring
          _ = (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω *
                ((chebXi k : ℂ) * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) := by ring
    convert hfib using 1
    funext k
    exact (hfib_eq k).symm
  have hprinted : ∀ (ω : ℝ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      HasSum (fun k : ℕ =>
        Complex.I ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ))
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    intro ω t ht
    have h := hrepaired (-ω) t ht
    have harg : -Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ) = Complex.I * (ω : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [harg] at h
    convert h using 1
    funext k
    rw [besselJ_neg_eqE13 k ω]
    have hpow : (-Complex.I) ^ k * (-1 : ℂ) ^ k = Complex.I ^ k := by
      rw [← mul_pow]; simp
    calc Complex.I ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ)
        = ((-Complex.I) ^ k * (-1 : ℂ) ^ k) * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ) := by
          rw [hpow]
      _ = (-Complex.I) ^ k * (chebXi k : ℂ) * ((-1 : ℂ) ^ k * besselJ k ω) * (chebNormT k t : ℂ) := by
          ring
  refine ⟨hrepaired, hprinted, ?_⟩
  have hexp_ne : Complex.exp (Complex.I * (1 : ℂ) * (1 : ℂ)) ≠
      Complex.exp (-Complex.I * (1 : ℂ) * (1 : ℂ)) := by
    intro heq
    have him := congr_arg Complex.im heq
    have h1 : Complex.im (Complex.exp (Complex.I * (1 : ℂ) * (1 : ℂ))) = Real.sin 1 := by
      have he : Complex.exp (Complex.I * (1 : ℂ) * (1 : ℂ)) =
          ((Real.cos 1 : ℝ) : ℂ) + ((Real.sin 1 : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (1 : ℂ) * (1 : ℂ) = ((1 : ℝ) : ℂ) * Complex.I by simp,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [he]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re]
      ring
    have h2 : Complex.im (Complex.exp (-Complex.I * (1 : ℂ) * (1 : ℂ))) = -Real.sin 1 := by
      have he : Complex.exp (-Complex.I * (1 : ℂ) * (1 : ℂ)) =
          ((Real.cos 1 : ℝ) : ℂ) + ((-Real.sin 1 : ℝ) : ℂ) * Complex.I := by
        rw [show -Complex.I * (1 : ℂ) * (1 : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I by simp,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      rw [he]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re]
      ring
    rw [h1, h2] at him
    have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  have hJ11_ne : besselJ 1 1 ≠ 0 := by
    -- Split `J_1(1) = 1/2 + ∑_{r ≥ 0} term(r + 1)` and bound the tail norm by `1/12 < 1/2`
    have hhas := (besselJ_hasSum_and_poisson_eq 1 1).1
    let f : ℕ → ℂ := fun r =>
      ((-1 : ℂ) ^ r / ((r.factorial : ℂ) * ((1 + r).factorial : ℂ))) *
        (((1 : ℝ) : ℂ) / 2) ^ (1 + 2 * r)
    have hf0 : f 0 = (1 / 2 : ℂ) := by simp [f]
    have hsum_norm : Summable fun r : ℕ => ‖f (r + 1)‖ :=
      (besselJ_term_summable_norm 1 1).comp_injective Nat.succ_injective
    have htail_has : HasSum (fun r : ℕ => f (r + 1)) (besselJ 1 1 - f 0) := by
      have h1 : HasSum (fun r : ℕ => f (r + 1)) (besselJ 1 1 - ∑ i ∈ Finset.range 1, f i) :=
        (hasSum_nat_add_iff' 1).mpr hhas
      rwa [Finset.sum_range_one] at h1
    have htail_le : ‖besselJ 1 1 - (1 / 2 : ℂ)‖ ≤ 1 / 12 := by
      rw [← hf0, ← htail_has.tsum_eq]
      have hnorm_tsum : ‖∑' r : ℕ, f (r + 1)‖ ≤ ∑' r : ℕ, ‖f (r + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      have hgeom : HasSum (fun r : ℕ => (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ r)
          ((1 / 16 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹) :=
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16 : ℝ)
      have hterm_le : ∀ r : ℕ, ‖f (r + 1)‖ ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ r := by
        intro r
        dsimp only [f]
        simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
          Complex.norm_ofNat, Complex.norm_real]
        have hfac1 : (1 : ℝ) ≤ ((r + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (r + 1)
        have hfac2 : (2 : ℝ) ≤ ((1 + (r + 1)).factorial : ℝ) := by
          have h2 : 2 ≤ (r + 2).factorial := by
            have := Nat.factorial_le (show 2 ≤ r + 2 by omega)
            simpa using this
          rw [show 1 + (r + 1) = r + 2 by omega]
          exact_mod_cast h2
        have hpow : (1 / 2 : ℝ) ^ (1 + 2 * (r + 1)) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ r := by
          rw [show 1 + 2 * (r + 1) = 3 + 2 * r by omega, pow_add, pow_mul]
          norm_num
        rw [hpow]
        have hdenom : (2 : ℝ) ≤ ((r + 1).factorial : ℝ) * ((1 + (r + 1)).factorial : ℝ) := by
          nlinarith
        calc 1 / (((r + 1).factorial : ℝ) * ((1 + (r + 1)).factorial : ℝ)) *
              ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ r)
            ≤ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ r) := by
              have hdiv : 1 / (((r + 1).factorial : ℝ) * ((1 + (r + 1)).factorial : ℝ)) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) hdenom
              gcongr
          _ = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ r := by ring
      have hsum_le : ∑' r : ℕ, ‖f (r + 1)‖ ≤ ∑' r : ℕ, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ r :=
        hsum_norm.tsum_le_tsum hterm_le hgeom.summable
      have hgeom_val : ∑' r : ℕ, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ r = 1 / 12 := by
        rw [hgeom.tsum_eq]; norm_num
      linarith
    intro h0
    rw [h0, zero_sub, norm_neg] at htail_le
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  refine ⟨hexp_ne, hJ11_ne, ?_⟩
  intro heq
  have hxi1_ne : (chebXi 1 : ℂ) ≠ 0 := by
    simp only [chebXi, one_ne_zero, ↓reduceIte]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiff : (2 * Complex.I) * ((chebXi 1 : ℂ) * besselJ 1 1) = 0 := by
    linear_combination heq
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rcases mul_eq_zero.mp hdiff with h | h
  · exact h2I_ne h
  · rcases mul_eq_zero.mp h with h1 | h2
    · exact hxi1_ne h1
    · exact hJ11_ne h2

/-- **Fermionic Chebyshev tail bound (Section VII, Eqs. 148–150, pp. 18–19)**:
Given non-negative Chebyshev-expansion coefficients `a_k` bounded by
`2^{2 n + 1/2} ‖J_k(ω_k)‖` for `k ≥ 1` with `|ω_k| ≤ ω_max`, whenever `e ω_max ≤ R + 1`:
1. For every `k > R`, `‖J_k(ω_k)‖ ≤ (1 / 2)^k`;
2. `∑_{k > R} a_k ≤ 2^{2 n + 1/2 - R}` (Eq. 149);
3. For any `γ > 0`, if `R ≥ 2 n + 1/2 + log_2(1 / γ)`, then `∑_{k > R} a_k ≤ γ` (Eq. 150). -/
public theorem fermionic_chebyshev_tail_eq149_eq150
    (n R : ℕ) (ωmax : ℝ) (ω : ℕ → ℝ) (a : ℕ → ℝ)
    (hω_bound : ∀ k : ℕ, |ω k| ≤ ωmax)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (ha_bound : ∀ k : ℕ, 1 ≤ k → a k ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * ‖besselJ k (ω k)‖)
    (hR_freq : Real.exp 1 * ωmax ≤ (R : ℝ) + 1) :
    (∀ k : ℕ, R < k → ‖besselJ k (ω k)‖ ≤ (1 / 2 : ℝ) ^ k) ∧
    (Summable (fun k : ℕ => if R < k then a k else 0) ∧
      (∑' k : ℕ, if R < k then a k else 0) ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ))) ∧
    (∀ γ : ℝ, 0 < γ → 2 * (n : ℝ) + 1 / 2 + Real.logb 2 (1 / γ) ≤ (R : ℝ) →
      (∑' k : ℕ, if R < k then a k else 0) ≤ γ) := by
  have hbessel_half : ∀ k : ℕ, R < k → ‖besselJ k (ω k)‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hbase : Real.exp 1 * |ω k| / (2 * (k : ℝ)) ≤ 1 / 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hRk : (R : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : Real.exp 1 * |ω k| ≤ Real.exp 1 * ωmax :=
        mul_le_mul_of_nonneg_left (hω_bound k) (Real.exp_pos 1).le
      linarith
    calc ‖besselJ k (ω k)‖
        ≤ (Real.exp 1 * |ω k| / (2 * (k : ℝ))) ^ k :=
          besselJ_bound_eqE15_and_stirling_lemma21.2.2 k (ω k) hk1
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  have hgeom_shift : HasSum (fun j : ℕ => (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (R + 1 + j))
      ((2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ))) := by
    have h0 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) (1 - 1 / 2 : ℝ)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 := h0.mul_left ((2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (R + 1))
    have hval : (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (R + 1) * (1 - 1 / 2 : ℝ)⁻¹ =
        (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ)) := by
      have hpow_half : (1 / 2 : ℝ) ^ (R + 1) * (1 - 1 / 2 : ℝ)⁻¹ = ((2 : ℝ) ^ (R : ℝ))⁻¹ := by
        rw [Real.rpow_natCast, pow_succ, _root_.one_div_pow]
        norm_num
        field_simp
      rw [mul_assoc, hpow_half, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← div_eq_mul_inv]
    rw [hval] at h1
    convert h1 using 1
    funext j
    rw [pow_add]; ring
  have ha_shift_sum : Summable (fun j : ℕ => a (R + 1 + j)) := by
    refine hgeom_shift.summable.of_nonneg_of_le (fun j => ha_nonneg _) fun j => ?_
    have hgt : R < R + 1 + j := by omega
    calc a (R + 1 + j)
        ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * ‖besselJ (R + 1 + j) (ω (R + 1 + j))‖ :=
          ha_bound (R + 1 + j) (by omega)
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (R + 1 + j) := by
          gcongr; exact hbessel_half _ hgt
  have htsum_eq_shift :
      (∑' k : ℕ, if R < k then a k else 0) = ∑' j : ℕ, a (R + 1 + j) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun j => R + 1 + j.1) ?_ ?_ ?_
    · intro j₁ j₂ h; apply Subtype.ext; dsimp at h; omega
    · intro k hk
      rw [Function.mem_support] at hk
      by_cases hRk : R < k
      · have hj_ne : a (R + 1 + (k - (R + 1))) ≠ 0 := by
          rw [show R + 1 + (k - (R + 1)) = k by omega]
          simpa [hRk] using hk
        exact ⟨⟨k - (R + 1), hj_ne⟩, by dsimp; omega⟩
      · exfalso; apply hk; simp [hRk]
    · intro j
      simp [show R < R + 1 + j.1 by omega]
  have hsum_ite : Summable (fun k : ℕ => if R < k then a k else 0) := by
    rw [← summable_nat_add_iff (R + 1)]
    have hfn : (fun j : ℕ => if R < j + (R + 1) then a (j + (R + 1)) else 0) =
        fun j : ℕ => a (R + 1 + j) := by
      funext j
      simp [show R < j + (R + 1) by omega, add_comm]
    rw [hfn]
    exact ha_shift_sum
  have htail_bound : (∑' k : ℕ, if R < k then a k else 0) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ)) := by
    rw [htsum_eq_shift, ← hgeom_shift.tsum_eq]
    refine ha_shift_sum.tsum_le_tsum (fun j => ?_) hgeom_shift.summable
    have hgt : R < R + 1 + j := by omega
    calc a (R + 1 + j)
        ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * ‖besselJ (R + 1 + j) (ω (R + 1 + j))‖ :=
          ha_bound (R + 1 + j) (by omega)
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (R + 1 + j) := by
          gcongr; exact hbessel_half _ hgt
  refine ⟨hbessel_half, ⟨hsum_ite, htail_bound⟩, fun γ hγ hR_thresh => ?_⟩
  have hexp_le : 2 * (n : ℝ) + 1 / 2 - (R : ℝ) ≤ -Real.logb 2 (1 / γ) := by linarith
  calc (∑' k : ℕ, if R < k then a k else 0)
      ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ)) := htail_bound
    _ ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / γ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 : ℝ) ^ (Real.logb 2 (1 / γ)))⁻¹ := Real.rpow_neg (by norm_num) _
    _ = (1 / γ)⁻¹ := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hγ)]
    _ = γ := by field_simp

end FermionicChebyshevBessel

end QatlibQuantumMeasurement.Papers.ParamQST24

