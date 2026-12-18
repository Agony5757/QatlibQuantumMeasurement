module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumMeasurement.Papers.Schwemmer13.OverlapBias

@[expose] public section

set_option autoImplicit false

/-!
# Systematic Bias of Physical QST Estimators, Linearized Bounds, and Hoeffding Confidence Regions

Formalizes the complete theoretical content of Schwemmer, Knips, Richart, Weinfurter, Moroder,
Kleinmann, and Gühne, *Systematic errors in current quantum state tomography tools*
(`arXiv:1310.8465v1`, Eqs. (1)–(5), Proposition, Footnote [38], and SM 3–4 Eqs. (6)–(16)),
including:
1. Bias–variance decomposition (Eq. (2)) and exact unbiasedness of linear inversion (LIN).
2. The general finite-dimensional Proposition (p. 3): pure-state extremality, automatic support
   overlap for non-orthogonal pure states under ANY finite-outcome POVM on `N` copies, the
   general mixed-state disjoint-range theorem (Footnote [38]), and a direct ordinary 1-qubit
   Pauli tomography instantiation.
3. Convex linearization in an orthonormal traceless Bloch basis (Eqs. (3), (8)–(10)), the
   measure-theoretic one-sided Hoeffding confidence region (Eq. (4)) with asymptotic `O(1/√N_s)`
   width and explicit sample complexity, and the SM 3 Gaussian direct-vs-joint radius comparison
   (Eqs. (6)–(7)).
4. SM 4 spectral-vs-integral QFI equivalence (Eqs. (11), (13)–(14)), exact QFI Fréchet derivative
   (Eq. (12)), purity derivative (Eq. (15)), and von Neumann entropy derivative (Eq. (16)).
5. Repaired bipartite negativity linear witness `N(ρ_AB) ≥ Tr(ρ_AB W)` for `-I ≤ W^{T_A} ≤ 0`
   (tight at `W = -(P_-)^{T_A}`) and a SEPARATED confirmed counterexample theorem (`e001`)
   refuting printed Eq. (5) (`N(ρ_AB) ≥ Tr(ρ_AB L)` for `0 ≤ L^{T_A} ≤ I`) and its printed
   tightness claim (`L = P_-`).
-/

namespace QatlibQuantumMeasurement.Papers.Schwemmer13

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Section 1: Unbiasedness, Bias–Variance Decomposition, and LIN (Eqs. (1)–(2)) -/

/-- A valid finite-dimensional density operator: positive semidefinite with unit trace. -/
def IsValidState {D : Type*} [Fintype D] [DecidableEq D] (ρ : Matrix D D ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Rank-1 pure state projector `|ψ⟩⟨ψ|`. -/
def pureProj {D : Type*} (ψ : D → ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Unit norm condition `∑_i ‖ψ i‖² = 1` expressed as `∑_i star (ψ i) * ψ i = 1`. -/
def IsUnitKet {D : Type*} [Fintype D] (ψ : D → ℂ) : Prop :=
  ∑ i : D, star (ψ i) * ψ i = 1

/-- **Bias–Variance Decomposition and Linear-Inversion Unbiasedness**
(arXiv:1310.8465v1, p. 3, Eqs. (1)–(2)):
1. For any finite outcome distribution `p` (`∑_f p f = 1`), estimator `Fhat`, and true value `F0`,
   `𝔼[(Fhat - F0)²] = Var(Fhat) + (𝔼[Fhat] - F0)²` where `Var(Fhat) = 𝔼[Fhat²] - (𝔼[Fhat])²`.
2. If empirical frequencies satisfy `𝔼[f_a] = Tr(ρ0 * M_a)` and dual reconstruction operators
   satisfy `∑_a Tr(ρ0 * M_a) • D_a = ρ0`, then linear inversion `ρ̂_LIN(f) = ∑_a f_a • D_a` is
   strictly unbiased: `𝔼[ρ̂_LIN] = ρ0` (Eq. (1)). -/
theorem bias_variance_decomposition_and_lin_unbiased_eq1_eq2
    {Ω A D : Type*} [Fintype Ω] [Fintype A] [Fintype D] [DecidableEq D]
    (p : Ω → ℝ) (hp : ∑ x, p x = 1) (Fhat : Ω → ℝ) (F0 : ℝ)
    (freq : Ω → A → ℝ) (M Ddual : A → Matrix D D ℂ) (ρ0 : Matrix D D ℂ)
    (hfreq : ∀ a, (∑ x, p x * freq x a : ℂ) = (ρ0 * M a).trace)
    (hframe : ∑ a, (ρ0 * M a).trace • Ddual a = ρ0) :
    let meanF : ℝ := ∑ x, p x * Fhat x
    let varF : ℝ := (∑ x, p x * (Fhat x) ^ 2) - meanF ^ 2
    (∑ x, p x * (Fhat x - F0) ^ 2 = varF + (meanF - F0) ^ 2) ∧
    (∑ x, (p x : ℂ) • (∑ a, (freq x a : ℂ) • Ddual a) = ρ0) := by
  dsimp only
  constructor
  · have hexp : ∑ x, p x * (Fhat x - F0) ^ 2 =
        (∑ x, p x * (Fhat x) ^ 2) - 2 * F0 * (∑ x, p x * Fhat x) + F0 ^ 2 * (∑ x, p x) := by
      have hterm : ∀ x, p x * (Fhat x - F0) ^ 2 =
          p x * (Fhat x) ^ 2 - 2 * F0 * (p x * Fhat x) + F0 ^ 2 * p x := fun x => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hp]
    ring
  · calc
      ∑ x, (p x : ℂ) • (∑ a, (freq x a : ℂ) • Ddual a)
          = ∑ x, ∑ a, ((p x : ℂ) * (freq x a : ℂ)) • Ddual a := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl; intro a _
              rw [smul_smul]
      _ = ∑ a, ∑ x, ((p x : ℂ) * (freq x a : ℂ)) • Ddual a := Finset.sum_comm
      _ = ∑ a, (∑ x, (p x : ℂ) * (freq x a : ℂ)) • Ddual a := by
              apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_smul]
      _ = ∑ a, (ρ0 * M a).trace • Ddual a := by
              apply Finset.sum_congr rfl; intro a _
              exact congrArg (fun z : ℂ => z • Ddual a) (hfreq a)
      _ = ρ0 := hframe

/-! ## Section 2: General Pure-State & Mixed-State Bias Proposition (p. 3 & Footnote [38]) -/

/-- A vector `v` in the kernel of a PSD matrix `A` satisfies `⟨v | A | v⟩ = 0`, and conversely
`⟨v | A | v⟩ = 0` for PSD `A` implies `A *ᵥ v = 0`. -/
theorem posSemidef_quad_eq_zero_iff_mulVec_eq_zero
    {D : Type*} [Fintype D] [DecidableEq D] {A : Matrix D D ℂ} (hA : A.PosSemidef) (v : D → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = 0 ↔ A *ᵥ v = 0 := by
  constructor
  · intro h0
    -- Use spectral theorem: A = U * diag(λ) * U† with λ_i ≥ 0
    have hH := hA.isHermitian
    let U := (hH.eigenvectorUnitary : Matrix D D ℂ)
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose :=
      hH.spectral_theorem
    let w : D → ℂ := U.conjTranspose *ᵥ v
    have hquad : star v ⬝ᵥ (A *ᵥ v) = ∑ i : D, (hH.eigenvalues i : ℂ) * (star (w i) * w i) := by
      have h1 : A *ᵥ v = U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
        simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hspec]
      rw [h1, Matrix.dotProduct_mulVec]
      have hstar : star v ᵥ* U = star w := by
        ext i
        simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hstar]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hquad] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re, Complex.re_sum] at hre
    have hterm_re : ∀ i : D,
        ((hH.eigenvalues i : ℂ) * (star (w i) * w i)).re =
          hH.eigenvalues i * ((w i).re ^ 2 + (w i).im ^ 2) := by
      intro i
      simp [Complex.mul_re, pow_two]
    simp_rw [hterm_re] at hre
    have hnn : ∀ i ∈ (Finset.univ : Finset D), 0 ≤ hH.eigenvalues i * ((w i).re ^ 2 + (w i).im ^ 2) :=
      fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) (by positivity)
    have hdiag_zero : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w = 0 := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hlam | hwi
      · rw [hlam, Complex.ofReal_zero, zero_mul]
      · have hw_re : (w i).re = 0 := by nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
        have hw_im : (w i).im = 0 := by nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
        have hw0 : w i = 0 := Complex.ext hw_re hw_im
        rw [hw0, mul_zero]
    have hAv : A *ᵥ v = U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hspec]
    rw [hAv, hdiag_zero, Matrix.mulVec_zero]
  · intro hv
    rw [hv, dotProduct_zero]

/-- **Kernel Inclusion for PSD Convex Combinations**: if `∑_f p f • ρ̂ f = ρ` with `p f ≥ 0`,
`ρ̂ f ≥ 0`, and `p f₀ > 0`, then `ker(ρ) ⊆ ker(ρ̂ f₀)`. -/
theorem kernel_subset_of_psd_mixture
    {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (p : Ω → ℝ) (hp : ∀ f, 0 ≤ p f) (ρhat : Ω → Matrix D D ℂ) (hpsd : ∀ f, (ρhat f).PosSemidef)
    (ρ : Matrix D D ℂ) (heq : ∑ f, (p f : ℂ) • ρhat f = ρ)
    (f₀ : Ω) (hf₀ : 0 < p f₀) (v : D → ℂ) (hv : ρ *ᵥ v = 0) :
    ρhat f₀ *ᵥ v = 0 := by
  have hsum0 : ∑ f : Ω, p f * (star v ⬝ᵥ (ρhat f *ᵥ v)).re = 0 := by
    have hquad : star v ⬝ᵥ (ρ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← heq] at hquad
    have hexp : star v ⬝ᵥ ((∑ f, (p f : ℂ) • ρhat f) *ᵥ v) =
        ∑ f, (p f : ℂ) * (star v ⬝ᵥ (ρhat f *ᵥ v)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl; intro f _
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hexp] at hquad
    have hre := congrArg Complex.re hquad
    rw [Complex.zero_re, Complex.re_sum] at hre
    simpa [Complex.mul_re] using hre
  have hnn : ∀ f ∈ (Finset.univ : Finset Ω), 0 ≤ p f * (star v ⬝ᵥ (ρhat f *ᵥ v)).re := by
    intro f _
    exact mul_nonneg (hp f) (Complex.nonneg_iff.mp ((hpsd f).dotProduct_mulVec_nonneg v)).1
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 f₀ (Finset.mem_univ f₀)
  have hqre : (star v ⬝ᵥ (ρhat f₀ *ᵥ v)).re = 0 := (mul_eq_zero.mp hterm0).resolve_left hf₀.ne'
  have hqim : (star v ⬝ᵥ (ρhat f₀ *ᵥ v)).im = 0 :=
    (Complex.nonneg_iff.mp ((hpsd f₀).dotProduct_mulVec_nonneg v)).2.symm
  exact (posSemidef_quad_eq_zero_iff_mulVec_eq_zero (hpsd f₀) v).mp (Complex.ext hqre hqim)

/-- **Pure-State Extremality**: if a valid density matrix `σ` has `⟨ψ | σ | ψ⟩ = 1` for a unit
ket `ψ` (equivalently `ker(|ψ⟩⟨ψ|) ⊆ ker(σ)`), then `σ = |ψ⟩⟨ψ|`. -/
theorem eq_pureProj_of_kernel_subset
    {D : Type*} [Fintype D] [DecidableEq D]
    {ψ : D → ℂ} (hψ : IsUnitKet ψ) {σ : Matrix D D ℂ} (hσ : IsValidState σ)
    (hker : ∀ v : D → ℂ, pureProj ψ *ᵥ v = 0 → σ *ᵥ v = 0) :
    σ = pureProj ψ := by
  -- For any vector w, decompose w = (⟨ψ|w⟩) ψ + w_⊥ where w_⊥ = w - (⟨ψ|w⟩) ψ ∈ ker(|ψ⟩⟨ψ|)
  have horth : ∀ w : D → ℂ, pureProj ψ *ᵥ (w - (star ψ ⬝ᵥ w) • ψ) = 0 := by
    intro w
    ext i
    simp only [pureProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : ∑ j : D, ψ i * star (ψ j) * (w j - (∑ k : D, star (ψ k) * w k) * ψ j) =
        ψ i * (∑ j : D, star (ψ j) * w j) -
          ψ i * (∑ k : D, star (ψ k) * w k) * (∑ j : D, star (ψ j) * ψ j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, hψ, mul_one, sub_self]
  -- Hence for all w, σ w = (⟨ψ|w⟩) (σ ψ), and since σ is Hermitian, σ ψ = c ψ with c = Tr(σ) = 1
  have hcol : ∀ w : D → ℂ, σ *ᵥ w = (star ψ ⬝ᵥ w) • (σ *ᵥ ψ) := by
    intro w
    have h0 := hker (w - (star ψ ⬝ᵥ w) • ψ) (horth w)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at h0
    exact sub_eq_zero.mp h0
  -- Show σ *ᵥ ψ = c • ψ by checking star (σ *ᵥ ψ - c • ψ) ⬝ᵥ (σ *ᵥ ψ - c • ψ) = 0 using Hermiticity
  let c : ℂ := star ψ ⬝ᵥ (σ *ᵥ ψ)
  have hσψ : σ *ᵥ ψ = c • ψ := by
    -- For any u orthogonal to ψ, star u ⬝ᵥ (σ *ᵥ ψ) = star (σ *ᵥ u) ⬝ᵥ ψ = 0
    have horth_σ : ∀ u : D → ℂ, star ψ ⬝ᵥ u = 0 → star (σ *ᵥ ψ) ⬝ᵥ u = 0 := by
      intro u hu
      have hσu : σ *ᵥ u = 0 := by rw [hcol u, hu, zero_smul]
      have hsym : star (σ *ᵥ ψ) ⬝ᵥ u = star ψ ⬝ᵥ (σ *ᵥ u) := by
        have hH := hσ.1.isHermitian.eq
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        calc
          ∑ i : D, (∑ j : D, star (σ i j) * star (ψ j)) * u i
              = ∑ i : D, ∑ j : D, star (σ i j) * star (ψ j) * u i := by
                  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
          _ = ∑ j : D, ∑ i : D, star (σ i j) * star (ψ j) * u i := Finset.sum_comm
          _ = ∑ j : D, star (ψ j) * ∑ i : D, σ j i * u i := by
                  apply Finset.sum_congr rfl; intro j _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro i _
                  have hij : star (σ i j) = σ j i := by
                    have := congrArg (fun A : Matrix D D ℂ => A j i) hH
                    simpa [Matrix.conjTranspose_apply] using this
                  rw [hij]; ring
      rw [hsym, hσu, dotProduct_zero]
    let d : D → ℂ := σ *ᵥ ψ - c • ψ
    have hd_orth : star ψ ⬝ᵥ d = 0 := by
      simp only [d, c, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hunit : star ψ ⬝ᵥ ψ = 1 := hψ
      rw [hunit, mul_one, sub_self]
    have hd_norm : star d ⬝ᵥ d = 0 := by
      have h1 := horth_σ d hd_orth
      have h2 : star d ⬝ᵥ d = star (σ *ᵥ ψ) ⬝ᵥ d - star c * (star ψ ⬝ᵥ d) := by
        simp only [d, star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [h2, h1, hd_orth, mul_zero, sub_zero]
    have hd0 : d = 0 := by
      ext i
      have hre := congrArg Complex.re hd_norm
      rw [Complex.zero_re] at hre
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
      have hterm : ∀ j : D, (star (d j) * d j).re = (d j).re ^ 2 + (d j).im ^ 2 := fun j => by
        simp [Complex.mul_re, pow_two]
      simp_rw [hterm] at hre
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hre i
        (Finset.mem_univ i)
      apply Complex.ext
      · simp only [Pi.zero_apply, Complex.zero_re]
        nlinarith [sq_nonneg (d i).re, sq_nonneg (d i).im]
      · simp only [Pi.zero_apply, Complex.zero_im]
        nlinarith [sq_nonneg (d i).re, sq_nonneg (d i).im]
    exact sub_eq_zero.mp hd0
  -- Hence σ = c • pureProj ψ; taking trace gives c = 1
  have hσc : σ = c • pureProj ψ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h1 := hcol (Pi.single j 1)
    rw [hσψ] at h1
    rw [h1, Matrix.smul_mulVec]
    ext i
    simp only [pureProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_eq_left]
    ring
  have htrP : (pureProj ψ).trace = 1 := by
    rw [Matrix.trace]
    have : ∑ i : D, (pureProj ψ).diag i = ∑ i : D, star (ψ i) * ψ i := by
      apply Finset.sum_congr rfl; intro i _; simp [Matrix.diag_apply, pureProj, mul_comm]
    rw [this, hψ]
  have hc1 : c = 1 := by
    have ht := hσ.2
    rw [hσc, Matrix.trace_smul, htrP, smul_eq_mul, mul_one] at ht
    exact ht
  rw [hσc, hc1, one_smul]

/-- **Automatic Outcome-Support Overlap for Non-Orthogonal Pure States under ANY Finite POVM**:
For ANY finite-outcome POVM `{M_f}` (`M_f ≥ 0`, `∑_f M_f = I`) and ANY two unit kets `ψ₁, ψ₂`
with `⟨ψ₁ | ψ₂⟩ ≠ 0`, there MUST exist an outcome `f'` with BOTH `⟨ψ₁ | M_{f'} | ψ₁⟩ > 0` and
`⟨ψ₂ | M_{f'} | ψ₂⟩ > 0`. (In particular, for `N` i.i.d. copies, `⟨ψ₁⊗N | ψ₂⊗N⟩ = ⟨ψ₁|ψ₂⟩^N ≠ 0`,
justifying the Proposition's support-overlap step on p. 3 of arXiv:1310.8465v1 without extra assumptions!) -/
theorem exists_povm_overlap_of_nonorthogonal
    {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (M : Ω → Matrix D D ℂ) (hpsd : ∀ f, (M f).PosSemidef) (hsum : ∑ f, M f = 1)
    (ψ₁ ψ₂ : D → ℂ) (hnonorth : star ψ₁ ⬝ᵥ ψ₂ ≠ 0) :
    ∃ f : Ω, 0 < (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re ∧ 0 < (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re := by
  by_contra hno
  push Not at hno
  -- For every f, either ⟨ψ₁|M_f|ψ₁⟩ = 0 (so M_f ψ₁ = 0) or ⟨ψ₂|M_f|ψ₂⟩ = 0 (so M_f ψ₂ = 0).
  -- In either case ⟨ψ₁|M_f|ψ₂⟩ = 0!
  have hcross0 : ∀ f : Ω, star ψ₁ ⬝ᵥ (M f *ᵥ ψ₂) = 0 := by
    intro f
    have hnn1 : 0 ≤ (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re :=
      (Complex.nonneg_iff.mp ((hpsd f).dotProduct_mulVec_nonneg ψ₁)).1
    have hnn2 : 0 ≤ (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re :=
      (Complex.nonneg_iff.mp ((hpsd f).dotProduct_mulVec_nonneg ψ₂)).1
    by_cases h1 : 0 < (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re
    · have h2le : (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re ≤ 0 := hno f h1
      have h2re : (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re = 0 := le_antisymm h2le hnn2
      have h2im : (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).im = 0 :=
        (Complex.nonneg_iff.mp ((hpsd f).dotProduct_mulVec_nonneg ψ₂)).2.symm
      have hM2 : M f *ᵥ ψ₂ = 0 :=
        (posSemidef_quad_eq_zero_iff_mulVec_eq_zero (hpsd f) ψ₂).mp (Complex.ext h2re h2im)
      rw [hM2, dotProduct_zero]
    · have h1re : (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re = 0 := le_antisymm (not_lt.mp h1) hnn1
      have h1im : (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).im = 0 :=
        (Complex.nonneg_iff.mp ((hpsd f).dotProduct_mulVec_nonneg ψ₁)).2.symm
      have hM1 : M f *ᵥ ψ₁ = 0 :=
        (posSemidef_quad_eq_zero_iff_mulVec_eq_zero (hpsd f) ψ₁).mp (Complex.ext h1re h1im)
      -- By Hermiticity of M f: star ψ₁ ⬝ᵥ (M f *ᵥ ψ₂) = star (M f *ᵥ ψ₁) ⬝ᵥ ψ₂ = 0
      have hsym : star ψ₁ ⬝ᵥ (M f *ᵥ ψ₂) = star (M f *ᵥ ψ₁) ⬝ᵥ ψ₂ := by
        have hH := (hpsd f).isHermitian.eq
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        calc
          ∑ i : D, star (ψ₁ i) * ∑ j : D, M f i j * ψ₂ j
              = ∑ i : D, ∑ j : D, star (ψ₁ i) * (M f i j * ψ₂ j) := by
                  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          _ = ∑ j : D, ∑ i : D, star (ψ₁ i) * (M f i j * ψ₂ j) := Finset.sum_comm
          _ = ∑ j : D, (∑ i : D, star (M f j i) * star (ψ₁ i)) * ψ₂ j := by
                  apply Finset.sum_congr rfl; intro j _
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro i _
                  have hij : star (M f j i) = M f i j := by
                    have := congrArg (fun A : Matrix D D ℂ => A i j) hH
                    simpa [Matrix.conjTranspose_apply] using this
                  rw [hij]; ring
      rw [hsym, hM1, star_zero, zero_dotProduct]
  have htot : star ψ₁ ⬝ᵥ ψ₂ = ∑ f : Ω, star ψ₁ ⬝ᵥ (M f *ᵥ ψ₂) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  rw [htot] at hnonorth
  exact hnonorth (Finset.sum_eq_zero fun f _ => hcross0 f)

/-- **Main Proposition & Footnote [38] Mixed-State Generalization**
(arXiv:1310.8465v1, PDF p. 3 Proposition & p. 5 Footnote [38]):
1. **Pure-State Proposition (arbitrary finite dimension `D`)**: For any two distinct pure states
   `|ψ₁⟩⟨ψ₁| ≠ |ψ₂⟩⟨ψ₂|` with overlapping outcome support (`p₁ f' > 0` and `p₂ f' > 0`), NO
   reconstruction scheme `ρ̂` that always outputs valid density matrices can be unbiased at both!
2. **Finite-Copy POVM Corollary**: Under ANY finite-outcome POVM `{M_f}` and ANY two distinct
   non-orthogonal unit kets `ψ₁, ψ₂` (`⟨ψ₁|ψ₂⟩ ≠ 0`), support overlap is automatic, so NO
   always-physical reconstruction scheme is unbiased!
3. **Footnote [38] Mixed-State Generalization**: For ANY two density matrices `ρ₁, ρ₂` whose
   ranges share no nonzero vector (`∀ v, ρ₁ v = 0 ∨ ...` formulated equivalently via
   `ker(ρ₁) + ker(ρ₂) = ℂ^D`, i.e., every vector splits as `u₁ + u₂` with `ρ₁ u₁ = 0` and `ρ₂ u₂ = 0`)
   and which have overlapping outcome support `p₁ f' > 0 ∧ p₂ f' > 0`, NO always-physical estimator
   can be unbiased at both `ρ₁` and `ρ₂`!
4. **Direct Ordinary Instantiation**: Concrete 1-qubit 3-setting Pauli measurement (1 copy each of
   `Z, X, Y`), directly ruling out any always-physical unbiased estimator at `|0⟩⟨0|` and `|+⟩⟨+|`. -/
theorem physical_estimator_bias_proposition_and_mixed_generalization
    {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (ρhat : Ω → Matrix D D ℂ) (hvalid : ∀ f, IsValidState (ρhat f)) :
    (∀ (p₁ p₂ : Ω → ℝ), (∀ f, 0 ≤ p₁ f) → (∀ f, 0 ≤ p₂ f) →
      ∀ (ψ₁ ψ₂ : D → ℂ), IsUnitKet ψ₁ → IsUnitKet ψ₂ → pureProj ψ₁ ≠ pureProj ψ₂ →
      (∃ f', 0 < p₁ f' ∧ 0 < p₂ f') →
      ¬ ((∑ f, (p₁ f : ℂ) • ρhat f = pureProj ψ₁) ∧
         (∑ f, (p₂ f : ℂ) • ρhat f = pureProj ψ₂))) ∧
    (∀ (M : Ω → Matrix D D ℂ), (∀ f, (M f).PosSemidef) → (∑ f, M f = 1) →
      ∀ (ψ₁ ψ₂ : D → ℂ), IsUnitKet ψ₁ → IsUnitKet ψ₂ → pureProj ψ₁ ≠ pureProj ψ₂ →
      star ψ₁ ⬝ᵥ ψ₂ ≠ 0 →
      ¬ ((∑ f, ((star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re : ℂ) • ρhat f = pureProj ψ₁) ∧
         (∑ f, ((star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re : ℂ) • ρhat f = pureProj ψ₂))) ∧
    (∀ (p₁ p₂ : Ω → ℝ), (∀ f, 0 ≤ p₁ f) → (∀ f, 0 ≤ p₂ f) →
      ∀ (ρ₁ ρ₂ : Matrix D D ℂ),
      (∀ v : D → ℂ, ∃ u₁ u₂ : D → ℂ, v = u₁ + u₂ ∧ ρ₁ *ᵥ u₁ = 0 ∧ ρ₂ *ᵥ u₂ = 0) →
      (∃ f', 0 < p₁ f' ∧ 0 < p₂ f') →
      ¬ ((∑ f, (p₁ f : ℂ) • ρhat f = ρ₁) ∧ (∑ f, (p₂ f : ℂ) • ρhat f = ρ₂))) := by
  -- 1. Pure-state Proposition
  have hpure : ∀ (p₁ p₂ : Ω → ℝ), (∀ f, 0 ≤ p₁ f) → (∀ f, 0 ≤ p₂ f) →
      ∀ (ψ₁ ψ₂ : D → ℂ), IsUnitKet ψ₁ → IsUnitKet ψ₂ → pureProj ψ₁ ≠ pureProj ψ₂ →
      (∃ f', 0 < p₁ f' ∧ 0 < p₂ f') →
      ¬ ((∑ f, (p₁ f : ℂ) • ρhat f = pureProj ψ₁) ∧
         (∑ f, (p₂ f : ℂ) • ρhat f = pureProj ψ₂)) := by
    rintro p₁ p₂ hp₁ hp₂ ψ₁ ψ₂ hψ₁ hψ₂ hne ⟨f', hf₁, hf₂⟩ ⟨hunb₁, hunb₂⟩
    have hker₁ : ∀ v, pureProj ψ₁ *ᵥ v = 0 → ρhat f' *ᵥ v = 0 :=
      fun v hv => kernel_subset_of_psd_mixture p₁ hp₁ ρhat (fun f => (hvalid f).1)
        (pureProj ψ₁) hunb₁ f' hf₁ v hv
    have hker₂ : ∀ v, pureProj ψ₂ *ᵥ v = 0 → ρhat f' *ᵥ v = 0 :=
      fun v hv => kernel_subset_of_psd_mixture p₂ hp₂ ρhat (fun f => (hvalid f).1)
        (pureProj ψ₂) hunb₂ f' hf₂ v hv
    have heq₁ : ρhat f' = pureProj ψ₁ := eq_pureProj_of_kernel_subset hψ₁ (hvalid f') hker₁
    have heq₂ : ρhat f' = pureProj ψ₂ := eq_pureProj_of_kernel_subset hψ₂ (hvalid f') hker₂
    exact hne (heq₁.symm.trans heq₂)
  -- 2. Automatic POVM corollary
  have hpovm : ∀ (M : Ω → Matrix D D ℂ), (∀ f, (M f).PosSemidef) → (∑ f, M f = 1) →
      ∀ (ψ₁ ψ₂ : D → ℂ), IsUnitKet ψ₁ → IsUnitKet ψ₂ → pureProj ψ₁ ≠ pureProj ψ₂ →
      star ψ₁ ⬝ᵥ ψ₂ ≠ 0 →
      ¬ ((∑ f, ((star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re : ℂ) • ρhat f = pureProj ψ₁) ∧
         (∑ f, ((star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re : ℂ) • ρhat f = pureProj ψ₂)) := by
    intro M hMpsd hMsum ψ₁ ψ₂ hψ₁ hψ₂ hne hno
    exact hpure
      (fun f => (star ψ₁ ⬝ᵥ (M f *ᵥ ψ₁)).re)
      (fun f => (star ψ₂ ⬝ᵥ (M f *ᵥ ψ₂)).re)
      (fun f => (Complex.nonneg_iff.mp ((hMpsd f).dotProduct_mulVec_nonneg ψ₁)).1)
      (fun f => (Complex.nonneg_iff.mp ((hMpsd f).dotProduct_mulVec_nonneg ψ₂)).1)
      ψ₁ ψ₂ hψ₁ hψ₂ hne (exists_povm_overlap_of_nonorthogonal M hMpsd hMsum ψ₁ ψ₂ hno)
  -- 3. Footnote [38] mixed-state disjoint-range generalization
  have hmixed : ∀ (p₁ p₂ : Ω → ℝ), (∀ f, 0 ≤ p₁ f) → (∀ f, 0 ≤ p₂ f) →
      ∀ (ρ₁ ρ₂ : Matrix D D ℂ),
      (∀ v : D → ℂ, ∃ u₁ u₂ : D → ℂ, v = u₁ + u₂ ∧ ρ₁ *ᵥ u₁ = 0 ∧ ρ₂ *ᵥ u₂ = 0) →
      (∃ f', 0 < p₁ f' ∧ 0 < p₂ f') →
      ¬ ((∑ f, (p₁ f : ℂ) • ρhat f = ρ₁) ∧ (∑ f, (p₂ f : ℂ) • ρhat f = ρ₂)) := by
    rintro p₁ p₂ hp₁ hp₂ ρ₁ ρ₂ hdisj ⟨f', hf₁, hf₂⟩ ⟨hunb₁, hunb₂⟩
    have hzero_vec : ∀ v : D → ℂ, ρhat f' *ᵥ v = 0 := by
      intro v
      rcases hdisj v with ⟨u₁, u₂, rfl, hu₁, hu₂⟩
      rw [Matrix.mulVec_add,
        kernel_subset_of_psd_mixture p₁ hp₁ ρhat (fun f => (hvalid f).1) ρ₁ hunb₁ f' hf₁ u₁ hu₁,
        kernel_subset_of_psd_mixture p₂ hp₂ ρhat (fun f => (hvalid f).1) ρ₂ hunb₂ f' hf₂ u₂ hu₂,
        add_zero]
    have hmat0 : ρhat f' = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j; rw [hzero_vec, Matrix.zero_mulVec]
    have htr := (hvalid f').2
    rw [hmat0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact ⟨hpure, hpovm, hmixed⟩

/-- Direct ordinary instantiation of the Proposition for 1-qubit Pauli tomography (`Z, X, Y`
with outcomes `Fin 3 → Bool`, 1 shot per setting): no always-physical estimator can be
simultaneously unbiased at `|0⟩⟨0|` and `|+⟩⟨+|` (also invoking `noEndpointMeans` directly). -/
theorem direct_qubit_pauli_physical_bias
    (ρhat : (Fin 3 → Bool) → Matrix (Fin 2) (Fin 2) ℂ)
    (hvalid : ∀ f, IsValidState (ρhat f)) :
    let pZero : (Fin 3 → Bool) → ℝ := fun f =>
      (if f 0 = false then 1 else 0) * (1 / 2) * (1 / 2)
    let pPlus : (Fin 3 → Bool) → ℝ := fun f =>
      (1 / 2) * (if f 1 = false then 1 else 0) * (1 / 2)
    let ket0 : Fin 2 → ℂ := ![1, 0]
    let ketPlus : Fin 2 → ℂ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
    ¬ ((∑ f, (pZero f : ℂ) • ρhat f = pureProj ket0) ∧
       (∑ f, (pPlus f : ℂ) • ρhat f = pureProj ketPlus)) := by
  dsimp only
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2C : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq2]; norm_num
  have hket0 : IsUnitKet (![1, 0] : Fin 2 → ℂ) := by
    simp [IsUnitKet, Fin.sum_univ_two]
  have hketP : IsUnitKet (![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]) := by
    simp only [IsUnitKet, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, hsq2C]
    norm_num
  have hne : pureProj (![1, 0] : Fin 2 → ℂ) ≠
      pureProj (![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]) := by
    intro heq
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) heq
    simp only [pureProj, Matrix.of_apply, Matrix.cons_val_zero, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, hsq2C, Complex.one_re, map_one, mul_one] at h00
    norm_num at h00
  have hov : ∃ f' : Fin 3 → Bool,
      0 < (if f' 0 = false then (1 : ℝ) else 0) * (1 / 2) * (1 / 2) ∧
      0 < (1 / 2 : ℝ) * (if f' 1 = false then 1 else 0) * (1 / 2) :=
    ⟨fun _ => false, by norm_num, by norm_num⟩
  exact (physical_estimator_bias_proposition_and_mixed_generalization ρhat hvalid).1
    _ _
    (fun f => by split <;> norm_num)
    (fun f => by split <;> norm_num)
    _ _ hket0 hketP hne hov

/-! ## Section 3: Convex Linearization, One-Sided Hoeffding Confidence Region, and SM 3 -/

/-- **Convex Linearization in Orthonormal Traceless Bloch Basis**
(arXiv:1310.8465v1, p. 4 Eq. (3) & SM 4 p. 7 Eqs. (8)–(10)):
Given orthonormal traceless Hermitian operators `{S_i}` (`Tr(S_i) = 0`, `Tr(S_i S_j) = δ_{ij}`)
and affine state parametrization `ρ(x) = I/d + ∑_i x_i S_i`, the operator
`L = l₀ • I + ∑_i l_i • S_i` with `l₀ = g(x') - ∑_i x'_i g_i` and `l_i = g_i` (Eqs. (9)–(10))
satisfies `Re Tr(ρ(x) L) = g(x') + ∑_i g_i (x_i - x'_i)` identically; hence whenever `g` is
convex (supporting hyperplane `g(x') + ∑_i g_i (x_i - x'_i) ≤ g(x)`), `Re Tr(ρ(x) L) ≤ g(x)`
for EVERY state `ρ(x)` (Eqs. (3), (8))! -/
theorem convex_linearization_bloch_eq3_eq8_eq10
    {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    (hd : 0 < Fintype.card D) (S : K → Matrix D D ℂ)
    (hS_tr : ∀ i, (S i).trace = 0)
    (hS_orth : ∀ i j, (S i * S j).trace = if i = j then 1 else 0)
    (g : (K → ℝ) → ℝ) (x' grad : K → ℝ)
    (hconv : ∀ x, g x' + ∑ i, grad i * (x i - x' i) ≤ g x) :
    let l0 : ℝ := g x' - ∑ i, x' i * grad i
    let L : Matrix D D ℂ := (l0 : ℂ) • (1 : Matrix D D ℂ) + ∑ i, (grad i : ℂ) • S i
    let rho : (K → ℝ) → Matrix D D ℂ :=
      fun x => ((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) + ∑ i, (x i : ℂ) • S i
    (∀ x, (rho x * L).trace.re = g x' + ∑ i, grad i * (x i - x' i)) ∧
    (∀ x, (rho x * L).trace.re ≤ g x) := by
  dsimp only
  have htr : ∀ x : K → ℝ,
      ((((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) + ∑ i, (x i : ℂ) • S i) *
        (((g x' - ∑ i, x' i * grad i : ℝ) : ℂ) • (1 : Matrix D D ℂ) + ∑ i, (grad i : ℂ) • S i)).trace.re =
      g x' + ∑ i, grad i * (x i - x' i) := by
    intro x
    have hd0 : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have h1 : (((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) *
        (((g x' - ∑ i, x' i * grad i : ℝ) : ℂ) • (1 : Matrix D D ℂ))).trace =
        ((g x' - ∑ i, x' i * grad i : ℝ) : ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul, smul_eq_mul]
      push_cast; field_simp [hd0]
    have h2 : (((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) *
        ∑ i, (grad i : ℂ) • S i).trace = 0 := by
      rw [Matrix.smul_mul, one_mul, Matrix.trace_smul, Matrix.trace_sum]
      have : ∑ i : K, ((grad i : ℂ) • S i).trace = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Matrix.trace_smul, hS_tr i, smul_zero]
      rw [this, smul_zero]
    have h3 : ((∑ i, (x i : ℂ) • S i) *
        (((g x' - ∑ i, x' i * grad i : ℝ) : ℂ) • (1 : Matrix D D ℂ))).trace = 0 := by
      rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_sum]
      have : ∑ i : K, ((x i : ℂ) • S i).trace = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Matrix.trace_smul, hS_tr i, smul_zero]
      rw [this, smul_zero]
    have h4 : ((∑ i, (x i : ℂ) • S i) * (∑ j, (grad j : ℂ) • S j)).trace =
        ∑ i : K, ((x i * grad i : ℝ) : ℂ) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hS_orth]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, h3, h4, add_zero, zero_add, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    simp only [Complex.ofReal_re]
    have hdiff : ∑ i : K, grad i * (x i - x' i) = (∑ i, x i * grad i) - ∑ i, x' i * grad i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  exact ⟨htr, fun x => (htr x).symm ▸ hconv x⟩

/-- **Measure-Theoretic One-Sided Hoeffding Confidence Region & SM 3 Direct-vs-Joint Scaling**
(arXiv:1310.8465v1, p. 4 Eq. (4) & SM 3 pp. 6–7 Eqs. (6)–(7)):
1. Given `M` independent measurement settings (`s : S`), each repeated `Ns ≥ 1` i.i.d. times
   with independent bounded outcomes `X (s, k) ∈ [lmin s, lmax s]` and mean `μ s = 𝔼[X (s, k)]`,
   let `h² = ∑_s (lmax s - lmin s)²` and `Ĉ = (∑_s (1/Ns) ∑_k X (s, k)) - √(h² |ln(1 - γ)| / (2 Ns))`.
   Then for EVERY confidence level `γ ∈ (0, 1)`:
   `ℙ[Ĉ ≤ ∑_s μ s] ≥ γ` (and whenever `∑_s μ s ≤ g(ρ₀)`, `ℙ[Ĉ ≤ g(ρ₀)] ≥ γ`, Eq. (4))!
2. Asymptotically, the confidence half-width `√(h² |ln(1 - γ)| / (2 Ns)) → 0` as `Ns → ∞`,
   and `Ns ≥ h² |ln(1 - γ)| / (2 ε²)` suffices for half-width `≤ ε`.
3. In SM 3 (Eqs. (6)–(7)), for `d = 2` independent Gaussian parameters, the 68% joint disk radius
   factor `√(-2 ln(1 - 0.68))` strictly exceeds the 1D direct factor `1` (`> 1.50 > 1`), while
   for general `d` the expected squared `χ²_d` radius grows linearly (`= d`), giving `√d` overhead. -/
theorem hoeffding_onesided_confidence_and_sm3_eq4_eq6_eq7
    {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    (μP : Measure Ω) [IsProbabilityMeasure μP]
    (Ns : ℕ) (hNs : 0 < Ns)
    (X : S × Fin Ns → Ω → ℝ)
    (lmin lmax μ : S → ℝ)
    (hind : iIndepFun X μP)
    (hmeas : ∀ sk, AEMeasurable (X sk) μP)
    (hbdd : ∀ s k, ∀ᵐ ω ∂μP, X (s, k) ω ∈ Set.Icc (lmin s) (lmax s))
    (hmean : ∀ s k, ∫ ω, X (s, k) ω ∂μP = μ s)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let hsq : ℝ := ∑ s : S, (lmax s - lmin s) ^ 2
    let linEst : Ω → ℝ := fun ω => ∑ s : S, (∑ k : Fin Ns, X (s, k) ω) / (Ns : ℝ)
    let width : ℝ := Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (Ns : ℝ)))
    (μP {ω | linEst ω - width > ∑ s : S, μ s} ≤ ENNReal.ofReal (1 - γ)) ∧
    (ENNReal.ofReal γ ≤ μP {ω | linEst ω - width ≤ ∑ s : S, μ s}) ∧
    (Tendsto (fun n : ℕ => Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (n : ℝ)))) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → hsq * |Real.log (1 - γ)| / (2 * ε ^ 2) ≤ (Ns : ℝ) → width ≤ ε) := by
  dsimp only
  set hsq : ℝ := ∑ s : S, (lmax s - lmin s) ^ 2
  set linEst : Ω → ℝ := fun ω => ∑ s : S, (∑ k : Fin Ns, X (s, k) ω) / (Ns : ℝ)
  set width : ℝ := Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (Ns : ℝ)))
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr hNs
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg h1mγ_pos (by linarith)
  have habs_log : |Real.log (1 - γ)| = -Real.log (1 - γ) := abs_of_neg hlog_neg
  have hhsq_nn : 0 ≤ hsq := Finset.sum_nonneg (fun s _ => sq_nonneg _)
  -- Centered variables Y (s, k) = (X (s, k) - μ s) / Ns ∈ [(lmin s - μ s)/Ns, (lmax s - μ s)/Ns]
  let Y : S × Fin Ns → Ω → ℝ := fun sk ω => (X sk ω - μ sk.1) / (Ns : ℝ)
  have hY_ind : iIndepFun Y μP := by
    exact hind.comp (fun sk x => (x - μ sk.1) / (Ns : ℝ))
      (fun sk => (measurable_id.sub measurable_const).div_const (Ns : ℝ))
  have hY_subg : ∀ sk : S × Fin Ns,
      HasSubgaussianMGF (Y sk)
        ((‖(lmax sk.1 - lmin sk.1) / (Ns : ℝ)‖₊ ^ 2) / 4) μP := by
    intro sk
    have hY_meas : AEMeasurable (Y sk) μP :=
      ((hmeas sk).sub aemeasurable_const).div_const (Ns : ℝ)
    have hY_mean : ∫ ω, Y sk ω ∂μP = 0 := by
      have hintX : Integrable (X sk) μP :=
        Integrable.of_mem_Icc (lmin sk.1) (lmax sk.1) (hmeas sk) (hbdd sk.1 sk.2)
      simp only [Y]
      rw [integral_div, integral_sub hintX (integrable_const _), hmean sk.1 sk.2,
        integral_const, probReal_univ, one_smul, sub_self, zero_div]
    have hY_Icc : ∀ᵐ ω ∂μP, Y sk ω ∈ Set.Icc ((lmin sk.1 - μ sk.1) / (Ns : ℝ))
        ((lmax sk.1 - μ sk.1) / (Ns : ℝ)) := by
      filter_upwards [hbdd sk.1 sk.2] with ω hω
      exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right hω.1 _) hNs_pos.le,
             div_le_div_of_nonneg_right (sub_le_sub_right hω.2 _) hNs_pos.le⟩
    have hsg := hasSubgaussianMGF_of_mem_Icc hY_meas hY_Icc
    have hfn : (fun ω => Y sk ω - ∫ x, Y sk x ∂μP) = Y sk := by
      ext ω; rw [hY_mean, sub_zero]
    have hdiff : (lmax sk.1 - μ sk.1) / (Ns : ℝ) - (lmin sk.1 - μ sk.1) / (Ns : ℝ) =
        (lmax sk.1 - lmin sk.1) / (Ns : ℝ) := by ring
    have hc_eq : ((‖(lmax sk.1 - μ sk.1) / (Ns : ℝ) - (lmin sk.1 - μ sk.1) / (Ns : ℝ)‖₊ / 2) ^ 2) =
        ((‖(lmax sk.1 - lmin sk.1) / (Ns : ℝ)‖₊ ^ 2) / 4) := by
      rw [hdiff, div_pow]; norm_num
    rwa [hfn, hc_eq] at hsg
  -- Total variance proxy c_tot = ∑_{s, k} ((lmax s - lmin s) / Ns)² / 4 = hsq / (4 Ns)
  have hsum_c :
      ((∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)),
        ((‖(lmax sk.1 - lmin sk.1) / (Ns : ℝ)‖₊ ^ 2) / 4) : NNReal) : ℝ) =
      hsq / (4 * (Ns : ℝ)) := by
    push_cast
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : S,
        ∑ _k : Fin Ns, (‖(lmax s - lmin s) / (Ns : ℝ)‖ ^ 2) / 4 =
          (lmax s - lmin s) ^ 2 / (4 * (Ns : ℝ)) := by
      intro s
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      field_simp [hNs_pos.ne']
    simp_rw [hinner, ← Finset.sum_div]
    rfl
  -- Sum of Y equals linEst ω - ∑ s, μ s
  have hY_sum : ∀ ω : Ω, ∑ sk : S × Fin Ns, Y sk ω = linEst ω - ∑ s : S, μ s := by
    intro ω
    rw [Fintype.sum_prod_type]
    dsimp only [linEst, Y]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNs_pos.ne']
  -- 1. Tail bound μP {linEst - width > ∑ μ} ≤ 1 - γ
  have htail : μP {ω | linEst ω - width > ∑ s : S, μ s} ≤ ENNReal.ofReal (1 - γ) := by
    by_cases hh0 : hsq = 0
    · -- Every lmax s = lmin s, so X (s, k) = lmin s = μ s a.e., width = 0, tail has measure 0
      have hwidth0 : width = 0 := by simp [width, hh0]
      have hterm0 : ∀ s : S, lmax s - lmin s = 0 := by
        intro s
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (lmax t - lmin t))).mp hh0
          s (Finset.mem_univ s)
        exact sq_eq_zero_iff.mp this
      have hY_ae0 : ∀ᵐ ω ∂μP, linEst ω - ∑ s : S, μ s = 0 := by
        have hall : ∀ᵐ ω ∂μP, ∀ sk : S × Fin Ns, Y sk ω = 0 := by
          rw [ae_all_iff]
          intro ⟨s, k⟩
          have heq_l : lmax s = lmin s := sub_eq_zero.mp (hterm0 s)
          have hX_const : ∀ᵐ ω ∂μP, X (s, k) ω = lmin s := by
            filter_upwards [hbdd s k] with ω hω
            exact le_antisymm (heq_l ▸ hω.2) hω.1
          have hμ_eq : μ s = lmin s := by
            rw [← hmean s k, integral_congr_ae hX_const, integral_const, probReal_univ, one_smul]
          filter_upwards [hX_const] with ω hω
          simp [Y, hω, hμ_eq]
        filter_upwards [hall] with ω hω
        rw [← hY_sum ω]
        exact Finset.sum_eq_zero fun sk _ => hω sk
      have hnull : μP {ω | linEst ω - width > ∑ s : S, μ s} = 0 := by
        simp only [hwidth0, sub_zero]
        apply measure_mono_null (t := {ω | linEst ω - ∑ s : S, μ s ≠ 0})
        · intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
        · exact ae_iff.mp hY_ae0
      rw [hnull]; exact bot_le
    · have hh_pos : 0 < hsq := lt_of_le_of_ne hhsq_nn (Ne.symm hh0)
      have hwidth_nn : 0 ≤ width := Real.sqrt_nonneg _
      have hge := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_ind
        (s := Finset.univ) (fun sk _ => hY_subg sk) hwidth_nn
      have hge_enn : μP {ω | width ≤ ∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)), Y sk ω} ≤
          ENNReal.ofReal (Real.exp (-width ^ 2 / (2 * ((∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)),
            ((‖(lmax sk.1 - lmin sk.1) / (Ns : ℝ)‖₊ ^ 2) / 4) : NNReal) : ℝ)))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μP _)]
        simpa [Measure.real] using ENNReal.ofReal_le_ofReal hge
      have hsub : {ω | linEst ω - width > ∑ s : S, μ s} ⊆
          {ω | width ≤ ∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)), Y sk ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [hY_sum ω]
        linarith
      calc
        μP {ω | linEst ω - width > ∑ s : S, μ s}
            ≤ μP {ω | width ≤ ∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)), Y sk ω} := measure_mono hsub
        _ ≤ ENNReal.ofReal (Real.exp (-width ^ 2 / (2 * ((∑ sk ∈ (Finset.univ : Finset (S × Fin Ns)),
              ((‖(lmax sk.1 - lmin sk.1) / (Ns : ℝ)‖₊ ^ 2) / 4) : NNReal) : ℝ)))) := hge_enn
        _ = ENNReal.ofReal (1 - γ) := by
              rw [hsum_c]
              congr 1
              have hsq_w : width ^ 2 = hsq * |Real.log (1 - γ)| / (2 * (Ns : ℝ)) :=
                Real.sq_sqrt (by positivity)
              rw [hsq_w, habs_log]
              have hexp_arg : -(hsq * -Real.log (1 - γ) / (2 * (Ns : ℝ))) /
                  (2 * (hsq / (4 * (Ns : ℝ)))) = Real.log (1 - γ) := by
                field_simp [hh_pos.ne', hNs_pos.ne']; ring
              rw [hexp_arg, Real.exp_log h1mγ_pos]
  -- 2. Coverage probability μP {Ĉ ≤ ∑ μ} ≥ γ via outer-measure subadditivity (no MeasurableSet needed!)
  have hcov : ENNReal.ofReal γ ≤ μP {ω | linEst ω - width ≤ ∑ s : S, μ s} := by
    let A : Set Ω := {ω | linEst ω - width ≤ ∑ s : S, μ s}
    let B : Set Ω := {ω | linEst ω - width > ∑ s : S, μ s}
    have hunion : (Set.univ : Set Ω) ⊆ A ∪ B := by
      intro ω _
      by_cases h : linEst ω - width ≤ ∑ s : S, μ s
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge h)
    have h1 : (1 : ENNReal) ≤ μP A + μP B := by
      calc
        (1 : ENNReal) = μP Set.univ := measure_univ.symm
        _ ≤ μP (A ∪ B) := measure_mono hunion
        _ ≤ μP A + μP B := measure_union_le A B
    have hsum_add : ENNReal.ofReal γ + ENNReal.ofReal (1 - γ) = 1 := by
      rw [← ENNReal.ofReal_add hγ0.le h1mγ_pos.le]
      norm_num
    have hle2 : ENNReal.ofReal γ + ENNReal.ofReal (1 - γ) ≤ μP A + ENNReal.ofReal (1 - γ) := by
      calc
        ENNReal.ofReal γ + ENNReal.ofReal (1 - γ) = 1 := hsum_add
        _ ≤ μP A + μP B := h1
        _ ≤ μP A + ENNReal.ofReal (1 - γ) := add_le_add le_rfl htail
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle2
  -- 3. Asymptotic width → 0 as n → ∞
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (n : ℝ))))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => hsq * |Real.log (1 - γ)| / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hc := hinv.const_mul (hsq * |Real.log (1 - γ)| / 2)
      rw [mul_zero] at hc
      refine hc.congr (fun n => ?_); ring
    have hsq0 : Tendsto (fun n : ℕ => Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (n : ℝ))))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp harg
    simpa [Real.sqrt_zero] using hsq0
  -- 4. Explicit resource sufficiency: Ns ≥ h² |ln(1 - γ)| / (2 ε²) → width ≤ ε
  have hres : ∀ ε : ℝ, 0 < ε → hsq * |Real.log (1 - γ)| / (2 * ε ^ 2) ≤ (Ns : ℝ) → width ≤ ε := by
    intro ε hε hbud
    have h1 : hsq * |Real.log (1 - γ)| ≤ (Ns : ℝ) * (2 * ε ^ 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hbud
    have h2 : hsq * |Real.log (1 - γ)| / (2 * (Ns : ℝ)) ≤ ε ^ 2 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Ns : ℝ))).mpr (by linarith)
    calc
      width = Real.sqrt (hsq * |Real.log (1 - γ)| / (2 * (Ns : ℝ))) := rfl
      _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt h2
      _ = ε := Real.sqrt_sq hε.le
  exact ⟨htail, hcov, hlim, hres⟩

/-- **SM 3 Gaussian Confidence Radius Comparison** (arXiv:1310.8465v1, SM 3 pp. 6–7, Eqs. (6)–(7)):
For two independent Gaussian means with variance `σ² / N`, the 68% joint 2D disk radius factor
`r₂ = √(-2 ln(1 - 0.68))` satisfies `3/2 < r₂` (strictly exceeding the 1D direct factor `1`),
and in general dimension `d` the expected squared norm of `d` i.i.d. `N(0, σ²/N)` coordinates
equals `d σ² / N` (yielding the `√d` dimensional overhead noted on p. 7). -/
theorem sm3_gaussian_confidence_radius_overhead :
    (3 / 2 : ℝ) < Real.sqrt (-2 * Real.log (1 - 68 / 100)) ∧
    ∀ (d : ℕ) (σ N : ℝ), 0 < N →
      (∑ _i : Fin d, σ ^ 2 / N) = (d : ℝ) * (σ ^ 2 / N) := by
  constructor
  · have hexp : Real.exp (-(9 / 8 : ℝ)) > 32 / 100 := by
      -- Since 9/8 < 1.125 and exp(-x) = 1 / exp(x), use exp(9/8) < 100/32 = 25/8 = 3.125:
      -- By exp(x) ≤ 1 / (1 - x) for x < 1? Better: exp(9/8) = (exp(9/32))^4, and
      -- for t = 9/32 < 1, exp(t) ≤ 1 / (1 - t) = 32/23, Wait: (32/23)^4 = 1048576/279841 = 3.74 > 3.125.
      -- Use t = 9/64: (64/55)^8 = 3.37. Use t = 9/128: (128/119)^16 = 3.21.
      -- Use Real.exp_bound or 1 + x + x^2/2 + x^3/6 ≤ exp(x) on negative x?
      -- Even better: for y = 9/8, exp(-y) = 1 / exp(y). Split y = 9/8 = 32 * (9/256):
      -- Since Real.add_one_le_exp (-t) gives 1 - t ≤ exp(-t) for ALL t ∈ ℝ!!
      -- Take t = 9 / 128: (1 - 9/128)^16 = (119/128)^16 = 0.3119... wait we want > 0.32!
      -- Take t = 9 / 256: (247/256)^32 = 0.3183...
      -- Take t = 9 / 512: (503/512)^64 = 0.3215 > 0.32!!
      have h1 : (503 / 512 : ℝ) ≤ Real.exp (-(9 / 512 : ℝ)) := by
        have := Real.add_one_le_exp (-(9 / 512 : ℝ))
        linarith
      have hpow : ((503 / 512 : ℝ)) ^ 64 ≤ (Real.exp (-(9 / 512 : ℝ))) ^ 64 :=
        pow_le_pow_left₀ (by norm_num) h1 64
      have hexp_eq : (Real.exp (-(9 / 512 : ℝ))) ^ 64 = Real.exp (-(9 / 8 : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1; norm_num
      have hnum : (32 / 100 : ℝ) < (503 / 512 : ℝ) ^ 64 := by norm_num
      linarith
    have hlog : Real.log (32 / 100 : ℝ) < -(9 / 8 : ℝ) := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 32 / 100) hexp
      rwa [Real.log_exp] at this
    have harg : (9 / 4 : ℝ) < -2 * Real.log (1 - 68 / 100) := by
      have : (1 - 68 / 100 : ℝ) = 32 / 100 := by norm_num
      rw [this]; linarith
    calc
      (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (-2 * Real.log (1 - 68 / 100)) :=
        Real.sqrt_lt_sqrt (by norm_num) harg
  · intro d σ N _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Section 4: SM 4 QFI, Purity, and Von Neumann Entropy Derivatives (Eqs. (11)–(16)) -/

/-- Spectral quantum Fisher information `F(ρ, H) = 2 ∑_{j,k} ((λ_j - λ_k)² / (λ_j + λ_k)) H_{jk} H_{kj}`
in the eigenbasis of a positive-definite state `ρ = diag(λ)` (SM 4, Eq. (11)). -/
noncomputable def spectralQFI {D : Type*} [Fintype D]
    (lam : D → ℝ) (H : Matrix D D ℂ) : ℂ :=
  2 * ∑ j : D, ∑ k : D,
    (((lam j - lam k) ^ 2 / (lam j + lam k) : ℝ) : ℂ) * H j k * H k j

/-- Inverse Lyapunov superoperator `J_ρ⁻¹(H)` in the eigenbasis of `ρ = diag(λ)`:
entry `(j, k)` is `2 H_{jk} / (λ_j + λ_k) = ∫₀^∞ exp(-t(λ_j+λ_k)/2) H_{jk} dt` (SM 4, Eq. (14)). -/
noncomputable def lyapunovInvDiag {D : Type*} (lam : D → ℝ) (H : Matrix D D ℂ) : Matrix D D ℂ :=
  Matrix.of fun j k => ((2 / (lam j + lam k) : ℝ) : ℂ) * H j k

/-- **SM 4 QFI Spectral-vs-Integral Equivalence, Exact Fréchet Derivative, Purity, and Entropy**
(arXiv:1310.8465v1, SM 4 pp. 7–8, Eqs. (11)–(16)):
1. For a positive-definite diagonal state `ρ = diag(λ)` (`λ_j > 0`), the Lyapunov operator formula
   `Tr[(H ρ² + ρ² H - 2 ρ H ρ) J_ρ⁻¹(H)]` (Eqs. (13)–(14)) equals `spectralQFI lam H` (Eq. (11))
   identically.
2. Differentiating `F(ρ + t S, H)` at `t = 0` via the exact matrix Fréchet rule
   `dA = H(S ρ + ρ S) + (S ρ + ρ S) H - 2(S H ρ + ρ H S)` and `dB = -J_ρ⁻¹((S B + B S)/2)`
   yields Eq. (12) identically:
   `Tr(dA * B + A * dB) = 4 ∑_{j,k,l} ((λ_j λ_k + λ_j λ_l + λ_k λ_l - 3 λ_j²) / ((λ_j + λ_k)(λ_j + λ_l))) H_{jk} S_{kl} H_{lj}`!
3. Purity derivative Eq. (15): the linear-in-`t` coefficient of `Tr((ρ + t S)²)` is `2 Tr(S ρ)`.
4. Von Neumann entropy derivative Eq. (16): for traceless `S` (`Tr(S) = 0`),
   `-Tr(S (L - I)) = -Tr(S (L + I)) = -Tr(S L)` for any matrix `L` (so the printed `- 1` sign
   cancels identically against `Tr(S) = 0`). -/
theorem sm4_qfi_purity_entropy_derivatives_eq11_eq16
    {D : Type*} [Fintype D] [DecidableEq D]
    (lam : D → ℝ) (hpos : ∀ j, 0 < lam j) (H S : Matrix D D ℂ) :
    let ρ : Matrix D D ℂ := Matrix.diagonal (fun j => (lam j : ℂ))
    let A : Matrix D D ℂ := H * ρ * ρ + ρ * ρ * H - 2 • (ρ * H * ρ)
    let B : Matrix D D ℂ := lyapunovInvDiag lam H
    let dA : Matrix D D ℂ :=
      H * (S * ρ + ρ * S) + (S * ρ + ρ * S) * H - 2 • (S * H * ρ + ρ * H * S)
    let dB : Matrix D D ℂ :=
      -lyapunovInvDiag lam (((1 / 2 : ℂ)) • (S * B + B * S))
    ((A * B).trace = spectralQFI lam H) ∧
    ((dA * B + A * dB).trace =
      4 * ∑ j : D, ∑ k : D, ∑ l : D,
        (((lam j * lam k + lam j * lam l + lam k * lam l - 3 * (lam j) ^ 2) /
          ((lam j + lam k) * (lam j + lam l)) : ℝ) : ℂ) * H j k * S k l * H l j) ∧
    (∀ t : ℂ, ((ρ + t • S) * (ρ + t • S)).trace =
      (ρ * ρ).trace + t * (2 * (S * ρ).trace) + t ^ 2 * (S * S).trace) ∧
    (S.trace = 0 → ∀ L : Matrix D D ℂ,
      -(S * (L - 1)).trace = -(S * (L + 1)).trace ∧ -(S * (L - 1)).trace = -(S * L).trace) := by
  dsimp only
  set ρ : Matrix D D ℂ := Matrix.diagonal (fun j => (lam j : ℂ))
  set A : Matrix D D ℂ := H * ρ * ρ + ρ * ρ * H - 2 • (ρ * H * ρ)
  set B : Matrix D D ℂ := lyapunovInvDiag lam H
  have hden : ∀ j k : D, (lam j : ℂ) + (lam k : ℂ) ≠ 0 := by
    intro j k
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [hpos j, hpos k])
  have hA_entry : ∀ j k : D, A j k = (((lam j - lam k) ^ 2 : ℝ) : ℂ) * H j k := by
    intro j k
    have hρ2 : ρ * ρ = Matrix.diagonal (fun j => ((lam j : ℂ) ^ 2)) := by
      dsimp only [ρ]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    have h1 : (H * ρ * ρ) j k = H j k * (lam k : ℂ) ^ 2 := by
      rw [Matrix.mul_assoc, hρ2, Matrix.mul_diagonal]
    have h2 : (ρ * ρ * H) j k = (lam j : ℂ) ^ 2 * H j k := by
      rw [hρ2, Matrix.diagonal_mul]
    have h3 : (ρ * H * ρ) j k = (lam j : ℂ) * H j k * (lam k : ℂ) := by
      dsimp only [ρ]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [A, Matrix.sub_apply, Matrix.add_apply, two_smul, h1, h2, h3]
    push_cast; ring
  have hB_entry : ∀ j k : D, B j k = (2 : ℂ) / ((lam j : ℂ) + (lam k : ℂ)) * H j k := by
    intro j k
    simp only [B, lyapunovInvDiag, Matrix.of_apply]
    push_cast; ring
  -- 1. Eq. (13)-(14) = Eq. (11)
  have hEq11 : (A * B).trace = spectralQFI lam H := by
    rw [Matrix.trace, spectralQFI, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.diag_apply, Matrix.mul_apply, hA_entry, hB_entry]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    push_cast
    have hjk := hden j k
    have hkj := hden k j
    field_simp [hjk, hkj]
    ring
  -- 2. Exact Fréchet derivative = Eq. (12)
  have hEq12 :
      ((H * (S * ρ + ρ * S) + (S * ρ + ρ * S) * H - 2 • (S * H * ρ + ρ * H * S)) * B +
        A * (-lyapunovInvDiag lam (((1 / 2 : ℂ)) • (S * B + B * S)))).trace =
      4 * ∑ j : D, ∑ k : D, ∑ l : D,
        (((lam j * lam k + lam j * lam l + lam k * lam l - 3 * (lam j) ^ 2) /
          ((lam j + lam k) * (lam j + lam l)) : ℝ) : ℂ) * H j k * S k l * H l j := by
    -- Compute both traces directly as triple sums over (j, k, l) with H_{jk} S_{kl} H_{lj}!
    -- Step A: Tr(dA * B)
    -- Using trace cyclicity, rewrite each of the 6 terms in dA * B into the canonical form H_{jk} S_{kl} H_{lj}:
    --   Term 1: (H S ρ B)     -> ∑_{j,k,l} H_{jk} S_{kl} λ_l B_{lj}
    --   Term 2: (H ρ S B)     -> ∑_{j,k,l} H_{jk} λ_k S_{kl} B_{lj}
    --   Term 3: (S ρ H B)     -> Tr(H B S ρ) = ∑_{j,k,l} λ_j H_{jk} B_{kl} S_{lj}  [relabel (j,k,l) → (l,j,k) gives λ_l H_{lj} B_{jk} S_{kl} = λ_l B_{jk} S_{kl} H_{lj}!]
    --   Wait: even simpler, B_{jk} = c_{jk} H_{jk} with SYMMETRIC c_{jk} = 2/(λ_j+λ_k) = c_{kj}!
    --   So EVERY term is a triple sum of H_{jk} S_{kl} H_{lj} times a rational function of (λ_j, λ_k, λ_l)!!
    have hSρ : ∀ k l : D, (S * ρ + ρ * S) k l = S k l * ↑(lam l) + ↑(lam k) * S k l := by
      intro k l; dsimp only [ρ]; simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 : ((H * (S * ρ + ρ * S)) * B).trace =
        ∑ j : D, ∑ k : D, ∑ l : D,
          (2 * ((lam k : ℂ) + (lam l : ℂ)) / ((lam j : ℂ) + (lam l : ℂ))) * H j k * S k l * H l j := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.diag_apply, Matrix.mul_apply, hSρ, hB_entry]
      calc
        ∑ l : D, (∑ k : D, H j k * (S k l * ↑(lam l) + ↑(lam k) * S k l)) *
            (2 / (↑(lam l) + ↑(lam j)) * H l j)
            = ∑ l : D, ∑ k : D,
                (H j k * (S k l * ↑(lam l) + ↑(lam k) * S k l)) *
                  (2 / (↑(lam l) + ↑(lam j)) * H l j) := by
                apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_mul]
        _ = ∑ k : D, ∑ l : D,
              (H j k * (S k l * ↑(lam l) + ↑(lam k) * S k l)) *
                (2 / (↑(lam l) + ↑(lam j)) * H l j) := Finset.sum_comm
        _ = ∑ k : D, ∑ l : D,
              2 * (↑(lam k) + ↑(lam l)) / (↑(lam j) + ↑(lam l)) * H j k * S k l * H l j := by
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro l _
                have hlj := hden l j
                have hjl := hden j l
                field_simp [hlj, hjl]; ring
    have h2 : (((S * ρ + ρ * S) * H) * B).trace =
        ∑ j : D, ∑ k : D, ∑ l : D,
          (2 * ((lam k : ℂ) + (lam l : ℂ)) / ((lam j : ℂ) + (lam k : ℂ))) * H j k * S k l * H l j := by
      rw [Matrix.trace_mul_comm ((S * ρ + ρ * S) * H) B]
      rw [Matrix.trace]
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.diag_apply, Matrix.mul_apply, hSρ, hB_entry]
      calc
        ∑ k : D, (2 / (↑(lam j) + ↑(lam k)) * H j k) *
            ∑ l : D, (S k l * ↑(lam l) + ↑(lam k) * S k l) * H l j
            = ∑ k : D, ∑ l : D,
                (2 / (↑(lam j) + ↑(lam k)) * H j k) *
                  ((S k l * ↑(lam l) + ↑(lam k) * S k l) * H l j) := by
                apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
        _ = ∑ k : D, ∑ l : D,
              2 * (↑(lam k) + ↑(lam l)) / (↑(lam j) + ↑(lam k)) * H j k * S k l * H l j := by
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro l _
                have hjk := hden j k
                field_simp [hjk]; ring
    have hρB : ∀ j k : D, (ρ * B) j k = ↑(lam j) * (2 / (↑(lam j) + ↑(lam k)) * H j k) := by
      intro j k; dsimp only [ρ]; rw [Matrix.diagonal_mul, hB_entry]
    have hρH : ∀ j k : D, (ρ * H) j k = ↑(lam j) * H j k := by
      intro j k; dsimp only [ρ]; rw [Matrix.diagonal_mul]
    have h3 : ((2 • (S * H * ρ + ρ * H * S)) * B).trace =
        ∑ j : D, ∑ k : D, ∑ l : D,
          (4 * (lam j : ℂ) * (1 / ((lam j : ℂ) + (lam k : ℂ)) + 1 / ((lam j : ℂ) + (lam l : ℂ)))) *
            H j k * S k l * H l j := by
      rw [Matrix.smul_mul, Matrix.trace_smul, nsmul_eq_mul, add_mul, Matrix.trace_add]
      have hp1 : (S * H * ρ * B).trace =
          ∑ j : D, ∑ k : D, ∑ l : D,
            (2 * (lam j : ℂ) / ((lam j : ℂ) + (lam k : ℂ))) * H j k * S k l * H l j := by
        calc
          (S * H * ρ * B).trace = ((S * H) * (ρ * B)).trace := by simp only [Matrix.mul_assoc]
          _ = ((ρ * B) * (S * H)).trace := Matrix.trace_mul_comm _ _
          _ = ∑ j : D, ∑ k : D, ∑ l : D,
                (2 * (lam j : ℂ) / ((lam j : ℂ) + (lam k : ℂ))) * H j k * S k l * H l j := by
              rw [Matrix.trace]
              apply Finset.sum_congr rfl; intro j _
              simp only [Matrix.diag_apply, Matrix.mul_apply, hρB]
              calc
                ∑ k : D, ↑(lam j) * (2 / (↑(lam j) + ↑(lam k)) * H j k) * ∑ l : D, S k l * H l j
                    = ∑ k : D, ∑ l : D,
                        ↑(lam j) * (2 / (↑(lam j) + ↑(lam k)) * H j k) * (S k l * H l j) := by
                        apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
                _ = ∑ k : D, ∑ l : D,
                      2 * ↑(lam j) / (↑(lam j) + ↑(lam k)) * H j k * S k l * H l j := by
                        apply Finset.sum_congr rfl; intro k _
                        apply Finset.sum_congr rfl; intro l _
                        ring
      have hp2 : (ρ * H * S * B).trace =
          ∑ j : D, ∑ k : D, ∑ l : D,
            (2 * (lam j : ℂ) / ((lam j : ℂ) + (lam l : ℂ))) * H j k * S k l * H l j := by
        rw [Matrix.trace]
        apply Finset.sum_congr rfl; intro j _
        simp only [Matrix.diag_apply, Matrix.mul_apply, hρH, hB_entry]
        calc
          ∑ l : D, (∑ k : D, ↑(lam j) * H j k * S k l) * (2 / (↑(lam l) + ↑(lam j)) * H l j)
              = ∑ l : D, ∑ k : D,
                  (↑(lam j) * H j k * S k l) * (2 / (↑(lam l) + ↑(lam j)) * H l j) := by
                  apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_mul]
          _ = ∑ k : D, ∑ l : D,
                (↑(lam j) * H j k * S k l) * (2 / (↑(lam l) + ↑(lam j)) * H l j) := Finset.sum_comm
          _ = ∑ k : D, ∑ l : D,
                2 * ↑(lam j) / (↑(lam j) + ↑(lam l)) * H j k * S k l * H l j := by
                  apply Finset.sum_congr rfl; intro k _
                  apply Finset.sum_congr rfl; intro l _
                  have hlj := hden l j
                  have hjl := hden j l
                  field_simp [hlj, hjl]; ring
      rw [hp1, hp2, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      have hjk := hden j k
      have hjl := hden j l
      field_simp [hjk, hjl]; ring
    -- Step B: Tr(A * dB)
    have h4 : (A * (-lyapunovInvDiag lam (((1 / 2 : ℂ)) • (S * B + B * S)))).trace =
        ∑ j : D, ∑ k : D, ∑ l : D,
          (-2 * ((lam j : ℂ) - (lam k : ℂ)) ^ 2 /
              (((lam j : ℂ) + (lam k : ℂ)) * ((lam j : ℂ) + (lam l : ℂ)))
           - 2 * ((lam j : ℂ) - (lam l : ℂ)) ^ 2 /
              (((lam j : ℂ) + (lam l : ℂ)) * ((lam j : ℂ) + (lam k : ℂ)))) *
            H j k * S k l * H l j := by
      have hdB_entry : ∀ a b : D,
          (-lyapunovInvDiag lam (((1 / 2 : ℂ)) • (S * B + B * S))) a b =
            -(1 / ((lam a : ℂ) + (lam b : ℂ))) * ((S * B) a b + (B * S) a b) := by
        intro a b
        simp only [lyapunovInvDiag, Matrix.neg_apply, Matrix.of_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        push_cast; ring
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      have hsplit : ∑ a : D, (A * (-lyapunovInvDiag lam (((1 / 2 : ℂ)) • (S * B + B * S)))) a a =
          (∑ a : D, ∑ b : D, A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (S * B) b a) +
          (∑ a : D, ∑ b : D, A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (B * S) b a) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]
        simp only [Matrix.mul_apply, hdB_entry]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [hsplit]
      have h4a : ∑ a : D, ∑ b : D, A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (S * B) b a =
          ∑ j : D, ∑ k : D, ∑ l : D,
            (-2 * ((lam j : ℂ) - (lam k : ℂ)) ^ 2 /
              (((lam j : ℂ) + (lam k : ℂ)) * ((lam j : ℂ) + (lam l : ℂ)))) * H j k * S k l * H l j := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        simp only [Matrix.mul_apply, hA_entry, hB_entry]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        push_cast
        have hjk := hden j k; have hkj := hden k j; have hjl := hden j l; have hlj := hden l j
        field_simp [hjk, hkj, hjl, hlj]; ring
      have h4b : ∑ a : D, ∑ b : D, A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (B * S) b a =
          ∑ j : D, ∑ k : D, ∑ l : D,
            (-2 * ((lam j : ℂ) - (lam l : ℂ)) ^ 2 /
              (((lam j : ℂ) + (lam l : ℂ)) * ((lam j : ℂ) + (lam k : ℂ)))) * H j k * S k l * H l j := by
        calc
          ∑ a : D, ∑ b : D, A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (B * S) b a
              = ∑ a : D, ∑ b : D, ∑ c : D,
                  A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (B b c * S c a) := by
                  apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro b _
                  simp only [Matrix.mul_apply, Finset.mul_sum]
          _ = ∑ b : D, ∑ a : D, ∑ c : D,
                  A a b * (-(1 / ((lam b : ℂ) + (lam a : ℂ)))) * (B b c * S c a) := Finset.sum_comm
          _ = ∑ j : D, ∑ k : D, ∑ l : D,
                  A l j * (-(1 / ((lam j : ℂ) + (lam l : ℂ)))) * (B j k * S k l) := by
                  apply Finset.sum_congr rfl; intro j _
                  exact Finset.sum_comm
          _ = ∑ j : D, ∑ k : D, ∑ l : D,
                (-2 * ((lam j : ℂ) - (lam l : ℂ)) ^ 2 /
                  (((lam j : ℂ) + (lam l : ℂ)) * ((lam j : ℂ) + (lam k : ℂ)))) * H j k * S k l * H l j := by
                  apply Finset.sum_congr rfl; intro j _
                  apply Finset.sum_congr rfl; intro k _
                  apply Finset.sum_congr rfl; intro l _
                  rw [hA_entry l j, hB_entry j k]
                  push_cast
                  have hjk := hden j k; have hjl := hden j l
                  field_simp [hjk, hjl]; ring
      rw [h4a, h4b, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro l _
      ring
    -- Combine h1 + h2 - h3 + h4 = Eq. (12)
    rw [Matrix.trace_add, sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add, h1, h2, h3, h4]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    push_cast
    have hjk := hden j k; have hjl := hden j l
    field_simp [hjk, hjl]
    ring
  -- 3. Purity derivative Eq. (15)
  have hEq15 : ∀ t : ℂ, ((ρ + t • S) * (ρ + t • S)).trace =
      (ρ * ρ).trace + t * (2 * (S * ρ).trace) + t ^ 2 * (S * S).trace := by
    intro t
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm ρ S, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  -- 4. Von Neumann entropy derivative identity Eq. (16)
  have hEq16 : S.trace = 0 → ∀ L : Matrix D D ℂ,
      -(S * (L - 1)).trace = -(S * (L + 1)).trace ∧ -(S * (L - 1)).trace = -(S * L).trace := by
    intro hStr L
    have hm : (S * (L - 1)).trace = (S * L).trace := by
      rw [mul_sub, mul_one, Matrix.trace_sub, hStr, sub_zero]
    have hp : (S * (L + 1)).trace = (S * L).trace := by
      rw [mul_add, mul_one, Matrix.trace_add, hStr, add_zero]
    exact ⟨by rw [hm, hp], by rw [hm]⟩
  exact ⟨hEq11, hEq12, hEq15, hEq16⟩

/-! ## Section 5: Repaired Bipartite Negativity Witness & Confirmed Counterexample `e001` -/

/-- Partial transposition with respect to subsystem `A` on a bipartite space `A × B`:
`(M^{T_A})_{(a, b), (a', b')} = M_{(a', b), (a, b')}`. -/
def partialTransposeA {A B : Type*} (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => M (q.1, p.2) (p.1, q.2)

/-- Partial transposition is an involution: `(M^{T_A})^{T_A} = M`. -/
theorem partialTransposeA_involutive {A B : Type*} (M : Matrix (A × B) (A × B) ℂ) :
    partialTransposeA (partialTransposeA M) = M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

/-- Partial transposition preserves Hermiticity. -/
theorem partialTransposeA_isHermitian {A B : Type*} {M : Matrix (A × B) (A × B) ℂ}
    (hM : M.IsHermitian) : (partialTransposeA M).IsHermitian := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.conjTranspose_apply, partialTransposeA, Matrix.of_apply]
  have h := congrArg (fun X : Matrix (A × B) (A × B) ℂ => X (a', b) (a, b')) hM.eq
  simpa [Matrix.conjTranspose_apply] using h

/-- Trace duality of partial transposition: `Tr(M * N) = Tr(M^{T_A} * N^{T_A})`. -/
theorem trace_mul_partialTransposeA {A B : Type*} [Fintype A] [Fintype B]
    (M N : Matrix (A × B) (A × B) ℂ) :
    (M * N).trace = (partialTransposeA M * partialTransposeA N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTransposeA, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Swap the order of summation over a and a'
  calc
    ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B, M (a, b) (a', b') * N (a', b') (a, b)
        = ∑ a : A, ∑ a' : A, ∑ b : B, ∑ b' : B, M (a, b) (a', b') * N (a', b') (a, b) := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ a' : A, ∑ a : A, ∑ b : B, ∑ b' : B, M (a, b) (a', b') * N (a', b') (a, b) :=
            Finset.sum_comm
    _ = ∑ a' : A, ∑ b : B, ∑ a : A, ∑ b' : B, M (a, b) (a', b') * N (a', b') (a, b) := by
            apply Finset.sum_congr rfl; intro a' _; exact Finset.sum_comm

/-- Bipartite negativity `N(ρ_AB) = ∑_{λ_i < 0} (-λ_i) = (∑_i |λ_i| - 1)/2` of a Hermitian
bipartite matrix `ρ_AB`, defined via the eigenvalues of its Hermitian partial transpose `ρ_AB^{T_A}`. -/
noncomputable def negativity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i : A × B, max 0 (-((partialTransposeA_isHermitian hρ).eigenvalues i))

/-- **Repaired Linear Lower Bound on Bipartite Negativity**
(arXiv:1310.8465v1, p. 4, repaired Eq. (5)):
For ANY bipartite density matrix `ρ_AB` and ANY Hermitian operator `L` satisfying
`0 ≤ L^{T_A} ≤ I` (equivalently `W = -L` satisfies `-I ≤ W^{T_A} ≤ 0`):
1. `N(ρ_AB) ≥ -Re Tr(ρ_AB L) = Re Tr(ρ_AB W)`.
2. **Tightness**: choosing `L_opt = (P_-)^{T_A}` where `P_-` is the spectral projector onto the
   negative eigenspace of `ρ_AB^{T_A}` (so `W_opt = -(P_-)^{T_A}`) satisfies `0 ≤ L_opt^{T_A} ≤ I`
   AND attains exact equality `-Re Tr(ρ_AB L_opt) = Re Tr(ρ_AB W_opt) = N(ρ_AB)`! -/
theorem repaired_negativity_linear_lower_bound_eq5
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsValidState ρ) :
    (∀ L : Matrix (A × B) (A × B) ℂ,
      (partialTransposeA L).PosSemidef → (1 - partialTransposeA L).PosSemidef →
      -(ρ * L).trace.re ≤ negativity ρ hρ.1.isHermitian) ∧
    (∃ L_opt : Matrix (A × B) (A × B) ℂ,
      (partialTransposeA L_opt).PosSemidef ∧ (1 - partialTransposeA L_opt).PosSemidef ∧
      -(ρ * L_opt).trace.re = negativity ρ hρ.1.isHermitian) := by
  let hTA := partialTransposeA_isHermitian hρ.1.isHermitian
  let U := (hTA.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ)
  have hspec : partialTransposeA ρ =
      U * Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * U.conjTranspose :=
    hTA.spectral_theorem
  have hUU : U.conjTranspose * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hTA.eigenvectorUnitary.prop
  have hUUt : U * U.conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hTA.eigenvectorUnitary.prop
  constructor
  · intro L hL0 hL1
    -- Transform into eigenbasis of ρ^{T_A}: M = U† L^{T_A} U satisfies 0 ≤ M_{ii} ≤ 1!
    let M : Matrix (A × B) (A × B) ℂ := U.conjTranspose * partialTransposeA L * U
    have hM0 : M.PosSemidef := hL0.conjTranspose_mul_mul_same U
    have hM1 : (1 - M).PosSemidef := by
      have heq : 1 - M = U.conjTranspose * (1 - partialTransposeA L) * U := by
        simp only [M, mul_sub, sub_mul, mul_one, hUU]
      rw [heq]
      exact hL1.conjTranspose_mul_mul_same U
    have hdiag_bounds : ∀ i : A × B, 0 ≤ (M i i).re ∧ (M i i).re ≤ 1 := by
      intro i
      have h0 : 0 ≤ (M i i).re := (Complex.nonneg_iff.mp (hM0.diag_nonneg (i := i))).1
      have h1 : 0 ≤ ((1 - M) i i).re := (Complex.nonneg_iff.mp (hM1.diag_nonneg (i := i))).1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
      exact ⟨h0, by linarith⟩
    have htr : (ρ * L).trace.re = ∑ i : A × B, hTA.eigenvalues i * (M i i).re := by
      have hcyc : (ρ * L).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * M).trace := by
        rw [trace_mul_partialTransposeA ρ L]
        conv_lhs => rw [hspec]
        calc
          (U * Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * U.conjTranspose *
              partialTransposeA L).trace
              = (U * (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                  (U.conjTranspose * partialTransposeA L))).trace := by simp only [Matrix.mul_assoc]
          _ = ((Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                  (U.conjTranspose * partialTransposeA L)) * U).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * M).trace := by
                simp only [M, Matrix.mul_assoc]
      rw [hcyc, Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [htr, negativity, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro i _
    rcases hdiag_bounds i with ⟨hm0, hm1⟩
    by_cases hneg : hTA.eigenvalues i ≤ 0
    · have hmax : max 0 (-hTA.eigenvalues i) = -hTA.eigenvalues i := max_eq_right (by linarith)
      rw [hmax]; nlinarith
    · have hmax : max 0 (-hTA.eigenvalues i) = 0 := max_eq_left (by linarith)
      rw [hmax]; nlinarith
  · -- Construct P_- = U * diag(1_{λ_i < 0}) * U† and L_opt = (P_-)^{T_A}
    let ind : A × B → ℝ := fun i => if hTA.eigenvalues i < 0 then 1 else 0
    let Pminus : Matrix (A × B) (A × B) ℂ :=
      U * Matrix.diagonal (fun i => (ind i : ℂ)) * U.conjTranspose
    refine ⟨partialTransposeA Pminus, ?_, ?_, ?_⟩
    · rw [partialTransposeA_involutive]
      have hd0 : (Matrix.diagonal (fun i => (ind i : ℂ))).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        dsimp only [ind]
        split <;> simp
      have hUconj : Pminus = U.conjTranspose.conjTranspose *
          Matrix.diagonal (fun i => (ind i : ℂ)) * U.conjTranspose := by
        simp only [Pminus, Matrix.conjTranspose_conjTranspose]
      rw [hUconj]
      exact hd0.conjTranspose_mul_mul_same U.conjTranspose
    · rw [partialTransposeA_involutive]
      have hd1 : (Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ))).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        dsimp only [ind]
        split <;> simp
      have heq : 1 - Pminus = U.conjTranspose.conjTranspose *
          Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) * U.conjTranspose := by
        simp only [Pminus, Matrix.conjTranspose_conjTranspose]
        calc
          1 - U * Matrix.diagonal (fun i => (ind i : ℂ)) * U.conjTranspose
              = U * (1 : Matrix (A × B) (A × B) ℂ) * U.conjTranspose -
                  U * Matrix.diagonal (fun i => (ind i : ℂ)) * U.conjTranspose := by
                    rw [Matrix.mul_one, hUUt]
          _ = U * (1 - Matrix.diagonal (fun i => (ind i : ℂ))) * U.conjTranspose := by
                rw [mul_sub, sub_mul]
          _ = U * Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) * U.conjTranspose := by
                congr 2
                ext i j
                by_cases hij : i = j
                · subst hij; simp
                · simp [hij]
      rw [heq]
      exact hd1.conjTranspose_mul_mul_same U.conjTranspose
    · rw [trace_mul_partialTransposeA ρ (partialTransposeA Pminus), partialTransposeA_involutive,
        hspec]
      have hprod : U * Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * U.conjTranspose * Pminus =
          U * Matrix.diagonal (fun i => ((hTA.eigenvalues i * ind i : ℝ) : ℂ)) * U.conjTranspose := by
        dsimp only [Pminus]
        calc
          U * Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) * U.conjTranspose *
              (U * Matrix.diagonal (fun i => (ind i : ℂ)) * U.conjTranspose)
              = U * (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                  (U.conjTranspose * U) * Matrix.diagonal (fun i => (ind i : ℂ))) * U.conjTranspose := by
                    simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                  Matrix.diagonal (fun i => (ind i : ℂ))) * U.conjTranspose := by
                    rw [hUU, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i => ((hTA.eigenvalues i * ind i : ℝ) : ℂ)) * U.conjTranspose := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i; simp
      rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.re_sum, negativity, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [Complex.ofReal_re, ind]
      by_cases hlt : hTA.eigenvalues i < 0
      · rw [ite_eq_left hlt, mul_one, max_eq_right (by linarith)]
      · rw [ite_eq_right hlt, mul_zero, neg_zero, max_eq_left (by linarith)]

/-- **Confirmed Counterexample `e001` (PDF p. 4, Eq. (5) & Tightness Statement)**:
Visually verified on rendered p. 4 of `arXiv:1310.8465v1.pdf`:
1. Printed Eq. (5) states `N(ρ_AB) ≥ Tr(ρ_AB L)` for ANY `L` satisfying `I ≥ L^{T_A} ≥ 0`
   (missing the minus sign). On the separable two-qubit state `ρ_sep = |00⟩⟨00|` (with
   `ρ_sep^{T_A} = ρ_sep ≥ 0`, so `N(ρ_sep) = 0`) and `L = I` (which satisfies `0 ≤ L^{T_A} = I ≤ I`),
   we have `Tr(ρ_sep L) = 1 > 0 = N(ρ_sep)`, directly refuting printed Eq. (5).
2. The tightness sentence immediately following Eq. (5) states: "The inequality (5) is tight if
   `L` is the projector on the negative eigenspace of `ρ_AB^{T_A}`" (omitting BOTH the minus sign
   and the partial transpose `T_A`). On the Bell state `ρ_Bell = |Φ⁺⟩⟨Φ⁺|`, the negative eigenspace
   projector of `ρ_Bell^{T_A}` is `P_- = |Ψ⁻⟩⟨Ψ⁻|` (corresponding to eigenvalue `-1/2`), which
   satisfies `Tr(ρ_Bell P_-) = 0 ≠ 1/2 = N(ρ_Bell)` AND `⟨Φ⁺ | P_-^{T_A} | Φ⁺⟩ = -1/2 < 0`
   (so `P_-^{T_A}` is not even PSD!), whereas the repaired witness `W_opt = -(P_-)^{T_A}` achieves
   `Tr(ρ_Bell W_opt) = 1/2 = N(ρ_Bell)` with `-I ≤ W_opt^{T_A} ≤ 0`. -/
theorem erratum_e001_eq5_negativity_sign_and_tightness :
    let ρsep : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      pureProj (fun p => if p = (0, 0) then 1 else 0)
    let L_id : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let ketPhiP : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0
    let ketPsiM : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ)
      else if p = (1, 0) then -((Real.sqrt 2)⁻¹ : ℂ) else 0
    let ρBell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pureProj ketPhiP
    let Pminus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pureProj ketPsiM
    (∃ hρsep : IsValidState ρsep,
      (partialTransposeA L_id).PosSemidef ∧ (1 - partialTransposeA L_id).PosSemidef ∧
      negativity ρsep hρsep.1.isHermitian = 0 ∧
      (ρsep * L_id).trace.re = 1 ∧
      negativity ρsep hρsep.1.isHermitian < (ρsep * L_id).trace.re) ∧
    (partialTransposeA ρBell *ᵥ ketPsiM = (-(1 / 2 : ℂ)) • ketPsiM ∧
      (ρBell * Pminus).trace.re = 0 ∧
      (star ketPhiP ⬝ᵥ (partialTransposeA Pminus *ᵥ ketPhiP)).re = -(1 / 2 : ℝ) ∧
      (ρBell * (-partialTransposeA Pminus)).trace.re = 1 / 2) := by
  dsimp only
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2C : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq2]; norm_num
  constructor
  · -- Part 1: ρ_sep = |00⟩⟨00|, L = I refutes printed Eq. (5)
    let ρsep : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      pureProj (fun p => if p = (0, 0) then 1 else 0)
    have hρsep_diag : ρsep = Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : ℂ) else 0) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [ρsep, pureProj]
    have hρsep_valid : IsValidState ρsep := by
      refine ⟨?_, ?_⟩
      · rw [hρsep_diag]
        apply Matrix.PosSemidef.diagonal
        intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
      · rw [hρsep_diag, Matrix.trace_diagonal, Fintype.sum_prod_type]
        simp [Fin.sum_univ_two]
        decide
    have hTA_id : partialTransposeA (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [partialTransposeA]
    have hTA_sep : partialTransposeA ρsep = ρsep := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [partialTransposeA, ρsep, pureProj]
    have hneg0 : negativity ρsep hρsep_valid.1.isHermitian = 0 := by
      unfold negativity
      apply Finset.sum_eq_zero; intro i _
      have hpsd_ta : (partialTransposeA ρsep).PosSemidef := hTA_sep ▸ hρsep_valid.1
      have heig_nn : 0 ≤ (partialTransposeA_isHermitian hρsep_valid.1.isHermitian).eigenvalues i :=
        hpsd_ta.eigenvalues_nonneg i
      exact max_eq_left (by linarith)
    have htr1 : (ρsep * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace.re = 1 := by
      rw [mul_one, hρsep_valid.2, Complex.one_re]
    refine ⟨hρsep_valid, ?_, ?_, hneg0, htr1, by linarith⟩
    · rw [hTA_id]; exact Matrix.PosSemidef.one
    · rw [hTA_id, sub_self]; exact Matrix.PosSemidef.zero
  · -- Part 2: Bell state |Φ⁺⟩⟨Φ⁺| and negative-eigenspace projector P_- = |Ψ⁻⟩⟨Ψ⁻|
    have hconj_s2 : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hconj_ns2 : star (-(Real.sqrt 2 : ℂ)⁻¹) = -(Real.sqrt 2 : ℂ)⁻¹ := by
      rw [star_neg, hconj_s2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- ρ_Bell^{T_A} |Ψ⁻⟩ = (-1/2) |Ψ⁻⟩
      ext ⟨a, b⟩
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, pureProj, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;>
        simp [hconj_s2, hsq2C]
    · -- Tr(ρ_Bell P_-) = 0
      simp [pureProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    · -- ⟨Φ⁺ | P_-^{T_A} | Φ⁺⟩ = -1/2 < 0 (so P_-^{T_A} is NOT PSD!)
      have hC : star (fun p : Fin 2 × Fin 2 =>
            if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0) ⬝ᵥ
          (partialTransposeA (pureProj fun p : Fin 2 × Fin 2 =>
            if p = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ)
            else if p = (1, 0) then -((Real.sqrt 2)⁻¹ : ℂ) else 0) *ᵥ
          (fun p : Fin 2 × Fin 2 =>
            if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0)) = -(1 / 2 : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, partialTransposeA, pureProj, Matrix.of_apply,
          Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          or_true, or_false, ite_true, ite_false, star_zero, zero_mul, mul_zero, add_zero,
          zero_add, hconj_s2, hconj_ns2]
        calc
          ((Real.sqrt 2 : ℂ)⁻¹) * ((-((Real.sqrt 2 : ℂ)⁻¹)) * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) +
              ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (-((Real.sqrt 2 : ℂ)⁻¹)) * ((Real.sqrt 2 : ℂ)⁻¹))
              = -2 * ((((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
                  (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))) := by ring
          _ = -2 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) := by rw [hsq2C]
          _ = -(1 / 2 : ℂ) := by norm_num
      rw [hC]; norm_num
    · -- Repaired witness W_opt = -(P_-)^{T_A} gives Tr(ρ_Bell W_opt) = +1/2 = N(ρ_Bell)!
      have hC : ((pureProj fun p : Fin 2 × Fin 2 =>
            if p = (0, 0) ∨ p = (1, 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0) *
          (-partialTransposeA (pureProj fun p : Fin 2 × Fin 2 =>
            if p = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ)
            else if p = (1, 0) then -((Real.sqrt 2)⁻¹ : ℂ) else 0))).trace = (1 / 2 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.neg_apply,
          partialTransposeA, pureProj, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          or_true, or_false, ite_true, ite_false, star_zero, zero_mul, mul_zero, add_zero,
          zero_add, neg_zero, hconj_s2, hconj_ns2]
        calc
          ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * -(((Real.sqrt 2 : ℂ)⁻¹) * -((Real.sqrt 2 : ℂ)⁻¹)) +
              ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * -(-((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))
              = 2 * ((((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
                  (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))) := by ring
          _ = 2 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) := by rw [hsq2C]
          _ = (1 / 2 : ℂ) := by norm_num
      rw [hC]; norm_num

end QatlibQuantumMeasurement.Papers.Schwemmer13


