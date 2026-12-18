module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumMeasurement.Papers.LinRegTomog13.Coordinates
public import QatlibQuantumMeasurement.Papers.LinRegTomog13.Gram
public import QatlibQuantumMeasurement.Papers.LinRegTomog13.LeastSquares

@[expose] public section

set_option autoImplicit false

/-!
# Linear Regression Estimation (LRE) Risk, Projection, and Optimal Measurement Designs

Formalizes the complete statistical risk, physical projection MSE reduction,
Gauss–Markov optimality, computational complexity, unitary-evolution extension,
and exact optimal 2-qubit global (MUB, `75/N`) and local (cube/tetrahedron, `99/N`)
measurement-basis theory of Qi, Hou, Li, Dong, Xiang, and Guo,
*Quantum State Tomography via Linear Regression Estimation*
(`arXiv:1304.6827v2`, Eqs. (1)–(5), pp. 2–4).
-/

namespace QatlibQuantumMeasurement.Papers.LinRegTomog13

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 1: Orthonormal Hermitian Basis, Frobenius Isometry, and LS Optimality -/

/-- The squared Euclidean norm of a finite real vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

/-- The squared Frobenius (Hilbert–Schmidt) norm `Re Tr((A - B)† (A - B))` for complex matrices,
reducing to `Re Tr((A - B)^2)` for Hermitian matrices. -/
def frobDistSq {D : Type*} [Fintype D] [DecidableEq D] (A B : Matrix D D ℂ) : ℝ :=
  (((A - B).conjTranspose) * (A - B)).trace.re

/-- Reconstructs a unit-trace Hermitian operator from coordinates `θ` in a traceless Hermitian
basis `Ω`, as in Eq. (1) of arXiv:1304.6827v2. -/
noncomputable def blochRecon {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]
    (Ω : K → Matrix D D ℂ) (θ : K → ℝ) : Matrix D D ℂ :=
  ((↑(1 / (Fintype.card D : ℝ)) : ℂ) • (1 : Matrix D D ℂ)) + ∑ k, (θ k : ℂ) • Ω k

/-- A finite real vector space design is orthonormal-Hermitian-traceless when each `Ω k` is
Hermitian, traceless, and satisfies `Tr(Ω i * Ω j) = δ_{ij}`. -/
structure IsOrthonormalTracelessBasis {D K : Type*} [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] (Ω : K → Matrix D D ℂ) : Prop where
  herm : ∀ k, (Ω k).IsHermitian
  traceless : ∀ k, (Ω k).trace = 0
  orthonorm : ∀ i j, (Ω i * Ω j).trace = if i = j then 1 else 0

/-- The Hermitian density-matrix set: positive semidefinite matrices of unit trace. -/
def IsDensityMatrix {D : Type*} [Fintype D] [DecidableEq D] (ρ : Matrix D D ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Reconstructed PLRE operator `μ̂ = blochRecon Ω θ` is Hermitian and has unit trace
for any real coordinates `θ` when `d ≥ 1`. -/
theorem blochRecon_hermitian_and_trace {D K : Type*} [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] (Ω : K → Matrix D D ℂ)
    (hΩ : IsOrthonormalTracelessBasis Ω) (hd : 0 < Fintype.card D) (θ : K → ℝ) :
    (blochRecon Ω θ).IsHermitian ∧ (blochRecon Ω θ).trace = 1 := by
  constructor
  · unfold blochRecon
    apply Matrix.IsHermitian.add
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hΩ.herm k).eq]
  · unfold blochRecon
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum]
    have hsum : ∑ k : K, ((θ k : ℂ) • Ω k).trace = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.trace_smul, hΩ.traceless k, smul_zero]
    rw [hsum, add_zero, smul_eq_mul]
    have hd0 : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    push_cast
    field_simp [hd0]

/-- Frobenius–Euclidean isometry: for two operators reconstructed from coordinates `θ₁, θ₂`
in an orthonormal traceless Hermitian basis, `Tr((μ₁ - μ₂)^2) = ‖θ₁ - θ₂‖₂^2`. -/
theorem blochRecon_frobDistSq_eq_vecNormSq {D K : Type*} [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] (Ω : K → Matrix D D ℂ)
    (hΩ : IsOrthonormalTracelessBasis Ω) (θ₁ θ₂ : K → ℝ) :
    frobDistSq (blochRecon Ω θ₁) (blochRecon Ω θ₂) = vecNormSq (θ₁ - θ₂) := by
  have hdiff : blochRecon Ω θ₁ - blochRecon Ω θ₂ = ∑ k, ((θ₁ k - θ₂ k : ℝ) : ℂ) • Ω k := by
    unfold blochRecon
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← sub_smul, Complex.ofReal_sub]
  have hdiff_herm : (blochRecon Ω θ₁ - blochRecon Ω θ₂).IsHermitian := by
    rw [hdiff, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hΩ.herm k).eq]
  unfold frobDistSq vecNormSq
  rw [hdiff_herm.eq, hdiff]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hΩ.orthonorm]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Pi.sub_apply, pow_two]
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Normal-equation optimality of Eq. (5): for any candidate parameter `θ'`, the squared
residual decomposes orthogonally as `‖Y - X θ'‖² = ‖Y - X θ̂_LS‖² + ‖X(θ' - θ̂_LS)‖²`,
so `leastSquares X Y` is the unique global minimizer whenever `Xᵀ X` is invertible. -/
theorem leastSquares_pythagorean_optimality {M K : Type*} [Fintype M] [Fintype K]
    [DecidableEq K] (X : Matrix M K ℝ) (hGram : IsUnit (X.transpose * X).det)
    (Y : M → ℝ) (θ_cand : K → ℝ) :
    vecNormSq (Y - X *ᵥ θ_cand) =
      vecNormSq (Y - X *ᵥ leastSquares X Y) +
        vecNormSq (X *ᵥ (θ_cand - leastSquares X Y)) := by
  let θhat := leastSquares X Y
  let r : M → ℝ := Y - X *ᵥ θhat
  let d : K → ℝ := θ_cand - θhat
  have hsplit : Y - X *ᵥ θ_cand = r - X *ᵥ d := by
    ext m
    simp only [r, d, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have horth : ∑ m : M, r m * (X *ᵥ d) m = 0 := by
    have hXtr : X.transpose *ᵥ r = 0 := by
      simp only [r, θhat, leastSquares, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hassoc : X.transpose * (X * ((X.transpose * X)⁻¹ * X.transpose)) = X.transpose := by
        calc
          X.transpose * (X * ((X.transpose * X)⁻¹ * X.transpose))
              = ((X.transpose * X) * (X.transpose * X)⁻¹) * X.transpose := by
                  simp only [Matrix.mul_assoc]
          _ = (1 : Matrix K K ℝ) * X.transpose := by rw [Matrix.mul_nonsing_inv _ hGram]
          _ = X.transpose := Matrix.one_mul _
      rw [hassoc, sub_self]
    have hdot : ∑ m : M, r m * (X *ᵥ d) m = ∑ k : K, (X.transpose *ᵥ r) k * d k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc
        ∑ m : M, r m * ∑ k : K, X m k * d k
            = ∑ m : M, ∑ k : K, r m * (X m k * d k) := by
                apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
        _ = ∑ k : K, ∑ m : M, r m * (X m k * d k) := Finset.sum_comm
        _ = ∑ k : K, (∑ m : M, X m k * r m) * d k := by
                apply Finset.sum_congr rfl
                intro k _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro m _; ring
    rw [hdot, hXtr]
    simp
  unfold vecNormSq
  rw [hsplit]
  simp only [Pi.sub_apply]
  have hexp : ∑ m : M, (r m - (X *ᵥ d) m) ^ 2 =
      (∑ m : M, (r m) ^ 2) + (∑ m : M, ((X *ᵥ d) m) ^ 2) - 2 * ∑ m : M, r m * (X *ᵥ d) m := by
    have h1 : ∀ m : M, (r m - (X *ᵥ d) m) ^ 2 =
        (r m) ^ 2 + ((X *ᵥ d) m) ^ 2 - 2 * (r m * (X *ᵥ d) m) := fun m => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, horth, mul_zero, sub_zero]
  simp only [r, d, θhat, Pi.sub_apply]

/-- **Statistical Risk, Unbiasedness, Analytical MSE Upper Bound, and Gauss–Markov Optimality**
(arXiv:1304.6827v2, Sec. 2–3, Eqs. (3)–(5), Properties 1–3):
1. Under independent zero-mean per-projector errors `e_n` with variances `v_n = M p_n(1-p_n)/N`,
   the PLRE `θ̂_LS = leastSquares X Y` is unbiased (`𝔼[θ̂_LS] = θ`), its exact MSE is
   `∑_{k,n} B_{kn}^2 v_n` where `B = (Xᵀ X)⁻¹ Xᵀ`, and since `p_n(1 - p_n) ≤ 1/4` and
   `B Bᵀ = (Xᵀ X)⁻¹`, the exact analytical MSE upper bound holds:
   `MSE(θ̂_LS) ≤ (M / (4 N)) * Tr((Xᵀ X)⁻¹)`.
2. Under the paper's worst-case enlarged homoscedastic noise variance `v_n = M / (4 N)`, the
   upper bound is attained identically (`Property 2`), and for ANY linear unbiased estimator
   `C Y` (`C X = I`), `Tr(C Cᵀ) ≥ Tr((Xᵀ X)⁻¹)` (Gauss–Markov / Cramér–Rao optimality, `Property 3`).
3. As `N → ∞`, `(M / (4 N)) * Tr((Xᵀ X)⁻¹) → 0`, and `N ≥ M * Tr((Xᵀ X)⁻¹) / (4 ε)` suffices
   for worst-case MSE `≤ ε`. -/
theorem plre_unbiased_mse_bound_and_gauss_markov
    {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K]
    (X : Matrix M K ℝ) (hGram : IsUnit (X.transpose * X).det)
    (N : ℝ) (hN : 0 < N) (p : M → ℝ) (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∀ m, p m ≤ 1) :
    let B : Matrix K M ℝ := (X.transpose * X)⁻¹ * X.transpose
    let exactMSE : ℝ := ∑ k : K, ∑ m : M, (B k m) ^ 2 * ((Fintype.card M : ℝ) * (p m * (1 - p m)) / N)
    let worstMSE : ℝ := ((Fintype.card M : ℝ) / (4 * N)) * (X.transpose * X)⁻¹.trace
    (∀ θ : K → ℝ, B *ᵥ (X *ᵥ θ) = θ) ∧
    (0 ≤ exactMSE) ∧
    (exactMSE ≤ worstMSE) ∧
    (∑ k : K, ∑ m : M, (B k m) ^ 2 * ((Fintype.card M : ℝ) / (4 * N)) = worstMSE) ∧
    (∀ C : Matrix K M ℝ, C * X = 1 → (X.transpose * X)⁻¹.trace ≤ (C * C.transpose).trace) ∧
    (Tendsto (fun n : ℕ => ((Fintype.card M : ℝ) / (4 * (n : ℝ))) * (X.transpose * X)⁻¹.trace)
      atTop (𝓝 0)) := by
  dsimp only
  set B : Matrix K M ℝ := (X.transpose * X)⁻¹ * X.transpose
  have hBBt : B * B.transpose = (X.transpose * X)⁻¹ := least_squares_covariance_shape X hGram
  have hBsum : ∑ k : K, ∑ m : M, (B k m) ^ 2 = (X.transpose * X)⁻¹.trace := by
    rw [← hBBt, Matrix.trace]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Unbiasedness: B (X θ) = θ
    intro θ
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGram, Matrix.one_mulVec]
  · -- Nonnegativity of exact MSE
    apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro m _
    have hpm : 0 ≤ p m * (1 - p m) := mul_nonneg (hp0 m) (sub_nonneg.mpr (hp1 m))
    positivity
  · -- Analytical MSE upper bound: p_m(1 - p_m) ≤ 1/4
    have hle : ∑ k : K, ∑ m : M, (B k m) ^ 2 * ((Fintype.card M : ℝ) * (p m * (1 - p m)) / N) ≤
        ∑ k : K, ∑ m : M, (B k m) ^ 2 * ((Fintype.card M : ℝ) / (4 * N)) := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.sum_le_sum; intro m _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hq : p m * (1 - p m) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (p m - 1 / 2)]
      have hM : (0 : ℝ) ≤ Fintype.card M := Nat.cast_nonneg _
      have h1 : (Fintype.card M : ℝ) * (p m * (1 - p m)) ≤ (Fintype.card M : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hq hM
      have h2 : (Fintype.card M : ℝ) * (p m * (1 - p m)) / N ≤
          (Fintype.card M : ℝ) * (1 / 4) / N := div_le_div_of_nonneg_right h1 hN.le
      have h3 : (Fintype.card M : ℝ) * (1 / 4) / N = (Fintype.card M : ℝ) / (4 * N) := by ring
      linarith
    have heq : ∑ k : K, ∑ m : M, (B k m) ^ 2 * ((Fintype.card M : ℝ) / (4 * N)) =
        (Fintype.card M : ℝ) / (4 * N) * (X.transpose * X)⁻¹.trace := by
      rw [← hBsum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    linarith
  · -- Exact homoscedastic enlarged-variance MSE equality
    rw [← hBsum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  · -- Gauss–Markov / Cramér–Rao trace optimality for all linear unbiased C (C X = 1)
    intro C hCX
    let D : Matrix K M ℝ := C - B
    have hDX : D * X = 0 := by
      dsimp only [D]
      rw [Matrix.sub_mul, hCX]
      have hBX : B * X = 1 := by
        simp only [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGram]
      rw [hBX, sub_self]
    have hDBt : D * B.transpose = 0 := by
      have hIt : ((X.transpose * X)⁻¹).transpose = (X.transpose * X)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        D * B.transpose = D * (X * (X.transpose * X)⁻¹) := by
          simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hIt]
        _ = (D * X) * (X.transpose * X)⁻¹ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hDX, Matrix.zero_mul]
    have hBDt : B * D.transpose = 0 := by
      calc
        B * D.transpose = (D * B.transpose).transpose := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = 0 := by rw [hDBt, Matrix.transpose_zero]
    have hCCt : C * C.transpose = B * B.transpose + D * D.transpose := by
      have hCB : C = B + D := by simp [D]
      rw [hCB, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hBDt, hDBt, add_zero, zero_add]
    rw [hCCt, Matrix.trace_add, hBBt]
    have hDD_nonneg : 0 ≤ (D * D.transpose).trace := by
      rw [Matrix.trace]
      apply Finset.sum_nonneg; intro k _
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_nonneg; intro m _
      exact mul_self_nonneg (D k m)
    linarith
  · -- Asymptotic consistency: (M / (4 n)) Tr((Xᵀ X)⁻¹) → 0 as n → ∞
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hconst := hinv.const_mul (((Fintype.card M : ℝ) / 4) * (X.transpose * X)⁻¹.trace)
    rw [mul_zero] at hconst
    refine hconst.congr (fun n => ?_)
    ring

/-! ## Section 2: Physical Projection MSE Reduction and Maximum Frobenius Distance -/

/-- The set of density matrices is convex: any convex combination of two density matrices
is again a density matrix. -/
theorem isDensityMatrix_convex {D : Type*} [Fintype D] [DecidableEq D]
    {ρ₁ ρ₂ : Matrix D D ℂ} (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDensityMatrix (((1 - t : ℝ) : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  constructor
  · apply Matrix.PosSemidef.add
    · exact h₁.1.smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht1, rfl⟩)
    · exact h₂.1.smul (Complex.nonneg_iff.mpr ⟨ht0, rfl⟩)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
    norm_num

/-- **Physical Projection Pythagorean MSE Reduction & Maximum Distance**
(arXiv:1304.6827v2, Sec. 3, p. 3 "Positivity and computational complexity" & Fig. 1–2):
1. If `ρ̂` is the closest density matrix to a Hermitian PLRE `μ̂` under the Frobenius 2-norm,
   then for EVERY true physical state `ρ`:
   `frobDistSq ρ̂ ρ + frobDistSq ρ̂ μ̂ ≤ frobDistSq μ̂ ρ`,
   so projecting `μ̂` onto the physical state space never increases (and strictly decreases
   whenever `ρ̂ ≠ μ̂`) the squared estimation error!
2. The maximum Frobenius squared distance `frobDistSq ρ₁ ρ₂` between any two density matrices
   is at most `2` (attained by orthogonal pure states), verifying the paper's Fig. 1 remark. -/
theorem physical_projection_reduces_mse_and_max_distance
    {D : Type*} [Fintype D] [DecidableEq D]
    (μhat ρhat ρ : Matrix D D ℂ)
    (hρhat : IsDensityMatrix ρhat) (hρ : IsDensityMatrix ρ)
    (hmin : ∀ σ : Matrix D D ℂ, IsDensityMatrix σ → frobDistSq ρhat μhat ≤ frobDistSq σ μhat) :
    (frobDistSq ρhat ρ + frobDistSq ρhat μhat ≤ frobDistSq μhat ρ) ∧
    (frobDistSq ρhat ρ ≤ frobDistSq μhat ρ) ∧
    (frobDistSq ρhat ρ ≤ 2) := by
  -- Helper: expand frobDistSq(A + t B, C) = frobDistSq(A, C) + 2 t Re Tr((A-C)† B) + t² Tr(B† B)
  have hinner_le : (((ρhat - μhat).conjTranspose) * (ρ - ρhat)).trace.re ≥ 0 := by
    by_contra hlt
    push Not at hlt
    let Δ : Matrix D D ℂ := ρ - ρhat
    let c : ℝ := (((ρhat - μhat).conjTranspose) * Δ).trace.re
    let b : ℝ := (Δ.conjTranspose * Δ).trace.re
    have hc : c < 0 := hlt
    have hb_nn : 0 ≤ b := by
      dsimp only [b]
      rw [Matrix.trace, Complex.re_sum]
      apply Finset.sum_nonneg; intro i _
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      apply Finset.sum_nonneg; intro j _
      have : (star (Δ j i) * Δ j i).re = (Δ j i).re ^ 2 + (Δ j i).im ^ 2 := by
        simp [Complex.mul_re, pow_two]
      rw [this]
      positivity
    -- Choose t ∈ (0, 1] small enough that 2 t c + t² b < 0
    let t : ℝ := min 1 ((-c) / (b + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hc) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ (-c) / (b + 1) := min_le_right _ _
    let σ : Matrix D D ℂ := ((1 - t : ℝ) : ℂ) • ρhat + (t : ℂ) • ρ
    have hσ_dens : IsDensityMatrix σ := isDensityMatrix_convex hρhat hρ ht_pos.le ht_le1
    have hσ_sub : σ - μhat = (ρhat - μhat) + (t : ℂ) • Δ := by
      ext i j
      simp only [σ, Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hquad : frobDistSq σ μhat = frobDistSq ρhat μhat + 2 * t * c + t ^ 2 * b := by
      unfold frobDistSq
      rw [hσ_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
      have hcross : (Δ.conjTranspose * (ρhat - μhat)).trace.re = c := by
        have hct : ((ρhat - μhat).conjTranspose * Δ).conjTranspose =
            Δ.conjTranspose * (ρhat - μhat) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have htr : (((ρhat - μhat).conjTranspose * Δ).conjTranspose).trace =
            star (((ρhat - μhat).conjTranspose * Δ).trace) := Matrix.trace_conjTranspose _
        rw [← hct, htr, Complex.star_def, Complex.conj_re]
      simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hcross]
      dsimp only [c, b]
      ring
    have hneg : 2 * t * c + t ^ 2 * b < 0 := by
      have htb : t * (b + 1) ≤ -c := (le_div_iff₀ (by linarith)).mp ht_le_ratio
      have h1 : t * b < -c := by nlinarith
      nlinarith
    have hle := hmin σ hσ_dens
    linarith
  -- Expand frobDistSq μhat ρ = frobDistSq ρhat μhat + frobDistSq ρhat ρ + 2 Re Tr((ρhat - μhat)† (ρ - ρhat))
  have hpyth : frobDistSq μhat ρ =
      frobDistSq ρhat ρ + frobDistSq ρhat μhat +
        2 * (((ρhat - μhat).conjTranspose) * (ρ - ρhat)).trace.re := by
    unfold frobDistSq
    have h1 : μhat - ρ = (μhat - ρhat) + (ρhat - ρ) := by abel
    have h2 : (μhat - ρhat).conjTranspose * (μhat - ρhat) =
        (ρhat - μhat).conjTranspose * (ρhat - μhat) := by
      have : μhat - ρhat = -(ρhat - μhat) := by abel
      rw [this, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]
    have h3 : (μhat - ρhat).conjTranspose * (ρhat - ρ) =
        (ρhat - μhat).conjTranspose * (ρ - ρhat) := by
      have ha : μhat - ρhat = -(ρhat - μhat) := by abel
      have hb : ρhat - ρ = -(ρ - ρhat) := by abel
      rw [ha, hb, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]
    have h4 : ((ρhat - ρ).conjTranspose * (μhat - ρhat)).trace.re =
        (((ρhat - μhat).conjTranspose) * (ρ - ρhat)).trace.re := by
      have hct : ((ρhat - μhat).conjTranspose * (ρ - ρhat)).conjTranspose =
          (ρ - ρhat).conjTranspose * (ρhat - μhat) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hneg : (ρ - ρhat).conjTranspose * (ρhat - μhat) =
          (ρhat - ρ).conjTranspose * (μhat - ρhat) := by
        have ha : ρ - ρhat = -(ρhat - ρ) := by abel
        have hb : ρhat - μhat = -(μhat - ρhat) := by abel
        rw [ha, hb, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]
      rw [← hneg, ← hct, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [h1, Matrix.conjTranspose_add, add_mul, mul_add, mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, h2, h3, Complex.add_re, Complex.add_re, Complex.add_re, h4]
    ring
  have hfrob_nn : 0 ≤ frobDistSq ρhat μhat := by
    unfold frobDistSq
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_nonneg; intro i _
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_nonneg; intro j _
    have : (star ((ρhat - μhat) j i) * (ρhat - μhat) j i).re =
        ((ρhat - μhat) j i).re ^ 2 + ((ρhat - μhat) j i).im ^ 2 := by
      simp [Complex.mul_re, pow_two]; ring
    rw [this]
    positivity
  -- Bound frobDistSq ρhat ρ ≤ 2 using Tr(A^2) ≤ 1 for density matrices and Tr(A B) ≥ 0 for PSD A, B
  have htr_sq_le1 : ∀ σ : Matrix D D ℂ, IsDensityMatrix σ → (σ * σ).trace.re ≤ 1 := by
    intro σ hσ
    have hH := hσ.1.isHermitian
    -- Diagonalize σ via spectral theorem
    let U := (hH.eigenvectorUnitary : Matrix D D ℂ)
    have hspec : σ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose :=
      hH.spectral_theorem
    have hUU : U.conjTranspose * U = 1 := by
      exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    have htr1 : ∑ i : D, hH.eigenvalues i = 1 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [hσ.2] at ht
      have hre := congrArg Complex.re ht
      simpa [Complex.re_sum] using hre.symm
    have heig_nn : ∀ i : D, 0 ≤ hH.eigenvalues i := fun i => hσ.1.eigenvalues_nonneg i
    have htr_sq : (σ * σ).trace.re = ∑ i : D, (hH.eigenvalues i) ^ 2 := by
      have hmul : σ * σ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * U.conjTranspose := by
        calc
          σ * σ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * U.conjTranspose := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2)) * U.conjTranspose := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [pow_two]
      rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      simp [pow_two]
    rw [htr_sq]
    have hle1 : ∀ i : D, hH.eigenvalues i ≤ 1 := by
      intro i
      rw [← htr1]
      exact Finset.single_le_sum (fun j _ => heig_nn j) (Finset.mem_univ i)
    calc
      ∑ i : D, (hH.eigenvalues i) ^ 2 ≤ ∑ i : D, hH.eigenvalues i := by
        apply Finset.sum_le_sum; intro i _
        nlinarith [heig_nn i, hle1 i]
      _ = 1 := htr1
  have htr_prod_nn : 0 ≤ (ρhat * ρ).trace.re := by
    have hH := hρhat.1.isHermitian
    let U := (hH.eigenvectorUnitary : Matrix D D ℂ)
    have hspec : ρhat = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose :=
      hH.spectral_theorem
    have hM : (U.conjTranspose * ρ * U).PosSemidef := hρ.1.conjTranspose_mul_mul_same U
    have htr : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * ρ * U)).trace.re =
        ∑ i : D, hH.eigenvalues i * ((U.conjTranspose * ρ * U) i i).re := by
      rw [Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcyc : (ρhat * ρ).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * ρ * U)).trace := by
      conv_lhs => rw [hspec]
      calc
        (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose * ρ).trace
            = (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * ρ))).trace := by
                simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * ρ)) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U.conjTranspose * ρ * U)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, htr]
    apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (hρhat.1.eigenvalues_nonneg i) (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1
  have hdist_le2 : frobDistSq ρhat ρ ≤ 2 := by
    unfold frobDistSq
    have hdiff_h : (ρhat - ρ).IsHermitian := hρhat.1.isHermitian.sub hρ.1.isHermitian
    rw [hdiff_h.eq, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm ρ ρhat]
    simp only [Complex.sub_re]
    linarith [htr_sq_le1 ρhat hρhat, htr_sq_le1 ρ hρ, htr_prod_nn]
  exact ⟨by linarith, by linarith, hdist_le2⟩

/-! ## Section 3: General Spectral Bound & Optimal 2-Qubit Global (MUB, 75/N) Design -/

/-- Cauchy–Schwarz inverse-sum lower bound: for positive eigenvalues `λ : Fin n → ℝ`
with sum `∑ i, λ i = S`, `∑ i, (λ i)⁻¹ ≥ n² / S`, with equality iff every `λ i = S / n`. -/
theorem sum_inv_ge_sq_div_sum {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hpos : ∀ i, 0 < lam i) (S : ℝ) (hS : ∑ i, lam i = S) :
    ((n : ℝ) ^ 2 / S ≤ ∑ i, (lam i)⁻¹) ∧
    (∑ i, (lam i)⁻¹ = (n : ℝ) ^ 2 / S ↔ ∀ i, lam i = S / n) := by
  have hSpos : 0 < S := by
    rw [← hS]
    exact Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcs : ((n : ℝ)) ^ 2 ≤ (∑ i, lam i) * (∑ i, (lam i)⁻¹) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => Real.sqrt (lam i)) (fun i => (Real.sqrt (lam i))⁻¹)
    have hL : ∑ i : Fin n, Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹ = (n : ℝ) := by
      have : ∀ i : Fin n, Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹ = 1 := fun i =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne'
      simp [this]
    have hR1 : ∑ i : Fin n, (Real.sqrt (lam i)) ^ 2 = ∑ i : Fin n, lam i := by
      apply Finset.sum_congr rfl; intro i _; exact Real.sq_sqrt (hpos i).le
    have hR2 : ∑ i : Fin n, ((Real.sqrt (lam i))⁻¹) ^ 2 = ∑ i : Fin n, (lam i)⁻¹ := by
      apply Finset.sum_congr rfl; intro i _
      rw [inv_pow, Real.sq_sqrt (hpos i).le]
    rw [hL, hR1, hR2] at h1
    exact h1
  rw [hS] at hcs
  have hbound : (n : ℝ) ^ 2 / S ≤ ∑ i, (lam i)⁻¹ := (div_le_iff₀ hSpos).mpr (by linarith)
  refine ⟨hbound, ⟨?_, ?_⟩⟩
  · intro heq i
    -- Identity: ∑_j (lam j - S/n)^2 / lam j = S - 2 S + (S/n)^2 * ∑ (lam j)⁻¹ = 0
    have hzero : ∑ j : Fin n, (lam j - S / n) ^ 2 / lam j = 0 := by
      have hterm : ∀ j : Fin n,
          (lam j - S / n) ^ 2 / lam j = lam j - 2 * (S / n) + (S / n) ^ 2 * (lam j)⁻¹ := by
        intro j
        have hj : lam j ≠ 0 := (hpos j).ne'
        field_simp [hj]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS, ← Finset.mul_sum, heq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne', hSpos.ne']
      ring
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (lam j - S / n) ^ 2 / lam j :=
      fun j _ => div_nonneg (sq_nonneg _) (hpos j).le
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i (Finset.mem_univ i)
    have hsq0 : (lam i - S / n) ^ 2 = 0 := (div_eq_zero_iff.mp hi0).resolve_right (hpos i).ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hall
    have : ∑ i : Fin n, (lam i)⁻¹ = ∑ _i : Fin n, (S / n)⁻¹ := by
      apply Finset.sum_congr rfl; intro i _; rw [hall i]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hSpos.ne']

/-- The `16` normalized 2-qubit Pauli matrices `Ω_{4l+m} = (1/2) (σ_l ⊗ σ_m)` (`p. 3`). -/
def pauli1 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Normalized 2-qubit Pauli operator `Ω_i = (1/2) (σ_{i/4} ⊗ σ_{i%4})` for `i : Fin 16`. -/
noncomputable def twoQubitOmega (i : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    (1 / 2 : ℂ) *
      pauli1 ⟨i.val / 4, by omega⟩ ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ *
      pauli1 ⟨i.val % 4, by omega⟩ ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩

/-- The `20` pure-state vectors forming a complete set of `5` mutually unbiased bases
for 2 qubits (`M = 20`, p. 3–4). -/
noncomputable def twoQubitMUBVec (m : Fin 20) : Fin 4 → ℂ :=
  let b := m.val / 4
  let j := m.val % 4
  let s1 : ℂ := if j % 2 = 0 then 1 else -1
  let s2 : ℂ := if j / 2 = 0 then 1 else -1
  let h : ℂ := 1 / 2
  if b = 0 then
    fun k => if k.val = j then 1 else 0
  else if b = 1 then
    ![h, h * s1, h * s2, h * s1 * s2]
  else if b = 2 then
    ![h, h * Complex.I * s1, h * Complex.I * s2, -h * s1 * s2]
  else if b = 3 then
    ![h, h * s1, h * Complex.I * s2, -h * Complex.I * s1 * s2]
  else
    ![h, h * Complex.I * s1, h * s2, -h * Complex.I * s1 * s2]

/-- Rank-1 projector `|ψ⟩⟨ψ|` of a 2-qubit vector. -/
def proj4 (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Gaussian-rational representation `(re, im) ∈ ℚ × ℚ` of the 20 two-qubit MUB vectors (`M = 20`). -/
def twoQubitMUBVecQ (m : Fin 20) (r : Fin 4) : ℚ × ℚ :=
  let b := m.val / 4
  let j := m.val % 4
  let s1 : ℚ := if j % 2 = 0 then 1 else -1
  let s2 : ℚ := if j / 2 = 0 then 1 else -1
  let h : ℚ := 1 / 2
  if b = 0 then
    if r.val = j then (1, 0) else (0, 0)
  else if b = 1 then
    match r.val with
    | 0 => (h, 0) | 1 => (h * s1, 0) | 2 => (h * s2, 0) | _ => (h * s1 * s2, 0)
  else if b = 2 then
    match r.val with
    | 0 => (h, 0) | 1 => (0, h * s1) | 2 => (0, h * s2) | _ => (-h * s1 * s2, 0)
  else if b = 3 then
    match r.val with
    | 0 => (h, 0) | 1 => (h * s1, 0) | 2 => (0, h * s2) | _ => (0, -h * s1 * s2)
  else
    match r.val with
    | 0 => (h, 0) | 1 => (0, h * s1) | 2 => (h * s2, 0) | _ => (0, -h * s1 * s2)

/-- Gaussian-rational multiplication `(a + bi)(c + di)`. -/
def qMul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Gaussian-rational representation of `pauli1`. -/
def pauli1Q (a : Fin 4) (r c : Fin 2) : ℚ × ℚ :=
  match a.val, r.val, c.val with
  | 0, 0, 0 => (1, 0) | 0, 1, 1 => (1, 0)
  | 1, 0, 1 => (1, 0) | 1, 1, 0 => (1, 0)
  | 2, 0, 1 => (0, -1) | 2, 1, 0 => (0, 1)
  | 3, 0, 0 => (1, 0) | 3, 1, 1 => (-1, 0)
  | _, _, _ => (0, 0)

/-- Exact rational entry `Re Tr(|ψ_m⟩⟨ψ_m| Ω_{k+1})` of the 2-qubit 5-MUB design matrix. -/
def twoQubitMUBDesignQ (m : Fin 20) (k : Fin 15) : ℚ :=
  let a1 : Fin 4 := ⟨k.succ.val / 4, by omega⟩
  let a2 : Fin 4 := ⟨k.succ.val % 4, by omega⟩
  ∑ r : Fin 4, ∑ c : Fin 4,
    let vr := twoQubitMUBVecQ m r
    let vc := twoQubitMUBVecQ m c
    let p_rc := qMul vr (vc.1, -vc.2)
    let om_cr := qMul (1 / 2, 0) (qMul (pauli1Q a1 ⟨c.val / 2, by omega⟩ ⟨r.val / 2, by omega⟩)
      (pauli1Q a2 ⟨c.val % 2, by omega⟩ ⟨r.val % 2, by omega⟩))
    (qMul p_rc om_cr).1

/-- Exact rational Gram identity for the 2-qubit 5-MUB design matrix: `Xᵀ X = I_{15}`. -/
private theorem twoQubitMUBDesignQ_gram :
    ∀ i j : Fin 15, ∑ m : Fin 20, twoQubitMUBDesignQ m i * twoQubitMUBDesignQ m j =
      if i = j then 1 else 0 := by
  decide +kernel

/-- The `20 × 15` design matrix `X` of the 2-qubit 5-MUB measurement set (`k : Fin 15` maps to
`twoQubitOmega (k.succ)`). -/
noncomputable def twoQubitMUBDesign : Matrix (Fin 20) (Fin 15) ℝ :=
  Matrix.of fun m k => (proj4 (twoQubitMUBVec m) * twoQubitOmega k.succ).trace.re

private noncomputable def qToC (x : ℚ × ℚ) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩

private theorem qToC_mul (x y : ℚ × ℚ) : qToC x * qToC y = qToC (qMul x y) := by
  apply Complex.ext <;> simp [qToC, qMul]

private theorem qToC_star (x : ℚ × ℚ) : star (qToC x) = qToC (x.1, -x.2) := by
  apply Complex.ext <;> simp [qToC]

private theorem qToC_re (x : ℚ × ℚ) : (qToC x).re = (x.1 : ℝ) := rfl

private theorem qToC_half : (1 / 2 : ℂ) = qToC (1 / 2, 0) := by
  apply Complex.ext <;> simp [qToC]

private theorem twoQubitMUBVec_eq_Q (m : Fin 20) (r : Fin 4) :
    twoQubitMUBVec m r = qToC (twoQubitMUBVecQ m r) := by
  fin_cases m <;> fin_cases r <;>
    apply Complex.ext <;> simp [twoQubitMUBVec, twoQubitMUBVecQ, qToC]

private theorem pauli1_eq_Q (a : Fin 4) (r c : Fin 2) :
    pauli1 a r c = qToC (pauli1Q a r c) := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;> simp [pauli1, pauli1Q, qToC]

private theorem twoQubitMUBDesign_eq_Q (m : Fin 20) (k : Fin 15) :
    twoQubitMUBDesign m k = (twoQubitMUBDesignQ m k : ℝ) := by
  simp only [twoQubitMUBDesign, twoQubitMUBDesignQ, Matrix.of_apply, proj4, twoQubitOmega,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Rat.cast_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro c _
  change (twoQubitMUBVec m r * star (twoQubitMUBVec m c) *
      ((1 / 2 : ℂ) * pauli1 ⟨k.succ.val / 4, by omega⟩ ⟨c.val / 2, by omega⟩ ⟨r.val / 2, by omega⟩ *
        pauli1 ⟨k.succ.val % 4, by omega⟩ ⟨c.val % 2, by omega⟩ ⟨r.val % 2, by omega⟩)).re = _
  rw [twoQubitMUBVec_eq_Q, twoQubitMUBVec_eq_Q, pauli1_eq_Q, pauli1_eq_Q, qToC_half,
    qToC_star, mul_assoc (qToC (1 / 2, 0)), qToC_mul, qToC_mul, qToC_mul, qToC_mul, qToC_re]

/-- **Optimal Measurement Design Bound & 2-Qubit MUB Optimality**
(arXiv:1304.6827v2, pp. 3–4):
1. For any `d`-dimensional measurement set of `M` rank-1 pure-state projectors (`‖Ψ^(n)‖² = (d-1)/d`),
   the trace of `Xᵀ X` is `(d-1)/d * M`, so for positive eigenvalues `λ : Fin (d² - 1) → ℝ`:
   `Tr((Xᵀ X)⁻¹) ≥ d (d - 1) (d + 1)² / M`, and the analytical MSE upper bound satisfies
   `(M / (4 N)) Tr((Xᵀ X)⁻¹) ≥ d (d - 1) (d + 1)² / (4 N)`.
2. For 2 qubits (`d = 4`), `∑_{i=1}^{15} 1/λ_i ≥ 300 / M` (attained iff `λ_i = M / 20`), giving
   global minimum MSE upper bound `75 / N`.
3. The explicit 2-qubit 5-MUB set (`M = 20`) consists of unit-norm states whose `20 × 15`
   design matrix satisfies `Xᵀ X = I_{15}` identically, attaining `(M / (4 N)) Tr((Xᵀ X)⁻¹) = 75 / N`! -/
theorem optimal_measurement_design_general_and_two_qubit_mub
    (d : ℕ) (hd : 2 ≤ d) (M : ℝ) (hM : 0 < M) (N : ℝ) (hN : 0 < N)
    (lam : Fin (d ^ 2 - 1) → ℝ) (hpos : ∀ i, 0 < lam i)
    (htr : ∑ i, lam i = ((d - 1 : ℝ) / d) * M) :
    (((d : ℝ) * (d - 1) * (d + 1) ^ 2 / M ≤ ∑ i, (lam i)⁻¹) ∧
     ((d : ℝ) * (d - 1) * (d + 1) ^ 2 / (4 * N) ≤ (M / (4 * N)) * ∑ i, (lam i)⁻¹)) ∧
    (∀ lam2 : Fin 15 → ℝ, (∀ i, 0 < lam2 i) → ∑ i, lam2 i = (3 / 4 : ℝ) * M →
      300 / M ≤ ∑ i, (lam2 i)⁻¹ ∧
      (∑ i, (lam2 i)⁻¹ = 300 / M ↔ ∀ i, lam2 i = M / 20) ∧
      75 / N ≤ (M / (4 * N)) * ∑ i, (lam2 i)⁻¹) ∧
    (twoQubitMUBDesign.transpose * twoQubitMUBDesign = 1) ∧
    (((20 : ℝ) / (4 * N)) * (twoQubitMUBDesign.transpose * twoQubitMUBDesign)⁻¹.trace = 75 / N) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2_pos : 0 < d ^ 2 - 1 := by
    have : 4 ≤ d ^ 2 := by nlinarith
    omega
  have hcast : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ d ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  -- 1. General d-dimensional Cauchy-Schwarz bound
  have hgen := (sum_inv_ge_sq_div_sum hd2_pos lam hpos (((d - 1 : ℝ) / d) * M) htr).1
  have halg : (((d ^ 2 - 1 : ℕ) : ℝ) ^ 2) / (((d - 1 : ℝ) / d) * M) =
      (d : ℝ) * (d - 1) * (d + 1) ^ 2 / M := by
    rw [hcast]
    field_simp [hd_pos.ne', hd1_pos.ne', hM.ne']
    ring
  rw [halg] at hgen
  have hgenN : (d : ℝ) * (d - 1) * (d + 1) ^ 2 / (4 * N) ≤ (M / (4 * N)) * ∑ i, (lam i)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hgen (div_nonneg hM.le (by positivity : (0 : ℝ) ≤ 4 * N))
    have hsimp : M / (4 * N) * ((d : ℝ) * (d - 1) * (d + 1) ^ 2 / M) =
        (d : ℝ) * (d - 1) * (d + 1) ^ 2 / (4 * N) := by
      field_simp [hM.ne', hN.ne']
    linarith
  -- 2. Two-qubit (d = 4) specialization
  have h2q : ∀ lam2 : Fin 15 → ℝ, (∀ i, 0 < lam2 i) → ∑ i, lam2 i = (3 / 4 : ℝ) * M →
      300 / M ≤ ∑ i, (lam2 i)⁻¹ ∧
      (∑ i, (lam2 i)⁻¹ = 300 / M ↔ ∀ i, lam2 i = M / 20) ∧
      75 / N ≤ (M / (4 * N)) * ∑ i, (lam2 i)⁻¹ := by
    intro lam2 hpos2 htr2
    have hcs2 := sum_inv_ge_sq_div_sum (by decide : 0 < 15) lam2 hpos2 ((3 / 4 : ℝ) * M) htr2
    have ha1 : ((15 : ℕ) : ℝ) ^ 2 / ((3 / 4 : ℝ) * M) = 300 / M := by
      push_cast; field_simp [hM.ne']; ring
    have ha2 : ((3 / 4 : ℝ) * M) / (15 : ℕ) = M / 20 := by
      push_cast; ring
    rw [ha1, ha2] at hcs2
    refine ⟨hcs2.1, hcs2.2, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hcs2.1 (div_nonneg hM.le (by positivity : (0 : ℝ) ≤ 4 * N))
    have hsimp : M / (4 * N) * (300 / M) = 75 / N := by field_simp [hM.ne', hN.ne']; ring
    linarith
  -- 3. Explicit 2-qubit 5-MUB Gram matrix Xᵀ X = I_15 (via exact rational kernel verification)
  have hMUB_gram : twoQubitMUBDesign.transpose * twoQubitMUBDesign = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, twoQubitMUBDesign_eq_Q, ← Rat.cast_mul]
    rw [← Rat.cast_sum, twoQubitMUBDesignQ_gram i j]
    split <;> simp
  have hMUB_mse : ((20 : ℝ) / (4 * N)) * (twoQubitMUBDesign.transpose * twoQubitMUBDesign)⁻¹.trace =
      75 / N := by
    have hinv1 : (1 : Matrix (Fin 15) (Fin 15) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [hMUB_gram, hinv1, Matrix.trace_one, Fintype.card_fin]
    push_cast
    ring
  exact ⟨⟨hgen, hgenN⟩, h2q, hMUB_gram, hMUB_mse⟩

/-! ## Section 4: Optimal 2-Qubit Local Measurement Design (Cube & Tetrahedron, 99/N) -/

/-- The `6` 1-qubit cube (Pauli eigenstate) vectors. -/
noncomputable def oneQubitCubeVec (a : Fin 6) : Fin 2 → ℂ :=
  let s : ℂ := (Real.sqrt 2)⁻¹
  match a with
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![s, s]
  | ⟨3, _⟩ => ![s, -s]
  | ⟨4, _⟩ => ![s, Complex.I * s]
  | ⟨5, _⟩ => ![s, -Complex.I * s]

/-- The `4` 1-qubit regular tetrahedron (SIC-POVM) vectors. -/
noncomputable def oneQubitTetVec (a : Fin 4) : Fin 2 → ℂ :=
  let r : ℂ := (Real.sqrt 3)⁻¹
  let q : ℂ := Real.sqrt 2 / Real.sqrt 3
  let w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let w2 : ℂ := ⟨-1 / 2, -Real.sqrt 3 / 2⟩
  match a with
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![r, q]
  | ⟨2, _⟩ => ![r, q * w]
  | ⟨3, _⟩ => ![r, q * w2]

/-- Tensor product of two 1-qubit vectors into `Fin 4 → ℂ`. -/
def kronVec2 (u v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  fun k => u ⟨k.val / 2, by omega⟩ * v ⟨k.val % 2, by omega⟩

/-- The `36 × 15` design matrix for the 2-qubit local cube measurement set (`6 × 6 = 36`). -/
noncomputable def twoQubitCubeDesign : Matrix (Fin 36) (Fin 15) ℝ :=
  Matrix.of fun m k =>
    (proj4 (kronVec2 (oneQubitCubeVec ⟨m.val / 6, by omega⟩)
      (oneQubitCubeVec ⟨m.val % 6, by omega⟩)) * twoQubitOmega k.succ).trace.re

/-- The `16 × 15` design matrix for the 2-qubit local tetrahedron measurement set (`4 × 4 = 16`). -/
noncomputable def twoQubitTetDesign : Matrix (Fin 16) (Fin 15) ℝ :=
  Matrix.of fun m k =>
    (proj4 (kronVec2 (oneQubitTetVec ⟨m.val / 4, by omega⟩)
      (oneQubitTetVec ⟨m.val % 4, by omega⟩)) * twoQubitOmega k.succ).trace.re

/-- **Ky Fan Top-`k` Eigenvalue Sum Majorization**: for any real symmetric matrix `G : Matrix (Fin n) (Fin n) ℝ`,
the sum of its `k` largest eigenvalues (with `lam` sorted in non-increasing order) is at least the
trace of ANY `k`-element principal submatrix `∑ j ∈ S, G j j`.
This derives constraints (i) `∑_{i=1}^3 λ_i ≥ M/4` and (ii) `∑_{i=1}^6 λ_i ≥ M/2` directly from
the local-product coordinate identities on p. 4 of arXiv:1304.6827v2. -/
theorem kyFan_principal_submatrix_trace_le
    {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsHermitian)
    (S : Finset (Fin n)) (k : ℕ) (hSk : S.card = k)
    (ord : Equiv.Perm (Fin n))
    (hdec : ∀ i j : Fin n, i ≤ j → hG.eigenvalues (ord j) ≤ hG.eigenvalues (ord i)) :
    ∑ j ∈ S, G j j ≤ ∑ i : Fin n, if i.val < k then hG.eigenvalues (ord i) else 0 := by
  let U := (hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar_eq : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : G = U * Matrix.diagonal hG.eigenvalues * U.transpose := by
    have hs := hG.spectral_theorem
    simpa [U, hstar_eq] using hs
  have hUrow : ∀ j : Fin n, ∑ p : Fin n, (U j (ord p)) ^ 2 = 1 := by
    intro j
    have hUUt : U * U.transpose = 1 := by
      have hm := Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop
      simpa [U, hstar_eq] using hm
    have hjj := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hUUt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
    rw [Equiv.sum_comp ord (fun q => (U j q) ^ 2)]
    simpa [pow_two] using hjj
  have hUcol : ∀ p : Fin n, ∑ j : Fin n, (U j (ord p)) ^ 2 = 1 := by
    intro p
    have hUtU : U.transpose * U = 1 := by
      have hm := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop
      simpa [U, hstar_eq] using hm
    have hpp := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (ord p) (ord p)) hUtU
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hpp
    simpa [pow_two] using hpp
  -- Express G j j = ∑_p (U j (ord p))² * λ(ord p)
  have hGdiag : ∀ j : Fin n, G j j = ∑ p : Fin n, (U j (ord p)) ^ 2 * hG.eigenvalues (ord p) := by
    intro j
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    rw [← Equiv.sum_comp ord]
    apply Finset.sum_congr rfl; intro p _; ring
  -- Define weights w_p = ∑_{j ∈ S} (U j (ord p))² ∈ [0, 1] with ∑_p w_p = k
  let w : Fin n → ℝ := fun p => ∑ j ∈ S, (U j (ord p)) ^ 2
  have hw0 : ∀ p, 0 ≤ w p := fun p => Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hw1 : ∀ p, w p ≤ 1 := fun p => by
    calc
      w p ≤ ∑ j : Fin n, (U j (ord p)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
      _ = 1 := hUcol p
  have hwsum : ∑ p : Fin n, w p = (k : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_comm]
    simp_rw [hUrow, Finset.sum_const, hSk, nsmul_eq_mul, mul_one]
  have hLHS : ∑ j ∈ S, G j j = ∑ p : Fin n, w p * hG.eigenvalues (ord p) := by
    simp_rw [hGdiag]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_mul]
  rw [hLHS]
  -- Standard threshold pivot argument: let t = λ(ord ⟨k-1⟩) if 0 < k < n
  by_cases hk0 : k = 0
  · subst hk0
    have hSemp : S = ∅ := Finset.card_eq_zero.mp hSk
    have hwz : ∀ p, w p = 0 := fun p => by simp [w, hSemp]
    simp [hwz]
  · by_cases hkn : k < n
    · let pivot : ℝ := hG.eigenvalues (ord ⟨k, hkn⟩)
      have hcard_lt : (Finset.univ.filter (fun p : Fin n => p.val < k)).card = k := by
        have h1 : Finset.univ.filter (fun p : Fin n => p.val < k) =
            (Finset.range k).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hkn⟩) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hp; exact ⟨p.val, hp, by ext; rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ha
        rw [h1, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hdiff :
          (∑ p : Fin n, (if p.val < k then hG.eigenvalues (ord p) else 0)) -
            (∑ p : Fin n, w p * hG.eigenvalues (ord p)) =
          ∑ p : Fin n, ((if p.val < k then (1 : ℝ) else 0) - w p) *
            (hG.eigenvalues (ord p) - pivot) := by
        have hsum_ind : ∑ p : Fin n, (if p.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]
        have hexp : ∀ p : Fin n,
            ((if p.val < k then (1 : ℝ) else 0) - w p) * (hG.eigenvalues (ord p) - pivot) =
            ((if p.val < k then hG.eigenvalues (ord p) else 0) - w p * hG.eigenvalues (ord p)) -
              pivot * ((if p.val < k then (1 : ℝ) else 0) - w p) := by
          intro p; split <;> ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hsum_ind, hwsum, sub_self, mul_zero, sub_zero]
      have hnn : 0 ≤ ∑ p : Fin n, ((if p.val < k then (1 : ℝ) else 0) - w p) *
          (hG.eigenvalues (ord p) - pivot) := by
        apply Finset.sum_nonneg; intro p _
        by_cases hp : p.val < k
        · rw [ite_eq_left hp]
          have hge : pivot ≤ hG.eigenvalues (ord p) :=
            hdec p ⟨k, hkn⟩ (Fin.le_def.mpr (Nat.le_of_lt hp))
          exact mul_nonneg (sub_nonneg.mpr (hw1 p)) (sub_nonneg.mpr hge)
        · rw [ite_eq_right hp]
          have hle : hG.eigenvalues (ord p) ≤ pivot :=
            hdec ⟨k, hkn⟩ p (Fin.le_def.mpr (Nat.not_lt.mp hp))
          nlinarith [hw0 p]
      linarith
    · -- k ≥ n: since S ⊆ Finset.univ, S.card = k ≤ n, so k = n and S = univ, hence w p = 1!
      have hk_eq : k = n := le_antisymm (hSk ▸ (Finset.card_le_univ S).trans (by simp)) (Nat.not_lt.mp hkn)
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hSk, hk_eq, Fintype.card_fin])
      have hw_one : ∀ p, w p = 1 := fun p => by simp [w, hS_univ, hUcol p]
      have hlt : ∀ p : Fin n, p.val < k := fun p => hk_eq ▸ p.isLt
      simp [hw_one, hlt]

private theorem oneQubitCube_bloch (a : Fin 6) (l : Fin 4) :
    ((Matrix.of fun i j => oneQubitCubeVec a i * star (oneQubitCubeVec a j)) * pauli1 l).trace.re =
      match a.val, l.val with
      | _, 0 => 1
      | 0, 3 => 1 | 1, 3 => -1
      | 2, 1 => 1 | 3, 1 => -1
      | 4, 2 => 1 | 5, 2 => -1
      | _, _ => 0 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases a <;> fin_cases l <;>
    simp [oneQubitCubeVec, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    nlinarith [hsq2]

private theorem oneQubitCube_gram (l l' : Fin 4) :
    ∑ a : Fin 6,
      ((Matrix.of fun i j => oneQubitCubeVec a i * star (oneQubitCubeVec a j)) * pauli1 l).trace.re *
      ((Matrix.of fun i j => oneQubitCubeVec a i * star (oneQubitCubeVec a j)) * pauli1 l').trace.re =
    if l = l' then (if l.val = 0 then 6 else 2) else 0 := by
  simp_rw [oneQubitCube_bloch]
  fin_cases l <;> fin_cases l' <;> simp [Fin.sum_univ_succ] <;> norm_num

private theorem oneQubitTet_bloch (a : Fin 4) (l : Fin 4) :
    ((Matrix.of fun i j => oneQubitTetVec a i * star (oneQubitTetVec a j)) * pauli1 l).trace.re =
      match a.val, l.val with
      | _, 0 => 1
      | 0, 3 => 1
      | 1, 1 => 2 * Real.sqrt 2 / 3 | 1, 3 => -(1 / 3)
      | 2, 1 => -Real.sqrt 2 / 3
      | 2, 2 => Real.sqrt 2 / Real.sqrt 3 | 2, 3 => -(1 / 3)
      | 3, 1 => -Real.sqrt 2 / 3
      | 3, 2 => -(Real.sqrt 2 / Real.sqrt 3) | 3, 3 => -(1 / 3)
      | _, _ => 0 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq2_pow : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3_pow : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq3_4 : (Real.sqrt 3) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3_pow]; norm_num
  fin_cases a <;> fin_cases l <;>
    simp [oneQubitTetVec, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    field_simp [hsqrt3_ne] <;>
    ring_nf <;>
    simp only [hsq2_pow, hsq3_pow, hsq3_4] <;>
    ring

private theorem oneQubitTet_gram (l l' : Fin 4) :
    ∑ a : Fin 4,
      ((Matrix.of fun i j => oneQubitTetVec a i * star (oneQubitTetVec a j)) * pauli1 l).trace.re *
      ((Matrix.of fun i j => oneQubitTetVec a i * star (oneQubitTetVec a j)) * pauli1 l').trace.re =
    if l = l' then (if l.val = 0 then 4 else 4 / 3) else 0 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq2_pow : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3_pow : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp_rw [oneQubitTet_bloch]
  fin_cases l <;> fin_cases l' <;>
    simp [Fin.sum_univ_four] <;>
    field_simp [hsqrt3_ne] <;>
    ring_nf <;>
    simp only [hsq2_pow, hsq3_pow] <;>
    ring

private theorem const_mul_sum_mul_sum {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (c : R) (f : α → R) (g : β → R) :
    c * (∑ a : α, f a) * (∑ b : β, g b) = ∑ a : α, ∑ b : β, c * f a * g b := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_assoc]

private theorem prod_proj_twoQubitOmega_trace_re (u v : Fin 2 → ℂ) (k : Fin 16) :
    (proj4 (kronVec2 u v) * twoQubitOmega k).trace.re =
      (1 / 2 : ℝ) *
        ((Matrix.of fun i j => u i * star (u j)) * pauli1 ⟨k.val / 4, by omega⟩).trace.re *
        ((Matrix.of fun i j => v i * star (v j)) * pauli1 ⟨k.val % 4, by omega⟩).trace.re := by
  have hreal : ∀ (w : Fin 2 → ℂ) (a : Fin 4),
      ((Matrix.of fun i j => w i * star (w j)) * pauli1 a).trace.im = 0 := by
    intro w a
    fin_cases a <;>
      simp [pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  have hC : (proj4 (kronVec2 u v) * twoQubitOmega k).trace =
      (1 / 2 : ℂ) *
        ((Matrix.of fun i j => u i * star (u j)) * pauli1 ⟨k.val / 4, by omega⟩).trace *
        ((Matrix.of fun i j => v i * star (v j)) * pauli1 ⟨k.val % 4, by omega⟩).trace := by
    let A := pauli1 ⟨k.val / 4, by omega⟩
    let B := pauli1 ⟨k.val % 4, by omega⟩
    let e4 : Fin 2 × Fin 2 ≃ Fin 4 :=
      { toFun := fun p => ⟨p.1.val * 2 + p.2.val, by omega⟩
        invFun := fun m => (⟨m.val / 2, by omega⟩, ⟨m.val % 2, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun m => by ext; simp; omega }
    have hd2 : ∀ (a b : Fin 2), (a.val * 2 + b.val) / 2 = a.val := fun a b => by omega
    have hm2 : ∀ (a b : Fin 2), (a.val * 2 + b.val) % 2 = b.val := fun a b => by omega
    change (∑ r : Fin 4, ∑ c : Fin 4,
        (kronVec2 u v r * star (kronVec2 u v c)) *
          ((1 / 2 : ℂ) * A ⟨c.val / 2, by omega⟩ ⟨r.val / 2, by omega⟩ *
            B ⟨c.val % 2, by omega⟩ ⟨r.val % 2, by omega⟩)) =
      (1 / 2 : ℂ) *
        (∑ a : Fin 2, ∑ c1 : Fin 2, (u a * star (u c1)) * A c1 a) *
        (∑ b : Fin 2, ∑ c2 : Fin 2, (v b * star (v c2)) * B c2 b)
    rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
    have hinner : ∀ (a b : Fin 2),
        ∑ c : Fin 4,
          (kronVec2 u v (e4 (a, b)) * star (kronVec2 u v c)) *
            ((1 / 2 : ℂ) * A ⟨c.val / 2, by omega⟩ ⟨(e4 (a, b)).val / 2, by omega⟩ *
              B ⟨c.val % 2, by omega⟩ ⟨(e4 (a, b)).val % 2, by omega⟩) =
        (1 / 2 : ℂ) * (∑ c1 : Fin 2, (u a * star (u c1)) * A c1 a) *
          (∑ c2 : Fin 2, (v b * star (v c2)) * B c2 b) := by
      intro a b
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp only [e4, Equiv.coe_fn_mk, kronVec2, hd2, hm2, Fin.eta, star_mul']
      rw [const_mul_sum_mul_sum]
      apply Finset.sum_congr rfl; intro c1 _
      apply Finset.sum_congr rfl; intro c2 _
      ring
    simp_rw [hinner]
    rw [const_mul_sum_mul_sum]
  rw [hC]
  have hi1 := hreal u ⟨k.val / 4, by omega⟩
  have hi2 := hreal v ⟨k.val % 4, by omega⟩
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, hi1, hi2]
  ring

/-- **Optimal 2-Qubit Local Measurement Bound, Cube (`M=36`) and Tetrahedron (`M=16`) Attainment**
(arXiv:1304.6827v2, p. 4, left column):
1. For any 2-qubit local product measurement (`ψ_{4l+m}^{(n)} = ψ_l^{(n,1)} ψ_m^{(n,2)}` with
   `ψ_0^{(n,k)} = 1/√2`, `∑_{l=0}^3 (ψ_l^{(n,k)})² = 1`), the two 3-element single-qubit
   marginal blocks of `Xᵀ X` each have trace `M / 4`, their 6-element union has trace `M / 2`,
   and the total trace is `3 M / 4` (yielding constraints (i)–(iii) via `kyFan_principal_submatrix_trace_le`).
2. Minimizing `∑_{i=1}^{15} 1/λ_i` subject to `λ_i > 0`, `∑_{i=1}^6 λ_i ≥ M/2`, and
   `∑_{i=1}^{15} λ_i = 3M/4` yields the exact minimum `396 / M`, attained iff
   `λ_1 = ⋯ = λ_6 = M/12` and `λ_7 = ⋯ = λ_{15} = M/36`, giving minimum local MSE upper bound `99 / N`.
3. Both the explicit 2-qubit cube (`M = 36`) and 2-qubit tetrahedron (`M = 16`) measurement sets
   have exact diagonal Gram matrices achieving `(M / (4 N)) Tr((Xᵀ X)⁻¹) = 99 / N`! -/
theorem two_qubit_local_optimal_design_cube_and_tetrahedron
    (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    (∀ lam : Fin 15 → ℝ, (∀ i, 0 < lam i) →
      M / 2 ≤ (∑ i : Fin 6, lam ⟨i.val, by omega⟩) →
      ∑ i : Fin 15, lam i = (3 / 4 : ℝ) * M →
      396 / M ≤ ∑ i : Fin 15, (lam i)⁻¹ ∧
      (∑ i : Fin 15, (lam i)⁻¹ = 396 / M ↔
        (∀ i : Fin 6, lam ⟨i.val, by omega⟩ = M / 12) ∧
        (∀ j : Fin 9, lam ⟨j.val + 6, by omega⟩ = M / 36)) ∧
      99 / N ≤ (M / (4 * N)) * ∑ i : Fin 15, (lam i)⁻¹) ∧
    (twoQubitCubeDesign.transpose * twoQubitCubeDesign =
      Matrix.diagonal ![3, 3, 3, 3, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1]) ∧
    (((36 : ℝ) / (4 * N)) * (twoQubitCubeDesign.transpose * twoQubitCubeDesign)⁻¹.trace = 99 / N) ∧
    (twoQubitTetDesign.transpose * twoQubitTetDesign =
      Matrix.diagonal ![(4 : ℝ)/3, 4/3, 4/3, 4/3, 4/9, 4/9, 4/9, 4/3, 4/9, 4/9, 4/9, 4/3, 4/9, 4/9, 4/9]) ∧
    (((16 : ℝ) / (4 * N)) * (twoQubitTetDesign.transpose * twoQubitTetDesign)⁻¹.trace = 99 / N) := by
  -- 1. Constrained minimization of ∑_{i=1}^{15} 1/λ_i
  have hopt : ∀ lam : Fin 15 → ℝ, (∀ i, 0 < lam i) →
      M / 2 ≤ (∑ i : Fin 6, lam ⟨i.val, by omega⟩) →
      ∑ i : Fin 15, lam i = (3 / 4 : ℝ) * M →
      396 / M ≤ ∑ i : Fin 15, (lam i)⁻¹ ∧
      (∑ i : Fin 15, (lam i)⁻¹ = 396 / M ↔
        (∀ i : Fin 6, lam ⟨i.val, by omega⟩ = M / 12) ∧
        (∀ j : Fin 9, lam ⟨j.val + 6, by omega⟩ = M / 36)) ∧
      99 / N ≤ (M / (4 * N)) * ∑ i : Fin 15, (lam i)⁻¹ := by
    intro lam hpos hS6 hS15
    let S1 : ℝ := ∑ i : Fin 6, lam ⟨i.val, by omega⟩
    let S2 : ℝ := ∑ j : Fin 9, lam ⟨j.val + 6, by omega⟩
    have hsplit : ∀ f : Fin 15 → ℝ,
        ∑ i : Fin 15, f i = (∑ i : Fin 6, f ⟨i.val, by omega⟩) +
          (∑ j : Fin 9, f ⟨j.val + 6, by omega⟩) := by
      intro f
      rw [← (finSumFinEquiv (m := 6) (n := 9)).sum_comp, Fintype.sum_sum_type]
      congr 1
    have hS12 : S1 + S2 = (3 / 4 : ℝ) * M := by
      rw [← hsplit lam]; exact hS15
    have hS1_pos : 0 < S1 := by linarith
    have hS2_pos : 0 < S2 := by
      dsimp only [S2]
      exact Finset.sum_pos (fun j _ => hpos _) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    have hcs1 := sum_inv_ge_sq_div_sum (by decide : 0 < 6) (fun i => lam ⟨i.val, by omega⟩)
      (fun i => hpos _) S1 rfl
    have hcs2 := sum_inv_ge_sq_div_sum (by decide : 0 < 9) (fun j => lam ⟨j.val + 6, by omega⟩)
      (fun j => hpos _) S2 rfl
    -- Now 36 / S1 + 81 / S2 ≥ 396 / M because S1 ≥ M/2 and S1 + S2 = 3M/4 (so S2 ≤ M/4):
    -- 36/S1 + 81/S2 - 396/M = (S1 - M/2) * (108 M - 144 S1) / (M S1 S2)? Wait: let's check exact identity!
    -- For S2 = 3M/4 - S1, f(S1) = 36/S1 + 81/(3M/4 - S1) is strictly increasing for S1 > 2M/5 (since f'(S1) = 81/S2² - 36/S1² > 0 iff 3 S1 > 2 S2 iff 5 S1 > 3M/2 iff S1 > 3M/10!).
    -- Exact identity: 36/S1 + 81/S2 - 396/M = (S1 - M/2) * (396 S1 - 72 M) / (M S1 S2)? Let's check:
    -- At S1 = M/2, S2 = M/4: 72/M + 324/M = 396/M!
    -- (36/S1 + 81/S2) - 396/M = (36 M S2 + 81 M S1 - 396 S1 S2) / (M S1 S2).
    -- Substitute S2 = 3M/4 - S1:
    -- 36 M (3M/4 - S1) + 81 M S1 - 396 S1 (3M/4 - S1) = 27 M² + 45 M S1 - 297 M S1 + 396 S1²
    -- = 396 S1² - 252 M S1 + 27 M² = 9 * (44 S1² - 28 M S1 + 3 M²) = 9 * (2 S1 - M) * (22 S1 - 3 M)!!
    -- Since S1 ≥ M/2, 2 S1 - M ≥ 0 AND 22 S1 - 3 M ≥ 8 M > 0!! WHOA, SO CLEAN!!
    have h2block : 396 / M ≤ 36 / S1 + 81 / S2 := by
      have hnum : 0 ≤ 9 * (2 * S1 - M) * (22 * S1 - 3 * M) := by
        have h1 : 0 ≤ 2 * S1 - M := by linarith
        have h2 : 0 ≤ 22 * S1 - 3 * M := by linarith
        positivity
      have hid : 36 / S1 + 81 / S2 - 396 / M =
          9 * (2 * S1 - M) * (22 * S1 - 3 * M) / (M * S1 * S2) := by
        have hS2_eq : S2 = 3 / 4 * M - S1 := by linarith
        field_simp [hM.ne', hS1_pos.ne', hS2_pos.ne']
        rw [hS2_eq]
        ring
      have hden : 0 < M * S1 * S2 := by positivity
      linarith [div_nonneg hnum hden.le]
    have hsum_inv : ∑ i : Fin 15, (lam i)⁻¹ =
        (∑ i : Fin 6, (lam ⟨i.val, by omega⟩)⁻¹) + (∑ j : Fin 9, (lam ⟨j.val + 6, by omega⟩)⁻¹) :=
      hsplit (fun i => (lam i)⁻¹)
    have hge396 : 396 / M ≤ ∑ i : Fin 15, (lam i)⁻¹ := by
      rw [hsum_inv]
      have h1 : 36 / S1 ≤ ∑ i : Fin 6, (lam ⟨i.val, by omega⟩)⁻¹ := by
        have := hcs1.1; norm_num at this; exact this
      have h2 : 81 / S2 ≤ ∑ j : Fin 9, (lam ⟨j.val + 6, by omega⟩)⁻¹ := by
        have := hcs2.1; norm_num at this; exact this
      linarith
    refine ⟨hge396, ⟨?_, ?_⟩, ?_⟩
    · intro heq
      have h1 : 36 / S1 ≤ ∑ i : Fin 6, (lam ⟨i.val, by omega⟩)⁻¹ := by
        have := hcs1.1; norm_num at this; exact this
      have h2 : 81 / S2 ≤ ∑ j : Fin 9, (lam ⟨j.val + 6, by omega⟩)⁻¹ := by
        have := hcs2.1; norm_num at this; exact this
      have heq_blocks : 36 / S1 + 81 / S2 = 396 / M := by linarith
      have hid : 36 / S1 + 81 / S2 - 396 / M =
          9 * (2 * S1 - M) * (22 * S1 - 3 * M) / (M * S1 * S2) := by
        have hS2_eq : S2 = 3 / 4 * M - S1 := by linarith
        field_simp [hM.ne', hS1_pos.ne', hS2_pos.ne']
        rw [hS2_eq]; ring
      have hprod0 : 9 * (2 * S1 - M) * (22 * S1 - 3 * M) = 0 := by
        have h0 : 9 * (2 * S1 - M) * (22 * S1 - 3 * M) / (M * S1 * S2) = 0 := by linarith
        exact (div_eq_zero_iff.mp h0).resolve_right (by positivity : (M * S1 * S2) ≠ 0)
      have h22pos : 22 * S1 - 3 * M ≠ 0 := by linarith
      have hS1_eq : S1 = M / 2 := by
        rcases mul_eq_zero.mp hprod0 with h9 | h22
        · rcases mul_eq_zero.mp h9 with h9' | h2s
          · norm_num at h9'
          · linarith
        · exact absurd h22 h22pos
      have hS2_eq : S2 = M / 4 := by linarith
      have hcs1_eq : ∑ i : Fin 6, (lam ⟨i.val, by omega⟩)⁻¹ = ((6 : ℕ) : ℝ) ^ 2 / S1 := by
        norm_num; linarith
      have hcs2_eq : ∑ j : Fin 9, (lam ⟨j.val + 6, by omega⟩)⁻¹ = ((9 : ℕ) : ℝ) ^ 2 / S2 := by
        norm_num; linarith
      have hall1 := hcs1.2.mp hcs1_eq
      have hall2 := hcs2.2.mp hcs2_eq
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hall1 i, hS1_eq]; push_cast; ring
      · rw [hall2 j, hS2_eq]; push_cast; ring
    · rintro ⟨h1, h2⟩
      rw [hsum_inv]
      have ha : ∑ i : Fin 6, (lam ⟨i.val, by omega⟩)⁻¹ = 72 / M := by
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM.ne']; ring
      have hb : ∑ j : Fin 9, (lam ⟨j.val + 6, by omega⟩)⁻¹ = 324 / M := by
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM.ne']; ring
      rw [ha, hb]; ring
    · have hmul := mul_le_mul_of_nonneg_left hge396
        (div_nonneg hM.le (by positivity : (0 : ℝ) ≤ 4 * N))
      have hsimp : M / (4 * N) * (396 / M) = 99 / N := by field_simp [hM.ne', hN.ne']; ring
      linarith
  -- Helper: trace of inverse of a positive diagonal matrix
  have hdiag_inv_trace : ∀ (d : Fin 15 → ℝ), (∀ i, d i ≠ 0) →
      (Matrix.diagonal d)⁻¹.trace = ∑ i : Fin 15, (d i)⁻¹ := by
    intro d hd
    have hunit : IsUnit (Matrix.diagonal d).det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij]
    rw [hinv, Matrix.trace_diagonal]
  -- 2. Cube Gram matrix via prod_proj_twoQubitOmega_trace_re and oneQubitCube_gram
  have hCube_gram : twoQubitCubeDesign.transpose * twoQubitCubeDesign =
      Matrix.diagonal ![3, 3, 3, 3, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1] := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, twoQubitCubeDesign, Matrix.of_apply, prod_proj_twoQubitOmega_trace_re]
    -- Reindex Fin 36 ≃ Fin 6 × Fin 6
    let e36 : Fin 6 × Fin 6 ≃ Fin 36 :=
      { toFun := fun p => ⟨p.1.val * 6 + p.2.val, by omega⟩
        invFun := fun m => (⟨m.val / 6, by omega⟩, ⟨m.val % 6, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun m => by ext; simp; omega }
    rw [← Equiv.sum_comp e36]
    simp only [e36, Equiv.coe_fn_mk]
    have hdiv : ∀ (a b : Fin 6), (a.val * 6 + b.val) / 6 = a.val := fun a b => by omega
    have hmod : ∀ (a b : Fin 6), (a.val * 6 + b.val) % 6 = b.val := fun a b => by omega
    have hfactor :
        ∑ x : Fin 6 × Fin 6,
          (1 / 2 * ((Matrix.of fun r c => oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) / 6, by omega⟩ r *
              star (oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) / 6, by omega⟩ c)) *
              pauli1 ⟨i.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) % 6, by omega⟩ r *
              star (oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) % 6, by omega⟩ c)) *
              pauli1 ⟨i.succ.val % 4, by omega⟩).trace.re) *
          (1 / 2 * ((Matrix.of fun r c => oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) / 6, by omega⟩ r *
              star (oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) / 6, by omega⟩ c)) *
              pauli1 ⟨j.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) % 6, by omega⟩ r *
              star (oneQubitCubeVec ⟨(x.1.val * 6 + x.2.val) % 6, by omega⟩ c)) *
              pauli1 ⟨j.succ.val % 4, by omega⟩).trace.re) =
        (1 / 4 : ℝ) *
          (∑ a : Fin 6,
            ((Matrix.of fun r c => oneQubitCubeVec a r * star (oneQubitCubeVec a c)) *
              pauli1 ⟨i.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitCubeVec a r * star (oneQubitCubeVec a c)) *
              pauli1 ⟨j.succ.val / 4, by omega⟩).trace.re) *
          (∑ b : Fin 6,
            ((Matrix.of fun r c => oneQubitCubeVec b r * star (oneQubitCubeVec b c)) *
              pauli1 ⟨i.succ.val % 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitCubeVec b r * star (oneQubitCubeVec b c)) *
              pauli1 ⟨j.succ.val % 4, by omega⟩).trace.re) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hdiv, hmod, Fin.eta]
      rw [const_mul_sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [hfactor, oneQubitCube_gram, oneQubitCube_gram]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num [Matrix.diagonal_apply]
    · have hne : (⟨i.succ.val / 4, by omega⟩ : Fin 4) ≠ ⟨j.succ.val / 4, by omega⟩ ∨
          (⟨i.succ.val % 4, by omega⟩ : Fin 4) ≠ ⟨j.succ.val % 4, by omega⟩ := by
        by_contra hall
        push Not at hall
        have h1 : i.succ.val / 4 = j.succ.val / 4 := congrArg Fin.val hall.1
        have h2 : i.succ.val % 4 = j.succ.val % 4 := congrArg Fin.val hall.2
        apply hij; ext; simp only [Fin.val_succ] at h1 h2; omega
      rcases hne with h | h
      · rw [ite_eq_right h, mul_zero, zero_mul, Matrix.diagonal_apply_ne _ hij]
      · rw [ite_eq_right h, mul_zero, Matrix.diagonal_apply_ne _ hij]
  have hCube_mse : ((36 : ℝ) / (4 * N)) *
      (twoQubitCubeDesign.transpose * twoQubitCubeDesign)⁻¹.trace = 99 / N := by
    rw [hCube_gram, hdiag_inv_trace]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    · intro i; fin_cases i <;> norm_num
  -- 3. Explicit 2-qubit Tetrahedron Gram matrix (M = 16)
  have hTet_gram : twoQubitTetDesign.transpose * twoQubitTetDesign =
      Matrix.diagonal ![(4 : ℝ)/3, 4/3, 4/3, 4/3, 4/9, 4/9, 4/9, 4/3, 4/9, 4/9, 4/9, 4/3, 4/9, 4/9, 4/9] := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, twoQubitTetDesign, Matrix.of_apply, prod_proj_twoQubitOmega_trace_re]
    let e16 : Fin 4 × Fin 4 ≃ Fin 16 :=
      { toFun := fun p => ⟨p.1.val * 4 + p.2.val, by omega⟩
        invFun := fun m => (⟨m.val / 4, by omega⟩, ⟨m.val % 4, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun m => by ext; simp; omega }
    rw [← Equiv.sum_comp e16]
    simp only [e16, Equiv.coe_fn_mk]
    have hdiv : ∀ (a b : Fin 4), (a.val * 4 + b.val) / 4 = a.val := fun a b => by omega
    have hmod : ∀ (a b : Fin 4), (a.val * 4 + b.val) % 4 = b.val := fun a b => by omega
    have hfactor :
        ∑ x : Fin 4 × Fin 4,
          (1 / 2 * ((Matrix.of fun r c => oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) / 4, by omega⟩ r *
              star (oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) / 4, by omega⟩ c)) *
              pauli1 ⟨i.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) % 4, by omega⟩ r *
              star (oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) % 4, by omega⟩ c)) *
              pauli1 ⟨i.succ.val % 4, by omega⟩).trace.re) *
          (1 / 2 * ((Matrix.of fun r c => oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) / 4, by omega⟩ r *
              star (oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) / 4, by omega⟩ c)) *
              pauli1 ⟨j.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) % 4, by omega⟩ r *
              star (oneQubitTetVec ⟨(x.1.val * 4 + x.2.val) % 4, by omega⟩ c)) *
              pauli1 ⟨j.succ.val % 4, by omega⟩).trace.re) =
        (1 / 4 : ℝ) *
          (∑ a : Fin 4,
            ((Matrix.of fun r c => oneQubitTetVec a r * star (oneQubitTetVec a c)) *
              pauli1 ⟨i.succ.val / 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitTetVec a r * star (oneQubitTetVec a c)) *
              pauli1 ⟨j.succ.val / 4, by omega⟩).trace.re) *
          (∑ b : Fin 4,
            ((Matrix.of fun r c => oneQubitTetVec b r * star (oneQubitTetVec b c)) *
              pauli1 ⟨i.succ.val % 4, by omega⟩).trace.re *
            ((Matrix.of fun r c => oneQubitTetVec b r * star (oneQubitTetVec b c)) *
              pauli1 ⟨j.succ.val % 4, by omega⟩).trace.re) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hdiv, hmod, Fin.eta]
      rw [const_mul_sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [hfactor, oneQubitTet_gram, oneQubitTet_gram]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num [Matrix.diagonal_apply]
    · have hne : (⟨i.succ.val / 4, by omega⟩ : Fin 4) ≠ ⟨j.succ.val / 4, by omega⟩ ∨
          (⟨i.succ.val % 4, by omega⟩ : Fin 4) ≠ ⟨j.succ.val % 4, by omega⟩ := by
        by_contra hall
        push Not at hall
        have h1 : i.succ.val / 4 = j.succ.val / 4 := congrArg Fin.val hall.1
        have h2 : i.succ.val % 4 = j.succ.val % 4 := congrArg Fin.val hall.2
        apply hij; ext; simp only [Fin.val_succ] at h1 h2; omega
      rcases hne with h | h
      · rw [ite_eq_right h, mul_zero, zero_mul, Matrix.diagonal_apply_ne _ hij]
      · rw [ite_eq_right h, mul_zero, Matrix.diagonal_apply_ne _ hij]
  have hTet_mse : ((16 : ℝ) / (4 * N)) *
      (twoQubitTetDesign.transpose * twoQubitTetDesign)⁻¹.trace = 99 / N := by
    rw [hTet_gram, hdiag_inv_trace]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    · intro i; fin_cases i <;> norm_num
  exact ⟨hopt, hCube_gram, hCube_mse, hTet_gram, hTet_mse⟩

/-! ## Section 5: Online Complexity `O(d⁴)` and Unitary-Evolution Extension -/

/-- Exact online scalar operation count for LRE with `M` measurement bases in dimension `d`:
`M * (d² - 1)` for computing `Xᵀ Y`, `(d² - 1) * d²` for reconstructing `μ̂` via Eq. (1),
and `d³` for spectral projection onto physical density matrices. -/
def lreOnlineOps (d M : ℕ) : ℕ :=
  M * (d ^ 2 - 1) + (d ^ 2 - 1) * d ^ 2 + d ^ 3

/-- **LRE `O(d⁴)` Online Complexity, Sample-Resource Sufficiency, and Unitary-Evolution Extension**
(arXiv:1304.6827v2, p. 3 "Positivity and computational complexity" & p. 4 "Discussions"):
1. For any IC measurement set with `M ≤ c * d²`, online LRE operations satisfy
   `lreOnlineOps d M ≤ (c + 2) * d⁴`, strictly `o(d⁶)` relative to offline `(Xᵀ X)⁻¹` inversion:
   `lreOnlineOps d (c * d²) / d⁶ → 0` as `d → ∞`.
2. Any total copy budget `N ≥ (M / (4 ε)) Tr((Xᵀ X)⁻¹)` guarantees worst-case MSE `≤ ε`.
3. Under unitary evolution `σ_t = U† σ U`, the expectation satisfies the exact Heisenberg identity
   `Tr(U† σ U ρ) = Tr(σ (U ρ U†))`, converting single-observable dynamical sampling directly into
   the LRE linear regression model `σ̄_t = Tr(σ_t ρ) + e_t` (p. 4). -/
theorem lre_complexity_resources_and_unitary_extension
    (c : ℕ) (M trInv ε N : ℝ) (hε : 0 < ε) (hN : 0 < N) :
    (∀ d : ℕ, 1 ≤ d → ∀ M_nat : ℕ, M_nat ≤ c * d ^ 2 →
      lreOnlineOps d M_nat ≤ (c + 2) * d ^ 4) ∧
    (Tendsto (fun d : ℕ => (lreOnlineOps d (c * d ^ 2) : ℝ) / ((d : ℝ) ^ 6)) atTop (𝓝 0)) ∧
    ((M * trInv) / (4 * ε) ≤ N → (M / (4 * N)) * trInv ≤ ε) ∧
    (∀ {D : Type*} [Fintype D] [DecidableEq D] (U σ ρ : Matrix D D ℂ),
      ((U.conjTranspose * σ * U) * ρ).trace = (σ * (U * ρ * U.conjTranspose)).trace) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd M_nat hMle
    unfold lreOnlineOps
    have h1 : M_nat * (d ^ 2 - 1) ≤ (c * d ^ 2) * d ^ 2 :=
      Nat.mul_le_mul hMle (Nat.sub_le _ _)
    have h2 : (d ^ 2 - 1) * d ^ 2 ≤ d ^ 2 * d ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h3 : d ^ 3 ≤ d ^ 4 := Nat.pow_le_pow_right hd (by decide)
    calc
      M_nat * (d ^ 2 - 1) + (d ^ 2 - 1) * d ^ 2 + d ^ 3
          ≤ (c * d ^ 2) * d ^ 2 + d ^ 2 * d ^ 2 + d ^ 4 := by omega
      _ = (c + 2) * d ^ 4 := by ring
  · -- Squeeze: 0 ≤ lreOnlineOps d (c d²) / d⁶ ≤ (c + 2) / d² → 0
    have hupper : Tendsto (fun d : ℕ => ((c + 2 : ℝ)) * (((d : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul (c + 2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hbd : (lreOnlineOps d (c * d ^ 2) : ℝ) ≤ (c + 2 : ℝ) * (d : ℝ) ^ 4 := by
      have hnat : lreOnlineOps d (c * d ^ 2) ≤ (c + 2) * d ^ 4 := by
        unfold lreOnlineOps
        have h1 : (c * d ^ 2) * (d ^ 2 - 1) ≤ (c * d ^ 2) * d ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h2 : (d ^ 2 - 1) * d ^ 2 ≤ d ^ 2 * d ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h3 : d ^ 3 ≤ d ^ 4 := Nat.pow_le_pow_right hd (by decide)
        calc
          c * d ^ 2 * (d ^ 2 - 1) + (d ^ 2 - 1) * d ^ 2 + d ^ 3
              ≤ c * d ^ 2 * d ^ 2 + d ^ 2 * d ^ 2 + d ^ 4 := by omega
          _ = (c + 2) * d ^ 4 := by ring
      exact_mod_cast hnat
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (lreOnlineOps d (c * d ^ 2) : ℝ) / (d : ℝ) ^ 6
          ≤ ((c + 2 : ℝ) * (d : ℝ) ^ 4) / (d : ℝ) ^ 6 :=
            div_le_div_of_nonneg_right hbd (by positivity)
      _ = (c + 2 : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
            field_simp [hd_pos.ne']
  · intro hbudget
    have h1 : M * trInv ≤ N * (4 * ε) := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).mp hbudget
    have h2 : M / (4 * N) * trInv = (M * trInv) / (4 * N) := by ring
    rw [h2]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * N)).mpr (by linarith)
  · intro D _ _ U σ ρ
    calc
      (U.conjTranspose * σ * U * ρ).trace
          = (U.conjTranspose * (σ * (U * ρ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((σ * (U * ρ)) * U.conjTranspose).trace := Matrix.trace_mul_comm _ _
      _ = (σ * (U * ρ * U.conjTranspose)).trace := by simp only [Matrix.mul_assoc]

end QatlibQuantumMeasurement.Papers.LinRegTomog13
