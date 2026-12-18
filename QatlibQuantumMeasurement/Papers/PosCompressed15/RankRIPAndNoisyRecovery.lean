/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMeasurement.Papers.PosCompressed15.PosCompressed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rank-`4r` RIP Uniqueness, Candès–Plan Nuclear-Norm Stability, Noisy Recovery, and Appendix C Audit (1502.00536v1)

This module completes the formalization of A. Kalev, R. L. Kosut, and I. H. Deutsch,
*Informationally complete measurements from compressed sensing methodology*,
arXiv:1502.00536v1 (`PosCompressed15`), complementing `PosCompressed.lean`.

Main results:
1. **Rank-`k` RIP and RIP Polarization (Sec. II, Eq. (3))**:
   - True rank-restricted isometry property `RankRIP A k δ` (`(1-δ)‖M‖_F² ≤ ‖A(M)‖₂² ≤ (1+δ)‖M‖_F²`
     for `rank(M) ≤ k`, allowing nontrivial `ker A`),
   - Polarization bound `|⟨A X, A Y⟩| ≤ δ ‖X‖_F ‖Y‖_F` whenever `X ⊥ Y` and `rank(X) + rank(Y) ≤ k`.
2. **General Nuclear Norm via Variational Contraction Duality (Appendices A–C)**:
   - General singular-value nuclear norm `nuclearNorm M = ∑ᵢ σᵢ(M)` for arbitrary complex matrices,
   - Contraction duality `nuclearNorm M = max_{‖W‖_op ≤ 1} Re Tr(W† M)`, triangle inequality,
     two-sided orthogonal pinching `‖P_U M P_V‖_* + ‖Q_U M Q_V‖_* ≤ ‖M‖_*`, Hermitian identity
     `‖H‖_* = ∑ᵢ |λᵢ(H)|`, PSD identity `‖ρ‖_* = Tr(ρ)`, and rank Cauchy–Schwarz bound
     `‖M‖_* ≤ √(rank M) · ‖M‖_F`.
3. **Appendix B Lemma 3 (Candès–Plan Stability, exact constants `C₀`, `C₁`) & Eq. (B3)**:
   - Exact SVD tail `svdTailNorm M₀ r`, rank-`4r` RIP (`δ < √2 - 1`) stability bound
     `‖M̂ - M₀‖_F ≤ C₀ ε + C₁ √(2/r) ‖(M₀)_c‖_*` with exact
     `C₀ = 4 √(1 + δ) / (1 - (1 + √2) δ)` and `C₁ = (1 - (1 - √2) δ) / (1 - (1 + √2) δ)` (Eq. (B2)),
   - Low-rank specialization `‖M̂ - M₀‖_F ≤ C₀ ε` (Eq. (B3)) and noiseless exact recovery.
4. **Theorem 1, Lemma 2, Bruckstein Change of Representation, and Eqs. (5)–(6) (Sec. II–III & App. A)**:
   - **Lemma 2 & Theorem 1**: under rank-`4r` RIP (`δ < √2 - 1`) and `I ∈ range A*` (in particular,
     any trace-preserving POVM), `A` is strictly-IC for every rank-`≤ r` PSD matrix `ρ₀`:
     `{ρ ≥ 0 | A ρ = A ρ₀} = {ρ₀}` — solely from positivity, even when `ker A ≠ {0}`,
   - **Appendix A Bruckstein reduction**: positive-span `W = ∑ h_μ E_μ = B B† > 0` induces a
     rank- and positivity-preserving bijection to the trace-fixed problem `D[Z] = A[B⁻† Z B⁻¹]`,
   - **Eqs. (5)–(6)**: unique recovery by ANY convex objective `C` and ANY measurement norm `N`.
5. **Noisy Recovery Bounds, Asymptotic Stability, and Resource Scaling (Sec. III.B–IV & App. B)**:
   - **Eq. (7) / Eq. (B4)**: noisy nonnegative least-squares bound
     `‖ρ̂ - ρ₀‖_F ≤ 2 C₀ ε + C₁ √(2/r) ‖(ρ̂)_c‖_*` (proving existence of the nuclear-norm
     minimizer `ρ*` by compactness),
   - **Asymptotic stability (`g(ε) → 0`)**: for ANY strictly-IC sensing map with `I ∈ range A*`,
     any sequence of noisy PSD estimators with `‖A ρ_n - A ρ₀‖₂ → 0` converges to `ρ₀` in
     Frobenius norm,
   - **Measurement-resource separation**: compressed-sensing scaling `m(d) = C r d (log d)^k` is
     strictly sub-quadratic (`m(d) / d² → 0` as `d → ∞`) compared to `d²` full tomography.
6. **Appendix C Source-Erratum Counterexample (`e001`) and Repaired Equivalence**:
   - **Counterexample (`e001`)**: explicitly refutes Lemma 4, Eqs. (C8)–(C9), and Eqs. (C16)–(C17)
     for linearly dependent POVMs (`E₁ = E₂ = I/2, f = (3/2, 1/2), ε = 1`), where true `p_tr = 1`
     strictly exceeds the claimed `2 - √2` and EVERY solution of `(C2)` at Lemma 4's `t = 2 - √2`
     is infeasible for `(C1)` (`p_ls = √(3/2) > 1 = ε`), plus refutes the sign error in Eq. (C16)
     when `t > ∑ f_j`.
   - **Repaired Appendix C**: proves (a) the valid weak-duality lower bounds `∑ f_j - √m ε ≤ p_tr`
     and `|∑ f_j - t| / √m ≤ p_ls` (exact for surjective/linearly-independent `A`), and (b) the
     **exact general equivalence `(C18) ↔ (C19) ↔ (C20)`** at the true optimal trace `t = Tr(ρ*)`
     for ANY POVM, ANY convex norm `N`, and ANY convex constraint set `K ⊆ {ρ ≥ 0}` containing `0`
     with `N(f) > ε`.
-/

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.PosCompressed15

open Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology

/-! ## Section 1: Frobenius / Vector Inner Products, Rank-`k` RIP, and Polarization -/

/-- Frobenius norm `‖M‖_F = √(‖M‖_F²)` of a complex `d × d` matrix (Eq. (3)). -/
public noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

/-- Euclidean `ℓ₂` norm `‖v‖₂ = √(‖v‖₂²)` of a measurement record `v : Fin m → ℂ` (Eq. (3)). -/
public noncomputable def vecNorm {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Complex inner product `⟨u, v⟩ = ∑ μ, u_μ* v_μ` on `ℂ^m`. -/
public def cInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  ∑ μ : Fin m, star (u μ) * v μ

/-- Real Euclidean inner product `Re ⟨u, v⟩` on `ℂ^m`. -/
public def vecInner {m : ℕ} (u v : Fin m → ℂ) : ℝ :=
  (cInner u v).re

/-- Real Hilbert–Schmidt inner product `Re Tr(X† Y)` on `ℂ^{d × d}`. -/
public def frobInner {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Xᴴ * Y).trace).re

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  have h1 : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj z
  rw [h1, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cInner_self_re {m : ℕ} (u : Fin m → ℂ) : (cInner u u).re = vecNormSq u := by
  simp only [cInner, vecNormSq, Complex.re_sum, star_mul_self_re]

private lemma cInner_self_eq {m : ℕ} (u : Fin m → ℂ) : cInner u u = (vecNormSq u : ℂ) := by
  have h : ∀ μ : Fin m, star (u μ) * u μ = ((‖u μ‖ ^ 2 : ℝ) : ℂ) := by
    intro μ
    have h1 : star (u μ) * u μ = ((Complex.normSq (u μ) : ℝ) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj (u μ)
    rw [h1, Complex.normSq_eq_norm_sq]
  simp only [cInner, vecNormSq, h, Complex.ofReal_sum]

private lemma cInner_conj_symm {m : ℕ} (u v : Fin m → ℂ) :
    star (cInner u v) = cInner v u := by
  simp only [cInner, star_sum, star_mul', star_star, mul_comm]

private lemma vecNormSq_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma cInner_cauchy_schwarz {m : ℕ} (u v : Fin m → ℂ) :
    ‖cInner u v‖ ≤ vecNorm u * vecNorm v := by
  have h1 : ‖cInner u v‖ ≤ ∑ μ : Fin m, ‖u μ‖ * ‖v μ‖ := by
    calc
      ‖∑ μ : Fin m, star (u μ) * v μ‖
          ≤ ∑ μ : Fin m, ‖star (u μ) * v μ‖ := norm_sum_le _ _
      _ = ∑ μ : Fin m, ‖u μ‖ * ‖v μ‖ := by
          refine Finset.sum_congr rfl fun μ _ => by rw [norm_mul, norm_star]
  have hsq : (∑ μ : Fin m, ‖u μ‖ * ‖v μ‖) ^ 2 ≤ vecNormSq u * vecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun μ => ‖u μ‖) (fun μ => ‖v μ‖)
  have hnonneg : 0 ≤ ∑ μ : Fin m, ‖u μ‖ * ‖v μ‖ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : ∑ μ : Fin m, ‖u μ‖ * ‖v μ‖ ≤ vecNorm u * vecNorm v := by
    rw [← Real.sqrt_sq hnonneg, vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg u)]
    exact Real.sqrt_le_sqrt hsq
  exact h1.trans h2

private lemma abs_vecInner_le {m : ℕ} (u v : Fin m → ℂ) :
    |vecInner u v| ≤ vecNorm u * vecNorm v :=
  (Complex.abs_re_le_norm (cInner u v)).trans (cInner_cauchy_schwarz u v)

private lemma vecNorm_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {m : ℕ} (v : Fin m → ℂ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

private lemma vecNormSq_eq_zero_iff {m : ℕ} (v : Fin m → ℂ) : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext μ
    have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (‖v k‖))).mp
      h μ (Finset.mem_univ μ)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hμ)
  · intro h; subst h; exact vecNormSq_zero

private lemma vecNorm_eq_zero_iff {m : ℕ} (v : Fin m → ℂ) : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm, Real.sqrt_eq_zero (vecNormSq_nonneg v), vecNormSq_eq_zero_iff]

private lemma vecNormSq_add {m : ℕ} (u v : Fin m → ℂ) :
    vecNormSq (u + v) = vecNormSq u + 2 * vecInner u v + vecNormSq v := by
  have h : cInner (u + v) (u + v) = cInner u u + cInner u v + cInner v u + cInner v v := by
    simp only [cInner, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  have hre := congrArg Complex.re h
  simp only [cInner_self_re, Complex.add_re] at hre
  have hsym : (cInner v u).re = (cInner u v).re := by
    rw [← cInner_conj_symm u v, Complex.star_def, Complex.conj_re]
  simp only [vecInner]
  linarith

private lemma vecNormSq_sub {m : ℕ} (u v : Fin m → ℂ) :
    vecNormSq (u - v) = vecNormSq u - 2 * vecInner u v + vecNormSq v := by
  have h : u - v = u + (-v) := sub_eq_add_neg u v
  rw [h, vecNormSq_add]
  have hneg_sq : vecNormSq (-v) = vecNormSq v := by simp [vecNormSq]
  have hneg_in : vecInner u (-v) = -vecInner u v := by
    simp [vecInner, cInner, Finset.sum_neg_distrib]
  rw [hneg_sq, hneg_in]; ring

private lemma vecNorm_add_le {m : ℕ} (u v : Fin m → ℂ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNormSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNormSq_add]
    have hcs : vecInner u v ≤ vecNorm u * vecNorm v :=
      (le_abs_self _).trans (abs_vecInner_le u v)
    have hu : vecNorm u ^ 2 = vecNormSq u := vecNorm_sq u
    have hv : vecNorm v ^ 2 = vecNormSq v := vecNorm_sq v
    nlinarith
  rw [vecNorm, ← Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

private lemma vecNorm_neg {m : ℕ} (v : Fin m → ℂ) : vecNorm (-v) = vecNorm v := by
  simp [vecNorm, vecNormSq]

private lemma vecNorm_sub_le {m : ℕ} (u v : Fin m → ℂ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  rw [sub_eq_add_neg, ← vecNorm_neg v]
  exact vecNorm_add_le u (-v)

private lemma vecNorm_sub_comm {m : ℕ} (u v : Fin m → ℂ) :
    vecNorm (u - v) = vecNorm (v - u) := by
  rw [← vecNorm_neg (v - u), neg_sub]

private lemma vecInner_add_right {m : ℕ} (u v w : Fin m → ℂ) :
    vecInner u (v + w) = vecInner u v + vecInner u w := by
  simp [vecInner, cInner, mul_add, Finset.sum_add_distrib]

private lemma vecInner_add_left {m : ℕ} (u v w : Fin m → ℂ) :
    vecInner (u + v) w = vecInner u w + vecInner v w := by
  simp [vecInner, cInner, add_mul, Finset.sum_add_distrib]

private lemma vecInner_sum_right {ι : Type*} {m : ℕ} (s : Finset ι)
    (u : Fin m → ℂ) (f : ι → Fin m → ℂ) :
    vecInner u (∑ i ∈ s, f i) = ∑ i ∈ s, vecInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecInner, cInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, vecInner_add_right, ih]

private lemma frobInner_eq_sum {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobInner X Y = ∑ i : Fin d, ∑ j : Fin d, (star (X j i) * Y j i).re := by
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]

private lemma frobInner_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobInner M M = frobNormSq M := by
  rw [frobInner_eq_sum, Finset.sum_comm]
  simp only [frobNormSq, star_mul_self_re]

private lemma frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm M ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

private lemma frobNorm_eq_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm M = 0 ↔ M = 0 := by
  rw [frobNorm, Real.sqrt_eq_zero (frobNormSq_nonneg M)]
  constructor
  · intro h
    by_contra hne
    exact (frobNormSq_pos hne).ne' h
  · intro h; subst h; simp [frobNormSq]

private lemma frobNormSq_add {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq (X + Y) = frobNormSq X + 2 * frobInner X Y + frobNormSq Y := by
  rw [← frobInner_self, ← frobInner_self, ← frobInner_self]
  simp only [frobInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, Complex.add_re]
  have hsym : ((Yᴴ * X).trace).re = ((Xᴴ * Y).trace).re := by
    have hct : (Xᴴ * Y)ᴴ = Yᴴ * X := by simp [Matrix.conjTranspose_mul]
    rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
  linarith

private lemma frobNormSq_sub {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq (X - Y) = frobNormSq X - 2 * frobInner X Y + frobNormSq Y := by
  have h : X - Y = X + (-Y) := sub_eq_add_neg X Y
  rw [h, frobNormSq_add]
  have h1 : frobNormSq (-Y) = frobNormSq Y := by simp [frobNormSq]
  have h2 : frobInner X (-Y) = -frobInner X Y := by
    simp [frobInner, Matrix.trace_neg]
  rw [h1, h2]; ring

private lemma frobNormSq_smul {d : ℕ} (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq (c • M) = ‖c‖ ^ 2 * frobNormSq M := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma abs_frobInner_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner X Y| ≤ frobNorm X * frobNorm Y := by
  have h1 : |frobInner X Y| ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖ := by
    rw [frobInner_eq_sum]
    calc
      |∑ i : Fin d, ∑ j : Fin d, (star (X j i) * Y j i).re|
          ≤ ∑ i : Fin d, |∑ j : Fin d, (star (X j i) * Y j i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |(star (X j i) * Y j i).re| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            calc
              |(star (X j i) * Y j i).re| ≤ ‖star (X j i) * Y j i‖ := Complex.abs_re_le_norm _
              _ = ‖X j i‖ * ‖Y j i‖ := by rw [norm_mul, norm_star]
  have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ * ‖Y j i‖ =
      ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hfX : frobNormSq X = ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hfY : frobNormSq Y = ∑ p : Fin d × Fin d, ‖Y p.1 p.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hsq : (∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 ≤ frobNormSq X * frobNormSq Y := by
    rw [hfX, hfY]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin d × Fin d => ‖X p.1 p.2‖) (fun p : Fin d × Fin d => ‖Y p.1 p.2‖)
  have hnonneg : 0 ≤ ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ ≤ frobNorm X * frobNorm Y := by
    rw [← Real.sqrt_sq hnonneg, frobNorm, frobNorm, ← Real.sqrt_mul (frobNormSq_nonneg X)]
    exact Real.sqrt_le_sqrt hsq
  exact h1.trans (hsum_eq ▸ h2)

private lemma frobNorm_add_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
  have hsq : frobNormSq (X + Y) ≤ (frobNorm X + frobNorm Y) ^ 2 := by
    rw [frobNormSq_add]
    have hcs := (le_abs_self _).trans (abs_frobInner_le X Y)
    have hX := frobNorm_sq X
    have hY := frobNorm_sq Y
    nlinarith
  rw [frobNorm, ← Real.sqrt_sq (add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y))]
  exact Real.sqrt_le_sqrt hsq

private lemma frobNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frobNormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma frobNorm_sub_comm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (X - Y) = frobNorm (Y - X) := by
  have hneg : ∀ Z : Matrix (Fin d) (Fin d) ℂ, frobNorm (-Z) = frobNorm Z := fun Z => by
    simp [frobNorm, frobNormSq]
  rw [← hneg (Y - X), neg_sub]

private lemma rank_add_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  simp only [Matrix.rank]
  have hle : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro v ⟨w, rfl⟩
    have hadd : (X + Y).mulVecLin w = X.mulVecLin w + Y.mulVecLin w := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  calc
    Module.finrank ℂ (LinearMap.range (X + Y).mulVecLin)
        ≤ Module.finrank ℂ (↥(LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin)) :=
          Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin) +
        Module.finrank ℂ (LinearMap.range Y.mulVecLin) := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
          omega

private lemma rank_smul_le {d : ℕ} (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (c • X).rank ≤ X.rank := by
  simp only [Matrix.rank]
  have hle : LinearMap.range (c • X).mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rintro v ⟨w, rfl⟩
    refine ⟨c • w, ?_⟩
    simp
  exact Submodule.finrank_mono hle

private lemma rank_neg_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : (-X).rank ≤ X.rank := by
  have h : -X = (-1 : ℂ) • X := by simp
  rw [h]; exact rank_smul_le _ _

private lemma rank_sub_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (X - Y).rank ≤ X.rank + Y.rank := by
  rw [sub_eq_add_neg]
  exact (rank_add_le X (-Y)).trans (Nat.add_le_add_left (rank_neg_le Y) _)

private lemma rank_vecMulVec_le_one {d : ℕ} (u v : Fin d → ℂ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  simp only [Matrix.rank]
  have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤
      Submodule.span ℂ ({u} : Set (Fin d → ℂ)) := by
    rintro y ⟨w, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVecLin w = (v ⬝ᵥ w) • u := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hspan : Module.finrank ℂ (Submodule.span ℂ ({u} : Set (Fin d → ℂ))) ≤ 1 := by
    by_cases hu : u = 0
    · subst hu
      rw [Submodule.span_singleton_eq_bot.mpr rfl]
      simp
    · rw [finrank_span_singleton hu]
  exact (Submodule.finrank_mono hle).trans hspan

private lemma rank_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Rank-`k` Restricted Isometry Property (1502.00536v1, Sec. II, Eq. (3))**:
the sensing map `A : ℂ^{d × d} → ℂ^m` preserves squared Frobenius norms up to factor `1 ± δ`
for every matrix `M` of rank at most `k` (while allowing a large kernel on higher-rank matrices). -/
public def RankRIP {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℂ, M.rank ≤ k →
    (1 - δ) * frobNormSq M ≤ vecNormSq (A M) ∧ vecNormSq (A M) ≤ (1 + δ) * frobNormSq M

/-- **RIP Polarization Lemma (Appendix B / Candès–Plan Lemma 3.3)**: if `A` satisfies rank-`k`
RIP with constant `δ`, and `X, Y` are Hilbert–Schmidt orthogonal (`Re Tr(X† Y) = 0`) with
`rank(X) + rank(Y) ≤ k`, then `|Re ⟨A X, A Y⟩| ≤ δ ‖X‖_F ‖Y‖_F`. -/
public theorem rankRIP_inner_le {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (k : ℕ) (δ : ℝ)
    (hRIP : RankRIP A k δ)
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hRank : X.rank + Y.rank ≤ k)
    (hOrth : frobInner X Y = 0) :
    |vecInner (A X) (A Y)| ≤ δ * frobNorm X * frobNorm Y := by
  by_cases hX : X = 0
  · subst hX; simp [vecInner, cInner, frobNorm, frobNormSq]
  by_cases hY : Y = 0
  · subst hY; simp [vecInner, cInner, frobNorm, frobNormSq]
  have hXn : 0 < frobNorm X := Real.sqrt_pos.mpr (frobNormSq_pos hX)
  have hYn : 0 < frobNorm Y := Real.sqrt_pos.mpr (frobNormSq_pos hY)
  let X' : Matrix (Fin d) (Fin d) ℂ := ((frobNorm X)⁻¹ : ℂ) • X
  let Y' : Matrix (Fin d) (Fin d) ℂ := ((frobNorm Y)⁻¹ : ℂ) • Y
  have hX'_sq : frobNormSq X' = 1 := by
    rw [frobNormSq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hXn.le,
      inv_pow, ← frobNorm_sq X, inv_mul_cancel₀ (pow_ne_zero 2 hXn.ne')]
  have hY'_sq : frobNormSq Y' = 1 := by
    rw [frobNormSq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hYn.le,
      inv_pow, ← frobNorm_sq Y, inv_mul_cancel₀ (pow_ne_zero 2 hYn.ne')]
  have hOrth' : frobInner X' Y' = 0 := by
    simp only [frobInner, X', Y', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hmul : (((frobNorm Y)⁻¹ : ℂ) * (((frobNorm X)⁻¹ : ℂ) * (Xᴴ * Y).trace)).re =
        (frobNorm X)⁻¹ * (frobNorm Y)⁻¹ * ((Xᴴ * Y).trace).re := by
      have heq : ((frobNorm Y)⁻¹ : ℂ) * (((frobNorm X)⁻¹ : ℂ) * (Xᴴ * Y).trace) =
          ((((frobNorm X)⁻¹ * (frobNorm Y)⁻¹ : ℝ) : ℂ)) * (Xᴴ * Y).trace := by
        push_cast; ring
      rw [heq, Complex.re_ofReal_mul]
    rw [hmul, show ((Xᴴ * Y).trace).re = frobInner X Y from rfl, hOrth, mul_zero]
  have hRadd : (X' + Y').rank ≤ k :=
    (rank_add_le X' Y').trans ((Nat.add_le_add (rank_smul_le _ X) (rank_smul_le _ Y)).trans hRank)
  have hRsub : (X' - Y').rank ≤ k :=
    (rank_sub_le X' Y').trans ((Nat.add_le_add (rank_smul_le _ X) (rank_smul_le _ Y)).trans hRank)
  have hadd_sq : frobNormSq (X' + Y') = 2 := by
    rw [frobNormSq_add, hX'_sq, hY'_sq, hOrth']; ring
  have hsub_sq : frobNormSq (X' - Y') = 2 := by
    rw [frobNormSq_sub, hX'_sq, hY'_sq, hOrth']; ring
  have h1 := hRIP (X' + Y') hRadd
  have h2 := hRIP (X' - Y') hRsub
  rw [hadd_sq, map_add] at h1
  rw [hsub_sq, map_sub] at h2
  have hpol : 4 * vecInner (A X') (A Y') = vecNormSq (A X' + A Y') - vecNormSq (A X' - A Y') := by
    rw [vecNormSq_add, vecNormSq_sub]; ring
  have habs' : |vecInner (A X') (A Y')| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hpol]
  have hscale : vecInner (A X') (A Y') = (frobNorm X)⁻¹ * (frobNorm Y)⁻¹ * vecInner (A X) (A Y) := by
    simp only [vecInner, cInner, X', Y', map_smul, Pi.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have heq : (frobNorm X : ℂ)⁻¹ * (starRingEnd ℂ) (A X μ) * ((frobNorm Y : ℂ)⁻¹ * A Y μ) =
        ((((frobNorm X)⁻¹ * (frobNorm Y)⁻¹ : ℝ) : ℂ)) * ((starRingEnd ℂ) (A X μ) * A Y μ) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hXn), abs_of_pos (inv_pos.mpr hYn)] at habs'
  have hmul := mul_le_mul_of_nonneg_left habs' (mul_pos hXn hYn).le
  have hlhs : frobNorm X * frobNorm Y * ((frobNorm X)⁻¹ * (frobNorm Y)⁻¹ * |vecInner (A X) (A Y)|) =
      |vecInner (A X) (A Y)| := by
    field_simp [hXn.ne', hYn.ne']
  linarith

/-! ## Section 2: General Nuclear Norm and Variational Contraction Duality -/

/-- The singular values `σᵢ(M) = √λᵢ(M† M)` of an arbitrary complex `d × d` matrix `M`. -/
public noncomputable def singularValues {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  fun i => Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

/-- **General nuclear (trace) norm** `‖M‖_* = ∑ᵢ σᵢ(M)` of an arbitrary complex `d × d` matrix
(Appendix B Eq. (B1) & Appendix C Eq. (C20)). -/
public noncomputable def nuclearNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, singularValues M i

/-- Operator-norm contraction predicate `‖W‖_op ≤ 1`: `‖W x‖₂² ≤ ‖x‖₂²` for all `x ∈ ℂ^d`. -/
public def IsContraction {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ x : Fin d → ℂ, vecNormSq (W.mulVec x) ≤ vecNormSq x

private lemma singularValues_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    0 ≤ singularValues M i :=
  Real.sqrt_nonneg _

/-- The nuclear norm is nonnegative for every matrix. -/
public theorem nuclearNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ nuclearNorm M :=
  Finset.sum_nonneg fun i _ => singularValues_nonneg M i

private lemma unitary_conjTranspose_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma unitary_mul_conjTranspose_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma hermitian_spectral_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h

private lemma cInner_mulVec_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) :
    cInner (A.mulVec x) y = cInner x (Aᴴ.mulVec y) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma trace_conjTranspose_mul_vecMulVec {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    (Wᴴ * Matrix.vecMulVec u (star v)).trace = cInner (W.mulVec v) u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, cInner, Matrix.mulVec, dotProduct, star_sum,
    star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma mul_vecMulVec_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    A * Matrix.vecMulVec u (star v) * B = Matrix.vecMulVec (A.mulVec u) (star (Bᴴ.mulVec v)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma frobNormSq_eq_sum_singularValues_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq M = ∑ i : Fin d, (singularValues M i) ^ 2 := by
  have hA_psd := Matrix.posSemidef_conjTranspose_mul_self M
  have hA := hA_psd.isHermitian
  have hspec := hermitian_spectral_eq hA
  let V : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hV_star : Vᴴ * V = 1 := unitary_conjTranspose_mul_self hA.eigenvectorUnitary
  have htr : (Mᴴ * M).trace = ∑ i : Fin d, (hA.eigenvalues i : ℂ) := by
    calc
      (Mᴴ * M).trace
          = (V * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Vᴴ).trace := by
            conv_lhs => rw [hspec]
      _ = (V * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Vᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Vᴴ * V).trace :=
            Matrix.trace_mul_comm V _
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (Vᴴ * V)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
            rw [hV_star, Matrix.mul_one]
      _ = ∑ i : Fin d, (hA.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.diag_apply]
  have hre := congrArg Complex.re htr
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  rw [← frobInner_self M, frobInner, hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Real.sq_sqrt (hA_psd.eigenvalues_nonneg i)).symm

/-- Explicit SVD decomposition of any `d × d` complex matrix `M` from `M† M`:
there exist orthonormal right singular vectors `v` (satisfying Parseval's identity) and
sub-orthonormal left singular vectors `u` (unit on `{i | σᵢ ≠ 0}` and `0` otherwise) with
`M vᵢ = σᵢ uᵢ`, `M = ∑ᵢ σᵢ uᵢ vᵢ†`, and invariance under any two-sided projector `P_U M P_V = M`. -/
private lemma svd_exists {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (u v : Fin d → Fin d → ℂ),
      (∀ i j, cInner (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ x : Fin d → ℂ, ∑ i : Fin d, ‖cInner (v i) x‖ ^ 2 = vecNormSq x) ∧
      (∀ i j, cInner (u i) (u j) = if i = j ∧ singularValues M i ≠ 0 then 1 else 0) ∧
      (∀ i, singularValues M i = 0 → u i = 0) ∧
      (∀ i, M.mulVec (v i) = (singularValues M i : ℂ) • u i) ∧
      M = ∑ i : Fin d, (singularValues M i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) ∧
      (∀ (P_U P_V : Matrix (Fin d) (Fin d) ℂ),
        P_Uᴴ = P_U → P_U * P_U = P_U → P_Vᴴ = P_V → P_V * P_V = P_V →
        P_U * M * P_V = M →
        ∀ i, singularValues M i ≠ 0 → P_U.mulVec (u i) = u i ∧ P_V.mulVec (v i) = v i) := by
  have hA_psd := Matrix.posSemidef_conjTranspose_mul_self M
  have hA := hA_psd.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let μ : Fin d → ℝ := hA.eigenvalues
  let σ : Fin d → ℝ := singularValues M
  have hV_star : Vᴴ * V = 1 := unitary_conjTranspose_mul_self hA.eigenvectorUnitary
  have hV_mul_star : V * Vᴴ = 1 := unitary_mul_conjTranspose_self hA.eigenvectorUnitary
  have hspec : Mᴴ * M = V * Matrix.diagonal (RCLike.ofReal ∘ μ) * Vᴴ := hermitian_spectral_eq hA
  let v : Fin d → Fin d → ℂ := fun i k => V k i
  have hv_orth : ∀ i j, cInner (v i) (v j) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun X => X i j) hV_star
    simpa [cInner, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hv_parseval : ∀ x : Fin d → ℂ, ∑ i : Fin d, ‖cInner (v i) x‖ ^ 2 = vecNormSq x := by
    intro x
    have hVx : Vᴴ.mulVec x = fun i => cInner (v i) x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cInner, v]
    have h1 : vecNormSq (Vᴴ.mulVec x) = vecNormSq x := by
      have hc : cInner (Vᴴ.mulVec x) (Vᴴ.mulVec x) = cInner x x := by
        rw [cInner_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hV_mul_star, Matrix.one_mulVec]
      have hre := congrArg Complex.re hc
      simpa [cInner_self_re] using hre
    simpa [vecNormSq, hVx] using h1
  have hAv : ∀ i, (Mᴴ * M).mulVec (v i) = (μ i : ℂ) • v i := by
    intro i
    have hAV : (Mᴴ * M) * V = V * Matrix.diagonal (RCLike.ofReal ∘ μ) := by
      calc
        (Mᴴ * M) * V = V * Matrix.diagonal (RCLike.ofReal ∘ μ) * (Vᴴ * V) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (RCLike.ofReal ∘ μ) := by rw [hV_star, Matrix.mul_one]
    ext k
    have hk := congrArg (fun X => X k i) hAV
    simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm] using hk
  have hMv_inner : ∀ i j, cInner (M.mulVec (v i)) (M.mulVec (v j)) =
      (μ j : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    rw [cInner_mulVec_conjTranspose, Matrix.mulVec_mulVec, hAv j]
    simp only [cInner, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ k : Fin d, star (v i k) * ((μ j : ℂ) * v j k)
          = (μ j : ℂ) * ∑ k : Fin d, star (v i k) * v j k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (μ j : ℂ) * (if i = j then 1 else 0) := by rw [← cInner, hv_orth i j]
  let u : Fin d → Fin d → ℂ := fun i => if σ i = 0 then 0 else ((σ i : ℂ)⁻¹) • M.mulVec (v i)
  have hu_zero : ∀ i, σ i = 0 → u i = 0 := fun i h => by simp [u, h]
  have hMv_eq : ∀ i, M.mulVec (v i) = (σ i : ℂ) • u i := by
    intro i
    by_cases hσ : σ i = 0
    · have hμ0 : μ i = 0 := by
        have hsq : σ i ^ 2 = μ i := Real.sq_sqrt (hA_psd.eigenvalues_nonneg i)
        rw [hσ] at hsq; linarith
      have hnorm0 : vecNormSq (M.mulVec (v i)) = 0 := by
        have h := congrArg Complex.re (hMv_inner i i)
        simpa [cInner_self_re, hμ0] using h
      have h0 : M.mulVec (v i) = 0 := (vecNormSq_eq_zero_iff _).mp hnorm0
      simp [u, hσ, h0]
    · have hσc : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      simp only [u, hσ, ↓reduceIte, smul_smul, mul_inv_cancel₀ hσc, one_smul]
  have hu_orth : ∀ i j, cInner (u i) (u j) = if i = j ∧ σ i ≠ 0 then 1 else 0 := by
    intro i j
    by_cases hi : σ i = 0
    · simp [u, hi, cInner]
    · by_cases hj : σ j = 0
      · simp only [u, hj, ↓reduceIte, cInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [hij]
      · have hσi : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
        have hstar_inv : star (σ i : ℂ)⁻¹ = (σ i : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        simp only [u, hi, hj, ↓reduceIte, cInner, Pi.smul_apply, smul_eq_mul, star_mul', hstar_inv]
        have hfac : ∑ k : Fin d,
            (σ i : ℂ)⁻¹ * star (M.mulVec (v i) k) * ((σ j : ℂ)⁻¹ * M.mulVec (v j) k) =
            (σ i : ℂ)⁻¹ * (σ j : ℂ)⁻¹ * cInner (M.mulVec (v i)) (M.mulVec (v j)) := by
          simp only [cInner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac, hMv_inner i j]
        by_cases hij : i = j
        · subst hij
          have hsq : (σ i : ℂ) * (σ i : ℂ) = (μ i : ℂ) := by
            have := Real.mul_self_sqrt (hA_psd.eigenvalues_nonneg i)
            exact_mod_cast this
          simp only [↓reduceIte, mul_one, ne_eq, hi, not_false_eq_true, and_self]
          rw [← hsq]; field_simp [hσi]
        · simp [hij]
  have hM_svd : M = ∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := by
    have hmulV : (∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i))) * V = M * V := by
      ext k j
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin d,
          ∑ x : Fin d, (σ i : ℂ) * (u i k * star (v i x)) * V x j =
            (σ i : ℂ) * u i k * cInner (v i) (v j) := by
        intro i
        simp only [cInner, v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hterm, hv_orth]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcol := congrFun (hMv_eq j) k
      simpa [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul] using hcol.symm
    calc
      M = M * (V * Vᴴ) := by rw [hV_mul_star, Matrix.mul_one]
      _ = (M * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = ((∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i))) * V) * Vᴴ := by
            rw [← hmulV]
      _ = (∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i))) * (V * Vᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := by
            rw [hV_mul_star, Matrix.mul_one]
  refine ⟨u, v, hv_orth, hv_parseval, hu_orth, hu_zero, hMv_eq, hM_svd, ?_⟩
  intro P_U P_V hPUh hPU2 hPVh hPV2 hPM i hσi
  have hPM_left : P_U * M = M := by
    calc
      P_U * M = P_U * (P_U * M * P_V) := by conv_lhs => rw [← hPM]
      _ = (P_U * P_U) * M * P_V := by simp only [Matrix.mul_assoc]
      _ = P_U * M * P_V := by rw [hPU2]
      _ = M := hPM
  have hPM_right : M * P_V = M := by
    calc
      M * P_V = (P_U * M * P_V) * P_V := by conv_lhs => rw [← hPM]
      _ = P_U * M * (P_V * P_V) := by simp only [Matrix.mul_assoc]
      _ = P_U * M * P_V := by rw [hPV2]
      _ = M := hPM
  have hPVA : P_V * (Mᴴ * M) = Mᴴ * M := by
    have hMh : P_V * Mᴴ = Mᴴ := by
      have h := congrArg Matrix.conjTranspose hPM_right
      simpa [Matrix.conjTranspose_mul, hPVh] using h
    rw [← Matrix.mul_assoc, hMh]
  have hμi_ne : (μ i : ℂ) ≠ 0 := by
    intro h0
    have hμ0 : μ i = 0 := Complex.ofReal_eq_zero.mp h0
    exact hσi (by simp [singularValues, μ, hμ0])
  have hPv : P_V.mulVec (v i) = v i := by
    have h1 : (μ i : ℂ) • P_V.mulVec (v i) = (μ i : ℂ) • v i := by
      calc
        (μ i : ℂ) • P_V.mulVec (v i) = P_V.mulVec ((μ i : ℂ) • v i) :=
          (Matrix.mulVec_smul _ _ _).symm
        _ = P_V.mulVec ((Mᴴ * M).mulVec (v i)) := by rw [← hAv i]
        _ = (P_V * (Mᴴ * M)).mulVec (v i) := Matrix.mulVec_mulVec _ _ _
        _ = (Mᴴ * M).mulVec (v i) := by rw [hPVA]
        _ = (μ i : ℂ) • v i := hAv i
    have h2 := congrArg (fun x => (μ i : ℂ)⁻¹ • x) h1
    simp only [smul_smul, inv_mul_cancel₀ hμi_ne, one_smul] at h2
    exact h2
  have hPu : P_U.mulVec (u i) = u i := by
    have hσi' : σ i ≠ 0 := hσi
    simp only [u, hσi', ↓reduceIte, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPM_left]
  exact ⟨hPu, hPv⟩

/-- **Variational Contraction Duality for Nuclear Norm**:
1. For EVERY contraction `W` (`‖W‖_op ≤ 1`), `Re Tr(W† M) ≤ ‖M‖_*`;
2. There EXISTS a contraction `W_M` attaining `Re Tr(W_M† M) = ‖M‖_*`;
3. Moreover, if `P_U, P_V` are Hermitian idempotents with `P_U M P_V = M`, then `W_M` can be
   chosen to satisfy `P_U W_M P_V = W_M`. -/
public theorem nuclearNorm_contraction_duality {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (∀ W : Matrix (Fin d) (Fin d) ℂ, IsContraction W → frobInner W M ≤ nuclearNorm M) ∧
    (∃ W : Matrix (Fin d) (Fin d) ℂ, IsContraction W ∧ frobInner W M = nuclearNorm M) ∧
    (∀ P_U P_V : Matrix (Fin d) (Fin d) ℂ,
      P_Uᴴ = P_U → P_U * P_U = P_U → P_Vᴴ = P_V → P_V * P_V = P_V →
      P_U * M * P_V = M →
      ∃ W : Matrix (Fin d) (Fin d) ℂ, IsContraction W ∧ P_U * W * P_V = W ∧
        frobInner W M = nuclearNorm M) := by
  obtain ⟨u, v, hv_orth, hv_parseval, hu_orth, hu_zero, _hMv_eq, hM_svd, hproj⟩ := svd_exists M
  let σ := singularValues M
  have htr_W : ∀ W : Matrix (Fin d) (Fin d) ℂ,
      frobInner W M = ∑ i : Fin d, σ i * (cInner (W.mulVec (v i)) (u i)).re := by
    intro W
    have hc : (Wᴴ * M).trace = ∑ i : Fin d, (σ i : ℂ) * cInner (W.mulVec (v i)) (u i) := by
      conv_lhs => rw [hM_svd]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_mul_vecMulVec]
    simp only [frobInner, hc, Complex.re_sum, Complex.re_ofReal_mul]
  have hupper : ∀ W : Matrix (Fin d) (Fin d) ℂ, IsContraction W → frobInner W M ≤ nuclearNorm M := by
    intro W hW
    rw [htr_W W, nuclearNorm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hv1 : vecNormSq (v i) = 1 := by
      have := congrArg Complex.re (hv_orth i i)
      simpa [cInner_self_re] using this
    have hu1 : vecNormSq (u i) ≤ 1 := by
      have hre := congrArg Complex.re (hu_orth i i)
      simp only [cInner_self_re, true_and] at hre
      split_ifs at hre <;> simp at hre <;> linarith
    have hWv : vecNorm (W.mulVec (v i)) ≤ 1 := by
      have hle : vecNormSq (W.mulVec (v i)) ≤ 1 := (hW (v i)).trans_eq hv1
      rw [vecNorm, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hle
    have hu_le : vecNorm (u i) ≤ 1 := by
      rw [vecNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    have hre_le : (cInner (W.mulVec (v i)) (u i)).re ≤ 1 := by
      calc
        (cInner (W.mulVec (v i)) (u i)).re
            ≤ ‖cInner (W.mulVec (v i)) (u i)‖ := Complex.re_le_norm _
        _ ≤ vecNorm (W.mulVec (v i)) * vecNorm (u i) := cInner_cauchy_schwarz _ _
        _ ≤ 1 * 1 := mul_le_mul hWv hu_le (vecNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      σ i * (cInner (W.mulVec (v i)) (u i)).re ≤ σ i * 1 :=
        mul_le_mul_of_nonneg_left hre_le (singularValues_nonneg M i)
      _ = σ i := mul_one _
  -- Construct the attaining partial isometry `W_M = ∑ᵢ uᵢ vᵢ†`.
  let W_M : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin d, Matrix.vecMulVec (u i) (star (v i))
  have hWM_mulVec : ∀ x : Fin d → ℂ, W_M.mulVec x = ∑ i : Fin d, cInner (v i) x • u i := by
    intro x
    ext k
    simp only [W_M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cInner, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hWM_contr : IsContraction W_M := by
    intro x
    rw [hWM_mulVec x]
    let c : Fin d → ℂ := fun i => cInner (v i) x
    have hnorm : cInner (∑ i : Fin d, c i • u i) (∑ j : Fin d, c j • u j) =
        ∑ i : Fin d, ((‖c i‖ ^ 2 : ℝ) : ℂ) * (if σ i ≠ 0 then 1 else 0) := by
      have h1 : cInner (∑ i : Fin d, c i • u i) (∑ j : Fin d, c j • u j) =
          ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) * cInner (u i) (u j) := by
        calc
          cInner (∑ i : Fin d, c i • u i) (∑ j : Fin d, c j • u j)
              = ∑ μ : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                  star (c i) * star (u i μ) * (c j * u j μ) := by
                simp only [cInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
                  star_mul', Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j : Fin d, ∑ μ : Fin d,
                  (star (c i) * c j) * (star (u i μ) * u j μ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => by ring
          _ = ∑ i : Fin d, ∑ j : Fin d, (star (c i) * c j) * cInner (u i) (u j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [cInner, Finset.mul_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j : Fin d, (star (c i) * c j) * cInner (u i) (u j) =
          if i = j then (star (c i) * c i) * (if σ i ≠ 0 then 1 else 0) else 0 := by
        intro j
        rw [hu_orth i j]
        by_cases hij : i = j
        · subst hij; by_cases hσ : σ i ≠ 0 <;> simp [σ, hσ]
        · simp [hij]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h => (h (Finset.mem_univ i)).elim]
      have hsq : star (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
    have hre := congrArg Complex.re hnorm
    rw [cInner_self_re] at hre
    rw [show (∑ i : Fin d, cInner (v i) x • u i) = ∑ i : Fin d, c i • u i from rfl,
      hre, ← hv_parseval x, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [mul_one, Complex.ofReal_re]
    · simp
  have hWM_attain : frobInner W_M M = nuclearNorm M := by
    rw [htr_W W_M, nuclearNorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hWMv : W_M.mulVec (v i) = u i := by
      rw [hWM_mulVec (v i)]
      simp_rw [hv_orth]
      simp [Finset.sum_ite_eq']
    rw [hWMv, hu_orth i i]
    by_cases hσ : σ i = 0
    · simp [σ, hσ]
    · simp [σ, hσ]
  refine ⟨hupper, ⟨W_M, hWM_contr, hWM_attain⟩, ?_⟩
  intro P_U P_V hPUh hPU2 hPVh hPV2 hPM
  refine ⟨W_M, hWM_contr, ?_, hWM_attain⟩
  simp only [W_M, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hσ : σ i = 0
  · rw [hu_zero i hσ, show Matrix.vecMulVec (0 : Fin d → ℂ) (star (v i)) = 0 by
      ext a b; simp [Matrix.vecMulVec]]
    simp
  · obtain ⟨hPu, hPv⟩ := hproj P_U P_V hPUh hPU2 hPVh hPV2 hPM i hσ
    rw [mul_vecMulVec_mul, hPVh, hPu, hPv]

/-- **Triangle inequality for the nuclear norm**: `‖X + Y‖_* ≤ ‖X‖_* + ‖Y‖_*`. -/
public theorem nuclearNorm_add_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    nuclearNorm (X + Y) ≤ nuclearNorm X + nuclearNorm Y := by
  obtain ⟨W, hW, hAtt⟩ := (nuclearNorm_contraction_duality (X + Y)).2.1
  have hX := (nuclearNorm_contraction_duality X).1 W hW
  have hY := (nuclearNorm_contraction_duality Y).1 W hW
  have hlin : frobInner W (X + Y) = frobInner W X + frobInner W Y := by
    simp [frobInner, Matrix.mul_add, Matrix.trace_add]
  linarith

/-- Reverse triangle inequality for the nuclear norm: `‖X‖_* - ‖Y‖_* ≤ ‖X - Y‖_*`. -/
public theorem nuclearNorm_sub_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    nuclearNorm X - nuclearNorm Y ≤ nuclearNorm (X - Y) := by
  have h := nuclearNorm_add_le (X - Y) Y
  rw [sub_add_cancel] at h
  linarith

private lemma nuclearNorm_neg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    nuclearNorm (-X) = nuclearNorm X := by
  have h : (-X)ᴴ * (-X) = Xᴴ * X := by simp
  simp only [nuclearNorm, singularValues]
  congr 1
  ext i
  congr 1
  generalize_proofs h1 h2
  have heq : (Matrix.posSemidef_conjTranspose_mul_self (-X)).isHermitian.eigenvalues =
      (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues := by
    congr 1
  exact congrFun heq i

/-- **Two-sided orthogonal pinching inequality for the nuclear norm**:
if `P_U, P_V` are Hermitian idempotents and `Q_U = 1 - P_U`, `Q_V = 1 - P_V`, then
`‖P_U M P_V‖_* + ‖Q_U M Q_V‖_* ≤ ‖M‖_*`. -/
public theorem nuclearNorm_pinching_le {d : ℕ}
    (M P_U P_V : Matrix (Fin d) (Fin d) ℂ)
    (hPUh : P_Uᴴ = P_U) (hPU2 : P_U * P_U = P_U)
    (hPVh : P_Vᴴ = P_V) (hPV2 : P_V * P_V = P_V) :
    nuclearNorm (P_U * M * P_V) + nuclearNorm ((1 - P_U) * M * (1 - P_V)) ≤ nuclearNorm M := by
  let Q_U := (1 : Matrix (Fin d) (Fin d) ℂ) - P_U
  let Q_V := (1 : Matrix (Fin d) (Fin d) ℂ) - P_V
  have hQUh : Q_Uᴴ = Q_U := by simp [Q_U, Matrix.conjTranspose_sub, hPUh]
  have hQU2 : Q_U * Q_U = Q_U := by
    simp only [Q_U, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPU2]; abel
  have hQVh : Q_Vᴴ = Q_V := by simp [Q_V, Matrix.conjTranspose_sub, hPVh]
  have hQV2 : Q_V * Q_V = Q_V := by
    simp only [Q_V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPV2]; abel
  have hPQ_U : P_U * Q_U = 0 := by simp [Q_U, Matrix.mul_sub, hPU2]
  have hPQ_V : P_V * Q_V = 0 := by simp [Q_V, Matrix.mul_sub, hPV2]
  have hPMP : P_U * (P_U * M * P_V) * P_V = P_U * M * P_V := by
    calc
      P_U * (P_U * M * P_V) * P_V = (P_U * P_U) * M * (P_V * P_V) := by simp only [Matrix.mul_assoc]
      _ = P_U * M * P_V := by rw [hPU2, hPV2]
  have hQMQ : Q_U * (Q_U * M * Q_V) * Q_V = Q_U * M * Q_V := by
    calc
      Q_U * (Q_U * M * Q_V) * Q_V = (Q_U * Q_U) * M * (Q_V * Q_V) := by simp only [Matrix.mul_assoc]
      _ = Q_U * M * Q_V := by rw [hQU2, hQV2]
  obtain ⟨W₁, hW₁_c, hW₁_p, hW₁_att⟩ :=
    (nuclearNorm_contraction_duality (P_U * M * P_V)).2.2 P_U P_V hPUh hPU2 hPVh hPV2 hPMP
  obtain ⟨W₂, hW₂_c, hW₂_p, hW₂_att⟩ :=
    (nuclearNorm_contraction_duality (Q_U * M * Q_V)).2.2 Q_U Q_V hQUh hQU2 hQVh hQV2 hQMQ
  -- `W := W₁ + W₂` is a contraction because `W₁ x ∈ ran P_U ⊥ ran Q_U ∋ W₂ x` and `W₁ x = W₁(P_V x)`, `W₂ x = W₂(Q_V x)`.
  have hW_contr : IsContraction (W₁ + W₂) := by
    intro x
    have horthU : cInner (W₁.mulVec x) (W₂.mulVec x) = 0 := by
      have h1 : W₁.mulVec x = P_U.mulVec (W₁.mulVec x) := by
        calc
          W₁.mulVec x = (P_U * W₁ * P_V).mulVec x := by rw [hW₁_p]
          _ = P_U.mulVec ((P_U * W₁ * P_V).mulVec x) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPU2]
          _ = P_U.mulVec (W₁.mulVec x) := by rw [hW₁_p]
      have h2 : W₂.mulVec x = Q_U.mulVec (W₂.mulVec x) := by
        calc
          W₂.mulVec x = (Q_U * W₂ * Q_V).mulVec x := by rw [hW₂_p]
          _ = Q_U.mulVec ((Q_U * W₂ * Q_V).mulVec x) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQU2]
          _ = Q_U.mulVec (W₂.mulVec x) := by rw [hW₂_p]
      rw [h1, h2, cInner_mulVec_conjTranspose, hPUh, Matrix.mulVec_mulVec, hPQ_U, Matrix.zero_mulVec]
      simp [cInner]
    have hW₁x : W₁.mulVec x = W₁.mulVec (P_V.mulVec x) := by
      calc
        W₁.mulVec x = (P_U * W₁ * P_V).mulVec x := by rw [hW₁_p]
        _ = (P_U * W₁ * P_V * P_V).mulVec x := by rw [Matrix.mul_assoc _ P_V P_V, hPV2]
        _ = (W₁ * P_V).mulVec x := by rw [hW₁_p]
        _ = W₁.mulVec (P_V.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
    have hW₂x : W₂.mulVec x = W₂.mulVec (Q_V.mulVec x) := by
      calc
        W₂.mulVec x = (Q_U * W₂ * Q_V).mulVec x := by rw [hW₂_p]
        _ = (Q_U * W₂ * Q_V * Q_V).mulVec x := by rw [Matrix.mul_assoc _ Q_V Q_V, hQV2]
        _ = (W₂ * Q_V).mulVec x := by rw [hW₂_p]
        _ = W₂.mulVec (Q_V.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
    have hPythV : vecNormSq (P_V.mulVec x) + vecNormSq (Q_V.mulVec x) = vecNormSq x := by
      have hsum : P_V.mulVec x + Q_V.mulVec x = x := by
        simp [Q_V, Matrix.sub_mulVec, Matrix.one_mulVec]
      have horthV : vecInner (P_V.mulVec x) (Q_V.mulVec x) = 0 := by
        have hc : cInner (P_V.mulVec x) (Q_V.mulVec x) = 0 := by
          rw [cInner_mulVec_conjTranspose, hPVh, Matrix.mulVec_mulVec, hPQ_V, Matrix.zero_mulVec]
          simp [cInner]
        simp [vecInner, hc]
      conv_rhs => rw [← hsum]
      rw [vecNormSq_add, horthV]; ring
    rw [Matrix.add_mulVec, vecNormSq_add, show vecInner (W₁.mulVec x) (W₂.mulVec x) = 0 by simp [vecInner, horthU]]
    rw [hW₁x, hW₂x]
    linarith [hW₁_c (P_V.mulVec x), hW₂_c (Q_V.mulVec x), hPythV]
  have htr₁ : frobInner W₁ (P_U * M * P_V) = frobInner W₁ M := by
    simp only [frobInner]
    congr 1
    calc
      (W₁ᴴ * (P_U * M * P_V)).trace
          = ((P_V * W₁ᴴ * P_U) * M).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ P_V]
            simp only [Matrix.mul_assoc]
      _ = ((P_U * W₁ * P_V)ᴴ * M).trace := by
            simp only [Matrix.conjTranspose_mul, hPUh, hPVh, Matrix.mul_assoc]
      _ = (W₁ᴴ * M).trace := by rw [hW₁_p]
  have htr₂ : frobInner W₂ (Q_U * M * Q_V) = frobInner W₂ M := by
    simp only [frobInner]
    congr 1
    calc
      (W₂ᴴ * (Q_U * M * Q_V)).trace
          = ((Q_V * W₂ᴴ * Q_U) * M).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Q_V]
            simp only [Matrix.mul_assoc]
      _ = ((Q_U * W₂ * Q_V)ᴴ * M).trace := by
            simp only [Matrix.conjTranspose_mul, hQUh, hQVh, Matrix.mul_assoc]
      _ = (W₂ᴴ * M).trace := by rw [hW₂_p]
  have hsum : frobInner (W₁ + W₂) M = nuclearNorm (P_U * M * P_V) + nuclearNorm (Q_U * M * Q_V) := by
    have hadd : frobInner (W₁ + W₂) M = frobInner W₁ M + frobInner W₂ M := by
      simp [frobInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    rw [hadd, ← htr₁, ← htr₂, hW₁_att, hW₂_att]
  have hle := (nuclearNorm_contraction_duality M).1 (W₁ + W₂) hW_contr
  linarith

/-- **Exact block additivity of nuclear norm**: if `P_U X P_V = X` and `Q_U Y Q_V = Y`
(`Q_U = 1 - P_U`, `Q_V = 1 - P_V`), then `‖X + Y‖_* = ‖X‖_* + ‖Y‖_*`. -/
public theorem nuclearNorm_block_add_eq {d : ℕ}
    (X Y P_U P_V : Matrix (Fin d) (Fin d) ℂ)
    (hPUh : P_Uᴴ = P_U) (hPU2 : P_U * P_U = P_U)
    (hPVh : P_Vᴴ = P_V) (hPV2 : P_V * P_V = P_V)
    (hX : P_U * X * P_V = X)
    (hY : (1 - P_U) * Y * (1 - P_V) = Y) :
    nuclearNorm (X + Y) = nuclearNorm X + nuclearNorm Y := by
  have hPQ_U : P_U * (1 - P_U) = 0 := by simp [Matrix.mul_sub, hPU2]
  have hQP_U : (1 - P_U) * P_U = 0 := by simp [Matrix.sub_mul, hPU2]
  have hPY : P_U * Y = 0 := by
    calc
      P_U * Y = P_U * ((1 - P_U) * Y * (1 - P_V)) := by conv_lhs => rw [← hY]
      _ = (P_U * (1 - P_U)) * Y * (1 - P_V) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ_U, Matrix.zero_mul, Matrix.zero_mul]
  have hQX : (1 - P_U) * X = 0 := by
    calc
      (1 - P_U) * X = (1 - P_U) * (P_U * X * P_V) := by conv_lhs => rw [← hX]
      _ = ((1 - P_U) * P_U) * X * P_V := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP_U, Matrix.zero_mul, Matrix.zero_mul]
  have hPXY : P_U * (X + Y) * P_V = X := by
    simp only [Matrix.mul_add, hPY, add_zero, hX]
  have hQXY : (1 - P_U) * (X + Y) * (1 - P_V) = Y := by
    simp only [Matrix.mul_add, hQX, zero_add, hY]
  have h1 := nuclearNorm_pinching_le (X + Y) P_U P_V hPUh hPU2 hPVh hPV2
  rw [hPXY, hQXY] at h1
  exact le_antisymm (nuclearNorm_add_le X Y) h1

/-- **Hermitian nuclear norm identity**: for any Hermitian matrix `H`, `‖H‖_* = ∑ᵢ |λᵢ(H)|`. -/
public theorem nuclearNorm_hermitian_eq_sum_abs {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    nuclearNorm H = ∑ i : Fin d, |hH.eigenvalues i| := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hH.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := unitary_mul_conjTranspose_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := hermitian_spectral_eq hH
  -- 1. `∑ |λᵢ| ≤ nuclearNorm H` via the unitary sign contraction `W = U diag(sign λ) U†`.
  let sgn : Fin d → ℝ := fun i => if 0 ≤ hH.eigenvalues i then 1 else -1
  let W : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal (RCLike.ofReal ∘ sgn) * Uᴴ
  have hW_contr : IsContraction W := by
    intro x
    have hW_unit : Wᴴ * W = 1 := by
      have hD : (Matrix.diagonal (RCLike.ofReal ∘ sgn) : Matrix (Fin d) (Fin d) ℂ)ᴴ *
          Matrix.diagonal (RCLike.ofReal ∘ sgn) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.one_apply_eq]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [sgn, h0]
        · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
      calc
        Wᴴ * W = U * (Matrix.diagonal (RCLike.ofReal ∘ sgn))ᴴ * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ sgn) * Uᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U * ((Matrix.diagonal (RCLike.ofReal ∘ sgn))ᴴ *
            Matrix.diagonal (RCLike.ofReal ∘ sgn)) * Uᴴ := by
          rw [hU_star]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hD, Matrix.mul_one, hU_mul_star]
    have hc : cInner (W.mulVec x) (W.mulVec x) = cInner x x := by
      rw [cInner_mulVec_conjTranspose, Matrix.mulVec_mulVec, hW_unit, Matrix.one_mulVec]
    have hre := congrArg Complex.re hc
    simpa [cInner_self_re] using hre.le
  have hW_val : frobInner W H = ∑ i : Fin d, |hH.eigenvalues i| := by
    have hmul : Wᴴ * H = U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
      have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ sgn) : Matrix (Fin d) (Fin d) ℂ)ᴴ *
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
          Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          by_cases h0 : 0 ≤ hH.eigenvalues i
          · simp [sgn, h0, abs_of_nonneg h0]
          · simp [sgn, h0, abs_of_neg (not_le.mp h0)]
        · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
      calc
        Wᴴ * H = U * (Matrix.diagonal (RCLike.ofReal ∘ sgn))ᴴ * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
          conv_lhs => rw [hspec]
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U * ((Matrix.diagonal (RCLike.ofReal ∘ sgn))ᴴ *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
          rw [hU_star]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by rw [hdiag]
    have htr : (Wᴴ * H).trace = ∑ i : Fin d, ((|hH.eigenvalues i| : ℝ) : ℂ) := by
      rw [hmul, Matrix.mul_assoc, Matrix.trace_mul_comm U _, Matrix.mul_assoc, hU_star, Matrix.mul_one]
      simp [Matrix.trace, Matrix.diag_apply]
    simp [frobInner, htr]
  have hge : ∑ i : Fin d, |hH.eigenvalues i| ≤ nuclearNorm H :=
    hW_val ▸ (nuclearNorm_contraction_duality H).1 W hW_contr
  -- 2. `nuclearNorm H ≤ ∑ |λᵢ|` using the attaining contraction `W_H` on `H = U diag(λ) U†`.
  obtain ⟨W_H, hWH_c, hWH_att⟩ := (nuclearNorm_contraction_duality H).2.1
  let uH : Fin d → Fin d → ℂ := fun i k => U k i
  have huH_norm : ∀ i, vecNormSq (uH i) = 1 := by
    intro i
    have h := congrArg (fun X => X i i) hU_star
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, star_mul_self_re, Complex.one_re] at hre
    exact hre
  have hWH_tr : (W_Hᴴ * H).trace =
      ∑ i : Fin d, (hH.eigenvalues i : ℂ) * cInner (W_H.mulVec (uH i)) (uH i) := by
    have hH_sum : H = ∑ i : Fin d, (hH.eigenvalues i : ℂ) • Matrix.vecMulVec (uH i) (star (uH i)) := by
      conv_lhs => rw [hspec]
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, uH]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => by ring
    conv_lhs => rw [hH_sum]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_mul_vecMulVec]
  have hle : nuclearNorm H ≤ ∑ i : Fin d, |hH.eigenvalues i| := by
    rw [← hWH_att, frobInner, hWH_tr, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_ofReal_mul]
    have hcs : |(cInner (W_H.mulVec (uH i)) (uH i)).re| ≤ 1 := by
      have h1 := (Complex.abs_re_le_norm _).trans (cInner_cauchy_schwarz (W_H.mulVec (uH i)) (uH i))
      have h2 : vecNorm (W_H.mulVec (uH i)) ≤ 1 := by
        rw [vecNorm, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((hWH_c (uH i)).trans_eq (huH_norm i))
      have h3 : vecNorm (uH i) = 1 := by rw [vecNorm, huH_norm i, Real.sqrt_one]
      linarith [mul_le_mul_of_nonneg_right h2 (vecNorm_nonneg (uH i))]
    have hprod : hH.eigenvalues i * (cInner (W_H.mulVec (uH i)) (uH i)).re ≤ |hH.eigenvalues i| := by
      calc
        hH.eigenvalues i * (cInner (W_H.mulVec (uH i)) (uH i)).re
            ≤ |hH.eigenvalues i * (cInner (W_H.mulVec (uH i)) (uH i)).re| := le_abs_self _
        _ = |hH.eigenvalues i| * |(cInner (W_H.mulVec (uH i)) (uH i)).re| := abs_mul _ _
        _ ≤ |hH.eigenvalues i| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        _ = |hH.eigenvalues i| := mul_one _
    exact hprod
  exact le_antisymm hle hge

/-- **PSD nuclear norm equals trace (Appendix A & Appendix C Eq. (C20))**:
for any positive semidefinite matrix `ρ ≥ 0`, `‖ρ‖_* = Re(Tr ρ)` and `Im(Tr ρ) = 0`. -/
public theorem nuclearNorm_posSemidef_eq_trace {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    nuclearNorm ρ = (ρ.trace).re ∧ (ρ.trace).im = 0 := by
  have hH := hρ.isHermitian
  rw [nuclearNorm_hermitian_eq_sum_abs hH]
  have htr : ρ.trace = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    have hU_star : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hH.eigenvectorUnitary
    calc
      ρ.trace = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ).trace := by
        conv_lhs => rw [hermitian_spectral_eq hH]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U)).trace := by
        rw [Matrix.trace_mul_comm U _, Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
        rw [hU_star, Matrix.mul_one]
      _ = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by simp [Matrix.trace, Matrix.diag_apply]
  refine ⟨?_, ?_⟩
  · rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re, abs_of_nonneg (hρ.eigenvalues_nonneg i)]
  · rw [htr, Complex.im_sum]
    simp

/-- Frobenius norm is bounded above by nuclear norm: `‖M‖_F ≤ ‖M‖_*`. -/
public theorem frobNorm_le_nuclearNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm M ≤ nuclearNorm M := by
  have hsq : frobNormSq M ≤ (nuclearNorm M) ^ 2 := by
    rw [frobNormSq_eq_sum_singularValues_sq, nuclearNorm, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, Finset.mul_sum]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (singularValues_nonneg M i)
      (singularValues_nonneg M j)) (Finset.mem_univ i)
  rw [frobNorm, ← Real.sqrt_sq (nuclearNorm_nonneg M)]
  exact Real.sqrt_le_sqrt hsq

private lemma card_nonzero_singularValues_le_rank {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (Finset.univ.filter fun i : Fin d => singularValues M i ≠ 0).card ≤ M.rank := by
  obtain ⟨u, v, _hv_orth, _hv_pars, hu_orth, _hu_zero, hMv_eq, _hM_svd, _hproj⟩ := svd_exists M
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => singularValues M i ≠ 0
  let f : {i : Fin d // i ∈ S} → LinearMap.range M.mulVecLin :=
    fun i => ⟨M.mulVec (v i.1), ⟨v i.1, rfl⟩⟩
  have hlin : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hvec : ∑ i ∈ s, g i • M.mulVec (v i.1) = 0 := by
      have := congrArg Subtype.val hg
      simpa [f] using this
    have hdot : cInner (u j.1) (∑ i ∈ s, g i • M.mulVec (v i.1)) = 0 := by
      rw [hvec]; simp [cInner]
    have hcalc : cInner (u j.1) (∑ i ∈ s, g i • M.mulVec (v i.1)) =
        g j * (singularValues M j.1 : ℂ) := by
      have hterm : ∀ i ∈ s, cInner (u j.1) (g i • M.mulVec (v i.1)) =
          g i * (singularValues M i.1 : ℂ) * cInner (u j.1) (u i.1) := by
        intro i _
        rw [hMv_eq i.1, smul_smul]
        simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsum_in : cInner (u j.1) (∑ i ∈ s, g i • M.mulVec (v i.1)) =
          ∑ i ∈ s, cInner (u j.1) (g i • M.mulVec (v i.1)) := by
        simp only [cInner, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum_in, Finset.sum_congr rfl hterm]
      have hite : ∀ i ∈ s, g i * (singularValues M i.1 : ℂ) * cInner (u j.1) (u i.1) =
          if j = i then g i * (singularValues M i.1 : ℂ) else 0 := by
        intro i _
        rw [hu_orth j.1 i.1]
        have hj_nz : singularValues M j.1 ≠ 0 := (Finset.mem_filter.mp j.2).2
        by_cases hji : j = i
        · subst hji; simp [hj_nz]
        · have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp [hji, hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h => (h hj).elim]
    rw [hcalc] at hdot
    have hj_nz : (singularValues M j.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp j.2).2
    exact (mul_eq_zero.mp hdot).resolve_right hj_nz
  have hcard : Fintype.card {i : Fin d // i ∈ S} ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  exact hcard

/-- **Rank Cauchy–Schwarz bound for nuclear norm**:
`‖M‖_* ≤ √(rank M) · ‖M‖_F` for every complex `d × d` matrix `M`. -/
public theorem nuclearNorm_le_sqrt_rank_mul_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    nuclearNorm M ≤ Real.sqrt (M.rank : ℝ) * frobNorm M := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => singularValues M i ≠ 0
  have hsum_eq : nuclearNorm M = ∑ i ∈ S, singularValues M i := by
    rw [nuclearNorm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d => singularValues M i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬singularValues M i ≠ 0),
        singularValues M i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simpa using (Finset.mem_filter.mp hi).2
    rw [h0, add_zero]
  have hcs : (∑ i ∈ S, (1 : ℝ) * singularValues M i) ^ 2 ≤
      (∑ i ∈ S, (1 : ℝ) ^ 2) * (∑ i ∈ S, singularValues M i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (singularValues M)
  have hS_sq : ∑ i ∈ S, singularValues M i ^ 2 ≤ frobNormSq M := by
    rw [frobNormSq_eq_sum_singularValues_sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have hcard_le : (S.card : ℝ) ≤ (M.rank : ℝ) := by
    exact_mod_cast card_nonzero_singularValues_le_rank M
  have hsq_bound : (nuclearNorm M) ^ 2 ≤ (M.rank : ℝ) * frobNormSq M := by
    rw [hsum_eq]
    have h1 : (∑ i ∈ S, singularValues M i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, singularValues M i ^ 2 := by
      simpa using hcs
    calc
      (∑ i ∈ S, singularValues M i) ^ 2
          ≤ (S.card : ℝ) * ∑ i ∈ S, singularValues M i ^ 2 := h1
      _ ≤ (M.rank : ℝ) * frobNormSq M :=
          mul_le_mul hcard_le hS_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [← Real.sqrt_sq (nuclearNorm_nonneg M), frobNorm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_bound

/-! ## Section 3: SVD Tail and Appendix B Lemma 3 (Candès–Plan Exact Constants `C₀, C₁`) -/

/-- Exact Candès–Plan noise-amplification constant `C₀(δ) = 4 √(1 + δ) / (1 - (1 + √2) δ)`
(1502.00536v1, Appendix B Lemma 3, Eq. (B2)). -/
public noncomputable def c0Const (δ : ℝ) : ℝ :=
  4 * Real.sqrt (1 + δ) / (1 - (1 + Real.sqrt 2) * δ)

/-- Exact Candès–Plan tail-amplification constant `C₁(δ) = (1 - (1 - √2) δ) / (1 - (1 + √2) δ)`
(1502.00536v1, Appendix B Lemma 3, Eq. (B2)). -/
public noncomputable def c1Const (δ : ℝ) : ℝ :=
  (1 - (1 - Real.sqrt 2) * δ) / (1 - (1 + Real.sqrt 2) * δ)

/-- Decreasing sort permutation of the singular values of `M`:
`σ(svdSortPerm M 0) ≥ σ(svdSortPerm M 1) ≥ ... ≥ σ(svdSortPerm M (d - 1))`. -/
public noncomputable def svdSortPerm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun i : Fin d => OrderDual.toDual (singularValues M i))

private lemma svdSortPerm_antitone {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ∀ {a b : Fin d}, a ≤ b → singularValues M (svdSortPerm M b) ≤ singularValues M (svdSortPerm M a) := by
  intro a b hab
  have h := Tuple.monotone_sort (fun i : Fin d => OrderDual.toDual (singularValues M i)) hab
  exact OrderDual.ofDual_le_ofDual.mpr h

/-- **SVD tail nuclear norm `‖M_c‖_*`** (1502.00536v1, Appendix B, p. 6): the sum of the
`d - r` smallest singular values of `M`. -/
public noncomputable def svdTailNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : ℝ :=
  ∑ j : Fin d, if r ≤ j.val then singularValues M (svdSortPerm M j) else 0

/-- The SVD tail nuclear norm is nonnegative. -/
public theorem svdTailNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    0 ≤ svdTailNorm M r := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact singularValues_nonneg M _
  · exact le_rfl

/-- For any matrix `M` with `rank(M) ≤ r`, its `r`-tail nuclear norm vanishes: `‖M_c‖_* = 0`
(Appendix B, Eq. (B3)). -/
public theorem svdTailNorm_eq_zero_of_rank_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    {r : ℕ} (hr : M.rank ≤ r) :
    svdTailNorm M r = 0 := by
  unfold svdTailNorm
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · by_contra hne
    have hpos : 0 < singularValues M (svdSortPerm M j) :=
      lt_of_le_of_ne (singularValues_nonneg M _) (Ne.symm hne)
    let prefixSet : Finset (Fin d) := Finset.univ.filter fun k : Fin d => k.val ≤ j.val
    let imgSet : Finset (Fin d) := prefixSet.image (svdSortPerm M)
    have hsub : imgSet ⊆ Finset.univ.filter (fun i : Fin d => singularValues M i ≠ 0) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      have hkj : k ≤ j := (Finset.mem_filter.mp hk).2
      have hge : singularValues M (svdSortPerm M j) ≤ singularValues M (svdSortPerm M k) :=
        svdSortPerm_antitone M hkj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_lt_of_le hpos hge).ne'⟩
    have hcard_img : imgSet.card = prefixSet.card :=
      Finset.card_image_of_injective prefixSet (svdSortPerm M).injective
    have hcard_pre : j.val + 1 ≤ prefixSet.card := by
      let f : Fin (j.val + 1) → Fin d := fun k => ⟨k.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab; exact Fin.ext (by simpa [f] using congrArg Fin.val hab)
      have hf_mem : Finset.univ.image f ⊆ prefixSet := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]; omega⟩
      calc
        j.val + 1 = (Finset.univ : Finset (Fin (j.val + 1))).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ prefixSet.card := Finset.card_le_card hf_mem
    have hcard_le := Finset.card_le_card hsub
    have hrank_ge := card_nonzero_singularValues_le_rank M
    omega
  · rfl

/-- Core block-decomposition lemma for the Candès–Plan proof (Appendix B Lemma 3):
any matrix `H_c` supported on `Q_U · Q_V` decomposes as `H_c = ∑_{j=0}^{L-1} H_j` of
pairwise orthogonal matrices of rank `≤ 2r` such that
`∑_{j ≥ 1} ‖H_j‖_F ≤ (1 / √(2r)) ‖H_c‖_*`. -/
private lemma block_decomp_tail_bound {d : ℕ}
    (H_c Q_U Q_V : Matrix (Fin d) (Fin d) ℂ)
    (hQUh : Q_Uᴴ = Q_U) (hQU2 : Q_U * Q_U = Q_U)
    (hQVh : Q_Vᴴ = Q_V) (hQV2 : Q_V * Q_V = Q_V)
    (hQ : Q_U * H_c * Q_V = H_c)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (L : ℕ) (H : Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ),
      H_c = ∑ j : Fin (L + 1), H j ∧
      (∀ j, (H j).rank ≤ 2 * r) ∧
      (∀ j, Q_U * H j * Q_V = H j) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → frobInner (H j₁) (H j₂) = 0) ∧
      ∑ j : Fin L, frobNorm (H j.succ) ≤ (1 / Real.sqrt (2 * (r : ℝ))) * nuclearNorm H_c := by
  obtain ⟨u, v, hv_orth, _hv_pars, hu_orth, hu_zero, _hMv_eq, hHc_svd, hproj⟩ := svd_exists H_c
  let σ := singularValues H_c
  let e := svdSortPerm H_c
  let q : ℕ := 2 * r
  have hq_pos : 0 < q := by omega
  let L : ℕ := d / q
  -- Partition `Fin d` into blocks `B j = {k : Fin d | k.val / q = j.val}` mapped via `e`.
  let blk : Fin (L + 1) → Finset (Fin d) :=
    fun j => Finset.univ.filter fun k : Fin d => k.val / q = j.val
  let H : Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ :=
    fun j => ∑ k ∈ blk j, (σ (e k) : ℂ) • Matrix.vecMulVec (u (e k)) (star (v (e k)))
  have hpart : ∀ k : Fin d, ∃! j : Fin (L + 1), k ∈ blk j := by
    intro k
    refine ⟨⟨k.val / q, Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le)⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro j hj
      exact Fin.ext ((Finset.mem_filter.mp hj).2).symm
  -- 1. `H_c = ∑ j, H j`.
  have hsum_H : H_c = ∑ j : Fin (L + 1), H j := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (L + 1))) blk := by
      intro j₁ _ j₂ _ hne
      show Disjoint (blk j₁) (blk j₂)
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      exact hne (Fin.ext (h1.symm.trans h2))
    have hbiU : Finset.univ.biUnion blk = (Finset.univ : Finset (Fin d)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨j, hj, _⟩ := hpart k
      exact ⟨j, hj⟩
    calc
      H_c = ∑ i : Fin d, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := hHc_svd
      _ = ∑ k : Fin d, (σ (e k) : ℂ) • Matrix.vecMulVec (u (e k)) (star (v (e k))) := by
            exact (Equiv.sum_comp e fun i => (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i))).symm
      _ = ∑ k ∈ Finset.univ.biUnion blk,
            (σ (e k) : ℂ) • Matrix.vecMulVec (u (e k)) (star (v (e k))) := by rw [hbiU]
      _ = ∑ j : Fin (L + 1), H j := Finset.sum_biUnion hdisj
  -- 2. Block cardinality `≤ q = 2r`, hence `rank (H j) ≤ 2r`.
  have hblk_card : ∀ j : Fin (L + 1), (blk j).card ≤ q := by
    intro j
    let g : Fin d → Fin q := fun k => ⟨k.val % q, Nat.mod_lt _ hq_pos⟩
    have hg_inj : Set.InjOn g (blk j : Set (Fin d)) := by
      intro a ha b hb hab
      have ha_eq : a.val / q = j.val := (Finset.mem_filter.mp ha).2
      have hb_eq : b.val / q = j.val := (Finset.mem_filter.mp hb).2
      have hmod : a.val % q = b.val % q := by simpa [g] using congrArg Fin.val hab
      exact Fin.ext (by
        have ha' := (Nat.div_add_mod a.val q).symm
        have hb' := (Nat.div_add_mod b.val q).symm
        rw [ha_eq] at ha'
        rw [hb_eq] at hb'
        omega)
    calc
      (blk j).card = ((blk j).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
      _ = q := by simp
  have hrank_H : ∀ j : Fin (L + 1), (H j).rank ≤ 2 * r := by
    intro j
    calc
      (H j).rank ≤ ∑ k ∈ blk j, ((σ (e k) : ℂ) • Matrix.vecMulVec (u (e k)) (star (v (e k)))).rank :=
        rank_sum_le _ _
      _ ≤ ∑ _k ∈ blk j, 1 := Finset.sum_le_sum fun k _ =>
            (rank_smul_le _ _).trans (rank_vecMulVec_le_one _ _)
      _ = (blk j).card := by simp
      _ ≤ 2 * r := hblk_card j
  -- 3. `Q_U * H j * Q_V = H j`.
  have hQ_H : ∀ j : Fin (L + 1), Q_U * H j * Q_V = H j := by
    intro j
    simp only [H, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hσ : σ (e k) = 0
    · simp [hσ]
    · obtain ⟨hQu, hQv⟩ := hproj Q_U Q_V hQUh hQU2 hQVh hQV2 hQ (e k) hσ
      rw [mul_vecMulVec_mul, hQVh, hQu, hQv]
  -- 4. Termwise orthogonality of rank-1 SVD pieces.
  have hterm_inner : ∀ (a b : Fin d),
      ((Matrix.vecMulVec (u a) (star (v a)))ᴴ * Matrix.vecMulVec (u b) (star (v b))).trace =
        cInner (u a) (u b) * cInner (v b) (v a) := by
    intro a b
    have hmul : (Matrix.vecMulVec (u a) (star (v a)))ᴴ * Matrix.vecMulVec (u b) (star (v b)) =
        cInner (u a) (u b) • Matrix.vecMulVec (v a) (star (v b)) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star, Matrix.smul_apply, smul_eq_mul, cInner,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, cInner]
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have horth_H : ∀ j₁ j₂ : Fin (L + 1), j₁ ≠ j₂ → frobInner (H j₁) (H j₂) = 0 := by
    intro j₁ j₂ hne
    have htr0 : ((H j₁)ᴴ * H j₂).trace = 0 := by
      simp only [H, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
      rw [hterm_inner, hv_orth (e k₂) (e k₁)]
      have hne_k : k₂ ≠ k₁ := by
        intro heq; subst heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact hne (Fin.ext (h1.symm.trans h2))
      have hne_e : e k₂ ≠ e k₁ := fun h => hne_k (e.injective h)
      simp [hne_e]
    simp [frobInner, htr0]
  -- 5. Exact squared Frobenius norm of each block `H j`: `frobNormSq (H j) = ∑_{k ∈ blk j} σ(e k)²`.
  have hnorm_H : ∀ j : Fin (L + 1), frobNormSq (H j) = ∑ k ∈ blk j, (σ (e k)) ^ 2 := by
    intro j
    rw [← frobInner_self (H j), frobInner]
    have htr : ((H j)ᴴ * H j).trace = ∑ k ∈ blk j, ((σ (e k) ^ 2 : ℝ) : ℂ) := by
      simp only [H, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
      rw [Finset.mul_sum]
      have hsimp : ∀ k₁ ∈ blk j,
          (σ (e k₂) : ℂ) * ((σ (e k₁) : ℂ) *
            ((Matrix.vecMulVec (u (e k₁)) (star (v (e k₁))))ᴴ *
              Matrix.vecMulVec (u (e k₂)) (star (v (e k₂)))).trace) =
          if k₂ = k₁ then ((σ (e k₂) ^ 2 : ℝ) : ℂ) else 0 := by
        intro k₁ _
        rw [hterm_inner, hu_orth, hv_orth]
        by_cases h21 : k₂ = k₁
        · subst h21
          by_cases hσ : σ (e k₂) = 0
          · simp [σ, hσ]
          · simp [σ, hσ, sq]
        · have hne_e : e k₁ ≠ e k₂ := fun h => h21 (e.injective h).symm
          have hne_e' : e k₂ ≠ e k₁ := hne_e.symm
          simp [h21, hne_e, hne_e']
      rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h => (h hk₂).elim]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [Complex.ofReal_re]
  -- 6. Candès–Plan block tail inequality: for every `j : Fin L`,
  --    `frobNorm (H j.succ) ≤ (1 / √(2r)) * ∑_{k ∈ blk j.castSucc} σ(e k)`.
  have hstep : ∀ j : Fin L,
      frobNorm (H j.succ) ≤ (1 / Real.sqrt (2 * (r : ℝ))) * ∑ k ∈ blk j.castSucc, σ (e k) := by
    intro j
    by_cases hempty : (blk j.succ).Nonempty
    · -- Since `blk j.succ` is nonempty, `d > (j+1) * q`, so `blk j.castSucc` has exact size `q`!
      obtain ⟨k₀, hk₀⟩ := hempty
      have hk₀_div : k₀.val / q = j.val + 1 := (Finset.mem_filter.mp hk₀).2
      have hbound_d : (j.val + 1) * q ≤ d := by
        have h1 : (j.val + 1) * q ≤ k₀.val := by
          have := Nat.div_mul_le_self k₀.val q
          rw [hk₀_div] at this; exact this
        omega
      have hprev_card : (blk j.castSucc).card = q := by
        let f : Fin q → Fin d := fun t => ⟨j.val * q + t.val, by nlinarith [t.isLt]⟩
        have hf_inj : Function.Injective f := by
          intro a b hab
          have := congrArg Fin.val hab
          simp only [f] at this
          exact Fin.ext (by omega)
        have hf_eq : blk j.castSucc = Finset.univ.image f := by
          ext k
          simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.val_castSucc]
          constructor
          · intro hk
            refine ⟨⟨k.val % q, Nat.mod_lt _ hq_pos⟩, ?_⟩
            apply Fin.ext
            simp only [f]
            have hdm := Nat.div_add_mod k.val q
            rw [hk, mul_comm q j.val] at hdm
            omega
          · rintro ⟨t, rfl⟩
            simp only [f]
            rw [show j.val * q + t.val = t.val + q * j.val by ring, Nat.add_mul_div_left _ _ hq_pos,
              Nat.div_eq_of_lt t.isLt, zero_add]
        rw [hf_eq, Finset.card_image_of_injective _ hf_inj]
        simp
      -- Every `k ∈ blk j.succ` satisfies `σ(e k) ≤ (1 / q) * ∑_{l ∈ blk j.castSucc} σ(e l)`.
      have hmax_le : ∀ k ∈ blk j.succ,
          σ (e k) ≤ (1 / (q : ℝ)) * ∑ l ∈ blk j.castSucc, σ (e l) := by
        intro k hk
        have hk_div : k.val / q = j.val + 1 := (Finset.mem_filter.mp hk).2
        have hle_each : ∀ l ∈ blk j.castSucc, σ (e k) ≤ σ (e l) := by
          intro l hl
          have hl_div : l.val / q = j.val := (Finset.mem_filter.mp hl).2
          have hlk : l ≤ k := by
            change l.val ≤ k.val
            have h1 : l.val < (j.val + 1) * q := by
              have hdm := Nat.div_add_mod l.val q
              have hm := Nat.mod_lt l.val hq_pos
              rw [hl_div] at hdm; nlinarith
            have h2 : (j.val + 1) * q ≤ k.val := by
              have := Nat.div_mul_le_self k.val q
              rw [hk_div] at this; exact this
            omega
          exact svdSortPerm_antitone H_c hlk
        have hsum_ge : (q : ℝ) * σ (e k) ≤ ∑ l ∈ blk j.castSucc, σ (e l) := by
          calc
            (q : ℝ) * σ (e k) = ((blk j.castSucc).card : ℝ) * σ (e k) := by rw [hprev_card]
            _ = ∑ _l ∈ blk j.castSucc, σ (e k) := by simp
            _ ≤ ∑ l ∈ blk j.castSucc, σ (e l) := Finset.sum_le_sum hle_each
        have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_rpos]
        linarith
      -- Now `frobNormSq (H j.succ) ≤ q * ((1/q) * S_prev)² = (1/q) * S_prev²`.
      let S_prev : ℝ := ∑ l ∈ blk j.castSucc, σ (e l)
      have hS_nonneg : 0 ≤ S_prev := Finset.sum_nonneg fun l _ => singularValues_nonneg H_c (e l)
      have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hsq_le : frobNormSq (H j.succ) ≤ (1 / (q : ℝ)) * S_prev ^ 2 := by
        rw [hnorm_H j.succ]
        calc
          ∑ k ∈ blk j.succ, (σ (e k)) ^ 2
              ≤ ∑ _k ∈ blk j.succ, ((1 / (q : ℝ)) * S_prev) ^ 2 :=
                Finset.sum_le_sum fun k hk =>
                  pow_le_pow_left₀ (singularValues_nonneg H_c _) (hmax_le k hk) 2
          _ = ((blk j.succ).card : ℝ) * ((1 / (q : ℝ)) * S_prev) ^ 2 := by simp
          _ ≤ (q : ℝ) * ((1 / (q : ℝ)) * S_prev) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hblk_card j.succ) (sq_nonneg _)
          _ = (1 / (q : ℝ)) * S_prev ^ 2 := by field_simp [hq_rpos.ne']
      have h2r_eq : (q : ℝ) = 2 * (r : ℝ) := by simp [q]
      rw [frobNorm, ← h2r_eq]
      calc
        Real.sqrt (frobNormSq (H j.succ))
            ≤ Real.sqrt ((1 / (q : ℝ)) * S_prev ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (1 / (q : ℝ)) * Real.sqrt (S_prev ^ 2) :=
              Real.sqrt_mul (by positivity) _
        _ = (1 / Real.sqrt (q : ℝ)) * S_prev := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hS_nonneg]
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : H j.succ = 0 := by simp [H, hempty]
      rw [h0, show frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 by simp [frobNorm, frobNormSq]]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => singularValues_nonneg H_c _)
  -- 7. Sum `hstep` over `j : Fin L`.
  have hsum_bound : ∑ j : Fin L, frobNorm (H j.succ) ≤
      (1 / Real.sqrt (2 * (r : ℝ))) * nuclearNorm H_c := by
    calc
      ∑ j : Fin L, frobNorm (H j.succ)
          ≤ ∑ j : Fin L, (1 / Real.sqrt (2 * (r : ℝ))) * ∑ k ∈ blk j.castSucc, σ (e k) :=
            Finset.sum_le_sum fun j _ => hstep j
      _ = (1 / Real.sqrt (2 * (r : ℝ))) * ∑ j : Fin L, ∑ k ∈ blk j.castSucc, σ (e k) := by
            rw [Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (2 * (r : ℝ))) * ∑ j : Fin (L + 1), ∑ k ∈ blk j, σ (e k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Fin.sum_univ_castSucc]
            have hlast : 0 ≤ ∑ k ∈ blk (Fin.last L), σ (e k) :=
              Finset.sum_nonneg fun k _ => singularValues_nonneg H_c _
            linarith
      _ = (1 / Real.sqrt (2 * (r : ℝ))) * nuclearNorm H_c := by
            congr 1
            have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (L + 1))) blk := by
              intro j₁ _ j₂ _ hne
              show Disjoint (blk j₁) (blk j₂)
              rw [Finset.disjoint_left]
              intro k hk₁ hk₂
              exact hne (Fin.ext ((Finset.mem_filter.mp hk₁).2.symm.trans
                (Finset.mem_filter.mp hk₂).2))
            have hbiU : Finset.univ.biUnion blk = (Finset.univ : Finset (Fin d)) := by
              ext k
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
              obtain ⟨j, hj, _⟩ := hpart k
              exact ⟨j, hj⟩
            rw [← Finset.sum_biUnion hdisj, hbiU]
            exact Equiv.sum_comp e σ
  exact ⟨L, H, hsum_H, hrank_H, hQ_H, horth_H, hsum_bound⟩

/-- **Appendix B Lemma 3 (Candès–Plan 2011 Nuclear-Norm Stability, Eq. (B2))**:
suppose `r ≥ 1`, `0 ≤ δ`, `(1 + √2) δ < 1` (i.e. `δ < √2 - 1`), and `A` satisfies rank-`4r` RIP
with constant `δ`. For ANY matrices `M₀, M_hat` and record `f` with `‖M_hat‖_* ≤ ‖M₀‖_*`,
`‖A M₀ - f‖₂ ≤ ε`, and `‖A M_hat - f‖₂ ≤ ε` (`ε ≥ 0`), the estimation error obeys Eq. (B2)
with the exact constants `c0Const δ` and `c1Const δ`:
`‖M_hat - M₀‖_F ≤ C₀ ε + C₁ √(2 / r) ‖(M₀)_c‖_*`. -/
public theorem lemma3_nuclear_norm_stability {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {r : ℕ} (hr : 1 ≤ r) {δ ε : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1) (hε : 0 ≤ ε)
    (hRIP : RankRIP A (4 * r) δ)
    (M₀ M_hat : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → ℂ)
    (hNuc : nuclearNorm M_hat ≤ nuclearNorm M₀)
    (hM₀ : vecNorm (A M₀ - f) ≤ ε)
    (hM_hat : vecNorm (A M_hat - f) ≤ ε) :
    frobNorm (M_hat - M₀) ≤
      c0Const δ * ε + c1Const δ * Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r := by
  let H : Matrix (Fin d) (Fin d) ℂ := M_hat - M₀
  -- 1. Measurement error bound: `η = ‖A H‖₂ ≤ 2 ε`.
  have hAH : vecNorm (A H) ≤ 2 * ε := by
    have hsplit : A H = (A M_hat - f) - (A M₀ - f) := by
      simp only [H, map_sub]; abel
    rw [hsplit]
    exact (vecNorm_sub_le _ _).trans (by linarith)
  -- 2. Construct top-`r` SVD projectors `P_U, P_V` of `M₀` and decompose `M₀ = M_r + M_c`, `H = H₀ + H_c`.
  obtain ⟨u, v, hv_orth, _hv_pars, hu_orth, _hu_zero, _hMv_eq, hM₀_svd, _hproj⟩ := svd_exists M₀
  let σ := singularValues M₀
  let e := svdSortPerm M₀
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => (e.symm i).val < r ∧ σ i ≠ 0
  have hS_card : S.card ≤ r := by
    let g : Fin d → Fin d := e.symm
    have hsub : S.image g ⊆ Finset.univ.filter (fun j : Fin d => j.val < r) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hcard_lt : (Finset.univ.filter fun j : Fin d => j.val < r).card ≤ r := by
      let h_inj : Fin d → ℕ := Fin.val
      have h1 : (Finset.univ.filter fun j : Fin d => j.val < r).image h_inj ⊆ Finset.range r := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      calc
        (Finset.univ.filter fun j : Fin d => j.val < r).card
            = ((Finset.univ.filter fun j : Fin d => j.val < r).image h_inj).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range r).card := Finset.card_le_card h1
        _ = r := Finset.card_range r
    calc
      S.card = (S.image g).card := (Finset.card_image_of_injective _ e.symm.injective).symm
      _ ≤ (Finset.univ.filter fun j : Fin d => j.val < r).card := Finset.card_le_card hsub
      _ ≤ r := hcard_lt
  let P_U : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ S, Matrix.vecMulVec (u i) (star (u i))
  let P_V : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ S, Matrix.vecMulVec (v i) (star (v i))
  let Q_U : Matrix (Fin d) (Fin d) ℂ := 1 - P_U
  let Q_V : Matrix (Fin d) (Fin d) ℂ := 1 - P_V
  have hPUh : P_Uᴴ = P_U := by
    ext a b
    simp [P_U, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      star_sum, star_mul', mul_comm]
  have hPVh : P_Vᴴ = P_V := by
    ext a b
    simp [P_V, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      star_sum, star_mul', mul_comm]
  have hPU2 : P_U * P_U = P_U := by
    ext a b
    simp only [P_U, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_nz : σ j ≠ 0 := (Finset.mem_filter.mp hj).2.2
    have hterm : ∀ i ∈ S,
        (Matrix.vecMulVec (u i) (star (u i)) * Matrix.vecMulVec (u j) (star (u j))) a b =
        if j = i then Matrix.vecMulVec (u j) (star (u j)) a b else 0 := by
      intro i _
      have hmul : (Matrix.vecMulVec (u i) (star (u i)) * Matrix.vecMulVec (u j) (star (u j))) a b =
          u i a * cInner (u i) (u j) * star (u j b) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, cInner,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul, hu_orth i j]
      by_cases hji : j = i
      · subst hji; simp [σ, hj_nz, Matrix.vecMulVec_apply]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h => (h hj).elim]
  have hPV2 : P_V * P_V = P_V := by
    ext a b
    simp only [P_V, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hterm : ∀ i ∈ S,
        (Matrix.vecMulVec (v i) (star (v i)) * Matrix.vecMulVec (v j) (star (v j))) a b =
        if j = i then Matrix.vecMulVec (v j) (star (v j)) a b else 0 := by
      intro i _
      have hmul : (Matrix.vecMulVec (v i) (star (v i)) * Matrix.vecMulVec (v j) (star (v j))) a b =
          v i a * cInner (v i) (v j) * star (v j b) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, cInner,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul, hv_orth i j]
      by_cases hji : j = i
      · subst hji; simp [Matrix.vecMulVec_apply]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h => (h hj).elim]
  have hQUh : Q_Uᴴ = Q_U := by simp [Q_U, Matrix.conjTranspose_sub, hPUh]
  have hQU2 : Q_U * Q_U = Q_U := by
    simp only [Q_U, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPU2]; abel
  have hQVh : Q_Vᴴ = Q_V := by simp [Q_V, Matrix.conjTranspose_sub, hPVh]
  have hQV2 : Q_V * Q_V = Q_V := by
    simp only [Q_V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPV2]; abel
  have hPU_rank : P_U.rank ≤ r := by
    calc
      P_U.rank ≤ ∑ i ∈ S, (Matrix.vecMulVec (u i) (star (u i))).rank := rank_sum_le _ _
      _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => rank_vecMulVec_le_one _ _
      _ = S.card := by simp
      _ ≤ r := hS_card
  have hPV_rank : P_V.rank ≤ r := by
    calc
      P_V.rank ≤ ∑ i ∈ S, (Matrix.vecMulVec (v i) (star (v i))).rank := rank_sum_le _ _
      _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => rank_vecMulVec_le_one _ _
      _ = S.card := by simp
      _ ≤ r := hS_card
  -- Action of `P_U, P_V` on `u i, v i`.
  have hPU_u : ∀ i : Fin d, P_U.mulVec (u i) = if i ∈ S then u i else 0 := by
    intro i
    ext a
    simp only [P_U, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ S, ∑ x : Fin d, u j a * star (u j x) * u i x =
        if j = i then u i a else 0 := by
      intro j hj
      have hj_nz : σ j ≠ 0 := (Finset.mem_filter.mp hj).2.2
      have h1 : ∑ x : Fin d, u j a * star (u j x) * u i x = u j a * cInner (u j) (u i) := by
        simp only [cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, hu_orth j i]
      by_cases hji : j = i
      · subst hji; simp [σ, hj_nz]
      · simp [hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> simp
  have hPV_v : ∀ i : Fin d, P_V.mulVec (v i) = if i ∈ S then v i else 0 := by
    intro i
    ext a
    simp only [P_V, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ S, ∑ x : Fin d, v j a * star (v j x) * v i x =
        if j = i then v i a else 0 := by
      intro j _
      have h1 : ∑ x : Fin d, v j a * star (v j x) * v i x = v j a * cInner (v j) (v i) := by
        simp only [cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, hv_orth j i]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> simp
  -- `M_r = P_U M₀ P_V` and `M_c = M₀ - M_r = Q_U M₀ Q_V` with `‖M_c‖_* = svdTailNorm M₀ r`.
  let M_r : Matrix (Fin d) (Fin d) ℂ := P_U * M₀ * P_V
  let M_c : Matrix (Fin d) (Fin d) ℂ := M₀ - M_r
  have hMr_eq : M_r = ∑ i ∈ S, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := by
    simp only [M_r]
    conv_lhs => rw [hM₀_svd]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hterm : ∀ i : Fin d,
        (σ i : ℂ) • (P_U * Matrix.vecMulVec (u i) (star (v i)) * P_V) =
        if i ∈ S then (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) else 0 := by
      intro i
      rw [mul_vecMulVec_mul, hPVh, hPU_u i, hPV_v i]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        ext a b; simp [Matrix.vecMulVec]
    refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hMc_eq : M_c = ∑ i ∈ Sᶜ, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := by
    have hsplit : M₀ = (∑ i ∈ S, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i))) +
        ∑ i ∈ Sᶜ, (σ i : ℂ) • Matrix.vecMulVec (u i) (star (v i)) := by
      rw [Finset.sum_add_sum_compl S]
      exact hM₀_svd
    simp only [M_c, hMr_eq]
    rw [hsplit, add_sub_cancel_left]
  have hMc_Q : Q_U * M_c * Q_V = M_c := by
    rw [hMc_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_not : i ∉ S := Finset.mem_compl.mp hi
    have hQu : Q_U.mulVec (u i) = u i := by
      simp [Q_U, Matrix.sub_mulVec, Matrix.one_mulVec, hPU_u i, hi_not]
    have hQv : Q_V.mulVec (v i) = v i := by
      simp [Q_V, Matrix.sub_mulVec, Matrix.one_mulVec, hPV_v i, hi_not]
    rw [mul_vecMulVec_mul, hQVh, hQu, hQv]
  have hMr_P : P_U * M_r * P_V = M_r := by
    calc
      P_U * M_r * P_V = (P_U * P_U) * M₀ * (P_V * P_V) := by simp only [M_r, Matrix.mul_assoc]
      _ = M_r := by rw [hPU2, hPV2]
  have hM₀_nuc_split : nuclearNorm M₀ = nuclearNorm M_r + nuclearNorm M_c := by
    have hadd : M₀ = M_r + M_c := by simp [M_c]
    conv_lhs => rw [hadd]
    exact nuclearNorm_block_add_eq M_r M_c P_U P_V hPUh hPU2 hPVh hPV2 hMr_P hMc_Q
  -- `nuclearNorm M_c = svdTailNorm M₀ r`!
  have hMc_tail : nuclearNorm M_c = svdTailNorm M₀ r := by
    -- Compute `nuclearNorm M_c` via `nuclearNorm_contraction_duality` on `M_c = ∑_{i ∈ Sᶜ} σᵢ uᵢ vᵢ†`.
    have hW_tr : ∀ W : Matrix (Fin d) (Fin d) ℂ,
        frobInner W M_c = ∑ i ∈ Sᶜ, σ i * (cInner (W.mulVec (v i)) (u i)).re := by
      intro W
      have hc : (Wᴴ * M_c).trace = ∑ i ∈ Sᶜ, (σ i : ℂ) * cInner (W.mulVec (v i)) (u i) := by
        rw [hMc_eq, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_mul_vecMulVec]
      simp only [frobInner, hc, Complex.re_sum, Complex.re_ofReal_mul]
    have hsum_Sc : ∑ i ∈ Sᶜ, σ i = svdTailNorm M₀ r := by
      unfold svdTailNorm
      have hbij : ∑ i ∈ Sᶜ, σ i = ∑ i : Fin d, if i ∉ S then σ i else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext i; simp
      rw [hbij, ← Equiv.sum_comp e fun i => if i ∉ S then σ i else 0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      by_cases hlt : j.val < r
      · have hge : ¬(r ≤ j.val) := by omega
        by_cases hσ : σ (e j) = 0
        · simp [hlt, hge, hσ]
        · simp [hlt, hge, hσ]
      · have hge : r ≤ j.val := by omega
        simp [hlt, hge, σ, e]
    -- Upper bound `nuclearNorm M_c ≤ ∑_{i ∈ Sᶜ} σ i` using attaining contraction `W_c`.
    obtain ⟨W_c, hWc_c, hWc_att⟩ := (nuclearNorm_contraction_duality M_c).2.1
    have hle : nuclearNorm M_c ≤ ∑ i ∈ Sᶜ, σ i := by
      rw [← hWc_att, hW_tr W_c]
      refine Finset.sum_le_sum fun i _ => ?_
      have hv1 : vecNormSq (v i) = 1 := by
        have := congrArg Complex.re (hv_orth i i); simpa [cInner_self_re] using this
      have hu1 : vecNormSq (u i) ≤ 1 := by
        have hre := congrArg Complex.re (hu_orth i i)
        simp only [cInner_self_re, true_and] at hre
        split_ifs at hre <;> simp at hre <;> linarith
      have hre : (cInner (W_c.mulVec (v i)) (u i)).re ≤ 1 := by
        calc
          (cInner (W_c.mulVec (v i)) (u i)).re
              ≤ ‖cInner (W_c.mulVec (v i)) (u i)‖ := Complex.re_le_norm _
          _ ≤ vecNorm (W_c.mulVec (v i)) * vecNorm (u i) := cInner_cauchy_schwarz _ _
          _ ≤ 1 * 1 := mul_le_mul (by rw [vecNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((hWc_c (v i)).trans_eq hv1))
                (by rw [vecNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1)
                (vecNorm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc
        σ i * (cInner (W_c.mulVec (v i)) (u i)).re ≤ σ i * 1 :=
          mul_le_mul_of_nonneg_left hre (singularValues_nonneg M₀ i)
        _ = σ i := mul_one _
    -- Lower bound `∑_{i ∈ Sᶜ} σ i ≤ nuclearNorm M_c` via `nuclearNorm M₀ = nuclearNorm M_r + nuclearNorm M_c`!
    -- Even simpler: `nuclearNorm M_r ≤ ∑_{i ∈ S} σ i` by the exact same argument, so `nuclearNorm M_c ≥ ∑_{i ∈ Sᶜ} σ i`!
    obtain ⟨W_r, hWr_c, hWr_att⟩ := (nuclearNorm_contraction_duality M_r).2.1
    have hMr_le : nuclearNorm M_r ≤ ∑ i ∈ S, σ i := by
      have hc : (W_rᴴ * M_r).trace = ∑ i ∈ S, (σ i : ℂ) * cInner (W_r.mulVec (v i)) (u i) := by
        rw [hMr_eq, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_mul_vecMulVec]
      rw [← hWr_att, frobInner, hc, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.re_ofReal_mul]
      have hv1 : vecNormSq (v i) = 1 := by
        have := congrArg Complex.re (hv_orth i i); simpa [cInner_self_re] using this
      have hu1 : vecNormSq (u i) ≤ 1 := by
        have hre := congrArg Complex.re (hu_orth i i)
        simp only [cInner_self_re, true_and] at hre
        split_ifs at hre <;> simp at hre <;> linarith
      have hre : (cInner (W_r.mulVec (v i)) (u i)).re ≤ 1 := by
        calc
          (cInner (W_r.mulVec (v i)) (u i)).re
              ≤ ‖cInner (W_r.mulVec (v i)) (u i)‖ := Complex.re_le_norm _
          _ ≤ vecNorm (W_r.mulVec (v i)) * vecNorm (u i) := cInner_cauchy_schwarz _ _
          _ ≤ 1 * 1 := mul_le_mul (by rw [vecNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((hWr_c (v i)).trans_eq hv1))
                (by rw [vecNorm, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1)
                (vecNorm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc
        σ i * (cInner (W_r.mulVec (v i)) (u i)).re ≤ σ i * 1 :=
          mul_le_mul_of_nonneg_left hre (singularValues_nonneg M₀ i)
        _ = σ i := mul_one _
    have hsum_all : (∑ i ∈ S, σ i) + (∑ i ∈ Sᶜ, σ i) = nuclearNorm M₀ := by
      rw [Finset.sum_add_sum_compl S]; rfl
    linarith [hM₀_nuc_split, hle, hMr_le, hsum_all, hsum_Sc]
  -- 3. Decompose `H = H₀ + H_c` with `H_c = Q_U H Q_V`, `H₀ = H - H_c = P_U H + Q_U H P_V`.
  let H_c : Matrix (Fin d) (Fin d) ℂ := Q_U * H * Q_V
  let H₀ : Matrix (Fin d) (Fin d) ℂ := H - H_c
  have hHc_Q : Q_U * H_c * Q_V = H_c := by
    calc
      Q_U * H_c * Q_V = (Q_U * Q_U) * H * (Q_V * Q_V) := by simp only [H_c, Matrix.mul_assoc]
      _ = H_c := by rw [hQU2, hQV2]
  have hH₀_eq : H₀ = P_U * H + Q_U * H * P_V := by
    simp only [H₀, H_c, Q_U, Q_V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hH₀_rank : H₀.rank ≤ 2 * r := by
    rw [hH₀_eq]
    have h1 : (P_U * H).rank ≤ r := (Matrix.rank_mul_le_left P_U H).trans hPU_rank
    have h2 : (Q_U * H * P_V).rank ≤ r := (Matrix.rank_mul_le_right (Q_U * H) P_V).trans hPV_rank
    exact (rank_add_le _ _).trans (by omega)
  -- `H₀` is Hilbert–Schmidt orthogonal to ANY matrix `Y` with `Q_U Y Q_V = Y`!
  have hH₀_orth_Q : ∀ Y : Matrix (Fin d) (Fin d) ℂ, Q_U * Y * Q_V = Y → frobInner H₀ Y = 0 := by
    intro Y hYQ
    have hPQ_U : P_U * Q_U = 0 := by simp [Q_U, Matrix.mul_sub, hPU2]
    have hPQ_V : P_V * Q_V = 0 := by simp [Q_V, Matrix.mul_sub, hPV2]
    have h1 : ((P_U * H)ᴴ * Y).trace = 0 := by
      have h : (P_U * H)ᴴ * Y = 0 := by
        calc
          (P_U * H)ᴴ * Y = Hᴴ * P_U * (Q_U * Y * Q_V) := by
            conv_lhs => rw [← hYQ]
            simp only [Matrix.conjTranspose_mul, hPUh, Matrix.mul_assoc]
          _ = Hᴴ * (P_U * Q_U) * Y * Q_V := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPQ_U, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [h, Matrix.trace_zero]
    have h2 : ((Q_U * H * P_V)ᴴ * Y).trace = 0 := by
      calc
        ((Q_U * H * P_V)ᴴ * Y).trace
            = ((P_V * Hᴴ * Q_U * Q_U * Y) * Q_V).trace := by
              conv_lhs => rw [← hYQ]
              simp only [Matrix.conjTranspose_mul, hQUh, hPVh, Matrix.mul_assoc]
        _ = (Q_V * (P_V * Hᴴ * Q_U * Q_U * Y)).trace := Matrix.trace_mul_comm _ Q_V
        _ = ((Q_V * P_V) * (Hᴴ * Q_U * Q_U * Y)).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := by
              have hQP_V : Q_V * P_V = 0 := by simp [Q_V, Matrix.sub_mul, hPV2]
              rw [hQP_V, Matrix.zero_mul, Matrix.trace_zero]
    simp only [frobInner, hH₀_eq, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
      h1, h2, add_zero, Complex.zero_re]
  -- 4. Cone inequality: `‖H_c‖_* ≤ ‖H₀‖_* + 2 ‖M_c‖_*`.
  have hcone : nuclearNorm H_c ≤ nuclearNorm H₀ + 2 * nuclearNorm M_c := by
    have hMhat_split : M_hat = (M_r + H_c) + (M_c + H₀) := by
      simp only [M_c, H₀, H]; abel
    have h1 : nuclearNorm (M_r + H_c) - nuclearNorm (M_c + H₀) ≤ nuclearNorm M_hat := by
      have hneg := nuclearNorm_sub_le (M_r + H_c) (-(M_c + H₀))
      rw [sub_neg_eq_add, nuclearNorm_neg] at hneg
      rw [hMhat_split]; exact hneg
    have h2 : nuclearNorm (M_r + H_c) = nuclearNorm M_r + nuclearNorm H_c :=
      nuclearNorm_block_add_eq M_r H_c P_U P_V hPUh hPU2 hPVh hPV2 hMr_P hHc_Q
    have h3 : nuclearNorm (M_c + H₀) ≤ nuclearNorm M_c + nuclearNorm H₀ :=
      nuclearNorm_add_le M_c H₀
    linarith [hNuc, hM₀_nuc_split, h1, h2, h3]
  -- 5. Block decomposition of `H_c = ∑_{j=0}^L H_j` of rank `≤ 2r`.
  obtain ⟨L, Hblk, hHc_sum, hblk_rank, hblk_Q, hblk_orth, htail_sum⟩ :=
    block_decomp_tail_bound H_c Q_U Q_V hQUh hQU2 hQVh hQV2 hHc_Q hr
  -- Combine `htail_sum` + `hcone` + `nuclearNorm H₀ ≤ √(2r) ‖H₀‖_F`:
  let S_tail : ℝ := ∑ j : Fin L, frobNorm (Hblk j.succ)
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_rpos : (0 : ℝ) < 2 * (r : ℝ) := by linarith
  have hStail_le : S_tail ≤ frobNorm H₀ + Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r := by
    have hH₀_nuc : nuclearNorm H₀ ≤ Real.sqrt (2 * (r : ℝ)) * frobNorm H₀ := by
      calc
        nuclearNorm H₀ ≤ Real.sqrt (H₀.rank : ℝ) * frobNorm H₀ :=
          nuclearNorm_le_sqrt_rank_mul_frobNorm H₀
        _ ≤ Real.sqrt (2 * (r : ℝ)) * frobNorm H₀ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hH₀_rank))
            (frobNorm_nonneg _)
    have hcoeff : (1 / Real.sqrt (2 * (r : ℝ))) * (2 * nuclearNorm M_c) =
        Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r := by
      rw [hMc_tail]
      have hsq : 2 / Real.sqrt (2 * (r : ℝ)) = Real.sqrt (2 / (r : ℝ)) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hner : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_rpos).ne'
        calc
          2 / (Real.sqrt 2 * Real.sqrt (r : ℝ))
              = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt (r : ℝ)) := by rw [hsq2]
          _ = Real.sqrt 2 / Real.sqrt (r : ℝ) := by field_simp [hne2, hner]
      calc
        (1 / Real.sqrt (2 * (r : ℝ))) * (2 * svdTailNorm M₀ r)
            = (2 / Real.sqrt (2 * (r : ℝ))) * svdTailNorm M₀ r := by ring
        _ = Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r := by rw [hsq]
    have hmul := mul_le_mul_of_nonneg_left (hcone.trans (add_le_add hH₀_nuc le_rfl))
      (by positivity : 0 ≤ 1 / Real.sqrt (2 * (r : ℝ)))
    have hcancel : (1 / Real.sqrt (2 * (r : ℝ))) * (Real.sqrt (2 * (r : ℝ)) * frobNorm H₀ +
        2 * nuclearNorm M_c) = frobNorm H₀ + Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r := by
      have hne : Real.sqrt (2 * (r : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2r_rpos).ne'
      rw [mul_add, hcoeff]
      congr 1; field_simp [hne]
    linarith [htail_sum, hmul, hcancel]
  -- 6. Candès–Plan RIP bound on `X := H₀ + Hblk 0` (`rank(X) ≤ 4r`).
  let H₁ : Matrix (Fin d) (Fin d) ℂ := Hblk 0
  let X : Matrix (Fin d) (Fin d) ℂ := H₀ + H₁
  have hX_rank : X.rank ≤ 4 * r :=
    (rank_add_le H₀ H₁).trans (by linarith [hH₀_rank, hblk_rank 0])
  have hH₀H₁_orth : frobInner H₀ H₁ = 0 := hH₀_orth_Q H₁ (hblk_Q 0)
  have hX_sq : frobNormSq X = frobNormSq H₀ + frobNormSq H₁ := by
    rw [frobNormSq_add, hH₀H₁_orth]; ring
  have hH₀_le_X : frobNorm H₀ ≤ frobNorm X := by
    rw [frobNorm, frobNorm, hX_sq]
    exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg H₁])
  have hsum_le_sqrt2 : frobNorm H₀ + frobNorm H₁ ≤ Real.sqrt 2 * frobNorm X := by
    have hsq : (frobNorm H₀ + frobNorm H₁) ^ 2 ≤ 2 * frobNormSq X := by
      rw [hX_sq]
      have h0 := frobNorm_sq H₀
      have h1 := frobNorm_sq H₁
      nlinarith [sq_nonneg (frobNorm H₀ - frobNorm H₁)]
    calc
      frobNorm H₀ + frobNorm H₁
          = Real.sqrt ((frobNorm H₀ + frobNorm H₁) ^ 2) :=
            (Real.sqrt_sq (add_nonneg (frobNorm_nonneg H₀) (frobNorm_nonneg H₁))).symm
      _ ≤ Real.sqrt (2 * frobNormSq X) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * frobNorm X := by rw [Real.sqrt_mul (by norm_num), frobNorm]
  have hH_split : H = X + ∑ j : Fin L, Hblk j.succ := by
    have h1 : H = H₀ + H_c := by simp [H₀]
    rw [h1, hHc_sum, Fin.sum_univ_succ]
    simp only [X, H₁]; abel
  -- Key linear inequality: `(1 - δ) ‖X‖_F ≤ √(1 + δ) (2 ε) + √2 δ S_tail`.
  have hX_ineq : (1 - δ) * frobNorm X ≤ Real.sqrt (1 + δ) * (2 * ε) + Real.sqrt 2 * δ * S_tail := by
    by_cases hX0 : frobNorm X = 0
    · rw [hX0, mul_zero]
      have hS_nn : 0 ≤ S_tail := Finset.sum_nonneg fun j _ => frobNorm_nonneg _
      positivity
    · have hXpos : 0 < frobNorm X := lt_of_le_of_ne (frobNorm_nonneg X) (Ne.symm hX0)
      have hRIP_X := hRIP X hX_rank
      -- `vecNormSq (A X) = vecInner (A X) (A H) - ∑ j, vecInner (A X) (A (Hblk j.succ))`
      have hAX_eq : vecNormSq (A X) =
          vecInner (A X) (A H) - ∑ j : Fin L, vecInner (A X) (A (Hblk j.succ)) := by
        have hAH_eq : A H = A X + ∑ j : Fin L, A (Hblk j.succ) := by
          conv_lhs => rw [hH_split]
          rw [map_add, map_sum]
        rw [hAH_eq, vecInner_add_right, vecInner_sum_right]
        have hself : vecInner (A X) (A X) = vecNormSq (A X) := cInner_self_re _
        linarith
      -- Bound `vecInner (A X) (A H) ≤ √(1 + δ) ‖X‖_F · (2 ε)`.
      have hterm1 : vecInner (A X) (A H) ≤ Real.sqrt (1 + δ) * frobNorm X * (2 * ε) := by
        have hAX_norm : vecNorm (A X) ≤ Real.sqrt (1 + δ) * frobNorm X := by
          rw [vecNorm, frobNorm, ← Real.sqrt_mul (by linarith)]
          exact Real.sqrt_le_sqrt hRIP_X.2
        calc
          vecInner (A X) (A H) ≤ vecNorm (A X) * vecNorm (A H) :=
            (le_abs_self _).trans (abs_vecInner_le _ _)
          _ ≤ (Real.sqrt (1 + δ) * frobNorm X) * (2 * ε) :=
            mul_le_mul hAX_norm hAH (vecNorm_nonneg _) (by positivity)
      -- Bound `-vecInner (A X) (A (Hblk j.succ)) ≤ √2 δ ‖X‖_F ‖Hblk j.succ‖_F` via RIP polarization!
      have hterm2 : ∀ j : Fin L,
          -vecInner (A X) (A (Hblk j.succ)) ≤ Real.sqrt 2 * δ * frobNorm X * frobNorm (Hblk j.succ) := by
        intro j
        have h0j_orth : frobInner H₀ (Hblk j.succ) = 0 := hH₀_orth_Q _ (hblk_Q j.succ)
        have h1j_orth : frobInner H₁ (Hblk j.succ) = 0 :=
          hblk_orth 0 j.succ (Fin.succ_ne_zero j).symm
        have h0j := rankRIP_inner_le A (4 * r) δ hRIP
          (by linarith [hH₀_rank, hblk_rank j.succ]) h0j_orth
        have h1j := rankRIP_inner_le A (4 * r) δ hRIP
          (by linarith [hblk_rank 0, hblk_rank j.succ]) h1j_orth
        have hsplit_in : vecInner (A X) (A (Hblk j.succ)) =
            vecInner (A H₀) (A (Hblk j.succ)) + vecInner (A H₁) (A (Hblk j.succ)) := by
          simp only [X, map_add, vecInner_add_left]
        have hle_abs : -vecInner (A X) (A (Hblk j.succ)) ≤
            |vecInner (A H₀) (A (Hblk j.succ))| + |vecInner (A H₁) (A (Hblk j.succ))| := by
          rw [hsplit_in]
          linarith [neg_le_abs (vecInner (A H₀) (A (Hblk j.succ))),
            neg_le_abs (vecInner (A H₁) (A (Hblk j.succ)))]
        have hsum_bound : δ * frobNorm H₀ * frobNorm (Hblk j.succ) +
            δ * frobNorm H₁ * frobNorm (Hblk j.succ) ≤
            Real.sqrt 2 * δ * frobNorm X * frobNorm (Hblk j.succ) := by
          have hfac : δ * frobNorm H₀ * frobNorm (Hblk j.succ) +
              δ * frobNorm H₁ * frobNorm (Hblk j.succ) =
              δ * (frobNorm H₀ + frobNorm H₁) * frobNorm (Hblk j.succ) := by ring
          rw [hfac]
          have hmul := mul_le_mul_of_nonneg_left hsum_le_sqrt2 hδ_nonneg
          have hmul2 := mul_le_mul_of_nonneg_right hmul (frobNorm_nonneg (Hblk j.succ))
          linarith
        linarith
      have hsum_t2 : -(∑ j : Fin L, vecInner (A X) (A (Hblk j.succ))) ≤
          Real.sqrt 2 * δ * frobNorm X * S_tail := by
        rw [← Finset.sum_neg_distrib]
        calc
          ∑ j : Fin L, -vecInner (A X) (A (Hblk j.succ))
              ≤ ∑ j : Fin L, Real.sqrt 2 * δ * frobNorm X * frobNorm (Hblk j.succ) :=
                Finset.sum_le_sum fun j _ => hterm2 j
          _ = Real.sqrt 2 * δ * frobNorm X * S_tail := by rw [← Finset.mul_sum]
      have hsq_ineq : (1 - δ) * (frobNorm X * frobNorm X) ≤
          (Real.sqrt (1 + δ) * (2 * ε) + Real.sqrt 2 * δ * S_tail) * frobNorm X := by
        have hRIP1 := hRIP_X.1
        rw [← frobNorm_sq X, sq] at hRIP1
        linarith [hRIP1, hAX_eq, hterm1, hsum_t2]
      nlinarith
  -- 7. Final algebraic elimination of `frobNorm X` yielding exact `c0Const δ` and `c1Const δ`!
  have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * δ := by linarith
  let T : ℝ := Real.sqrt (2 / (r : ℝ)) * svdTailNorm M₀ r
  have hS_le_XT : S_tail ≤ frobNorm X + T := by linarith [hStail_le, hH₀_le_X]
  have hX_final : (1 - (1 + Real.sqrt 2) * δ) * frobNorm X ≤
      2 * Real.sqrt (1 + δ) * ε + Real.sqrt 2 * δ * T := by
    have hmul : Real.sqrt 2 * δ * S_tail ≤ Real.sqrt 2 * δ * (frobNorm X + T) :=
      mul_le_mul_of_nonneg_left hS_le_XT (by positivity)
    linarith
  have hH_le : frobNorm H ≤ 2 * frobNorm X + T := by
    have htri : frobNorm H ≤ frobNorm X + S_tail := by
      rw [hH_split]
      exact (frobNorm_add_le X _).trans (add_le_add le_rfl (frobNorm_sum_le _ _))
    linarith
  have hgoal_scaled : (1 - (1 + Real.sqrt 2) * δ) * frobNorm H ≤
      4 * Real.sqrt (1 + δ) * ε + (1 - (1 - Real.sqrt 2) * δ) * T := by
    have h1 := mul_le_mul_of_nonneg_left hH_le hden_pos.le
    linarith
  have hdiv : frobNorm H ≤
      (4 * Real.sqrt (1 + δ) * ε + (1 - (1 - Real.sqrt 2) * δ) * T) /
        (1 - (1 + Real.sqrt 2) * δ) :=
    (le_div_iff₀ hden_pos).mpr (by linarith [hgoal_scaled])
  have hrhs_eq : (4 * Real.sqrt (1 + δ) * ε + (1 - (1 - Real.sqrt 2) * δ) * T) /
      (1 - (1 + Real.sqrt 2) * δ) = c0Const δ * ε + c1Const δ * T := by
    unfold c0Const c1Const
    rw [add_div]
    congr 1 <;> ring
  simpa only [H, T, mul_assoc] using hdiv.trans_eq hrhs_eq

/-- **Appendix B Eq. (B3) (Low-rank nuclear-norm stability)**: when `rank(M₀) ≤ r`,
`svdTailNorm M₀ r = 0`, so `‖M_hat - M₀‖_F ≤ C₀ ε`. -/
public theorem lemma3_low_rank_stability {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {r : ℕ} (hr : 1 ≤ r) {δ ε : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1) (hε : 0 ≤ ε)
    (hRIP : RankRIP A (4 * r) δ)
    (M₀ M_hat : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → ℂ)
    (hRank : M₀.rank ≤ r)
    (hNuc : nuclearNorm M_hat ≤ nuclearNorm M₀)
    (hM₀ : vecNorm (A M₀ - f) ≤ ε)
    (hM_hat : vecNorm (A M_hat - f) ≤ ε) :
    frobNorm (M_hat - M₀) ≤ c0Const δ * ε := by
  have h := lemma3_nuclear_norm_stability A hr hδ_nonneg hδ_lt hε hRIP M₀ M_hat f hNuc hM₀ hM_hat
  rw [svdTailNorm_eq_zero_of_rank_le M₀ hRank, mul_zero, add_zero] at h
  exact h

/-- **Noiseless nuclear-norm exact recovery from rank-`4r` RIP** (Appendix A, proof of Lemma 2):
if `rank(M₀) ≤ r`, `RankRIP A (4r) δ` (`δ < √2 - 1`), `A M_hat = A M₀`, and
`‖M_hat‖_* ≤ ‖M₀‖_*`, then `M_hat = M₀`. -/
public theorem nuclear_norm_exact_recovery_of_rankRIP {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1)
    (hRIP : RankRIP A (4 * r) δ)
    {M₀ M_hat : Matrix (Fin d) (Fin d) ℂ}
    (hRank : M₀.rank ≤ r)
    (hNuc : nuclearNorm M_hat ≤ nuclearNorm M₀)
    (hMeas : A M_hat = A M₀) :
    M_hat = M₀ := by
  have h := lemma3_low_rank_stability A hr hδ_nonneg hδ_lt le_rfl hRIP M₀ M_hat (A M₀) hRank hNuc
    (by simp [vecNorm, vecNormSq_zero]) (by rw [hMeas]; simp [vecNorm, vecNormSq_zero])
  rw [mul_zero] at h
  have h0 : frobNorm (M_hat - M₀) = 0 := le_antisymm h (frobNorm_nonneg _)
  exact sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp h0)

/-! ## Section 4: Theorem 1, Lemma 2, Bruckstein Reduction, and Eqs. (5)–(6) (Sec. II–III, App. A) -/

/-- **Appendix A Lemma 2**: if `Z₀ ≥ 0`, `rank(Z₀) ≤ r`, and `D` satisfies rank-`4r` RIP with
`δ < √2 - 1`, then `{Z | Z ≥ 0, D Z = D Z₀, Tr Z = Tr Z₀} = {Z₀}`. -/
public theorem lemma2_psd_trace_unique_of_rankRIP {d m : ℕ}
    (D : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1)
    (hRIP : RankRIP D (4 * r) δ)
    {Z₀ : Matrix (Fin d) (Fin d) ℂ} (hZ₀ : Z₀.PosSemidef) (hRank : Z₀.rank ≤ r) :
    {Z : Matrix (Fin d) (Fin d) ℂ | Z.PosSemidef ∧ D Z = D Z₀ ∧ Z.trace = Z₀.trace} = {Z₀} := by
  ext Z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hZ, hDZ, hTr⟩
    have hNuc : nuclearNorm Z ≤ nuclearNorm Z₀ := by
      rw [(nuclearNorm_posSemidef_eq_trace hZ).1, (nuclearNorm_posSemidef_eq_trace hZ₀).1, hTr]
    exact nuclear_norm_exact_recovery_of_rankRIP D hr hδ_nonneg hδ_lt hRIP hRank hNuc hDZ
  · rintro rfl; exact ⟨hZ₀, rfl, rfl⟩

/-- **Theorem 1 of 1502.00536v1 (Sec. II–III & Appendix A — Positivity-Driven Strict IC from
Rank-`4r` RIP)**: if `A` has `I ∈ range A*` (`HasTraceDualFrame A h`, e.g., any trace-preserving
POVM with `h = 1`) and obeys the rank-`4r` RIP with `δ < √2 - 1`, then for EVERY positive
semidefinite matrix `ρ₀` of rank at most `r`, `ρ₀` is the UNIQUE positive semidefinite solution
of `A ρ = A ρ₀`: `feasibleSet A ρ₀ = {ρ₀}` — without any trace/nuclear-norm minimization, and
even when `ker A` is nontrivial! -/
public theorem theorem1_rankRIP_strictly_IC {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1)
    (hRIP : RankRIP A (4 * r) δ)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ₀ : ρ₀.PosSemidef) (hRank : ρ₀.rank ≤ r) :
    feasibleSet A ρ₀ = {ρ₀} := by
  ext ρ
  simp only [feasibleSet, QatlibQuantumMeasurement.Concepts.StrictComplete.psdFeasibleSet,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ, hAρ⟩
    have hTr : ρ.trace = ρ₀.trace := trace_eq_of_measurement_eq A ρ₀ ρ hframe hAρ
    have hmem : ρ ∈ {Z | Z.PosSemidef ∧ A Z = A ρ₀ ∧ Z.trace = ρ₀.trace} := ⟨hρ, hAρ, hTr⟩
    rw [lemma2_psd_trace_unique_of_rankRIP A hr hδ_nonneg hδ_lt hRIP hρ₀ hRank] at hmem
    exact hmem
  · rintro rfl; exact ⟨hρ₀, rfl⟩

/-- **Appendix A: Bruckstein Change of Representation for Positive-Span Sensing Maps**:
suppose `∃ h, ∑_μ h_μ E_μ = W = B B† > 0` (`B` invertible, `Tr(W M) = ∑_μ h_μ (A M)_μ`), and define
the transformed sensing map `D X = A (B⁻¹† X B⁻¹)` and transformed state `Z₀ = B† ρ₀ B`. Then:
1. `D` satisfies `HasTraceDualFrame D h` (`I ∈ range D*`);
2. `ρ ↦ B† ρ B` is a bijection between `feasibleSet A ρ₀` and
   `{Z | Z ≥ 0, D Z = A ρ₀, Tr Z = ∑ h_μ (A ρ₀)_μ}` preserving matrix rank;
3. Consequently, if `D` obeys rank-`4r` RIP with `δ < √2 - 1` and `rank(ρ₀) ≤ r`, then
   `feasibleSet A ρ₀ = {ρ₀}`! -/
public theorem theorem1_bruckstein_change_of_representation {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (B B_inv : Matrix (Fin d) (Fin d) ℂ)
    (hB_mul : B * B_inv = 1) (hB_mul' : B_inv * B = 1)
    (h : Fin m → ℂ)
    (hSpan : ∀ M : Matrix (Fin d) (Fin d) ℂ, ((B * Bᴴ) * M).trace = ∑ μ : Fin m, h μ * A M μ)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ₀ : ρ₀.PosSemidef) (hRank : ρ₀.rank ≤ r) :
    let D : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun X => A (B_invᴴ * X * B_inv)
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    HasTraceDualFrame D h ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ, (Bᴴ * ρ * B).rank = ρ.rank) ∧
    (RankRIP D (4 * r) δ → feasibleSet A ρ₀ = {ρ₀}) := by
  intro D
  have hBh_mul : B_invᴴ * Bᴴ = 1 := by
    have := congrArg Matrix.conjTranspose hB_mul
    simpa [Matrix.conjTranspose_mul] using this
  have hBh_mul' : Bᴴ * B_invᴴ = 1 := by
    have := congrArg Matrix.conjTranspose hB_mul'
    simpa [Matrix.conjTranspose_mul] using this
  have hD_frame : HasTraceDualFrame D h := by
    intro X
    have h1 := hSpan (B_invᴴ * X * B_inv)
    have htr : ((B * Bᴴ) * (B_invᴴ * X * B_inv)).trace = X.trace := by
      calc
        ((B * Bᴴ) * (B_invᴴ * X * B_inv)).trace
            = (B * ((Bᴴ * B_invᴴ) * X) * B_inv).trace := by simp only [Matrix.mul_assoc]
        _ = (B * X * B_inv).trace := by rw [hBh_mul', Matrix.one_mul]
        _ = (B_inv * (B * X)).trace := Matrix.trace_mul_comm _ B_inv
        _ = ((B_inv * B) * X).trace := by simp only [Matrix.mul_assoc]
        _ = X.trace := by rw [hB_mul', Matrix.one_mul]
    rw [← htr]
    exact h1
  have hrank_pres : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, (Bᴴ * ρ * B).rank = ρ.rank := by
    intro ρ
    have hle1 : (Bᴴ * ρ * B).rank ≤ ρ.rank :=
      (Matrix.rank_mul_le_left (Bᴴ * ρ) B).trans (Matrix.rank_mul_le_right Bᴴ ρ)
    have hle2 : ρ.rank ≤ (Bᴴ * ρ * B).rank := by
      have hrec : ρ = B_invᴴ * (Bᴴ * ρ * B) * B_inv := by
        symm
        calc
          B_invᴴ * (Bᴴ * ρ * B) * B_inv = (B_invᴴ * Bᴴ) * ρ * (B * B_inv) := by
            simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hBh_mul, hB_mul, Matrix.one_mul, Matrix.mul_one]
      conv_lhs => rw [hrec]
      exact (Matrix.rank_mul_le_left _ B_inv).trans (Matrix.rank_mul_le_right B_invᴴ _)
    exact le_antisymm hle1 hle2
  refine ⟨hD_frame, hrank_pres, ?_⟩
  intro hRIP_D
  let Z₀ : Matrix (Fin d) (Fin d) ℂ := Bᴴ * ρ₀ * B
  have hZ₀_psd : Z₀.PosSemidef := hρ₀.conjTranspose_mul_mul_same B
  have hZ₀_rank : Z₀.rank ≤ r := by rw [hrank_pres ρ₀]; exact hRank
  have hD_uniq := theorem1_rankRIP_strictly_IC D hD_frame hr hδ_nonneg hδ_lt hRIP_D hZ₀_psd hZ₀_rank
  ext ρ
  simp only [feasibleSet, QatlibQuantumMeasurement.Concepts.StrictComplete.psdFeasibleSet,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ, hAρ⟩
    have hZ_psd : (Bᴴ * ρ * B).PosSemidef := hρ.conjTranspose_mul_mul_same B
    have hDZ : D (Bᴴ * ρ * B) = D Z₀ := by
      have h1 : B_invᴴ * (Bᴴ * ρ * B) * B_inv = ρ := by
        calc
          B_invᴴ * (Bᴴ * ρ * B) * B_inv = (B_invᴴ * Bᴴ) * ρ * (B * B_inv) := by
            simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hBh_mul, hB_mul, Matrix.one_mul, Matrix.mul_one]
      have h2 : B_invᴴ * Z₀ * B_inv = ρ₀ := by
        calc
          B_invᴴ * (Bᴴ * ρ₀ * B) * B_inv = (B_invᴴ * Bᴴ) * ρ₀ * (B * B_inv) := by
            simp only [Matrix.mul_assoc]
          _ = ρ₀ := by rw [hBh_mul, hB_mul, Matrix.one_mul, Matrix.mul_one]
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hAρ]
    have hmem : Bᴴ * ρ * B ∈ feasibleSet D Z₀ := ⟨hZ_psd, hDZ⟩
    rw [hD_uniq] at hmem
    have hZeq : Bᴴ * ρ * B = Bᴴ * ρ₀ * B := hmem
    calc
      ρ = B_invᴴ * (Bᴴ * ρ * B) * B_inv := by
        symm
        calc
          B_invᴴ * (Bᴴ * ρ * B) * B_inv = (B_invᴴ * Bᴴ) * ρ * (B * B_inv) := by
            simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hBh_mul, hB_mul, Matrix.one_mul, Matrix.mul_one]
      _ = B_invᴴ * (Bᴴ * ρ₀ * B) * B_inv := by rw [hZeq]
      _ = ρ₀ := by
        calc
          B_invᴴ * (Bᴴ * ρ₀ * B) * B_inv = (B_invᴴ * Bᴴ) * ρ₀ * (B * B_inv) := by
            simp only [Matrix.mul_assoc]
          _ = ρ₀ := by rw [hBh_mul, hB_mul, Matrix.one_mul, Matrix.mul_one]
  · rintro rfl; exact ⟨hρ₀, rfl⟩

/-- **Eqs. (5)–(6) of 1502.00536v1 (Sec. II)**: under rank-`4r` RIP (`δ < √2 - 1`) and
`HasTraceDualFrame A h`, for any rank-`≤ r` PSD state `ρ₀`:
1. Every objective `C` (in particular any convex program Eq. (5)) has unique minimizer `{ρ₀}`
   over `{ρ ≥ 0 | A ρ = A ρ₀}`;
2. Every measurement-record norm `N` (`N 0 = 0`, `∀ v, 0 ≤ N v`, `N v = 0 → v = 0`, Eq. (6))
   has unique minimizer `{ρ₀}` over `{ρ ≥ 0}` for `ρ ↦ N (A ρ - A ρ₀)`. -/
public theorem eq5_eq6_arbitrary_convex_and_norm_unique_recovery {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1)
    (hRIP : RankRIP A (4 * r) δ)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (hρ₀ : ρ₀.PosSemidef) (hRank : ρ₀.rank ≤ r)
    (C : Matrix (Fin d) (Fin d) ℂ → ℝ)
    (N : (Fin m → ℂ) → ℝ) (hN0 : N 0 = 0) (hN_nn : ∀ v, 0 ≤ N v) (hN_def : ∀ v, N v = 0 → v = 0) :
    {ρ ∈ feasibleSet A ρ₀ | ∀ ρ' ∈ feasibleSet A ρ₀, C ρ ≤ C ρ'} = {ρ₀} ∧
    {ρ : Matrix (Fin d) (Fin d) ℂ | ρ.PosSemidef ∧
      ∀ ρ' : Matrix (Fin d) (Fin d) ℂ, ρ'.PosSemidef → N (A ρ - A ρ₀) ≤ N (A ρ' - A ρ₀)} = {ρ₀} := by
  have huniq := theorem1_rankRIP_strictly_IC A hframe hr hδ_nonneg hδ_lt hRIP hρ₀ hRank
  refine ⟨minimiserSet_eq_singleton A ρ₀ huniq C, ?_⟩
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ, hmin⟩
    have hle := hmin ρ₀ hρ₀
    rw [sub_self, hN0] at hle
    have hzero : N (A ρ - A ρ₀) = 0 := le_antisymm hle (hN_nn _)
    have hAeq : A ρ = A ρ₀ := sub_eq_zero.mp (hN_def _ hzero)
    exact eq_of_mem_feasibleSet_of_unique A ρ₀ huniq ⟨hρ, hAeq⟩
  · rintro rfl
    refine ⟨hρ₀, fun ρ' _ => ?_⟩
    rw [sub_self, hN0]
    exact hN_nn _

/-! ## Section 5: Noisy Nonnegative LS Eq. (7)/(B4), Asymptotic Stability `g(ε) → 0`, and Resource Scaling -/

section ContinuityAndStability

private lemma continuous_frobNorm {d : ℕ} : Continuous (frobNorm (d := d)) := by
  unfold frobNorm frobNormSq
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow 2

private lemma continuous_vecNorm {m : ℕ} : Continuous (vecNorm (m := m)) := by
  unfold vecNorm vecNormSq
  exact Continuous.sqrt (continuous_finsetSum _ fun μ _ => (continuous_apply μ).norm.pow 2)

private lemma continuous_nuclearNorm {d : ℕ} : Continuous (nuclearNorm (d := d)) := by
  change Continuous (fun X : Fin d → Fin d → ℂ => nuclearNorm (Matrix.of X))
  rw [Metric.continuous_iff]
  intro X ε hε
  let C : ℝ := ((d : ℝ) + 1) ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun Y hY => ?_⟩
  rw [Real.dist_eq]
  have hdiff : |nuclearNorm (Matrix.of Y) - nuclearNorm (Matrix.of X)| ≤
      nuclearNorm (Matrix.of Y - Matrix.of X) := by
    rw [abs_le]
    have h1 := nuclearNorm_sub_le (Matrix.of Y) (Matrix.of X)
    have h2 := nuclearNorm_sub_le (Matrix.of X) (Matrix.of Y)
    rw [← nuclearNorm_neg (Matrix.of X - Matrix.of Y), neg_sub] at h2
    exact ⟨by linarith, h1⟩
  have hrank : (Matrix.of Y - Matrix.of X).rank ≤ d := by
    simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range (Matrix.of Y - Matrix.of X).mulVecLin)
  have hcs : nuclearNorm (Matrix.of Y - Matrix.of X) ≤
      Real.sqrt (d : ℝ) * frobNorm (Matrix.of Y - Matrix.of X) :=
    (nuclearNorm_le_sqrt_rank_mul_frobNorm (Matrix.of Y - Matrix.of X)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hrank)) (frobNorm_nonneg _))
  have hfrob : frobNorm (Matrix.of Y - Matrix.of X) ≤ (d : ℝ) * dist Y X := by
    have hsq : frobNormSq (Matrix.of Y - Matrix.of X) ≤ ((d : ℝ) * dist Y X) ^ 2 := by
      unfold frobNormSq
      have hentry : ∀ i j : Fin d, ‖(Matrix.of Y - Matrix.of X) i j‖ ≤ dist Y X := by
        intro i j
        calc
          ‖(Matrix.of Y - Matrix.of X) i j‖ = dist (Y i j) (X i j) := by rw [dist_eq_norm]; rfl
          _ ≤ dist (Y i) (X i) := dist_le_pi_dist (Y i) (X i) j
          _ ≤ dist Y X := dist_le_pi_dist Y X i
      calc
        ∑ i : Fin d, ∑ j : Fin d, ‖(Matrix.of Y - Matrix.of X) i j‖ ^ 2
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, (dist Y X) ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
        _ = ((d : ℝ) * dist Y X) ^ 2 := by simp; ring
    rw [frobNorm, ← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) dist_nonneg)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hbound : |nuclearNorm (Matrix.of Y) - nuclearNorm (Matrix.of X)| ≤ C * dist Y X := by
    calc
      |nuclearNorm (Matrix.of Y) - nuclearNorm (Matrix.of X)|
          ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * dist Y X) :=
            hdiff.trans (hcs.trans (mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg _)))
      _ = (Real.sqrt (d : ℝ) * (d : ℝ)) * dist Y X := by ring
      _ ≤ ((d : ℝ) + 1) ^ 2 * dist Y X :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [hsqrt_le, Nat.cast_nonneg (α := ℝ) d]) dist_nonneg
  have hlt : C * dist Y X < ε := by
    have := (lt_div_iff₀ hC_pos).mp hY
    linarith
  exact hbound.trans_lt hlt

/-- **Compactness existence of the nuclear-norm minimizer `ρ*` for Eq. (B1)**:
whenever `{M | ‖A M - f‖₂ ≤ ε}` is nonempty (witnessed by `M₀`), there exists `M_star` minimizing
`nuclearNorm` over `{M | ‖A M - f‖₂ ≤ ε}`. -/
public theorem nuclear_norm_minimizer_exists {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (f : Fin m → ℂ) (ε : ℝ) (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (hM₀ : vecNorm (A M₀ - f) ≤ ε) :
    ∃ M_star : Matrix (Fin d) (Fin d) ℂ,
      vecNorm (A M_star - f) ≤ ε ∧
      ∀ M : Matrix (Fin d) (Fin d) ℂ, vecNorm (A M - f) ≤ ε →
        nuclearNorm M_star ≤ nuclearNorm M := by
  let S : Set (Fin d → Fin d → ℂ) :=
    {M | vecNorm (A (Matrix.of M) - f) ≤ ε ∧ nuclearNorm (Matrix.of M) ≤ nuclearNorm M₀}
  have hS_ne : S.Nonempty := ⟨Matrix.of.symm M₀, hM₀, le_rfl⟩
  have hA_cont : Continuous (fun M : Fin d → Fin d → ℂ => A (Matrix.of M)) :=
    LinearMap.continuous_of_finiteDimensional A
  have hN_cont : Continuous (fun M : Fin d → Fin d → ℂ => nuclearNorm (Matrix.of M)) :=
    continuous_nuclearNorm
  have hS_closed : IsClosed S :=
    (isClosed_le (continuous_vecNorm.comp (hA_cont.sub continuous_const)) continuous_const).inter
      (isClosed_le hN_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨nuclearNorm M₀, fun M hM => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ‖M‖ ≤ frobNorm (Matrix.of M) := by
      rw [pi_norm_le_iff_of_nonneg (frobNorm_nonneg (Matrix.of M))]
      intro i
      rw [pi_norm_le_iff_of_nonneg (frobNorm_nonneg (Matrix.of M))]
      intro j
      have hsq : ‖M i j‖ ^ 2 ≤ frobNormSq (Matrix.of M) := by
        have h1 : ‖M i j‖ ^ 2 ≤ ∑ j' : Fin d, ‖M i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin d, ‖M i j'‖ ^ 2 ≤ ∑ i' : Fin d, ∑ j' : Fin d, ‖M i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, ‖M i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      rw [← Real.sqrt_sq (norm_nonneg _), frobNorm]
      exact Real.sqrt_le_sqrt hsq
    exact hnorm_le.trans ((frobNorm_le_nuclearNorm (Matrix.of M)).trans hM.2)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨M_star, hMstar_mem, hMstar_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hN_cont.continuousOn
  refine ⟨Matrix.of M_star, hMstar_mem.1, fun M hM => ?_⟩
  by_cases hle : nuclearNorm M ≤ nuclearNorm M₀
  · exact hMstar_min (show Matrix.of.symm M ∈ S from ⟨hM, hle⟩)
  · exact hMstar_mem.2.trans (le_of_not_ge hle)

/-- **Sec. III.B Eq. (7) & Appendix B Eq. (B4) (Noisy Nonnegative Least-Squares Stability Bound)**:
suppose `ρ₀ ≥ 0` has `rank(ρ₀) ≤ r` (`r ≥ 1`), `‖A ρ₀ - f‖₂ ≤ ε` (`ε ≥ 0`), `A` obeys rank-`4r` RIP
with `δ < √2 - 1`, and `ρ_hat ≥ 0` minimizes `‖A ρ - f‖₂` over all PSD matrices `ρ ≥ 0` (Eq. (7)).
Then:
`‖ρ_hat - ρ₀‖_F ≤ 2 C₀ ε + C₁ √(2 / r) ‖(ρ_hat)_c‖_*`. -/
public theorem nonnegLS_noisy_stability_bound {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {r : ℕ} (hr : 1 ≤ r) {δ ε : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : (1 + Real.sqrt 2) * δ < 1) (hε : 0 ≤ ε)
    (hRIP : RankRIP A (4 * r) δ)
    (ρ₀ ρ_hat : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → ℂ)
    (hρ₀ : ρ₀.PosSemidef) (hRank : ρ₀.rank ≤ r)
    (hNoise : vecNorm (A ρ₀ - f) ≤ ε)
    (hLS : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
      vecNorm (A ρ_hat - f) ≤ vecNorm (A ρ - f)) :
    frobNorm (ρ_hat - ρ₀) ≤
      2 * c0Const δ * ε + c1Const δ * Real.sqrt (2 / (r : ℝ)) * svdTailNorm ρ_hat r := by
  obtain ⟨ρ_star, hstar_feas, hstar_min⟩ := nuclear_norm_minimizer_exists A f ε ρ₀ hNoise
  have hhat_feas : vecNorm (A ρ_hat - f) ≤ ε := (hLS ρ₀ hρ₀).trans hNoise
  -- Step 1 (Eq. (B3)): `‖ρ_star - ρ₀‖_F ≤ C₀ ε`.
  have h1 : frobNorm (ρ_star - ρ₀) ≤ c0Const δ * ε :=
    lemma3_low_rank_stability A hr hδ_nonneg hδ_lt hε hRIP ρ₀ ρ_star f hRank
      (hstar_min ρ₀ hNoise) hNoise hstar_feas
  -- Step 2 (Lemma 3 on `ρ_hat`): `‖ρ_star - ρ_hat‖_F ≤ C₀ ε + C₁ √(2/r) ‖(ρ_hat)_c‖_*`.
  have h2 : frobNorm (ρ_star - ρ_hat) ≤
      c0Const δ * ε + c1Const δ * Real.sqrt (2 / (r : ℝ)) * svdTailNorm ρ_hat r :=
    lemma3_nuclear_norm_stability A hr hδ_nonneg hδ_lt hε hRIP ρ_hat ρ_star f
      (hstar_min ρ_hat hhat_feas) hhat_feas hstar_feas
  -- Step 3 (Eq. (B4), triangle inequality): `‖ρ_hat - ρ₀‖_F ≤ ‖ρ_hat - ρ_star‖_F + ‖ρ_star - ρ₀‖_F`.
  have htri : frobNorm (ρ_hat - ρ₀) ≤ frobNorm (ρ_star - ρ_hat) + frobNorm (ρ_star - ρ₀) := by
    have hsplit : ρ_hat - ρ₀ = (ρ_hat - ρ_star) + (ρ_star - ρ₀) := by abel
    rw [hsplit]
    exact (frobNorm_add_le _ _).trans (by rw [frobNorm_sub_comm ρ_hat ρ_star])
  linarith

/-- **Sec. III.B Asymptotic Stability (`g(ε) → 0`) for Arbitrary Strictly-IC Noisy Positive Recovery**:
suppose `A` is strictly-IC at `ρ₀ ≥ 0` (`feasibleSet A ρ₀ = {ρ₀}`) and `HasTraceDualFrame A h`
(`I ∈ range A*`). Then for ANY sequence of positive semidefinite estimators `ρ_n ≥ 0` whose
measurement discrepancy `‖A(ρ_n) - A(ρ₀)‖₂ → 0`, the estimation error converges to zero:
`‖ρ_n - ρ₀‖_F → 0`. -/
public theorem noisy_convex_stability_tendsto_zero {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h)
    {ρ₀ : Matrix (Fin d) (Fin d) ℂ} (huniq : feasibleSet A ρ₀ = {ρ₀})
    (ρ_seq : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hPSD : ∀ n, (ρ_seq n).PosSemidef)
    (hMeas : Tendsto (fun n => vecNorm (A (ρ_seq n) - A ρ₀)) atTop (nhds 0)) :
    Tendsto (fun n => frobNorm (ρ_seq n - ρ₀)) atTop (nhds 0) := by
  -- 1. Uniform trace / norm bound on `ρ_seq n` for large `n` via `HasTraceDualFrame A h`.
  have hEv1 : ∀ᶠ n in atTop, vecNorm (A (ρ_seq n) - A ρ₀) < 1 :=
    (tendsto_order.mp hMeas).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hEv1
  obtain ⟨N₀, hN₀⟩ := hEv1
  let B : ℝ := |(ρ₀.trace).re| + vecNorm h
  have hB_bound : ∀ n ≥ N₀, frobNorm (ρ_seq n) ≤ B := by
    intro n hn
    have htr_diff : (ρ_seq n).trace - ρ₀.trace = ∑ μ : Fin m, h μ * (A (ρ_seq n) - A ρ₀) μ := by
      rw [hframe (ρ_seq n), hframe ρ₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => by simp [mul_sub]
    have hcs : ‖∑ μ : Fin m, h μ * (A (ρ_seq n) - A ρ₀) μ‖ ≤ vecNorm h * vecNorm (A (ρ_seq n) - A ρ₀) := by
      have h1 : ∑ μ : Fin m, h μ * (A (ρ_seq n) - A ρ₀) μ =
          cInner (fun μ => star (h μ)) (A (ρ_seq n) - A ρ₀) := by
        simp [cInner]
      rw [h1]
      have h2 := cInner_cauchy_schwarz (fun μ => star (h μ)) (A (ρ_seq n) - A ρ₀)
      have h3 : vecNorm (fun μ => star (h μ)) = vecNorm h := by simp [vecNorm, vecNormSq]
      rwa [h3] at h2
    have hlt1 : vecNorm (A (ρ_seq n) - A ρ₀) ≤ 1 := (hN₀ n hn).le
    have hre_diff : |((ρ_seq n).trace).re - (ρ₀.trace).re| ≤ vecNorm h := by
      calc
        |((ρ_seq n).trace).re - (ρ₀.trace).re|
            = |((ρ_seq n).trace - ρ₀.trace).re| := by simp
        _ ≤ ‖(ρ_seq n).trace - ρ₀.trace‖ := Complex.abs_re_le_norm _
        _ ≤ vecNorm h * vecNorm (A (ρ_seq n) - A ρ₀) := by rw [htr_diff]; exact hcs
        _ ≤ vecNorm h * 1 := mul_le_mul_of_nonneg_left hlt1 (vecNorm_nonneg h)
        _ = vecNorm h := mul_one _
    have htr_le : ((ρ_seq n).trace).re ≤ B := by
      have := (abs_le.mp hre_diff).2
      have hle_abs : (ρ₀.trace).re ≤ |(ρ₀.trace).re| := le_abs_self _
      linarith
    have hfn : frobNorm (ρ_seq n) ≤ ((ρ_seq n).trace).re := by
      rw [← (nuclearNorm_posSemidef_eq_trace (hPSD n)).1]
      exact frobNorm_le_nuclearNorm (ρ_seq n)
    exact hfn.trans htr_le
  -- 2. Prove `Tendsto` by contradiction via compactness of `{M | ‖M‖_F ≤ B}`.
  rw [Metric.tendsto_atTop]
  intro η hη
  by_contra hnot
  push Not at hnot
  -- Extract a strictly increasing sequence `φ k ≥ N₀` with `frobNorm (ρ_seq (φ k) - ρ₀) ≥ η`.
  have hex : ∀ k : ℕ, ∃ n ≥ max N₀ k, η ≤ frobNorm (ρ_seq n - ρ₀) := by
    intro k
    obtain ⟨n, hn, hdist⟩ := hnot (max N₀ k)
    refine ⟨n, hn, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hdist
    exact hdist
  choose φ hφ_ge hφ_eta using hex
  have hφ_tendsto : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun k => (le_max_right N₀ k).trans (hφ_ge k)) tendsto_id
  -- Compact set `K = {M : Fin d → Fin d → ℂ | frobNorm (Matrix.of M) ≤ B}`.
  let K : Set (Fin d → Fin d → ℂ) := {M | frobNorm (Matrix.of M) ≤ B}
  have hF_cont : Continuous (fun M : Fin d → Fin d → ℂ => frobNorm (Matrix.of M)) :=
    continuous_frobNorm
  have hK_compact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hF_cont continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max B 0, fun M hM => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ‖M‖ ≤ frobNorm (Matrix.of M) := by
      rw [pi_norm_le_iff_of_nonneg (frobNorm_nonneg (Matrix.of M))]
      intro i
      rw [pi_norm_le_iff_of_nonneg (frobNorm_nonneg (Matrix.of M))]
      intro j
      have hsq : ‖M i j‖ ^ 2 ≤ frobNormSq (Matrix.of M) := by
        have h1 : ‖M i j‖ ^ 2 ≤ ∑ j' : Fin d, ‖M i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin d, ‖M i j'‖ ^ 2 ≤ ∑ i' : Fin d, ∑ j' : Fin d, ‖M i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, ‖M i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      rw [← Real.sqrt_sq (norm_nonneg _), frobNorm]
      exact Real.sqrt_le_sqrt hsq
    exact hnorm_le.trans (hM.trans (le_max_left B 0))
  have hmemK : ∀ k, Matrix.of.symm (ρ_seq (φ k)) ∈ K :=
    fun k => hB_bound (φ k) ((le_max_left N₀ k).trans (hφ_ge k))
  obtain ⟨ρ_lim_raw, _hρlim_K, ψ, hψ_mono, hψ_lim_raw⟩ := hK_compact.tendsto_subseq hmemK
  let ρ_lim : Matrix (Fin d) (Fin d) ℂ := Matrix.of ρ_lim_raw
  have hψ_lim : Tendsto (fun k => ρ_seq (φ (ψ k))) atTop (nhds ρ_lim) := hψ_lim_raw
  -- Limit `ρ_lim` is PSD and satisfies `A ρ_lim = A ρ₀`.
  have hρlim_psd : ρ_lim.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · -- Hermitian limit of Hermitian matrices
      ext i j
      have hH_n : ∀ k, (ρ_seq (φ (ψ k)))ᴴ i j = ρ_seq (φ (ψ k)) i j := fun k => by
        rw [(hPSD (φ (ψ k))).isHermitian.eq]
      have hcont_l : Tendsto (fun k => (ρ_seq (φ (ψ k)))ᴴ i j) atTop (nhds (ρ_limᴴ i j)) := by
        have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => Mᴴ i j) :=
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
        exact (hcont.tendsto ρ_lim).comp hψ_lim
      have hcont_r : Tendsto (fun k => ρ_seq (φ (ψ k)) i j) atTop (nhds (ρ_lim i j)) := by
        have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (hcont.tendsto ρ_lim).comp hψ_lim
      exact tendsto_nhds_unique (by simpa only [hH_n] using hcont_l) hcont_r
    · -- `0 ≤ star x ⬝ᵥ ρ_lim *ᵥ x` (both `re ≥ 0` and `im = 0`)
      have hquad_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => star x ⬝ᵥ M.mulVec x) := by
        unfold dotProduct Matrix.mulVec
        refine continuous_finsetSum _ fun i _ => continuous_const.mul
          (continuous_finsetSum _ fun j _ =>
            ((continuous_apply j).comp
              (continuous_apply i : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i))).mul
              continuous_const)
      have hlim_q := (hquad_cont.tendsto ρ_lim).comp hψ_lim
      have hre_lim : Tendsto (fun k => (star x ⬝ᵥ (ρ_seq (φ (ψ k))).mulVec x).re) atTop
          (nhds ((star x ⬝ᵥ ρ_lim.mulVec x).re)) :=
        (Complex.continuous_re.tendsto _).comp hlim_q
      have him_lim : Tendsto (fun k => (star x ⬝ᵥ (ρ_seq (φ (ψ k))).mulVec x).im) atTop
          (nhds ((star x ⬝ᵥ ρ_lim.mulVec x).im)) :=
        (Complex.continuous_im.tendsto _).comp hlim_q
      have hre_nn : 0 ≤ (star x ⬝ᵥ ρ_lim.mulVec x).re :=
        ge_of_tendsto' hre_lim fun k =>
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPSD (φ (ψ k)))).2 x)).1
      have him_eq : (star x ⬝ᵥ ρ_lim.mulVec x).im = 0 := by
        have h0 : ∀ k, (star x ⬝ᵥ (ρ_seq (φ (ψ k))).mulVec x).im = 0 := fun k =>
          ((Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPSD (φ (ψ k)))).2 x)).2).symm
        exact tendsto_nhds_unique him_lim (by simpa only [h0] using tendsto_const_nhds)
      exact Complex.le_def.mpr ⟨hre_nn, him_eq.symm⟩
  have hρlim_meas : A ρ_lim = A ρ₀ := by
    have hA_cont : Continuous (A : Matrix (Fin d) (Fin d) ℂ → (Fin m → ℂ)) :=
      LinearMap.continuous_of_finiteDimensional A
    have hlim1 : Tendsto (fun k => vecNorm (A (ρ_seq (φ (ψ k))) - A ρ₀)) atTop
        (nhds (vecNorm (A ρ_lim - A ρ₀))) :=
      ((continuous_vecNorm.comp (hA_cont.sub continuous_const)).tendsto ρ_lim).comp hψ_lim
    have hlim2 : Tendsto (fun k => vecNorm (A (ρ_seq (φ (ψ k))) - A ρ₀)) atTop (nhds 0) :=
      hMeas.comp (hφ_tendsto.comp hψ_mono.tendsto_atTop)
    have h0 : vecNorm (A ρ_lim - A ρ₀) = 0 := tendsto_nhds_unique hlim1 hlim2
    exact sub_eq_zero.mp ((vecNorm_eq_zero_iff _).mp h0)
  -- By strict-IC, `ρ_lim = ρ₀`, contradicting `frobNorm (ρ_lim - ρ₀) ≥ η > 0`!
  have hρlim_eq : ρ_lim = ρ₀ := eq_of_mem_feasibleSet_of_unique A ρ₀ huniq ⟨hρlim_psd, hρlim_meas⟩
  have hfrob_lim : Tendsto (fun k => frobNorm (ρ_seq (φ (ψ k)) - ρ₀)) atTop
      (nhds (frobNorm (ρ_lim - ρ₀))) :=
    ((continuous_frobNorm.comp (continuous_id.sub continuous_const)).tendsto ρ_lim).comp hψ_lim
  have hge_eta : η ≤ frobNorm (ρ_lim - ρ₀) := ge_of_tendsto' hfrob_lim fun k => hφ_eta (ψ k)
  rw [hρlim_eq, sub_self, show frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 by simp [frobNorm, frobNormSq]] at hge_eta
  linarith

end ContinuityAndStability

/-- **Sec. II & IV Measurement-Resource Scaling Advantage (`m = O(r d (log d)^k) = o(d²)`)**:
for any constant `C > 0`, fixed rank `r ≥ 1`, and polylog exponent `k : ℕ`:
1. The ratio `C r d (log d)^k / d² → 0` as `d → ∞`, establishing strictly sub-quadratic
   measurement complexity relative to `O(d²)` full state tomography;
2. Consequently, there exists a dimension threshold `d₀` above which `C r d (log d)^k < d²`;
3. For any `1 ≤ r ≤ d`, the real parameter count of rank-`r` Hermitian matrices obeys
   `2 r d - r² ≤ d²` (and `2 r d - r² = O(r d)`). -/
public theorem cs_measurement_scaling_advantage
    (C : ℝ) (hC : 0 < C) (r : ℕ) (k : ℕ) :
    Tendsto (fun d : ℕ => C * (r : ℝ) * (d : ℝ) * (Real.log (d : ℝ)) ^ k / ((d : ℝ) ^ 2))
      atTop (nhds 0) ∧
    (∃ d₀ : ℕ, ∀ d ≥ d₀, C * (r : ℝ) * (d : ℝ) * (Real.log (d : ℝ)) ^ k < (d : ℝ) ^ 2) ∧
    (∀ d : ℕ, r ≤ d → 2 * r * d - r ^ 2 ≤ d ^ 2) := by
  -- From `isLittleO_log_rpow_atTop`: `(log x)^k / x → 0` as `x → ∞`.
  have hlog_pow : Tendsto (fun x : ℝ => (Real.log x) ^ k / x) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) by positivity)
    have hbase : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / ((k : ℝ) + 1))) atTop (nhds 0) :=
      h1.tendsto_div_nhds_zero
    have hpow := hbase.pow k
    by_cases hk : k = 0
    · subst hk
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    · have hzero : ((0 : ℝ) ^ k) = 0 := zero_pow hk
      rw [hzero] at hpow
      -- For `x ≥ 1`, `|(log x)^k / x| ≤ |(log x / x^{1/(k+1)})^k|`.
      have hev : ∀ᶠ x : ℝ in atTop,
          ‖(Real.log x) ^ k / x‖ ≤ ‖(Real.log x / x ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ k‖ := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
        have hxp_pos : 0 < x ^ ((1 : ℝ) / ((k : ℝ) + 1)) := Real.rpow_pos_of_pos hxpos _
        have hpow_le : (x ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ k ≤ x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
          have hexp : 1 / ((k : ℝ) + 1) * (k : ℝ) ≤ 1 := by
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [one_div, inv_mul_eq_div, div_le_one hk1]
            linarith
          calc
            x ^ (1 / ((k : ℝ) + 1) * (k : ℝ)) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx hexp
            _ = x := Real.rpow_one x
        rw [div_pow, Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn k) hxpos.le),
          Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn k) (pow_nonneg hxp_pos.le k))]
        exact div_le_div_of_nonneg_left (pow_nonneg hlog_nn k) (pow_pos hxp_pos k) hpow_le
      have hpow_norm : Tendsto (fun x : ℝ => ‖(Real.log x / x ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ k‖)
          atTop (nhds 0) := by
        simpa only [norm_zero] using hpow.norm
      exact squeeze_zero_norm' hev hpow_norm
  have hnat_log : Tendsto (fun d : ℕ => (Real.log (d : ℝ)) ^ k / (d : ℝ)) atTop (nhds 0) :=
    hlog_pow.comp tendsto_natCast_atTop_atTop
  have hmain : Tendsto (fun d : ℕ => C * (r : ℝ) * (d : ℝ) * (Real.log (d : ℝ)) ^ k / ((d : ℝ) ^ 2))
      atTop (nhds 0) := by
    have hmul : Tendsto (fun d : ℕ => (C * (r : ℝ)) * ((Real.log (d : ℝ)) ^ k / (d : ℝ)))
        atTop (nhds ((C * (r : ℝ)) * 0)) :=
      hnat_log.const_mul (C * (r : ℝ))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd_ne]
  refine ⟨hmain, ?_, ?_⟩
  · have hlt1 : ∀ᶠ d : ℕ in atTop,
        C * (r : ℝ) * (d : ℝ) * (Real.log (d : ℝ)) ^ k / ((d : ℝ) ^ 2) < 1 :=
      (tendsto_order.mp hmain).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hlt1
    obtain ⟨N, hN⟩ := hlt1
    refine ⟨max N 1, fun d hd => ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hd))
      positivity
    exact (div_lt_one hd_pos).mp (hN d ((le_max_left N 1).trans hd))
  · intro d hrd
    have hsq : (d - r) ^ 2 + (2 * r * d - r ^ 2) = d ^ 2 := by
      zify [hrd, show r ^ 2 ≤ 2 * r * d by nlinarith]
      ring
    omega

/-! ## Section 6: Appendix C Erratum Counterexample (`e001`) and Repaired General Equivalence -/

/-- Linear POVM sensing map `A(ρ)_μ = Tr(E_μ ρ)` determined by measurement operators `E : Fin m → Matrix`. -/
public def povmMap {d m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ) where
  toFun M μ := (E μ * M).trace
  map_add' X Y := by ext μ; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by ext μ; simp [Matrix.trace_smul]

/-- **Confirmed Source Erratum `e001` (Appendix C, Lemma 4, Eqs. (C8)–(C9) & Eqs. (C16)–(C17))**:
in Appendix C, the authors deduce from `∑_j u_j E_j = I` and `∑_j E_j = I` that the dual solution
is `u_j = 1`, claiming strong-duality values `p_tr = ∑ f_j - √m ε` (Eqs. (C8)–(C9)),
`p_ls = (∑ f_j - t) / √m` (Eq. (C16)), and exact equivalence of `(C1)` and `(C2)` at
`t = ∑ f_j - √m ε` (Lemma 4, Eq. (C17)).

**Explicit counterexample** (`d = 2, m = 2`, linearly dependent valid POVM `E₀ = E₁ = (1/2) I`,
record `f = (3/2, 1/2)`, noise bound `ε = 1`):
1. `E₀, E₁ ≥ 0` and `E₀ + E₁ = I` (a valid trace-preserving POVM);
2. Every matrix `ρ` (even unconstrained!) with `‖f - A(ρ)‖₂ ≤ 1` satisfies `1 ≤ Re(Tr ρ)` — and
   `ρ* = (1/2) I ≥ 0` attains `Re(Tr ρ*) = 1` and `‖f - A(ρ*)‖₂ = 1` — so the true optimal value
   of `(C1)` is `p_tr = 1`, STRICTLY GREATER than Eqs. (C8)–(C9)'s claimed `∑ f_j - √2 · 1 = 2 - √2 < 1`;
3. At Lemma 4's prescribed `t_claim = 2 - √2`, EVERY matrix `ρ` with `Tr ρ = t_claim` obeys
   `‖f - A(ρ)‖₂ = √(3/2) > 1 = ε`, so EVERY solution of `(C2)` at `t_claim` is **infeasible for
   `(C1)`**, refuting Lemma 4 and Eq. (C17);
4. **Sign bug in Eq. (C16)**: at `t = 3`, Eq. (C16) yields `(∑ f_j - t)/√2 = -1/√2 < 0`, which is
   strictly negative whereas `‖f - A(ρ)‖₂ ≥ 0` (true value `1 > 0`). -/
public theorem erratum_e001_appendixC_lemma4_counterexample :
    let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let A := povmMap E
    let f : Fin 2 → ℂ := ![((3 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    let ε : ℝ := 1
    let ρ_opt : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let t_claim : ℝ := (3 / 2 + 1 / 2) - Real.sqrt 2 * ε
    -- (1) Valid POVM: `E_j ≥ 0` and `∑ E_j = I`.
    (∀ j : Fin 2, (E j).PosSemidef) ∧ (∑ j : Fin 2, E j = 1) ∧
    -- (2) True `(C1)` minimum is `p_tr = 1`, attained at PSD `ρ_opt`, whereas Eq. (C8) claims `2 - √2 < 1`.
    ρ_opt.PosSemidef ∧
    vecNorm (f - A ρ_opt) = ε ∧
    (ρ_opt.trace).re = 1 ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, vecNorm (f - A ρ) ≤ ε → 1 ≤ (ρ.trace).re) ∧
    t_claim < 1 ∧
    -- (3) At Lemma 4's `t_claim`, EVERY matrix with `Tr ρ = t_claim` violates `‖f - A(ρ)‖₂ ≤ ε` (`p_ls = √(3/2) > 1`).
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.trace = (t_claim : ℂ) →
      vecNorm (f - A ρ) = Real.sqrt (3 / 2) ∧ ε < vecNorm (f - A ρ)) ∧
    -- (4) Sign bug in Eq. (C16) at `t = 3`: `(∑ f_j - 3)/√2 < 0` while `‖f - A(ρ)‖₂ ≥ 0` (and equals `1`).
    (((3 / 2 + 1 / 2 : ℝ) - 3) / Real.sqrt 2 < 0 ∧
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.trace = (3 : ℂ) → vecNorm (f - A ρ) = 1) := by
  intro E A f ε ρ_opt t_claim
  have hA_eval : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ∀ j : Fin 2,
      A ρ j = ((1 / 2 : ℝ) : ℂ) * ρ.trace := by
    intro ρ j
    simp [A, povmMap, E, Matrix.trace_smul]
  have hnorm_formula : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      vecNormSq (f - A ρ) =
        ((ρ.trace).re - 2) ^ 2 / 2 + 1 / 2 + ((ρ.trace).im) ^ 2 / 2 := by
    intro ρ
    simp only [vecNormSq, Fin.sum_univ_two, Pi.sub_apply, hA_eval, f, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : ‖((3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * ρ.trace‖ ^ 2 =
        (3 / 2 - (ρ.trace).re / 2) ^ 2 + (-(ρ.trace).im / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]; ring
    have h2 : ‖((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * ρ.trace‖ ^ 2 =
        (1 / 2 - (ρ.trace).re / 2) ^ 2 + (-(ρ.trace).im / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [h1, h2]; ring
  have hhalf_psd : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := Matrix.PosSemidef.one
    have hsmul : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact h1.smul (by norm_num)
  have hsum_E : ∑ j : Fin 2, E j = 1 := by
    rw [Fin.sum_univ_two]
    ext i j
    simp [E]; ring
  have htr_opt : ρ_opt.trace = 1 := by
    simp [ρ_opt, Matrix.trace_smul, Matrix.trace_one]
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun _ => hhalf_psd, hsum_E, hhalf_psd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vecNorm, hnorm_formula, htr_opt]
    simp [ε]; norm_num
  · simp [htr_opt]
  · intro ρ hρ
    have hsq : vecNormSq (f - A ρ) ≤ 1 := by
      rw [← vecNorm_sq]
      have hle : vecNorm (f - A ρ) ≤ 1 := hρ
      nlinarith [vecNorm_nonneg (f - A ρ)]
    rw [hnorm_formula] at hsq
    nlinarith [sq_nonneg (ρ.trace).im]
  · simp only [t_claim, ε]; linarith
  · intro ρ htr
    have hsq : vecNormSq (f - A ρ) = 3 / 2 := by
      rw [hnorm_formula, htr, Complex.ofReal_re, Complex.ofReal_im]
      simp only [t_claim, ε]
      have hdiff : 3 / 2 + 1 / 2 - Real.sqrt 2 * 1 - 2 = -Real.sqrt 2 := by ring
      rw [hdiff, neg_sq, hsq2_sq]; ring
    refine ⟨by rw [vecNorm, hsq], ?_⟩
    rw [vecNorm, hsq, show ε = Real.sqrt 1 by simp [ε]]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · refine ⟨div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)), ?_⟩
    intro ρ htr
    rw [vecNorm, hnorm_formula, htr]
    simp; norm_num

/-- **Repaired Appendix C, Part 1 (Weak-Duality Lower Bounds and Linearly-Independent Attainment)**:
for ANY trace-preserving POVM `∑_j E_j = I` (`m ≥ 1`), real record `f_j`, and real trace `t`:
1. Every matrix `ρ` with `‖f - A ρ‖₂ ≤ ε` satisfies the weak-duality lower bound
   `(∑_j f_j) - √m ε ≤ Re(Tr ρ)` (showing Eq. (C8) is a valid lower bound, not in general tight);
2. Every matrix `ρ` with `Re(Tr ρ) = t` satisfies `|∑_j f_j - t| / √m ≤ ‖f - A ρ‖₂` (fixing
   both the overcompleteness gap and the sign error in Eq. (C16));
3. When `A` is surjective (equivalently `{E_j}` linearly independent), BOTH bounds are attained
   with exact equality! -/
public theorem repaired_appendixC_weak_duality_and_linindep {d m : ℕ} (hm : 1 ≤ m)
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) (hPOVM : ∑ j : Fin m, E j = 1)
    (f : Fin m → ℝ) :
    let A := povmMap E
    let fc : Fin m → ℂ := fun j => (f j : ℂ)
    let sf : ℝ := ∑ j : Fin m, f j
    (∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ),
      vecNorm (fc - A ρ) ≤ ε → sf - Real.sqrt (m : ℝ) * ε ≤ (ρ.trace).re) ∧
    (∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ),
      (ρ.trace).re = t → |sf - t| / Real.sqrt (m : ℝ) ≤ vecNorm (fc - A ρ)) ∧
    (Function.Surjective A →
      (∀ ε : ℝ, 0 ≤ ε → ∃ ρ : Matrix (Fin d) (Fin d) ℂ,
        vecNorm (fc - A ρ) = ε ∧ (ρ.trace).re = sf - Real.sqrt (m : ℝ) * ε) ∧
      (∀ t : ℝ, ∃ ρ : Matrix (Fin d) (Fin d) ℂ,
        (ρ.trace).re = t ∧ vecNorm (fc - A ρ) = |sf - t| / Real.sqrt (m : ℝ))) := by
  intro A fc sf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsum_A : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ∑ j : Fin m, A ρ j = ρ.trace := by
    intro ρ
    calc
      ∑ j : Fin m, A ρ j = ((∑ j : Fin m, E j) * ρ).trace := by
        simp [A, povmMap, Matrix.sum_mul, Matrix.trace_sum]
      _ = ρ.trace := by rw [hPOVM, Matrix.one_mul]
  have hcs_main : ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
      |sf - (ρ.trace).re| ≤ Real.sqrt (m : ℝ) * vecNorm (fc - A ρ) := by
    intro ρ
    have hdiff_eq : sf - (ρ.trace).re = ∑ j : Fin m, ((fc - A ρ) j).re := by
      rw [← Complex.re_sum]
      have hsub : ∑ j : Fin m, (fc - A ρ) j = (sf : ℂ) - ρ.trace := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_A, fc, sf, Complex.ofReal_sum]
      rw [hsub, Complex.sub_re, Complex.ofReal_re]
    have h1 : |sf - (ρ.trace).re| ≤ ∑ j : Fin m, ‖(fc - A ρ) j‖ := by
      rw [hdiff_eq]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => Complex.abs_re_le_norm _)
    have hsq : (∑ j : Fin m, (1 : ℝ) * ‖(fc - A ρ) j‖) ^ 2 ≤
        (∑ _j : Fin m, (1 : ℝ) ^ 2) * vecNormSq (fc - A ρ) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun j => ‖(fc - A ρ) j‖)
    have hnn : 0 ≤ ∑ j : Fin m, ‖(fc - A ρ) j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : ∑ j : Fin m, ‖(fc - A ρ) j‖ ≤ Real.sqrt (m : ℝ) * vecNorm (fc - A ρ) := by
      rw [← Real.sqrt_sq hnn, vecNorm, ← Real.sqrt_mul hm_pos.le]
      apply Real.sqrt_le_sqrt
      simpa using hsq
    exact h1.trans h2
  refine ⟨?_, ?_, ?_⟩
  · intro ρ ε hε
    have h1 := (abs_le.mp (hcs_main ρ)).2
    have h2 := mul_le_mul_of_nonneg_left hε hsqm_pos.le
    linarith
  · intro ρ t ht
    rw [div_le_iff₀ hsqm_pos]
    have h1 := hcs_main ρ
    rw [ht] at h1
    linarith
  · intro hSurj
    refine ⟨?_, ?_⟩
    · intro ε hε
      let target : Fin m → ℂ := fun j => ((f j - ε / Real.sqrt (m : ℝ) : ℝ) : ℂ)
      obtain ⟨ρ, hAρ⟩ := hSurj target
      refine ⟨ρ, ?_, ?_⟩
      · have hsq : vecNormSq (fc - A ρ) = ε ^ 2 := by
          rw [hAρ]
          unfold vecNormSq
          have hterm : ∀ j : Fin m, ‖(fc - target) j‖ ^ 2 = (ε / Real.sqrt (m : ℝ)) ^ 2 := by
            intro j
            have hsub : (fc - target) j = ((ε / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
              simp only [Pi.sub_apply, fc, target]; push_cast; ring
            rw [hsub, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hε hsqm_pos.le)]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, Real.sq_sqrt hm_pos.le]
          field_simp [hm_pos.ne']
        rw [vecNorm, hsq, Real.sqrt_sq hε]
      · have htr : ρ.trace = ∑ j : Fin m, target j := by rw [← hsum_A, hAρ]
        rw [htr, Complex.re_sum]
        simp only [target, Complex.ofReal_re, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (m : ℝ) * (ε / Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) * ε := by
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          calc
            (m : ℝ) * (ε / Real.sqrt (m : ℝ))
                = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (ε / Real.sqrt (m : ℝ)) := by rw [hsq]
            _ = Real.sqrt (m : ℝ) * ε := by field_simp [hsqm_pos.ne']
        rw [heq]
    · intro t
      let δ : ℝ := (sf - t) / (m : ℝ)
      let target : Fin m → ℂ := fun j => ((f j - δ : ℝ) : ℂ)
      obtain ⟨ρ, hAρ⟩ := hSurj target
      refine ⟨ρ, ?_, ?_⟩
      · have htr : ρ.trace = ∑ j : Fin m, target j := by rw [← hsum_A, hAρ]
        rw [htr, Complex.re_sum]
        simp only [target, Complex.ofReal_re, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (m : ℝ) * δ = sf - t := by
          simp only [δ]; field_simp [hm_pos.ne']
        rw [heq]; ring
      · have hsq : vecNormSq (fc - A ρ) = (|sf - t| / Real.sqrt (m : ℝ)) ^ 2 := by
          rw [hAρ]
          unfold vecNormSq
          have hterm : ∀ j : Fin m, ‖(fc - target) j‖ ^ 2 = |δ| ^ 2 := by
            intro j
            have hsub : (fc - target) j = ((δ : ℝ) : ℂ) := by
              simp only [Pi.sub_apply, fc, target]; push_cast; ring
            rw [hsub, Complex.norm_real, Real.norm_eq_abs]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            sq_abs, δ, div_pow, Real.sq_sqrt hm_pos.le]
          field_simp [hm_pos.ne']
        rw [vecNorm, hsq, Real.sqrt_sq (div_nonneg (abs_nonneg _) hsqm_pos.le)]

/-- **Repaired Appendix C, Part 2 (Exact General Equivalence `(C18) ↔ (C19) ↔ (C20)` at the True
Optimal Trace `t = Tr(ρ*)` for ANY Linear Map, ANY Convex Norm `N`, and ANY Convex PSD Set `K`)**:
let `K ⊆ {ρ | ρ.PosSemidef}` be ANY convex set containing `0` (e.g., the full PSD cone `{ρ ≥ 0}`),
let `N : (Fin m → ℂ) → ℝ` be ANY convex norm-like function (`N(θ u + (1-θ) v) ≤ θ N u + (1-θ) N v`),
and suppose `ε < N f` (the nontrivial noisy regime where `ρ = 0` is infeasible).
If `ρ* ∈ K` solves `(C18)` (`min Re(Tr ρ)` subject to `ρ ∈ K, N(f - A ρ) ≤ ε`), then:
1. `(C18)` and `(C20)` (nuclear-norm minimization `min ‖ρ‖_*`) have IDENTICAL objectives on `K`
   and identical minimizer sets;
2. The constraint is active at the optimum: `N(f - A ρ*) = ε`;
3. For EVERY `ρ ∈ K` with `Re(Tr ρ) = Re(Tr ρ*)`, `ε ≤ N(f - A ρ)` (so the optimal value of
   `(C19)` at `t = Re(Tr ρ*)` is exactly `ε`);
4. The minimizer sets of `(C18)`, `(C19)` at `t = Re(Tr ρ*)`, and `(C20)` are **IDENTICAL**! -/
public theorem repaired_eqC18_C19_C20_equivalence {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (f : Fin m → ℂ) (ε : ℝ)
    (N : (Fin m → ℂ) → ℝ)
    (hN_conv : ∀ (u v : Fin m → ℂ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      N ((θ : ℂ) • u + ((1 - θ : ℝ) : ℂ) • v) ≤ θ * N u + (1 - θ) * N v)
    (hNf_gt : ε < N f)
    (K : Set (Matrix (Fin d) (Fin d) ℂ))
    (hK_psd : ∀ ρ ∈ K, ρ.PosSemidef)
    (hK_zero : (0 : Matrix (Fin d) (Fin d) ℂ) ∈ K)
    (hK_conv : ∀ ρ₁ ∈ K, ∀ ρ₂ ∈ K, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((θ : ℂ) • ρ₁ + ((1 - θ : ℝ) : ℂ) • ρ₂) ∈ K)
    {ρ_star : Matrix (Fin d) (Fin d) ℂ}
    (hstar_K : ρ_star ∈ K)
    (hstar_feas : N (f - A ρ_star) ≤ ε)
    (hstar_min : ∀ ρ ∈ K, N (f - A ρ) ≤ ε → (ρ_star.trace).re ≤ (ρ.trace).re) :
    let t_star : ℝ := (ρ_star.trace).re
    -- (1) Active residual at `ρ_star` and lower bound `ε ≤ N (f - A ρ)` for every `ρ ∈ K` with `Tr ρ = t_star`.
    N (f - A ρ_star) = ε ∧
    (∀ ρ ∈ K, (ρ.trace).re = t_star → ε ≤ N (f - A ρ)) ∧
    -- (2) Exact equality of minimizer sets of `(C18)`, `(C19)` at `t = t_star`, and `(C20)`!
    ({ρ ∈ K | N (f - A ρ) ≤ ε ∧ ∀ ρ' ∈ K, N (f - A ρ') ≤ ε → (ρ.trace).re ≤ (ρ'.trace).re} =
     {ρ ∈ K | (ρ.trace).re = t_star ∧ ∀ ρ' ∈ K, (ρ'.trace).re = t_star → N (f - A ρ) ≤ N (f - A ρ')}) ∧
    ({ρ ∈ K | N (f - A ρ) ≤ ε ∧ ∀ ρ' ∈ K, N (f - A ρ') ≤ ε → (ρ.trace).re ≤ (ρ'.trace).re} =
     {ρ ∈ K | N (f - A ρ) ≤ ε ∧ ∀ ρ' ∈ K, N (f - A ρ') ≤ ε → nuclearNorm ρ ≤ nuclearNorm ρ'}) := by
  intro t_star
  -- `0 < t_star`: if `t_star ≤ 0`, since `ρ_star ≥ 0`, `ρ_star = 0`, contradicting `N(f - A ρ_star) ≤ ε < N f`.
  have ht_pos : 0 < t_star := by
    have ht_nn : 0 ≤ t_star := by
      dsimp only [t_star]
      rw [← (nuclearNorm_posSemidef_eq_trace (hK_psd ρ_star hstar_K)).1]
      exact nuclearNorm_nonneg ρ_star
    by_contra hle
    have ht0 : t_star = 0 := le_antisymm (not_lt.mp hle) ht_nn
    have hnuc0 : nuclearNorm ρ_star = 0 := by
      rw [(nuclearNorm_posSemidef_eq_trace (hK_psd ρ_star hstar_K)).1]; exact ht0
    have hfrob0 : frobNorm ρ_star = 0 :=
      le_antisymm ((frobNorm_le_nuclearNorm ρ_star).trans_eq hnuc0) (frobNorm_nonneg ρ_star)
    have hρ0 : ρ_star = 0 := (frobNorm_eq_zero_iff ρ_star).mp hfrob0
    rw [hρ0, map_zero, sub_zero] at hstar_feas
    linarith
  -- Key scaling contradiction lemma: NO `ρ ∈ K` with `(ρ.trace).re = t_star` can have `N (f - A ρ) < ε`.
  have hno_strict : ∀ ρ ∈ K, (ρ.trace).re = t_star → ε ≤ N (f - A ρ) := by
    intro ρ hρK hρtr
    by_contra hlt
    push Not at hlt
    have hgap_pos : 0 < N f - N (f - A ρ) := by linarith
    -- Choose `θ ∈ (0, 1)` close enough to `1` that `θ N(f - A ρ) + (1 - θ) N f ≤ ε`.
    let δ : ℝ := (ε - N (f - A ρ)) / (N f - N (f - A ρ))
    have hδ_pos : 0 < δ := div_pos (by linarith) hgap_pos
    have hδ_lt1 : δ < 1 := (div_lt_one hgap_pos).mpr (by linarith)
    let θ : ℝ := 1 - δ / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
    let ρ' : Matrix (Fin d) (Fin d) ℂ := (θ : ℂ) • ρ + ((1 - θ : ℝ) : ℂ) • 0
    have hρ'_K : ρ' ∈ K := hK_conv ρ hρK 0 hK_zero θ hθ_pos.le hθ_lt1.le
    have hres_eq : f - A ρ' = (θ : ℂ) • (f - A ρ) + ((1 - θ : ℝ) : ℂ) • f := by
      simp only [ρ', smul_zero, add_zero, map_smul, smul_sub]
      ext μ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hρ'_feas : N (f - A ρ') ≤ ε := by
      rw [hres_eq]
      have hconv := hN_conv (f - A ρ) f θ hθ_pos.le hθ_lt1.le
      have hcalc : θ * N (f - A ρ) + (1 - θ) * N f = N (f - A ρ) + (δ / 2) * (N f - N (f - A ρ)) := by
        simp only [θ]; ring
      have hδ_eq : δ * (N f - N (f - A ρ)) = ε - N (f - A ρ) :=
        div_mul_cancel₀ _ hgap_pos.ne'
      linarith
    have hρ'_tr : (ρ'.trace).re = θ * t_star := by
      simp only [ρ', smul_zero, add_zero, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hρtr]
    have hmin_le := hstar_min ρ' hρ'_K hρ'_feas
    rw [hρ'_tr] at hmin_le
    nlinarith
  have hactive : N (f - A ρ_star) = ε := le_antisymm hstar_feas (hno_strict ρ_star hstar_K rfl)
  refine ⟨hactive, hno_strict, ?_, ?_⟩
  · -- Equivalence `(C18) = (C19)` at `t = t_star`.
    ext ρ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hρK, hρfeas, hρmin⟩
      have htr_eq : (ρ.trace).re = t_star :=
        le_antisymm (hρmin ρ_star hstar_K hstar_feas) (hstar_min ρ hρK hρfeas)
      refine ⟨hρK, htr_eq, fun ρ' hρ'K hρ'tr => ?_⟩
      exact hρfeas.trans (hno_strict ρ' hρ'K hρ'tr)
    · rintro ⟨hρK, hρtr, hρmin⟩
      have hfeas : N (f - A ρ) ≤ ε := by
        calc
          N (f - A ρ) ≤ N (f - A ρ_star) := hρmin ρ_star hstar_K rfl
          _ = ε := hactive
      refine ⟨hρK, hfeas, fun ρ' hρ'K hρ'feas => ?_⟩
      rw [hρtr]
      exact hstar_min ρ' hρ'K hρ'feas
  · -- Equivalence `(C18) = (C20)` since `nuclearNorm ρ = (ρ.trace).re` on `K ⊆ PSD`.
    ext ρ
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hρK, hρfeas, hρmin⟩
    · refine ⟨hρK, hρfeas, fun ρ' hρ'K hρ'feas => ?_⟩
      rw [(nuclearNorm_posSemidef_eq_trace (hK_psd ρ hρK)).1,
        (nuclearNorm_posSemidef_eq_trace (hK_psd ρ' hρ'K)).1]
      exact hρmin ρ' hρ'K hρ'feas
    · refine ⟨hρK, hρfeas, fun ρ' hρ'K hρ'feas => ?_⟩
      rw [← (nuclearNorm_posSemidef_eq_trace (hK_psd ρ hρK)).1,
        ← (nuclearNorm_posSemidef_eq_trace (hK_psd ρ' hρ'K)).1]
      exact hρmin ρ' hρ'K hρ'feas

end QatlibQuantumMeasurement.Papers.PosCompressed15
