module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.CSQST10

open scoped ComplexOrder Matrix

/-!
# Pauli expectations, nuclear-norm recovery, and rank-`r` error bounds

Formalization of the algebraic and convex-geometric backbone of
*Quantum state tomography via compressed sensing* by D. Gross, Y.-K. Liu,
S. T. Flammia, S. Becker and J. Eisert (arXiv:0909.3304v4, 16 Aug 2010):

* normalization and orthogonality of the Pauli operator basis
  (`tr (w(a) w(b)) = d δ_{ab}`, `d = 2^n`),
* the trace-norm / Frobenius-norm optimality (dual-certificate) condition for
  low-rank matrix recovery, i.e. feasibility and uniqueness for the program (1),
* the Frobenius-to-trace-norm error propagation inequality for rank-`r` states
  used in Observation 1,
* the scalar geometric decay behind the golfing scheme, Eq. (4) and Eq. (5).
-/

/-! ## 1. The Pauli operator basis: normalization and orthogonality -/

/-- The four single-qubit Pauli matrices, indexed by `0 = 1`, `1 = σx`, `2 = σy`,
`3 = σz` (0909.3304v4, Sec. "Matrix recovery using Pauli measurements"). -/
public def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Hilbert–Schmidt inner product `tr (A B)` on square complex matrices
(0909.3304v4, footnote [17]). -/
public noncomputable def hsInner {m : Type*} [Fintype m] (A B : Matrix m m ℂ) : ℂ :=
  ∑ x, ∑ y, A x y * B y x

/-- `hsInner A B` is the trace of the matrix product `A * B` (0909.3304v4,
footnote [17]). -/
public theorem hsInner_eq_trace {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    hsInner A B = Matrix.trace (A * B) := by
  simp [hsInner, Matrix.trace, Matrix.mul_apply]

/-- The Hilbert–Schmidt inner product is symmetric (0909.3304v4, footnote [17]). -/
public theorem hsInner_comm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    hsInner A B = hsInner B A := by
  calc hsInner A B = ∑ x, ∑ y, A x y * B y x := rfl
    _ = ∑ y, ∑ x, A x y * B y x := Finset.sum_comm
    _ = ∑ y, ∑ x, B y x * A x y :=
          Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ = hsInner B A := rfl

/-- Index bookkeeping for the single-qubit Pauli labels of 0909.3304v4,
Sec. "Matrix recovery using Pauli measurements": every element of `Fin 2` is
`0` or `1`. -/
public theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hle : x.val ≤ 1 := Nat.lt_succ_iff.mp x.isLt
  rcases Nat.lt_or_eq_of_le hle with h0 | h1
  · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
  · exact Or.inr (Fin.ext h1)

/-- Index bookkeeping for the single-qubit Pauli labels of 0909.3304v4,
Sec. "Matrix recovery using Pauli measurements": the four labels are
`0, 1, 2, 3`. -/
public theorem fin4_cases (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  have hle : p.val ≤ 3 := Nat.lt_succ_iff.mp p.isLt
  rcases Nat.lt_or_eq_of_le hle with h3 | h3
  · have hle2 : p.val ≤ 2 := Nat.lt_succ_iff.mp h3
    rcases Nat.lt_or_eq_of_le hle2 with h2 | h2
    · have hle1 : p.val ≤ 1 := Nat.lt_succ_iff.mp h2
      rcases Nat.lt_or_eq_of_le hle1 with h1 | h1
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h1))
      · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h3)))

/-- The label `0` is the identity of the Pauli basis (0909.3304v4,
Sec. "Matrix recovery using Pauli measurements"). -/
public theorem pauli1_zero : pauli1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Each single-qubit Pauli matrix is Hermitian, as required for it to be an
observable (0909.3304v4, Sec. "Matrix recovery using Pauli measurements"). -/
public theorem pauli1_hermitian (p : Fin 4) : (pauli1 p)ᴴ = pauli1 p := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    refine Matrix.ext ?_ <;>
    intro x y <;>
    rcases fin2_cases x with rfl | rfl <;>
    rcases fin2_cases y with rfl | rfl <;>
    simp [pauli1, Matrix.conjTranspose_apply, Complex.conj_I]

/-- The three non-identity single-qubit Pauli matrices are traceless
(0909.3304v4, footnote [17]: the Pauli basis is orthogonal to the identity). -/
public theorem pauli1_trace_eq_zero (p : Fin 4) (hp : p ≠ 0) :
    Matrix.trace (pauli1 p) = 0 := by
  have h : p = 1 ∨ p = 2 ∨ p = 3 := by
    rcases fin4_cases p with h | h | h | h
    · exact absurd h hp
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases h with rfl | rfl | rfl <;>
    simp [pauli1, Matrix.trace, Fin.sum_univ_two]

/-- Orthonormality of the single-qubit Pauli basis:
`tr (σ_p σ_q) = 2 δ_{pq}` (0909.3304v4, Sec. "Matrix recovery using Pauli
measurements" and footnote [17]). -/
public theorem pauli1_hsInner (p q : Fin 4) :
    hsInner (pauli1 p) (pauli1 q) = if p = q then (2 : ℂ) else 0 := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    (simp [hsInner, pauli1, Fin.sum_univ_two, Complex.I_mul_I]; try norm_num)

/-- The single-qubit orthonormality relation in the explicit entrywise form
`∑_{x,y} σ_p(x,y) σ_q(y,x) = 2 δ_{pq}` (0909.3304v4, footnote [17]). -/
public theorem pauli1_orthogonal_sum (p q : Fin 4) :
    (∑ x : Fin 2, ∑ y : Fin 2, pauli1 p x y * pauli1 q y x)
      = if p = q then (2 : ℂ) else 0 := by
  simpa [hsInner] using pauli1_hsInner p q

/-! ### Tensor products: `n`-qubit Pauli operators -/

/-- Interchange of a double sum with a product over a finite index: this is the
entrywise form of the tensor-product factorization `w(a) = ⊗_i σ_{a i}`
(0909.3304v4, Sec. "Matrix recovery using Pauli measurements"). -/
public theorem sum_pi_prod {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (F : ι → V → V → ℂ) :
    (∑ x : ι → V, ∑ y : ι → V, ∏ i, F i (x i) (y i))
      = ∏ i, ∑ x : V, ∑ y : V, F i x y := by
  calc
    (∑ x : ι → V, ∑ y : ι → V, ∏ i, F i (x i) (y i))
        = ∑ x : ι → V, ∏ i, ∑ y : V, F i (x i) y := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact (Fintype.prod_sum (fun i (y : V) => F i (x i) y)).symm
    _ = ∏ i, ∑ x : V, ∑ y : V, F i x y :=
          (Fintype.prod_sum (fun i (x : V) => ∑ y : V, F i x y)).symm

/-- A product of Kronecker deltas over a finite index: the product is `c ^ n` when
all labels agree and `0` otherwise (0909.3304v4, Sec. "Matrix recovery using
Pauli measurements"). -/
public theorem prod_ite_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → Fin 4) (c : ℂ) :
    (∏ i, if f i = g i then c else 0)
      = if f = g then c ^ Fintype.card ι else 0 := by
  classical
  by_cases h : f = g
  · subst h
    simp
  · have hex : ∃ i, f i ≠ g i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j, if f j = g j then c else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero, h]

/-- The `n`-qubit Pauli operator `w(a) = ⊗_i σ_{a i}` in entrywise form
(0909.3304v4, Sec. "Matrix recovery using Pauli measurements"). -/
public def pauliW {ι V : Type*} [Fintype ι] (P : Fin 4 → Matrix V V ℂ) (a : ι → Fin 4)
    (x y : ι → V) : ℂ :=
  ∏ i, P (a i) (x i) (y i)

/-- Orthonormality transfers to tensor products with normalization raised to the
number of factors: if `tr (P_p P_q) = c δ_{pq}` then
`tr (w(a) w(b)) = c ^ n δ_{ab}` (0909.3304v4, Sec. "Matrix recovery using Pauli
measurements"). -/
public theorem pauliW_hsInner {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (P : Fin 4 → Matrix V V ℂ) (c : ℂ)
    (hP : ∀ p q : Fin 4,
      (∑ x : V, ∑ y : V, P p x y * P q y x) = if p = q then c else 0)
    (a b : ι → Fin 4) :
    hsInner (pauliW P a) (pauliW P b)
      = if a = b then c ^ Fintype.card ι else 0 := by
  have hmul : ∀ x y : ι → V,
      pauliW P a x y * pauliW P b y x
        = ∏ i, P (a i) (x i) (y i) * P (b i) (y i) (x i) := by
    intro x y
    simp only [pauliW, ← Finset.prod_mul_distrib]
  simp only [hsInner, hmul]
  rw [sum_pi_prod (fun i (x y : V) => P (a i) x y * P (b i) y x)]
  rw [Finset.prod_congr rfl (fun i _ => hP (a i) (b i))]
  exact prod_ite_eq_const a b c

/-- Normalization and orthogonality of the `n`-qubit Pauli basis:
`tr (w(a) w(b)) = d δ_{ab}` with `d = 2^n` (0909.3304v4, Sec. "Matrix recovery
using Pauli measurements"). -/
public theorem pauliW_pauli1_hsInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Fin 4) :
    hsInner (pauliW pauli1 a) (pauliW pauli1 b)
      = if a = b then (2 : ℂ) ^ Fintype.card ι else 0 :=
  pauliW_hsInner (V := Fin 2) pauli1 2 pauli1_orthogonal_sum a b

/-- The squared normalization of each `n`-qubit Pauli operator:
`tr (w(a) w(a)) = 2^n` (0909.3304v4, footnote [17]). -/
public theorem pauliW_pauli1_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → Fin 4) :
    hsInner (pauliW pauli1 a) (pauliW pauli1 a) = (2 : ℂ) ^ Fintype.card ι := by
  rw [pauliW_pauli1_hsInner]
  simp

/-! ## 2. Density matrices: the feasible set of Eq. (1) -/

/-- A density matrix: positive semidefinite with unit trace, i.e. the feasible set
of the tomography program (0909.3304v4, Eq. (1)). -/
public def IsDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Eq. (1), `tr σ = 1`: every density matrix has unit trace (0909.3304v4,
Eq. (1)). -/
public theorem trace_eq_one_of_isDensityMatrix {m : Type*} [Fintype m]
    [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : IsDensityMatrix ρ) :
    Matrix.trace ρ = 1 := hρ.2

/-! ## 3. Nuclear-norm minimisation: feasibility and uniqueness -/

/-- A strict subgradient of the norm `n` at `ρ`: every nonzero deviation `Δ`
satisfies `n (ρ + Δ) > n ρ + ⟨Y, Δ⟩` (0909.3304v4, proof of Theorem 1,
"constructing a strict subgradient Y for the norm"). -/
public def IsStrictSubgradient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : E → ℝ) (Y : E →ₗ[ℝ] ℝ) (ρ : E) : Prop :=
  ∀ Δ : E, Δ ≠ 0 → n ρ + Y Δ < n (ρ + Δ)

/-- If the dual certificate `Y` lies in the range of the adjoint of the sampling
operator `R`, then `Y` annihilates `ker R`: this is the step `tr Y Δ = 0`
whenever `R Δ = 0` in the proof of Theorem 1 (0909.3304v4, proof of Theorem 1). -/
public theorem dualCertificate_apply_eq_zero {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {R : E →ₗ[ℝ] F}
    {Y : E →ₗ[ℝ] ℝ} {y : F →ₗ[ℝ] ℝ} (hY : Y = y.comp R) {Δ : E}
    (hΔ : R Δ = 0) : Y Δ = 0 := by
  rw [hY]
  simp [LinearMap.comp_apply, hΔ]

/-- If the norm strictly increases along every nonzero null-space direction of
the sampling operator `R`, then every feasible point whose norm is no larger than
`n ρ` coincides with `ρ` (0909.3304v4, proof of Theorem 1). -/
public theorem eq_of_strict_on_kernel {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {n : E → ℝ} {R : E →ₗ[ℝ] F}
    {ρ : E} (h : ∀ Δ : E, Δ ≠ 0 → R Δ = 0 → n ρ < n (ρ + Δ))
    {σ : E} (hR : R σ = R ρ) (hn : n σ ≤ n ρ) : σ = ρ := by
  by_contra hne
  have hΔ : σ - ρ ≠ 0 := sub_ne_zero.mpr hne
  have hRΔ : R (σ - ρ) = 0 := by rw [map_sub, hR, sub_self]
  have hlt : n ρ < n σ := by
    have h' := h (σ - ρ) hΔ hRΔ
    rwa [show ρ + (σ - ρ) = σ by rw [add_comm, sub_add_cancel]] at h'
  linarith

/-- Theorem 1, uniqueness step: if a strict subgradient `Y` of the trace norm at
`ρ` lies in the range of the adjoint of the sampling operator `R`, then `ρ` is
the unique feasible point of minimal norm, i.e. the unique solution of the convex
program (1) (0909.3304v4, Eq. (1) and proof of Theorem 1). -/
public theorem unique_minimiser_of_strictSubgradient {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {n : E → ℝ} {R : E →ₗ[ℝ] F}
    {Y : E →ₗ[ℝ] ℝ} {y : F →ₗ[ℝ] ℝ} {ρ : E}
    (hY : Y = y.comp R) (hsub : IsStrictSubgradient n Y ρ)
    {σ : E} (hR : R σ = R ρ) (hn : n σ ≤ n ρ) : σ = ρ := by
  refine eq_of_strict_on_kernel ?_ hR hn
  intro Δ hΔ hRΔ
  have hYΔ : Y Δ = 0 := dualCertificate_apply_eq_zero hY hRΔ
  have h' := hsub Δ hΔ
  rwa [hYΔ, add_zero] at h'

/-- Feasible minimiser of the nuclear-norm program `min n σ` subject to
`R σ = R ρ` (0909.3304v4, Eq. (1)). -/
public def IsFeasibleMinimiser {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (n : E → ℝ) (R : E →ₗ[ℝ] F) (ρ σ : E) : Prop :=
  R σ = R ρ ∧ ∀ τ : E, R τ = R ρ → n σ ≤ n τ

/-- A feasible minimiser of (1) coincides with `ρ` once the norm is strict on the
null space of `R` (0909.3304v4, Eq. (1) and proof of Theorem 1). -/
public theorem eq_of_isFeasibleMinimiser {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {n : E → ℝ} {R : E →ₗ[ℝ] F}
    {ρ σ : E} (hσ : IsFeasibleMinimiser n R ρ σ)
    (h : ∀ Δ : E, Δ ≠ 0 → R Δ = 0 → n ρ < n (ρ + Δ)) : σ = ρ :=
  eq_of_strict_on_kernel h hσ.1 (hσ.2 ρ rfl)

/-- The solution set of the convex program (1) is the singleton `{ρ}` under the
strict null-space condition (0909.3304v4, Eq. (1) and proof of Theorem 1). -/
public theorem solutionSet_eq_singleton {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {n : E → ℝ} {R : E →ₗ[ℝ] F}
    {ρ : E} (h : ∀ Δ : E, Δ ≠ 0 → R Δ = 0 → n ρ < n (ρ + Δ)) :
    {σ : E | R σ = R ρ ∧ n σ ≤ n ρ} = {ρ} := by
  ext σ
  constructor
  · rintro ⟨hR, hn⟩
    exact eq_of_strict_on_kernel h hR hn
  · intro hσ
    have hσ' : σ = ρ := by simpa using hσ
    subst hσ'
    exact ⟨rfl, le_refl _⟩

/-- Eq. (1) is feasible: the true state `ρ` satisfies its own constraints
(0909.3304v4, Eq. (1)). -/
public theorem exists_feasible {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (R : E →ₗ[ℝ] F) (ρ : E) :
    ∃ σ : E, R σ = R ρ :=
  ⟨ρ, rfl⟩

/-! ## 4. Trace-norm duality and the rank-`r` Frobenius bound -/

/-- The sign of a real number, used as the dual certificate `Y = sign(σ)` of the
trace norm (0909.3304v4, proof of Theorem 1). -/
public noncomputable def signum (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

/-- The elementary subgradient inequality `|a| + sign(a) · b ≤ |a + b|`
(0909.3304v4, proof of Theorem 1). -/
public theorem abs_add_ge_signum_mul (a b : ℝ) :
    |a| + signum a * b ≤ |a + b| := by
  classical
  by_cases ha : 0 ≤ a
  · have h1 : |a| = a := abs_of_nonneg ha
    have h2 : signum a = 1 := by simp [signum, ha]
    rw [h1, h2, one_mul]
    exact le_abs_self (a + b)
  · have hlt : a < 0 := lt_of_not_ge ha
    have h1 : |a| = -a := abs_of_neg hlt
    have h2 : signum a = -1 := by simp [signum, ha]
    rw [h1, h2]
    have h3 : -a + -1 * b = -(a + b) := by ring
    rw [h3]
    exact neg_le_abs (a + b)

/-- The trace norm is bounded below by pairing with its subgradient `sign(σ)`:
`‖σ‖_tr + ∑_i sign(σ_i) δ_i ≤ ‖σ + δ‖_tr` (0909.3304v4, proof of Theorem 1). -/
public theorem traceNorm_add_ge_subgradient {ι : Type*} [Fintype ι] (σ δ : ι → ℝ) :
    (∑ i, |σ i|) + ∑ i, signum (σ i) * δ i ≤ ∑ i, |σ i + δ i| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_ge_signum_mul (σ i) (δ i)

/-- Trace norm of a vector of singular values. -/
public noncomputable def singularTraceNorm {ι : Type*} [Fintype ι] (σ : ι → ℝ) : ℝ :=
  ∑ i, |σ i|

/-- Frobenius norm of a vector of singular values. -/
public noncomputable def singularFrobeniusNorm {ι : Type*} [Fintype ι] (σ : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, σ i ^ 2)

/-- Rank, i.e. the number of nonzero singular values. -/
public noncomputable def singularRank {ι : Type*} [Fintype ι] (σ : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i => σ i ≠ 0).card

/-- For a matrix with at most `r` nonzero singular values,
`‖X‖_tr ≤ √r ‖X‖_F` (Cauchy–Schwarz on the singular values; 0909.3304v4,
Eq. (3) and Observation 1). -/
public theorem traceNorm_le_sqrt_rank_mul_frobenius {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (r : ℕ) (hr : singularRank σ ≤ r) :
    singularTraceNorm σ ≤ Real.sqrt r * singularFrobeniusNorm σ := by
  classical
  set s := Finset.univ.filter (fun i => σ i ≠ 0) with hs
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  have hcard_nat : s.card ≤ r := by
    simpa [hs, singularRank] using hr
  have hout : ∀ i, i ∉ s → σ i = 0 := by
    intro i hi
    by_contra hne
    exact hi (by simp [hs, hne])
  have hsum_abs : ∑ i, |σ i| = ∑ i ∈ s, |σ i| := by
    refine (Finset.sum_subset hsub ?_).symm
    intro i _ hi
    simp [hout i hi]
  have hsum_sq : ∑ i, σ i ^ 2 = ∑ i ∈ s, σ i ^ 2 := by
    refine (Finset.sum_subset hsub ?_).symm
    intro i _ hi
    simp [hout i hi]
  have hnonneg : 0 ≤ ∑ i ∈ s, |σ i| := Finset.sum_nonneg fun i _ => abs_nonneg (σ i)
  have hcs : (∑ i ∈ s, |σ i|) ^ 2 ≤ (∑ i ∈ s, |σ i| ^ 2) * (s.card : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |σ i|) (fun _ => (1 : ℝ))
  have hle : (∑ i ∈ s, |σ i| ^ 2) ≤ ∑ i, σ i ^ 2 := by
    rw [hsum_sq]
    exact Finset.sum_le_sum fun i _ => by simp [sq_abs]
  have hcard : (s.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_nat
  have hsq : (∑ i ∈ s, |σ i|) ^ 2 ≤ (r : ℝ) * ∑ i, σ i ^ 2 := by
    calc (∑ i ∈ s, |σ i|) ^ 2
        ≤ (∑ i ∈ s, |σ i| ^ 2) * (s.card : ℝ) := hcs
      _ ≤ (∑ i, σ i ^ 2) * (r : ℝ) :=
          mul_le_mul hle hcard (by positivity)
            (Finset.sum_nonneg fun i _ => sq_nonneg (σ i))
      _ = (r : ℝ) * ∑ i, σ i ^ 2 := by ring
  calc singularTraceNorm σ = ∑ i ∈ s, |σ i| := hsum_abs
    _ = Real.sqrt ((∑ i ∈ s, |σ i|) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((r : ℝ) * ∑ i, σ i ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (r : ℝ) * Real.sqrt (∑ i, σ i ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt r * singularFrobeniusNorm σ := rfl

/-- Observation 1 (error propagation): a rank-`r` error whose Frobenius norm is at
most `ε` has trace norm at most `√r · ε` (0909.3304v4, Observation 1). -/
public theorem traceNorm_le_sqrt_rank_mul_of_frobenius_le {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (r : ℕ) (ε : ℝ) (hr : singularRank σ ≤ r)
    (hε : singularFrobeniusNorm σ ≤ ε) :
    singularTraceNorm σ ≤ Real.sqrt r * ε := by
  calc singularTraceNorm σ ≤ Real.sqrt r * singularFrobeniusNorm σ :=
        traceNorm_le_sqrt_rank_mul_frobenius σ r hr
    _ ≤ Real.sqrt r * ε := mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg r)

/-- The reconstruction error `σ* - ρ_t` of Observation 1 is a difference of two
rank-`r` states, hence has rank at most `2r`; accordingly
`‖σ* - ρ_t‖_tr ≤ √(2r) ‖σ* - ρ_t‖_F` (0909.3304v4, Observation 1). -/
public theorem traceNorm_le_sqrt_two_rank_mul_frobenius {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (r : ℕ) (hr : singularRank σ ≤ 2 * r) :
    singularTraceNorm σ ≤ Real.sqrt (2 * r) * singularFrobeniusNorm σ := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    traceNorm_le_sqrt_rank_mul_frobenius σ (2 * r) hr

/-- Trace distance, half the trace norm (0909.3304v4, Fig. 1 and the discussion
of fidelity versus trace distance). -/
public noncomputable def traceDistance {ι : Type*} [Fintype ι] (σ : ι → ℝ) : ℝ :=
  singularTraceNorm σ / 2

/-- Trace-distance version of the rank-`r` Frobenius bound (0909.3304v4,
Observation 1). -/
public theorem traceDistance_le_half_sqrt_rank_mul_frobenius {ι : Type*}
    [Fintype ι] (σ : ι → ℝ) (r : ℕ) (hr : singularRank σ ≤ r) :
    traceDistance σ ≤ Real.sqrt r / 2 * singularFrobeniusNorm σ := by
  have hmain : singularTraceNorm σ ≤ Real.sqrt r * singularFrobeniusNorm σ :=
    traceNorm_le_sqrt_rank_mul_frobenius σ r hr
  rw [traceDistance]
  nlinarith [hmain]

/-! ## 5. The golfing scheme: geometric decay and sample complexity -/

/-- The golfing-scheme recursion `‖X_{i+1}‖ ≤ (1/2) ‖X_i‖` gives
`‖X_i‖ ≤ 2^{-i} ‖X_0‖` (0909.3304v4, Eq. (4) and the estimate following it). -/
public theorem geometric_decay {x : ℕ → ℝ}
    (hstep : ∀ i, x (i + 1) ≤ (1 / 2) * x i) :
    ∀ i : ℕ, x i ≤ (1 / 2 : ℝ) ^ i * x 0 := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
      calc x (k + 1) ≤ (1 / 2) * x k := hstep k
        _ ≤ (1 / 2) * ((1 / 2) ^ k * x 0) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2) ^ (k + 1) * x 0 := by rw [pow_succ]; ring

/-- Eq. (5) of 0909.3304v4: the off-support part of the golfing-scheme dual
certificate obeys `‖P_{T⊥} Y‖ ≤ (1/4) ∑_j 2^{-j} < 1/2`. -/
public theorem golfing_tail_lt_half (l : ℕ) :
    (∑ j ∈ Finset.range l, (1 / 4 : ℝ) * (1 / 2) ^ j) < 1 / 2 := by
  have hgeom : (∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2) ^ l := by
    have h := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) l
    rw [h]
    ring
  have hpos : 0 < (1 / 2 : ℝ) ^ l := pow_pos (by norm_num) l
  calc (∑ j ∈ Finset.range l, (1 / 4 : ℝ) * (1 / 2) ^ j)
      = (1 / 4) * ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
    _ = (1 / 4) * (2 - 2 * (1 / 2) ^ l) := by rw [hgeom]
    _ < 1 / 2 := by linarith

/-- Sample-complexity arithmetic of the golfing scheme: `2^l ≥ 2 d² √r` implies
`2 d² (√r / 2^l) ≤ 1`, i.e. the first bound in Eq. (3) (0909.3304v4, proof of
Theorem 1). -/
public theorem golfing_precision {r d l : ℕ}
    (hl : 2 * (d : ℝ) ^ 2 * Real.sqrt r ≤ 2 ^ l) :
    2 * (d : ℝ) ^ 2 * (Real.sqrt r / 2 ^ l) ≤ 1 := by
  have hB : (0 : ℝ) < 2 ^ l := by positivity
  calc 2 * (d : ℝ) ^ 2 * (Real.sqrt r / 2 ^ l)
      = 2 * (d : ℝ) ^ 2 * Real.sqrt r / 2 ^ l := by ring
    _ ≤ 1 := by
        rw [div_le_one hB]
        exact hl
