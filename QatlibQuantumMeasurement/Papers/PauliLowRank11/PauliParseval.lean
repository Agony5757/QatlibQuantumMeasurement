module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal low-rank matrix recovery from Pauli measurements

Algebraic core of

  Yi-Kai Liu,
  *Universal low-rank matrix recovery from Pauli measurements*,
  arXiv:1103.2816v1.

For a family `P : σ → Matrix ι ι ℂ` of measurement operators the file formalizes

* the matrix trace `mtrace` and the Hilbert–Schmidt inner product `(A, B) = Tr(A† B)`,
  together with the Frobenius energy `‖X‖₂² = (X, X)`;
* the orthonormality of the Pauli basis, `Tr(P_a† P_b) = d δ_ab`, and the Parseval
  energy identity `∑_P |Tr(P X)|² = d Tr(X† X)`;
* the restricted-isometry quadratic-form algebra of Eqs. (14)–(16) and the quadratic
  inequality of Eqs. (23)–(24);
* the deterministic null-space / cone uniqueness criterion for matrix recovery under
  the RIP of Eq. (6), and the sampling coefficients of Eq. (2).

Main results:

* `parseval_pauli`: `∑ a, (P a, X) conj (P a, X) = d * (X, X)`, i.e.
  `∑_P |Tr(P X)|² = d Tr(X† X)`.
* `hsPair_eq_mtrace`: the Hilbert–Schmidt form is `Tr(A† B)`.
* `rip_of_quadratic_bound`: Eq. (16) implies the RIP bound of Eq. (14).
* `quadratic_ineq_bound`: Eq. (23) implies `E₀ ≤ C₀² + C₀`, the bound on the larger
  root in Eq. (24).
* `recovery_unique_of_rip`: measurement feasibility plus the RIP lower bound on the
  cone forces `X = M`.
-/

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11

@[expose] public section

open scoped Matrix

/-! ## Trace, Hilbert–Schmidt inner product and Frobenius energy -/

/-- The matrix trace `Tr M = ∑ i, M i i`, the trace appearing in the measurement
coefficients `Tr(S_i* X)` of Eq. (2) of 1103.2816v1. -/
public def mtrace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℂ :=
  ∑ i, M i i

/-- The formal trace `mtrace` is Mathlib's `Matrix.trace`, so it is the matrix trace
`Tr` of Sec. 1 of 1103.2816v1. -/
public theorem mtrace_eq_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    mtrace M = M.trace := by
  simp [mtrace, Matrix.trace]

/-- The Hilbert–Schmidt inner product `(A, B) = Tr(A† B) = ∑ i j, conj(A i j) * B i j`
of Sec. 1 of 1103.2816v1, the inner product of the measurement coefficients of
Eq. (2) and of the RIP condition (6). -/
public def hsPair {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ j, star (A i j) * B i j

/-- Entry form of the Hilbert–Schmidt inner product of Sec. 1 of 1103.2816v1. -/
public theorem hsPair_apply {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsPair A B = ∑ i, ∑ j, star (A i j) * B i j := rfl

/-- The squared Frobenius norm `‖X‖₂² = (X, X) = Tr(X† X)` of Sec. 1 of
1103.2816v1. -/
public def frobSq {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℂ :=
  hsPair X X

/-- Entry form of the squared Frobenius norm of Sec. 1 of 1103.2816v1. -/
public theorem frobSq_apply {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    frobSq X = ∑ i, ∑ j, star (X i j) * X i j := rfl

/-- The Hilbert–Schmidt inner product is `Tr(A† B)`, the trace form of Sec. 1 of
1103.2816v1. -/
public theorem hsPair_eq_mtrace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsPair A B = mtrace (Aᴴ * B) := by
  have h : mtrace (Aᴴ * B) = ∑ i, ∑ j, star (A j i) * B j i := by
    simp [mtrace, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Finset.sum_comm

/-- The Hilbert–Schmidt inner product is conjugate-symmetric, `conj (A, B) = (B, A)`;
this is the Hermiticity of `(A, B) = Tr(A† B)` used in Sec. 1 and Sec. 3.1 of
1103.2816v1. -/
public theorem hsPair_conj_symm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    star (hsPair A B) = hsPair B A := by
  simp only [hsPair, star_sum, star_mul, star_star]

/-- The Frobenius energy `(X, X)` is real, `conj (X, X) = (X, X)`; this is the
real-valued squared 2-norm `‖X‖₂²` entering the RIP condition (6) of 1103.2816v1. -/
public theorem frobSq_conj {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    star (frobSq X) = frobSq X := by
  simpa [frobSq] using hsPair_conj_symm X X

/-- `Tr(X† X) = ‖X‖₂²`, the energy on the right-hand side of the Parseval identity of
Sec. 1 of 1103.2816v1. -/
public theorem frobSq_eq_mtrace {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    frobSq X = mtrace (Xᴴ * X) := by
  simpa [frobSq] using hsPair_eq_mtrace X X

/-! ## Orthonormality of the Pauli basis and Parseval energy conservation -/

/-- Eq. (1) of 1103.2816v1 in the extremal incoherent case `K = 1`: every element of a
scaled-orthonormal Pauli-type basis has Hilbert–Schmidt energy `Tr(P_a† P_a) = d`, so
the normalized elements `P_a/√d` have unit Frobenius norm. -/
public theorem basis_element_energy {ι σ : Type*} [Fintype ι]
    (P : σ → Matrix ι ι ℂ) (d : ℂ) (hdiag : ∀ a, hsPair (P a) (P a) = d) (a : σ) :
    frobSq (P a) = d := by
  simpa [frobSq] using hdiag a

/-- The orthogonality relations `Tr(P_a† P_b) = d δ_ab` of the Pauli basis (Sec. 1 of
1103.2816v1) in coefficient form: `∑ b, (P_a, P_b) * (P_b, X) = d * (P_a, X)`. -/
public theorem coeff_orthogonality {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : σ → Matrix ι ι ℂ) (d : ℂ)
    (hdiag : ∀ a, hsPair (P a) (P a) = d)
    (hoff : ∀ a b, a ≠ b → hsPair (P a) (P b) = 0)
    (X : Matrix ι ι ℂ) (a : σ) :
    ∑ b, hsPair (P a) (P b) * hsPair (P b) X = d * hsPair (P a) X := by
  classical
  have hmain : (∑ b, hsPair (P a) (P b) * hsPair (P b) X)
      = hsPair (P a) (P a) * hsPair (P a) X := by
    refine Finset.sum_eq_single a ?_ ?_
    · intro b _ hb
      simp only [hoff a b (fun h : a = b => hb h.symm), zero_mul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hmain, hdiag a]

/-- Parseval / energy conservation for a complete scaled-orthonormal Pauli-type basis:
`∑ a, |(P a, X)|² = d * (X, X)`, i.e. `∑_P |Tr(P X)|² = d Tr(X† X)` for the Pauli
basis of `C^{d×d}`.  This is the Hilbert–Schmidt energy identity of Sec. 1 and Sec. 3
of 1103.2816v1. -/
public theorem parseval_pauli {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : σ → Matrix ι ι ℂ) (d : ℂ) (_hd : star d = d)
    (hP : ∀ (X : Matrix ι ι ℂ) (i j : ι), ∑ a, hsPair (P a) X * P a i j = d * X i j)
    (X : Matrix ι ι ℂ) :
    ∑ a, hsPair (P a) X * star (hsPair (P a) X) = d * frobSq X := by
  calc
    ∑ a, hsPair (P a) X * star (hsPair (P a) X)
        = ∑ a, ∑ i, ∑ j, hsPair (P a) X * (P a i j * star (X i j)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [hsPair, star_sum, star_mul, star_star, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ a, hsPair (P a) X * (P a i j * star (X i j)) := by
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, (∑ a, hsPair (P a) X * P a i j) * star (X i j) := by
          simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ j, (d * X i j) * star (X i j) := by
          simp only [hP X]
    _ = d * (∑ i, ∑ j, star (X i j) * X i j) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
    _ = d * frobSq X := rfl

/-! ## Restricted isometry: quadratic forms and the mean-error inequality -/

/-- Eqs. (14)–(16) of 1103.2816v1: if the quadratic form `q = (X, (A*A - I) X)` of the
sampling operator satisfies `|q| ≤ (2δ - δ²) ‖X‖₂²`, then the two-sided RIP bound
`(1-δ)² ‖X‖₂² ≤ ‖A X‖₂² ≤ (1+δ)² ‖X‖₂²` of Eq. (14) holds. -/
public theorem rip_of_quadratic_bound {e q δ : ℝ} (he : 0 ≤ e)
    (h : |q| ≤ (2 * δ - δ ^ 2) * e) :
    (1 - δ) ^ 2 * e ≤ e + q ∧ e + q ≤ (1 + δ) ^ 2 * e := by
  have hlow : -((2 * δ - δ ^ 2) * e) ≤ q := (abs_le.mp h).1
  have hup : q ≤ (2 * δ - δ ^ 2) * e := (abs_le.mp h).2
  have h1 : (1 - δ) ^ 2 * e = e - (2 * δ - δ ^ 2) * e := by ring
  have h2 : (1 + δ) ^ 2 * e = e + (2 * δ + δ ^ 2) * e := by ring
  have h3 : (2 * δ - δ ^ 2) * e ≤ (2 * δ + δ ^ 2) * e := by
    nlinarith [mul_nonneg (sq_nonneg δ) he]
  constructor
  · rw [h1]
    linarith
  · rw [h2]
    linarith

/-- Eq. (14) implies Eq. (15) of 1103.2816v1: the two-sided RIP bound
`(1-δ)² e ≤ e + q ≤ (1+δ)² e` implies the quadratic-form bounds
`-(2δ + δ²) e ≤ q ≤ (2δ + δ²) e` for the error form `q` and the energy `e ≥ 0`. -/
public theorem quadratic_bound_of_rip {e q δ : ℝ} (he : 0 ≤ e)
    (h : (1 - δ) ^ 2 * e ≤ e + q ∧ e + q ≤ (1 + δ) ^ 2 * e) :
    -((2 * δ + δ ^ 2) * e) ≤ q ∧ q ≤ (2 * δ + δ ^ 2) * e := by
  have h1 : (1 - δ) ^ 2 * e = e - (2 * δ - δ ^ 2) * e := by ring
  have h2 : (1 + δ) ^ 2 * e = e + (2 * δ + δ ^ 2) * e := by ring
  have h3 : -((2 * δ + δ ^ 2) * e) ≤ -((2 * δ - δ ^ 2) * e) := by
    nlinarith [mul_nonneg (sq_nonneg δ) he]
  rw [h1] at h
  rw [h2] at h
  constructor
  · linarith [h.1, h3]
  · linarith [h.2]

/-- Eqs. (23)–(24) of 1103.2816v1: the quadratic inequality
`E₀² - C₀² E₀ - C₀² ≤ 0` for the mean restricted-isometry error `E₀` forces
`E₀ ≤ C₀² + C₀`, the simplified upper bound for the larger root `α₊`. -/
public theorem quadratic_ineq_bound {E0 C0 : ℝ} (hE0 : 0 ≤ E0) (hC0 : 0 ≤ C0)
    (h : E0 ^ 2 - C0 ^ 2 * E0 - C0 ^ 2 ≤ 0) :
    E0 ≤ C0 ^ 2 + C0 := by
  have hfac : (E0 - (C0 ^ 2 + C0)) * (E0 + C0)
      = E0 ^ 2 - C0 ^ 2 * E0 - C0 ^ 2 - C0 ^ 3 := by ring
  have hc3 : 0 ≤ C0 ^ 3 := by nlinarith [mul_nonneg hC0 (sq_nonneg C0)]
  have hkey : (E0 - (C0 ^ 2 + C0)) * (E0 + C0) ≤ 0 := by nlinarith [hfac, hc3]
  have hsum : 0 ≤ E0 + C0 := by linarith
  rcases eq_or_lt_of_le hsum with heq | hpos
  · have hzero : E0 = 0 := by linarith
    nlinarith [sq_nonneg C0, hC0]
  · by_contra hcon
    have hlt : C0 ^ 2 + C0 < E0 := lt_of_not_ge hcon
    have h1 : 0 < E0 - (C0 ^ 2 + C0) := by linarith
    have h2 : 0 < (E0 - (C0 ^ 2 + C0)) * (E0 + C0) := mul_pos h1 hpos
    linarith

/-! ## Uniqueness of matrix recovery under the RIP cone condition -/

/-- The null-space step of the RIP uniqueness argument (Eq. (6) and Sec. 2.2 of
1103.2816v1): if the measurement map annihilates `H`, `H` lies in the RIP cone `U`
where the lower bound of Eq. (6) holds with `δ < 1`, and the energy `nrm` vanishes only
at the zero matrix, then `H = 0`. -/
public theorem eq_zero_of_rip_nullspace {ι σ : Type*}
    (A : Matrix ι ι ℂ → σ → ℂ) (nrm : Matrix ι ι ℂ → ℝ) (nrmY : (σ → ℂ) → ℝ)
    (U : Matrix ι ι ℂ → Prop) (δ : ℝ) (hδ : δ < 1) (hzero : nrmY 0 = 0)
    (hnrm0 : ∀ H, nrm H = 0 → H = 0) (hnrmpos : ∀ H, 0 ≤ nrm H)
    (hRIP : ∀ H, U H → (1 - δ) * nrm H ≤ nrmY (A H) ∧ nrmY (A H) ≤ (1 + δ) * nrm H)
    (H : Matrix ι ι ℂ) (hU : U H) (hNull : A H = 0) : H = 0 := by
  have hlower : (1 - δ) * nrm H ≤ nrmY (A H) := (hRIP H hU).1
  have h0 : nrmY (A H) = 0 := by rw [hNull, hzero]
  have h1 : (1 - δ) * nrm H ≤ 0 := by
    rw [h0] at hlower
    exact hlower
  have hpos : 0 < 1 - δ := by linarith
  have hle : nrm H ≤ 0 := by
    by_contra hc
    have hc' : 0 < nrm H := lt_of_not_ge hc
    have h2 : 0 < (1 - δ) * nrm H := mul_pos hpos hc'
    linarith
  have heq : nrm H = 0 := le_antisymm hle (hnrmpos H)
  exact hnrm0 H heq

/-- Sec. 2.2 of 1103.2816v1: finite-dimensional uniqueness of low-rank matrix recovery
under the RIP cone condition.  If `X` and `M` give the same measurements `A X = A M`
and the error `X - M` lies in the cone `U` on which the RIP lower bound of Eq. (6)
holds with `δ < 1`, then `X = M`. -/
public theorem recovery_unique_of_rip {ι σ : Type*}
    (A : Matrix ι ι ℂ → σ → ℂ) (nrm : Matrix ι ι ℂ → ℝ) (nrmY : (σ → ℂ) → ℝ)
    (U : Matrix ι ι ℂ → Prop) (δ : ℝ) (hδ : δ < 1) (hzero : nrmY 0 = 0)
    (hnrm0 : ∀ H, nrm H = 0 → H = 0) (hnrmpos : ∀ H, 0 ≤ nrm H)
    (hlin : ∀ X Y : Matrix ι ι ℂ, A (X - Y) = A X - A Y)
    (hRIP : ∀ H, U H → (1 - δ) * nrm H ≤ nrmY (A H) ∧ nrmY (A H) ≤ (1 + δ) * nrm H)
    (M X : Matrix ι ι ℂ) (hmeas : A X = A M) (hU : U (X - M)) : X = M := by
  have hdiff : A (X - M) = 0 := by
    rw [hlin X M, hmeas, sub_self]
  have hzero' : X - M = 0 :=
    eq_zero_of_rip_nullspace A nrm nrmY U δ hδ hzero hnrm0 hnrmpos hRIP (X - M) hU hdiff
  exact sub_eq_zero.mp hzero'

/-! ## The sampling operator of Eq. (2) -/

/-- Eq. (2) of 1103.2816v1: the sampling coefficients `(A(X))_i = (S_i, X)` of the
measurement operators `S_i`, before the paper's scalar normalization by `√(d/m)`. -/
public def samplingCoeff {ι σ : Type*} [Fintype ι]
    (S : σ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : σ → ℂ :=
  fun i => hsPair (S i) X

/-- Eq. (2) of 1103.2816v1: the sampling operator annihilates the zero matrix,
`A(0) = 0`. -/
public theorem samplingCoeff_zero {ι σ : Type*} [Fintype ι]
    (S : σ → Matrix ι ι ℂ) : samplingCoeff S 0 = 0 := by
  funext i
  simp [samplingCoeff, hsPair]

end

end QatlibQuantumMeasurement.Papers.PauliLowRank11
