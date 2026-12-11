module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Random unitary maps for quantum state reconstruction

Formalization of Sec. II, Eq. (3) and Eqs. (10)-(11), pp. 2-3, of *Random unitary maps for
quantum state reconstruction* (S. T. Merkel, C. A. Riofrío, S. T. Flammia, I. H. Deutsch),
fixed edition `0912.2101v1` (arXiv:0912.2101v1 [quant-ph]).

Main contents:

* `orbit U O n` is the one-parameter operator orbit `O_n = (U₀†)^n O U₀^n`.
* `trace_orbit_mul_eq` and `trace_orbit_mul_eq_zero` formalize Eq. (2) and the obstruction
  `B ⊆ A^⊥` behind Eq. (3): every matrix commuting with `U₀` and trace-orthogonal to `O`
  is trace-orthogonal to every orbit operator `O_n`.
* `det_vandermonde_eq_prod` and `det_vandermonde_ne_zero` formalize the Vandermonde
  determinant of Eq. (10) and its nonvanishing under condition (11) 3, i.e. the
  distinctness of the eigenfrequency ratios `x_k = e^{-iΔ_k}`.
-/

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## One-parameter measurement records (Sec. II, p. 2) -/

/-- The one-parameter operator orbit `O_n = (U₀†)^n O U₀^n` of the measurement record of
0912.2101v1, Sec. II, p. 2, in recursive form: `O_0 = O` and `O_{n+1} = U₀† O_n U₀`. -/
public def orbit (U O : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => O
  | n + 1 => Matrix.conjTranspose U * orbit U O n * U

omit [DecidableEq ι] in
/-- Base case of the orbit recursion of 0912.2101v1, Sec. II, p. 2: `O_0 = O`. -/
public theorem orbit_zero (U O : Matrix ι ι ℂ) : orbit U O 0 = O := rfl

omit [DecidableEq ι] in
/-- Recursion step of the orbit of 0912.2101v1, Sec. II, p. 2: `O_{n+1} = U₀† O_n U₀`. -/
public theorem orbit_succ (U O : Matrix ι ι ℂ) (n : ℕ) :
    orbit U O (n + 1) = Matrix.conjTranspose U * orbit U O n * U := rfl

/-- The recursive orbit is the paper's one-parameter trajectory of 0912.2101v1, Sec. II,
p. 2: `O_n = (U₀†)^n O U₀^n` for every `n`. -/
public theorem orbit_eq_pow (U O : Matrix ι ι ℂ) (n : ℕ) :
    orbit U O n = (Matrix.conjTranspose U) ^ n * O * U ^ n := by
  induction n with
  | zero => simp [orbit_zero]
  | succ n ih =>
    rw [orbit_succ, ih]
    have hpow : (Matrix.conjTranspose U) ^ (n + 1) =
        Matrix.conjTranspose U * (Matrix.conjTranspose U) ^ n :=
      pow_succ' (Matrix.conjTranspose U) n
    have hpow' : U ^ (n + 1) = U ^ n * U := pow_succ U n
    rw [hpow, hpow']
    simp only [mul_assoc]

omit [DecidableEq ι] in
/-- Trace cyclicity over four factors: `Tr(A B C D) = Tr(D A B C)`. -/
private lemma trace_mul_rotate (A B C D : Matrix ι ι ℂ) :
    (A * B * C * D).trace = (D * A * B * C).trace := by
  rw [Matrix.trace_mul_comm (A * B * C) D]
  simp only [mul_assoc]

omit [DecidableEq ι] in
/-- One step of Eq. (2) of 0912.2101v1 (p. 2): the trace pairing with a matrix `g` that
commutes with `U₀` is invariant under `X ↦ U₀† X U₀`. -/
private lemma trace_orbit_step (U g X : Matrix ι ι ℂ)
    (hcomm : U * g * Matrix.conjTranspose U = g) :
    ((Matrix.conjTranspose U * X * U) * g).trace = (X * g).trace := by
  rw [trace_mul_rotate (Matrix.conjTranspose U) X U g]
  rw [trace_mul_rotate g (Matrix.conjTranspose U) X U]
  rw [hcomm]
  rw [Matrix.trace_mul_comm]

omit [DecidableEq ι] in
/-- Sec. II, Eq. (2) of 0912.2101v1 (p. 2): for a matrix `g` commuting with the unitary `U₀`
(`U₀ g U₀† = g`), the trace pairing `Tr(O_n g)` with the one-parameter orbit is independent
of `n` and equals `Tr(O g)`. -/
public theorem trace_orbit_mul_eq (U O g : Matrix ι ι ℂ)
    (hcomm : U * g * Matrix.conjTranspose U = g) (n : ℕ) :
    (orbit U O n * g).trace = (O * g).trace := by
  induction n with
  | zero => rw [orbit_zero]
  | succ n ih =>
    rw [orbit_succ]
    exact (trace_orbit_step U g (orbit U O n) hcomm).trans ih

omit [DecidableEq ι] in
/-- Sec. II, Eqs. (2)-(3) of 0912.2101v1 (p. 2), the obstruction `B ⊆ A^⊥`: a matrix `g`
that commutes with `U₀` (`U₀ g U₀† = g`) and is trace-orthogonal to `O` is trace-orthogonal
to every operator `O_n` of the one-parameter orbit. -/
public theorem trace_orbit_mul_eq_zero (U O g : Matrix ι ι ℂ)
    (hcomm : U * g * Matrix.conjTranspose U = g) (horth : (g * O).trace = 0) (n : ℕ) :
    (orbit U O n * g).trace = 0 := by
  rw [trace_orbit_mul_eq U O g hcomm n, Matrix.trace_mul_comm]
  exact horth

/-! ## The Vandermonde system of Eqs. (10)-(11) (p. 3) -/

/-- The eigenfrequency ratio `x = e^{-iΔ}` attached to a frequency difference `Δ`, written by
Euler's formula as `cos Δ - i sin Δ` (0912.2101v1, Eqs. (5) and (9), pp. 2-3). For the
diagonal unitary `U₀ = ∑_j e^{-iφ_j}|j⟩⟨j|` the ordered pair `(j,k)` carries the ratio
`e^{-i(φ_j - φ_k)}`. -/
public def freqRatio (Δ : ℝ) : ℂ := ⟨Real.cos Δ, -Real.sin Δ⟩

/-- The eigenfrequency ratio `x_{jk} = e^{-i(φ_j - φ_k)}` attached to an ordered pair of
eigenphases, as used in condition 3 of Eq. (11) of 0912.2101v1 (p. 3). -/
public def eigenRatio {κ : Type*} (φ : κ → ℝ) (p : κ × κ) : ℂ :=
  freqRatio (φ p.1 - φ p.2)

/-- Sec. II, Eqs. (5)–(6) of 0912.2101v1 (pp. 2–3): for the diagonal unitary
`U₀ = diag(e^{-iφ_j})`, the `(k, j)` matrix element of the `n`-th orbit operator `O_n`
scales by the `n`-th power of the eigenfrequency ratio `e^{-i(φ_j - φ_k)}`, connecting the
operator orbit directly to the Vandermonde matrix of Eqs. (9)–(10). -/
public theorem orbit_diagonal_entry (φ : ι → ℝ) (O : Matrix ι ι ℂ) (n : ℕ) (k j : ι) :
    orbit (Matrix.diagonal fun a => freqRatio (φ a)) O n k j =
      (eigenRatio φ (j, k)) ^ n * O k j := by
  have hstep : ∀ a b : ι, star (freqRatio (φ a)) * freqRatio (φ b) = eigenRatio φ (b, a) := by
    intro a b
    apply Complex.ext <;> simp [freqRatio, eigenRatio, Real.cos_sub, Real.sin_sub] <;> ring
  induction n with
  | zero => simp [orbit_zero]
  | succ n ih =>
    rw [orbit_succ]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    have h1 : ∀ x : ι,
        (∑ y : ι, star (if y = k then freqRatio (φ y) else 0) *
          orbit (Matrix.diagonal fun a => freqRatio (φ a)) O n y x) =
          star (freqRatio (φ k)) * orbit (Matrix.diagonal fun a => freqRatio (φ a)) O n k x := by
      intro x
      trans star (if k = k then freqRatio (φ k) else 0) *
          orbit (Matrix.diagonal fun a => freqRatio (φ a)) O n k x
      · exact Finset.sum_eq_single k (fun y _ hy => by simp [hy]) (fun h => by simp at h)
      · simp
    simp only [h1]
    trans (star (freqRatio (φ k)) * orbit (Matrix.diagonal fun a => freqRatio (φ a)) O n k j) *
        (if j = j then freqRatio (φ j) else 0)
    · exact Finset.sum_eq_single j (fun x _ hx => by
        simp [hx]) (fun h => by simp at h)
    · simp only [ite_true, ih]
      calc star (freqRatio (φ k)) * (eigenRatio φ (j, k) ^ n * O k j) * freqRatio (φ j)
          = (star (freqRatio (φ k)) * freqRatio (φ j)) * eigenRatio φ (j, k) ^ n * O k j := by ring
        _ = eigenRatio φ (j, k) * eigenRatio φ (j, k) ^ n * O k j := by rw [hstep k j]
        _ = eigenRatio φ (j, k) ^ (n + 1) * O k j := by rw [pow_succ']

/-- Sec. II, Eq. (10) of 0912.2101v1 (p. 3): the Vandermonde determinant of the
eigenfrequency ratios `x_k = e^{-iΔ_k}` equals the product `∏_{p<q} (x_q - x_p)` over pairs
of nodes, which is the paper's formula for `det V`. -/
public theorem det_vandermonde_eq_prod {m : ℕ} (x : Fin m → ℂ) :
    (Matrix.vandermonde x).det = ∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (x q - x p) :=
  Matrix.det_vandermonde x

/-- Sec. II, Eq. (11) of 0912.2101v1 (p. 3): when the eigenfrequency ratios `x_k` are
pairwise distinct — condition 3 of Eq. (11) in exponential form — the Vandermonde
determinant `∏_{p<q} (x_q - x_p)` is nonzero, so the orbit operators `O_0, …, O_{m-1}` are
linearly independent and the bound `dim A ≤ d² - d + 1` of Eq. (3) is saturated. -/
public theorem det_vandermonde_ne_zero {m : ℕ} (x : Fin m → ℂ)
    (hx : Function.Injective x) : (Matrix.vandermonde x).det ≠ 0 := by
  rw [det_vandermonde_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro p _
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro q hq
  exact sub_ne_zero.mpr fun h => (ne_of_lt (Finset.mem_Ioi.mp hq)) (hx h).symm

/-- Sec. II, Eqs. (10)-(11) of 0912.2101v1 (p. 3): for a finite family of frequency
differences `Δ_k`, pairwise distinctness of the eigenfrequency ratios `x_k = e^{-iΔ_k}`
makes the Vandermonde determinant of the orbit evaluation matrix nonzero. -/
public theorem det_vandermonde_freqRatio_ne_zero {m : ℕ} (Δ : Fin m → ℝ)
    (hΔ : Function.Injective (fun k => freqRatio (Δ k))) :
    (Matrix.vandermonde (fun k => freqRatio (Δ k))).det ≠ 0 :=
  det_vandermonde_ne_zero _ hΔ

/-- Sec. II, Eq. (11) condition 3 of 0912.2101v1 (p. 3): if all eigenfrequency ratios
`x_{jk} = e^{-i(φ_j - φ_k)}` belonging to a finite family of ordered index pairs are
pairwise distinct, the Vandermonde determinant of the orbit evaluation matrix is nonzero. -/
public theorem det_vandermonde_eigenRatio_ne_zero {m : ℕ} {κ : Type*} (φ : κ → ℝ)
    (P : Fin m → κ × κ) (hP : Function.Injective (fun k => eigenRatio φ (P k))) :
    (Matrix.vandermonde (fun k => eigenRatio φ (P k))).det ≠ 0 :=
  det_vandermonde_ne_zero _ hP

end

end QatlibQuantumMeasurement.Papers.RandUnitary09
