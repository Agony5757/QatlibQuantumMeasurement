module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.SDistRecon09

@[expose] public section

/-!
# Algebraic core of state reconstruction for the s-distributions (0909.3416v1)

Algebraic skeleton of the reconstruction formulas of Kiukas, Pellonpää and
Schultz, *State reconstruction formulas for the s-distributions and quadratures*
(arXiv:0909.3416v1):

* the `s ↦ -s` duality, the ordering monotonicity and the normalization of the
  Cahill-Glauber s-ordering weight (abstract and §4);
* the unitary-conjugation duality behind `D(z)ᴴ = D(-z)` and
  `R(θ) D(z) R(θ)ᴴ = D(z e^{iθ})` (§2);
* the linear inversion kernels of Eqs. (4)-(5), the Kronecker-delta
  formal-inverse condition displayed between them, and the reconstruction
  formula of Eq. (5) (§2);
* the angular-average collapse of Eq. (1), which leaves the single sum
  `∑ₙ ρ_{n+k,n} f_{n,n+k}(r)` (§2).
-/

/-! ## 1. The s-ordering parameter of the Cahill-Glauber distributions -/

/-- The s-ordering weight `exp (s * t / 2)` multiplying the characteristic
function at squared modulus `t = ‖ξ‖ ^ 2`: `s = 0` is the Wigner function,
`s = -1` the Husimi distribution and `s = 1` the Glauber-Sudarshan distribution
(§4, Cahill-Glauber s-parametrized distributions). -/
public noncomputable def sOrderKernel (s t : ℝ) : ℝ := Real.exp (s * t / 2)

/-- The duality involution `s ↦ -s` of the s-ordering parameter. -/
public noncomputable def sDual (s : ℝ) : ℝ := -s

/-- The s-ordering weight is identically `1` at `s = 0`, the Wigner case. -/
public theorem sOrderKernel_zero (t : ℝ) : sOrderKernel 0 t = 1 := by
  unfold sOrderKernel
  simp

/-- Normalization identity: at the origin `t = 0` of the characteristic function
the s-ordering weight equals `1` for every `s`, so all s-distributions carry the
same unit total probability (§4). -/
public theorem sOrderKernel_normalization (s : ℝ) : sOrderKernel s 0 = 1 := by
  unfold sOrderKernel
  simp

/-- Composition law of the s-ordering: the weights add in the exponent, i.e.
adjoining two orderings composes their Gaussians. -/
public theorem sOrderKernel_add (s₁ s₂ t : ℝ) :
    sOrderKernel (s₁ + s₂) t = sOrderKernel s₁ t * sOrderKernel s₂ t := by
  unfold sOrderKernel
  have h : (s₁ + s₂) * t / 2 = s₁ * t / 2 + s₂ * t / 2 := by ring
  rw [h, Real.exp_add]

/-- Duality: the `s`- and `(-s)`-ordering weights are mutually inverse. -/
public theorem sOrderKernel_dual_mul (s t : ℝ) :
    sOrderKernel (sDual s) t * sOrderKernel s t = 1 := by
  unfold sOrderKernel sDual
  have h : (-s) * t / 2 + s * t / 2 = 0 := by ring
  rw [← Real.exp_add, h, Real.exp_zero]

/-- The duality involution is involutive: `sDual (sDual s) = s`. -/
public theorem sDual_involutive (s : ℝ) : sDual (sDual s) = s := by
  unfold sDual
  ring

/-- Duality reverses the ordering of the s-parameter. -/
public theorem sDual_antitone {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : sDual s₂ ≤ sDual s₁ := by
  unfold sDual
  linarith

/-- Ordering: for `t ≥ 0` the s-ordering weight is monotone in the parameter `s`. -/
public theorem sOrderKernel_mono (t : ℝ) (ht : 0 ≤ t) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    sOrderKernel s₁ t ≤ sOrderKernel s₂ t := by
  unfold sOrderKernel
  have ht2 : (0 : ℝ) ≤ t / 2 := by linarith
  have h' : s₁ * (t / 2) ≤ s₂ * (t / 2) := mul_le_mul_of_nonneg_right h ht2
  have e1 : s₁ * t / 2 = s₁ * (t / 2) := by ring
  have e2 : s₂ * t / 2 = s₂ * (t / 2) := by ring
  rw [e1, e2]
  exact Real.exp_le_exp.mpr h'

/-- Strict ordering: for `t > 0` the s-ordering weight is strictly monotone in `s`. -/
public theorem sOrderKernel_strictMono (t : ℝ) (ht : 0 < t) {s₁ s₂ : ℝ} (h : s₁ < s₂) :
    sOrderKernel s₁ t < sOrderKernel s₂ t := by
  unfold sOrderKernel
  have ht2 : (0 : ℝ) < t / 2 := by linarith
  have h' : s₁ * (t / 2) < s₂ * (t / 2) := mul_lt_mul_of_pos_right h ht2
  have e1 : s₁ * t / 2 = s₁ * (t / 2) := by ring
  have e2 : s₂ * t / 2 = s₂ * (t / 2) := by ring
  rw [e1, e2]
  exact Real.exp_lt_exp.mpr h'

/-- Positivity of the s-ordering weight. -/
public theorem sOrderKernel_pos (s t : ℝ) : 0 < sOrderKernel s t := by
  unfold sOrderKernel
  exact Real.exp_pos _

/-- For `t ≥ 0` and `s ≤ 0` the s-ordering weight is bounded by the Wigner value `1`. -/
public theorem sOrderKernel_le_one (t : ℝ) (ht : 0 ≤ t) {s : ℝ} (hs : s ≤ 0) :
    sOrderKernel s t ≤ 1 := by
  have h := sOrderKernel_mono t ht hs
  simpa [sOrderKernel_zero] using h

/-- For `t ≥ 0` and `s ≥ 0` the s-ordering weight dominates the Wigner value `1`. -/
public theorem one_le_sOrderKernel (t : ℝ) (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ sOrderKernel s t := by
  have h := sOrderKernel_mono t ht hs
  simpa [sOrderKernel_zero] using h

/-! ## 2. Duality of the displacement-operator conjugation (§2) -/

/-- Conjugation `A ↦ U * A * Uᴴ` of an operator by a matrix `U`. -/
public noncomputable def conjBy {N : ℕ} (U A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := U * A * Uᴴ

/-- Conjugation by the identity is trivial. -/
public theorem conjBy_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : conjBy 1 A = A := by
  simp [conjBy]

/-- Conjugation is a right action, `conjBy (U * V) A = conjBy U (conjBy V A)`, the
algebraic form of `R(θ) D(z) R(θ)ᴴ = D(z e^{iθ})` (§2). -/
public theorem conjBy_mul {N : ℕ} (U V A : Matrix (Fin N) (Fin N) ℂ) :
    conjBy (U * V) A = conjBy U (conjBy V A) := by
  simp only [conjBy, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation commutes with the star involution, the algebraic form of
`D(z)ᴴ = D(-z)` (§2). -/
public theorem conjBy_star {N : ℕ} (U A : Matrix (Fin N) (Fin N) ℂ) :
    (conjBy U A)ᴴ = conjBy U Aᴴ := by
  simp only [conjBy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Unitary duality: for unitary `U` conjugation by `U` followed by conjugation by
`Uᴴ` returns the original operator, the algebraic form of
`R(θ)ᴴ D(z) R(θ) = D(z e^{-iθ})` (§2). -/
public theorem conjBy_conjTranspose {N : ℕ} (U A : Matrix (Fin N) (Fin N) ℂ)
    (_hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) : conjBy Uᴴ (conjBy U A) = A := by
  simp only [conjBy, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hU', Matrix.mul_one, ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- The converse unitary duality: conjugation by `Uᴴ` followed by conjugation by
`U` returns the original operator. -/
public theorem conjBy_transpose_conj {N : ℕ} (U A : Matrix (Fin N) (Fin N) ℂ)
    (hU : U * Uᴴ = 1) (_hU' : Uᴴ * U = 1) : conjBy U (conjBy Uᴴ A) = A := by
  simp only [conjBy, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-! ## 3. Linear inversion kernels (Eqs. (4)-(5)) -/

/-- Eq. (4): the truncated linear data `y_l = ∑_n a_{ln} x_n` produced by the kernel `a`. -/
public noncomputable def linearData {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) : Fin N → ℂ :=
  fun l => ∑ n, A l n * x n

/-- Eq. (4) in `mulVec` form: the data function is the matrix-vector product. -/
public theorem linearData_eq_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    linearData A x = A.mulVec x := rfl

/-- The entrywise formal-inverse condition `∑_n a_{ln} b_{nm} = δ_{lm}` displayed
between Eqs. (4) and (5) is exactly the matrix identity `A * B = 1`. -/
public theorem inverse_condition_iff {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∀ l m, ∑ n, A l n * B n m = if l = m then (1 : ℂ) else 0) ↔ A * B = 1 := by
  constructor
  · intro h
    refine Matrix.ext ?_
    intro l m
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h l m
  · intro h l m
    rw [← Matrix.mul_apply, h, Matrix.one_apply]

/-- The mirror formal-inverse condition `∑_n b_{ln} a_{nm} = δ_{lm}` is exactly the
matrix identity `B * A = 1`. -/
public theorem inverse_condition_iff' {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∀ l m, ∑ n, B l n * A n m = if l = m then (1 : ℂ) else 0) ↔ B * A = 1 :=
  inverse_condition_iff B A

/-- The Kronecker-delta entries `∑_n a_{ln} b_{nm} = δ_{lm}` of a right inverse. -/
public theorem inverse_entry {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (h : A * B = 1)
    (l m : Fin N) : ∑ n, A l n * B n m = if l = m then (1 : ℂ) else 0 := by
  rw [← Matrix.mul_apply, h, Matrix.one_apply]

/-- Uniqueness of the formal inverse: two two-sided inverses of the same kernel agree. -/
public theorem inverse_unique {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ)
    (hBA : B * A = 1) (hAC : A * C = 1) : B = C := by
  calc B = B * 1 := by rw [Matrix.mul_one]
    _ = B * (A * C) := by rw [hAC]
    _ = (B * A) * C := by rw [Matrix.mul_assoc]
    _ = 1 * C := by rw [hBA]
    _ = C := by rw [Matrix.one_mul]

/-- Eq. (5): if the data satisfy the linear relation `y = A.mulVec x` of Eq. (4) and
`B` inverts `A` on the left, then the inversion formula `x = B.mulVec y` holds. -/
public theorem reconstruction_formula {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x y : Fin N → ℂ) (hBA : B * A = 1) (hy : y = A.mulVec x) : B.mulVec y = x := by
  rw [hy, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- The two kernels compose to the identity on the data, `A.mulVec (B.mulVec y) = y`. -/
public theorem reconstruction_roundtrip {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) (hAB : A * B = 1) : A.mulVec (B.mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

/-! ## 4. The angular average and the collapse of Eq. (1) -/

/-- The `j`-th angular phase average `(1/M) ∑_t φ_t(j)`; for `φ_t(j) = e^{i j θ_t}`
and many angles this is the discrete form of `(2π)⁻¹ ∫_0^{2π} e^{i j θ} dθ`. -/
public noncomputable def averagedPhase {M : ℕ} (phase : Fin M → ℤ → ℂ) (j : ℤ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ t : Fin M, phase t j

/-- The Fourier-orthogonality input behind Eq. (1): the angular average of the
phase is the Kronecker delta `δ_{j,0}`. -/
public def phaseDelta {M : ℕ} (phase : Fin M → ℤ → ℂ) : Prop :=
  ∀ j : ℤ, averagedPhase phase j = if j = 0 then (1 : ℂ) else 0

/-- Eq. (1) before the collapse: the `k`-th angular Fourier component of the
phase-space density, the coefficient of `ρ_{mn} f_{mn}(r)` being the averaged phase
at frequency `k + n - m`. -/
public noncomputable def shadowComponent (N M : ℕ) (rho : ℕ → ℕ → ℂ)
    (f : ℕ → ℕ → ℝ → ℂ) (phase : Fin M → ℤ → ℂ) (k : ℕ) (r : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
    averagedPhase phase ((k : ℤ) + (n : ℤ) - (m : ℤ)) * (rho m n * f m n r)

/-- The resonance index identity of Eq. (1): the exponent `k + n - m` vanishes
exactly on the `k`-th off-diagonal, `m = n + k`. -/
public theorem delta_index {k m n : ℕ} :
    ((k : ℤ) + (n : ℤ) - (m : ℤ) = 0) ↔ m = n + k := by
  constructor
  · intro h
    have h1 : (m : ℤ) = (n : ℤ) + (k : ℤ) := by linarith
    have h2 : (m : ℤ) = ((n + k : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      linarith
    exact Nat.cast_inj.mp h2
  · intro h
    rw [h, Nat.cast_add]
    ring

/-- The averaged phase at frequency `k + n - m` is the Kronecker delta `δ_{m,n+k}`,
i.e. the angular average of `e^{i(k+n-m)θ}` in Eq. (1). -/
public theorem averagedPhase_delta {M : ℕ} (phase : Fin M → ℤ → ℂ) (hδ : phaseDelta phase)
    (k m n : ℕ) :
    averagedPhase phase ((k : ℤ) + (n : ℤ) - (m : ℤ)) = if m = n + k then (1 : ℂ) else 0 := by
  rw [hδ ((k : ℤ) + (n : ℤ) - (m : ℤ))]
  by_cases h : m = n + k
  · have hc : ((k : ℤ) + (n : ℤ) - (m : ℤ)) = 0 := delta_index.mpr h
    have h1 : (if ((k : ℤ) + (n : ℤ) - (m : ℤ)) = 0 then (1 : ℂ) else 0) = 1 := by
      simp [hc]
    have h2 : (if m = n + k then (1 : ℂ) else 0) = 1 := by simp [h]
    rw [h1, h2]
  · have hc : ¬(((k : ℤ) + (n : ℤ) - (m : ℤ)) = 0) := fun hh => h (delta_index.mp hh)
    have h1 : (if ((k : ℤ) + (n : ℤ) - (m : ℤ)) = 0 then (1 : ℂ) else 0) = 0 := by
      simp [hc]
    have h2 : (if m = n + k then (1 : ℂ) else 0) = 0 := by simp [h]
    rw [h1, h2]

/-- Eq. (1): after the angular average only the resonant terms `m = n + k` survive,
so the `k`-th component is the single sum `∑_n ρ_{n+k,n} f_{n+k,n}(r)`. -/
public theorem shadowComponent_eq_single_sum (N M : ℕ) (rho : ℕ → ℕ → ℂ)
    (f : ℕ → ℕ → ℝ → ℂ) (phase : Fin M → ℤ → ℂ) (hδ : phaseDelta phase) (k : ℕ) (r : ℝ) :
    shadowComponent N M rho f phase k r
      = ∑ n ∈ Finset.range N, (if n + k < N then rho (n + k) n * f (n + k) n r else 0) := by
  have hL : shadowComponent N M rho f phase k r
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (if m = n + k then (1 : ℂ) else 0) * (rho m n * f m n r) := by
    simp only [shadowComponent]
    refine Finset.sum_congr rfl ?_
    intro n hn
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [averagedPhase_delta phase hδ k m n]
  rw [hL]
  refine Finset.sum_congr rfl ?_
  intro n hn
  by_cases h : n + k < N
  · have hif : (if n + k < N then rho (n + k) n * f (n + k) n r else 0)
        = rho (n + k) n * f (n + k) n r := by simp [h]
    rw [hif]
    rw [Finset.sum_eq_single (n + k)]
    · simp
    · intro m _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr h) hnot
  · have hif : (if n + k < N then rho (n + k) n * f (n + k) n r else 0) = 0 := by simp [h]
    rw [hif]
    refine Finset.sum_eq_zero ?_
    intro m hm
    by_cases hm' : m = n + k
    · subst hm'
      exact absurd (Finset.mem_range.mp hm) h
    · simp [hm']

/-- The zeroth component with unit radial kernel is the truncated trace `∑_n ρ_{nn}`,
i.e. the total phase-space probability. -/
public theorem shadowComponent_zero_eq_trace (N M : ℕ) (rho : ℕ → ℕ → ℂ)
    (phase : Fin M → ℤ → ℂ) (hδ : phaseDelta phase) (r : ℝ) :
    shadowComponent N M rho (fun _ _ _ => 1) phase 0 r = ∑ n ∈ Finset.range N, rho n n := by
  rw [shadowComponent_eq_single_sum N M rho (fun _ _ _ => 1) phase hδ 0 r]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have h : n < N := Finset.mem_range.mp hn
  simp [h]

/-- Normalization identity: the `k = 0` component with unit radial kernel equals the
unit trace of the state, `∑_n ρ_{nn} = 1`. -/
public theorem shadowComponent_normalization (N M : ℕ) (rho : ℕ → ℕ → ℂ)
    (phase : Fin M → ℤ → ℂ) (hδ : phaseDelta phase)
    (hρ : ∑ n ∈ Finset.range N, rho n n = 1) (r : ℝ) :
    shadowComponent N M rho (fun _ _ _ => 1) phase 0 r = 1 := by
  rw [shadowComponent_zero_eq_trace N M rho phase hδ r, hρ]

/-- A density matrix diagonal in the number basis produces a phase-space density with
no angular dependence: every component with `k ≠ 0` vanishes. -/
public theorem shadowComponent_eq_zero_of_diagonal (N M : ℕ) (rho : ℕ → ℕ → ℂ)
    (f : ℕ → ℕ → ℝ → ℂ) (phase : Fin M → ℤ → ℂ) (hδ : phaseDelta phase)
    (hdiag : ∀ m n, m ≠ n → rho m n = 0) {k : ℕ} (hk : 0 < k) (r : ℝ) :
    shadowComponent N M rho f phase k r = 0 := by
  rw [shadowComponent_eq_single_sum N M rho f phase hδ k r]
  refine Finset.sum_eq_zero ?_
  intro n hn
  by_cases h : n + k < N
  · have hne : n + k ≠ n := by
      intro hh
      have hlt : n < n + k := Nat.lt_add_of_pos_right hk
      rw [hh] at hlt
      exact absurd hlt (lt_irrefl n)
    have hz : rho (n + k) n = 0 := hdiag (n + k) n hne
    have hif : (if n + k < N then rho (n + k) n * f (n + k) n r else 0) = 0 := by
      simp [h, hz]
    rw [hif]
  · have hif : (if n + k < N then rho (n + k) n * f (n + k) n r else 0) = 0 := by simp [h]
    rw [hif]

/-! ## 5. Normalization of the density matrix -/

/-- In the number basis the trace of the density matrix is the sum of its diagonal
entries `∑_n ρ_{nn}` (§2). -/
public theorem trace_eq_sum_diag {N : ℕ} (rho : Matrix (Fin N) (Fin N) ℂ) :
    rho.trace = ∑ i : Fin N, rho i i := by
  simp [Matrix.trace, Matrix.diag]

/-- Normalization of a state: the unit trace `ρ.trace = 1` is `∑_n ρ_{nn} = 1` (§2). -/
public theorem state_trace_eq_one {N : ℕ} (rho : Matrix (Fin N) (Fin N) ℂ) (h : rho.trace = 1) :
    ∑ i : Fin N, rho i i = 1 := by
  rw [← trace_eq_sum_diag, h]

end

end QatlibQuantumMeasurement.Papers.SDistRecon09
