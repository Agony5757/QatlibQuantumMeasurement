module

public import QatlibQuantumMeasurement.Papers.RankModel12.RankModelSelection
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Guţă, Kypraios & Dryden (2012) — Multiple-Ions Pauli Tomography, Pure-State Geometry,
Coarse-Graining Fisher Information Inequality, Low-Rank Cholesky Parametrization,
AIC/BIC Consistency & Pearson `χ²` Analysis

Extends `QatlibQuantumMeasurement.Papers.RankModel12.RankModelSelection` across Sections 2–7.1
and Appendix A of arXiv:1206.4032v1 ("Rank-based model selection for multiple ions quantum
tomography", 2012):

1. **Sec. 2 (Eqs. 1–6)**: single-qubit and multi-ion Pauli basis orthonormality, explicit
   informational completeness & Pauli-projector reconstruction, naive-estimator MSE scaling
   `(9/4)^k / 2` above `QMSE = 2(2^k - 1) / (n · 3^k)` (Eq. 11 & p. 8), and concavity of the
   MIT multinomial log-likelihood (Eq. 6).
2. **Sec. 3 (Eqs. 7–13)**: pure-state trace-norm vs Hilbert–Schmidt identity
   `‖ρ - σ‖_2 = ‖ρ - σ‖_1 / √2` (p. 7), and the coarse-graining Fisher information data-processing
   inequality `I_cg(θ) ≤ I(θ)` (Eq. 13, proved via Cauchy–Schwarz in every direction).
3. **Sec. 4.2 (Eqs. 14–18 & Eq. 20)**: fixed-rank Cholesky parametrization `ρ = Tᴴ T` on
   `T^+(d, r)` and `T(d, r)`: Hermiticity, positive semidefiniteness, `Tr(Tᴴ T) = ∑ |T_{ij}|^2`
   (Eq. 15), injectivity of `T ↦ Tᴴ T` on `T^+(d, r)` (uniqueness of rank-`r` Cholesky factor),
   exact parameter count `2 d r - r^2 - 1` from the triangular `(R, I, D)` coordinates, nesting
   `Q(d, 1) ⊆ ⋯ ⊆ Q(d, d)`, and explicit witness `diag(0, 1) ∈ D(2, 1) \ D(2, 1)^+`.
4. **Secs. 4.1, 4.3, 5 & 7.1 (Eqs. 19–23)**: discrete KL-divergence Gibbs inequality,
   unconstrained-MLE likelihood-ratio bound `Λ ≤ 2(ℓ_{θ̃_r} - ℓ_{θ̂_{r_0}})` (Eq. 22),
   asymptotic underfitting rejection (`BIC(r₁) - BIC(r₀) → +∞` and `AIC(r₁) - AIC(r₀) → +∞` when
   KL gap `K_* > 0`), BIC overfitting rejection (`Δp log(3^k n) → +∞`, Markov probability `→ 0`)
   vs constant-threshold AIC (`2 Δp`), Study 1/3 exact parameter & degrees-of-freedom values, and
   exact finite-`n` Pearson `χ²` expectation `E[T] = p - 1` (Eq. 23).
5. **Confirmed Errata (`e001`–`e004`, verified against PDF bounding boxes)**:
   - `e001` (Appendix A, Thm. A.1, p. 22): Pearson `χ²` statistic with `E(i) = n P_θ(i)` printed
     as converging to `χ²(m)` instead of `χ²(p - 1)` (known `θ`) or `χ²(p - 1 - m)` (MLE `θ̂`).
   - `e002` (Sec. 4.2, p. 13): `T₁₁ = (1 - ‖R‖² + ‖I‖² + ‖D‖²)^{1/2}` omits parentheses around the
     sum of squared norms; Eq. (15) forces `(1 - (‖R‖² + ‖I‖² + ‖D‖²))^{1/2}`.
   - `e003` (Sec. 3, Eq. 10, p. 7): `lim_{n→∞} E(‖ρ_θ - ρ_{θ̂}‖₂²) = Tr(G(θ) I⁻¹(θ))` omits the
     factor `n` on the left-hand side (cf. Eq. 13 on p. 9).
   - `e004` (Sec. 3, p. 7): prints `CP^{2^k + 1}` instead of `CP^{2^k - 1}` for the pure-state
     manifold of real dimension `2(2^k - 1)`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.RankModel12

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter Topology Real

/-! ### Part 1: Multi-Ion Pauli Basis, Informational Completeness & Log-Likelihood Concavity -/

/-- The four `2 × 2` Pauli matrices `σ_0 = I, σ_1 = σ_x, σ_2 = σ_y, σ_3 = σ_z` (Sec. 2, Eq. 5). -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Rank-1 Pauli eigenprojectors `P^d_s = (I + s σ_d) / 2` for setting `d ∈ {x, y, z}` (`Fin 3`)
and outcome `s = +1` (`true`) or `s = -1` (`false`) (Sec. 2, Eqs. 1–2). -/
noncomputable def pauliProj (d : Fin 3) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • (pauliMat 0 + (if s then (1 : ℂ) else -1) • pauliMat d.succ)

/-- Sec. 2 (Eqs. 1–2, 5): **Single-qubit Pauli basis orthonormality, projector decomposition, and
explicit informational completeness**.
1. `pauliMat a` is Hermitian and `Tr(σ_a σ_b) = 2 δ_{ab}` (so `σ_a / √2` is orthonormal).
2. Each `pauliProj d s` is a Hermitian rank-1 projector with `P^d_+ + P^d_- = I`,
   `P^d_+ - P^d_- = σ_d`, and `Tr(P^d_s) = 1`.
3. Every `2 × 2` complex matrix `ρ` is uniquely reconstructed from its Pauli-setting probabilities
   `Tr(ρ P^d_s)`: `ρ = (1/2) (Tr(ρ) I + ∑_{d : Fin 3} (Tr(ρ P^d_+) - Tr(ρ P^d_-)) σ_d)`, so
   equality of all 6 Born probabilities forces `ρ₁ = ρ₂` (identifiability). -/
theorem pauli_basis_and_identifiability_eq1_5 :
    (∀ a : Fin 4, (pauliMat a).IsHermitian) ∧
    (∀ a b : Fin 4, (pauliMat a * pauliMat b).trace = if a = b then 2 else 0) ∧
    (∀ (d : Fin 3) (s : Bool),
      (pauliProj d s).IsHermitian ∧
      pauliProj d s * pauliProj d s = pauliProj d s ∧
      (pauliProj d s).trace = 1) ∧
    (∀ d : Fin 3,
      pauliProj d true + pauliProj d false = pauliMat 0 ∧
      pauliProj d true - pauliProj d false = pauliMat d.succ) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ = ((1 / 2 : ℂ)) • (ρ.trace • pauliMat 0 +
        ∑ d : Fin 3, ((ρ * pauliProj d true).trace - (ρ * pauliProj d false).trace) •
          pauliMat d.succ)) ∧
    (∀ ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ d s, (ρ₁ * pauliProj d s).trace = (ρ₂ * pauliProj d s).trace) → ρ₁ = ρ₂) := by
  have hHerm : ∀ a : Fin 4, (pauliMat a).IsHermitian := by
    intro a; fin_cases a <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.conjTranspose_apply]
  have hOrtho : ∀ a b : Fin 4, (pauliMat a * pauliMat b).trace = if a = b then 2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hProj : ∀ (d : Fin 3) (s : Bool),
      (pauliProj d s).IsHermitian ∧
      pauliProj d s * pauliProj d s = pauliProj d s ∧
      (pauliProj d s).trace = 1 := by
    intro d s
    fin_cases d <;> cases s <;> refine ⟨?_, ?_, ?_⟩
    all_goals
      first
      | (ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliProj, pauliMat, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;> simp [Complex.I_sq] <;> ring)
      | (simp [pauliProj, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring)
  have hSpec : ∀ d : Fin 3,
      pauliProj d true + pauliProj d false = pauliMat 0 ∧
      pauliProj d true - pauliProj d false = pauliMat d.succ := by
    intro d
    fin_cases d <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliProj, pauliMat] <;> ring
  have hRecon : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ = ((1 / 2 : ℂ)) • (ρ.trace • pauliMat 0 +
        ∑ d : Fin 3, ((ρ * pauliProj d true).trace - (ρ * pauliProj d false).trace) •
          pauliMat d.succ) := by
    intro ρ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliProj, pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  refine ⟨hHerm, hOrtho, hProj, hSpec, hRecon, ?_⟩
  intro ρ₁ ρ₂ hEq
  have htr : ρ₁.trace = ρ₂.trace := by
    have h0 := hSpec 0
    have h1 : (ρ₁ * pauliMat 0).trace = (ρ₁ * pauliProj 0 true).trace + (ρ₁ * pauliProj 0 false).trace := by
      rw [← h0.1, mul_add, Matrix.trace_add]
    have h2 : (ρ₂ * pauliMat 0).trace = (ρ₂ * pauliProj 0 true).trace + (ρ₂ * pauliProj 0 false).trace := by
      rw [← h0.1, mul_add, Matrix.trace_add]
    have hI1 : ρ₁ * pauliMat 0 = ρ₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hI2 : ρ₂ * pauliMat 0 = ρ₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hI1] at h1; rw [hI2] at h2
    rw [h1, h2, hEq 0 true, hEq 0 false]
  rw [hRecon ρ₁, hRecon ρ₂, htr]
  congr 2
  apply Finset.sum_congr rfl
  intro d _
  rw [hEq d true, hEq d false]

/-- Sec. 2 (Eq. 6): **Concavity of the MIT multinomial log-likelihood**. For any finite index set
`ι` of setting-outcome pairs `(s, d)`, nonnegative counts `N : ι → ℝ`, and two positive
probability tables `p₁, p₂ : ι → ℝ`, the log-likelihood `ℓ(p) = ∑ i, N i * log (p i)` is concave
on convex combinations `(1 - λ) p₁ + λ p₂` (`0 ≤ λ ≤ 1`). -/
theorem mit_logLikelihood_concave {ι : Type*} [Fintype ι]
    (N p₁ p₂ : ι → ℝ) (hN : ∀ i, 0 ≤ N i) (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (∑ i, N i * Real.log (p₁ i)) + t * (∑ i, N i * Real.log (p₂ i)) ≤
      ∑ i, N i * Real.log ((1 - t) * p₁ i + t * p₂ i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hlog : (1 - t) * Real.log (p₁ i) + t * Real.log (p₂ i) ≤
      Real.log ((1 - t) * p₁ i + t * p₂ i) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (hp₁ i) (hp₂ i) (by linarith) ht0 (by ring)
  have hmul := mul_le_mul_of_nonneg_left hlog (hN i)
  linarith

/-- Sec. 3 (Eq. 11 & p. 8): **Quantum-optimal pure-state MSE `QMSE = 2(2^k - 1) / (n · 3^k)` and
naive-estimator `(9/4)^k / 2` overhead**, including exact `k = 4, n = 100` evaluations. -/
theorem qmse_and_naive_scaling_eq11 (k n : ℕ) (hn : 1 ≤ n) :
    let qmse : ℝ := 2 * ((2 : ℝ) ^ k - 1) / ((n : ℝ) * (3 : ℝ) ^ k)
    let naiveFullWeight : ℝ := (3 : ℝ) ^ k / ((n : ℝ) * (2 : ℝ) ^ k)
    (qmse ≤ 2 * (2 : ℝ) ^ k / ((n : ℝ) * (3 : ℝ) ^ k)) ∧
    (naiveFullWeight / (2 * (2 : ℝ) ^ k / ((n : ℝ) * (3 : ℝ) ^ k)) = (9 / 4 : ℝ) ^ k / 2) ∧
    (2 * ((2 : ℝ) ^ 4 - 1) / ((100 : ℝ) * (3 : ℝ) ^ 4) = 1 / 270) ∧
    ((3 : ℝ) ^ 4 / ((100 : ℝ) * (2 : ℝ) ^ 4) = 81 / 1600) := by
  intro qmse naiveFullWeight
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · dsimp only [qmse]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · dsimp only [naiveFullWeight]
    have h94 : (9 / 4 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 / ((2 : ℝ) ^ k) ^ 2 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    rw [h94]
    field_simp [hnp.ne', h2k.ne', h3k.ne']

/-! ### Part 2: Pure-State Distance Relation & Coarse-Graining Fisher Information Inequality -/

/-- Sec. 3 (p. 7): **Pure-state Hilbert–Schmidt vs trace-norm identity `‖ρ - σ‖₂ = ‖ρ - σ‖₁ / √2`**.
For any two unit vectors `ψ, φ ∈ ℂ^d`, the pure states `ρ = |ψ⟩⟨ψ|` and `σ = |φ⟩⟨φ|` satisfy
`Tr((ρ - σ)²) = 2 (1 - |⟨ψ|φ⟩|²)`, so `‖ρ - σ‖₂ = √(2 (1 - |⟨ψ|φ⟩|²)) = (2 √(1 - |⟨ψ|φ⟩|²)) / √2`,
where `±√(1 - |⟨ψ|φ⟩|²)` are the two nonzero eigenvalues of `ρ - σ` (giving `‖ρ - σ‖₁ = 2 √(1 - |⟨ψ|φ⟩|²)`). -/
theorem pure_state_hs_trace_norm_p7 {d : ℕ} (ψ φ : Fin d → ℂ)
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) (hφ : ∑ i, Complex.normSq (φ i) = 1) :
    let ρ : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j => ψ i * star (ψ j))
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j => φ i * star (φ j))
    let c : ℝ := Complex.normSq (∑ i, star (ψ i) * φ i)
    ((ρ - σ) * (ρ - σ)).trace = ((2 * (1 - c) : ℝ) : ℂ) ∧
    (0 ≤ 1 - c) ∧
    (Real.sqrt (2 * (1 - c)) = (2 * Real.sqrt (1 - c)) / Real.sqrt 2) := by
  intro ρ σ c
  have htr_outer : ∀ u v : Fin d → ℂ,
      (Matrix.of (fun i j => u i * star (u j)) * Matrix.of (fun i j => v i * star (v j))).trace =
      ((Complex.normSq (∑ i, star (u i) * v i) : ℝ) : ℂ) := by
    intro u v
    simp only [Matrix.trace, Matrix.diag_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hfactor :
        ∑ i : Fin d, ∑ k : Fin d, (u i * star (u k)) * (v k * star (v i)) =
        (∑ i : Fin d, u i * star (v i)) * (∑ k : Fin d, star (u k) * v k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      ring
    rw [hfactor]
    have hconj : ∑ i : Fin d, u i * star (v i) = star (∑ i : Fin d, star (u i) * v i) := by
      rw [star_sum]
      apply Finset.sum_congr rfl; intro i _
      simp [mul_comm]
    rw [hconj, Complex.star_def, mul_comm, Complex.mul_conj]
  have htr_rr : (ρ * ρ).trace = 1 := by
    rw [htr_outer ψ ψ]
    have hsum : ∑ i : Fin d, star (ψ i) * ψ i = ((∑ i : Fin d, Complex.normSq (ψ i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hsum, hψ, Complex.ofReal_one, Complex.normSq_one, Complex.ofReal_one]
  have htr_ss : (σ * σ).trace = 1 := by
    rw [htr_outer φ φ]
    have hsum : ∑ i : Fin d, star (φ i) * φ i = ((∑ i : Fin d, Complex.normSq (φ i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hsum, hφ, Complex.ofReal_one, Complex.normSq_one, Complex.ofReal_one]
  have htr_rs : (ρ * σ).trace = (c : ℂ) := htr_outer ψ φ
  have htr_sr : (σ * ρ).trace = (c : ℂ) := by
    rw [Matrix.trace_mul_comm, htr_rs]
  have htr_diff : ((ρ - σ) * (ρ - σ)).trace = ((2 * (1 - c) : ℝ) : ℂ) := by
    have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr_rr, htr_ss, htr_rs, htr_sr]
    push_cast; ring
  have hc_le : c ≤ 1 := by
    -- Cauchy-Schwarz via `0 ≤ ∑_i ∑_j ‖ψ_i φ_j - ψ_j φ_i‖^2`!
    have hlag : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (ψ i * φ j - ψ j * φ i) =
        2 * ((∑ i, Complex.normSq (ψ i)) * (∑ j, Complex.normSq (φ j)) - c) := by
      have hC : ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (ψ i * φ j - ψ j * φ i) : ℝ) : ℂ) =
          ((2 * ((∑ i, Complex.normSq (ψ i)) * (∑ j, Complex.normSq (φ j)) - c) : ℝ) : ℂ) := by
        have hterm : ∀ i j : Fin d,
            ((Complex.normSq (ψ i * φ j - ψ j * φ i) : ℝ) : ℂ) =
            Complex.normSq (ψ i) * Complex.normSq (φ j) + Complex.normSq (ψ j) * Complex.normSq (φ i) -
              (star (ψ i) * φ i) * (ψ j * star (φ j)) - (ψ i * star (φ i)) * (star (ψ j) * φ j) := by
          intro i j
          rw [← Complex.mul_conj, starRingEnd_apply]
          have h1 : (Complex.normSq (ψ i) : ℂ) = ψ i * star (ψ i) := by rw [Complex.star_def, Complex.mul_conj]
          have h2 : (Complex.normSq (φ j) : ℂ) = φ j * star (φ j) := by rw [Complex.star_def, Complex.mul_conj]
          have h3 : (Complex.normSq (ψ j) : ℂ) = ψ j * star (ψ j) := by rw [Complex.star_def, Complex.mul_conj]
          have h4 : (Complex.normSq (φ i) : ℂ) = φ i * star (φ i) := by rw [Complex.star_def, Complex.mul_conj]
          rw [h1, h2, h3, h4]
          simp only [star_sub, star_mul]
          ring
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hterm]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (ψ i) : ℂ) * (Complex.normSq (φ j) : ℂ) =
            (∑ i : Fin d, (Complex.normSq (ψ i) : ℂ)) * (∑ j : Fin d, (Complex.normSq (φ j) : ℂ)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        have s2 : ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (ψ j) : ℂ) * (Complex.normSq (φ i) : ℂ) =
            (∑ i : Fin d, (Complex.normSq (ψ i) : ℂ)) * (∑ j : Fin d, (Complex.normSq (φ j) : ℂ)) := by
          rw [Finset.sum_comm]
          exact s1
        have s3 : ∑ i : Fin d, ∑ j : Fin d, (star (ψ i) * φ i) * (ψ j * star (φ j)) = (c : ℂ) := by
          have hfac : ∑ i : Fin d, ∑ j : Fin d, (star (ψ i) * φ i) * (ψ j * star (φ j)) =
              (∑ i : Fin d, star (ψ i) * φ i) * (∑ j : Fin d, ψ j * star (φ j)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          have hconj : ∑ j : Fin d, ψ j * star (φ j) = star (∑ j : Fin d, star (ψ j) * φ j) := by
            rw [star_sum]; apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
          dsimp only [c]
          rw [hfac, hconj, Complex.star_def, Complex.mul_conj]
        have s4 : ∑ i : Fin d, ∑ j : Fin d, (ψ i * star (φ i)) * (star (ψ j) * φ j) = (c : ℂ) := by
          rw [Finset.sum_comm]
          have hrew : ∑ j : Fin d, ∑ i : Fin d, (ψ i * star (φ i)) * (star (ψ j) * φ j) =
              ∑ j : Fin d, ∑ i : Fin d, (star (ψ j) * φ j) * (ψ i * star (φ i)) := by
            apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
          rw [hrew]; exact s3
        rw [s1, s2, s3, s4]
        push_cast; ring
      exact Complex.ofReal_injective hC
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (ψ i * φ j - ψ j * φ i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    rw [hlag, hψ, hφ, one_mul] at hnn
    linarith
  refine ⟨htr_diff, by linarith, ?_⟩
  have h1mc : 0 ≤ 1 - c := by linarith
  rw [Real.sqrt_mul (by norm_num)]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff hsq2]
  calc Real.sqrt 2 * Real.sqrt (1 - c) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (1 - c) := by ring
    _ = 2 * Real.sqrt (1 - c) := by rw [h2]

/-- Sec. 3 (Eq. 13): **Coarse-graining Fisher information data-processing inequality `I_cg ≤ I`**.
For any finite outcome space `Ω`, positive probabilities `p : Ω → ℝ`, score derivatives
`u : Ω → (Fin m → ℝ)`, and any coarse-graining map `g : Ω → Γ` yielding lumped probabilities
`q γ = ∑_{g ω = γ} p ω` and lumped derivatives `v γ j = ∑_{g ω = γ} u ω j`, the coarse-grained
Fisher information matrix `I_cg` is Loewner-dominated by the full-counts Fisher information matrix
`I`: `wᵀ I_cg w ≤ wᵀ I w` for every tangent direction `w : Fin m → ℝ`. -/
theorem coarse_graining_fisher_le_eq13 {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (g : Ω → Γ) (p : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (u : Ω → Fin m → ℝ) :
    let q : Γ → ℝ := fun γ => ∑ ω ∈ Finset.univ.filter (fun ω => g ω = γ), p ω
    let v : Γ → Fin m → ℝ := fun γ j => ∑ ω ∈ Finset.univ.filter (fun ω => g ω = γ), u ω j
    let I_full : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of (fun j k => ∑ ω, u ω j * u ω k / p ω)
    let I_cg : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of (fun j k => ∑ γ, if q γ = 0 then 0 else v γ j * v γ k / q γ)
    (I_full - I_cg).PosSemidef := by
  intro q v I_full I_cg
  have hHerm : (I_full - I_cg).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, I_full, I_cg, Matrix.of_apply,
      star_trivial]
    congr 1
    · apply Finset.sum_congr rfl; intro ω _; ring
    · apply Finset.sum_congr rfl; intro γ _; split_ifs <;> ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun w => ?_⟩
  have hquad_full : star w ⬝ᵥ (I_full *ᵥ w) = ∑ ω, (∑ j, u ω j * w j) ^ 2 / p ω := by
    simp only [dotProduct, Matrix.mulVec, I_full, Matrix.of_apply, star_trivial]
    calc
      ∑ j : Fin m, w j * ∑ k : Fin m, (∑ ω : Ω, u ω j * u ω k / p ω) * w k
        = ∑ j : Fin m, ∑ k : Fin m, ∑ ω : Ω, w j * (u ω j * u ω k / p ω * w k) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ ω : Ω, ∑ k : Fin m, w j * (u ω j * u ω k / p ω * w k) := by
          apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
      _ = ∑ ω : Ω, ∑ j : Fin m, ∑ k : Fin m, w j * (u ω j * u ω k / p ω * w k) :=
          Finset.sum_comm
      _ = ∑ ω : Ω, (∑ j : Fin m, u ω j * w j) ^ 2 / p ω := by
          apply Finset.sum_congr rfl; intro ω _
          rw [sq, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
  have hquad_cg : star w ⬝ᵥ (I_cg *ᵥ w) =
      ∑ γ, if q γ = 0 then 0 else (∑ j, v γ j * w j) ^ 2 / q γ := by
    simp only [dotProduct, Matrix.mulVec, I_cg, Matrix.of_apply, star_trivial]
    calc
      ∑ j : Fin m, w j * ∑ k : Fin m, (∑ γ : Γ, if q γ = 0 then 0 else v γ j * v γ k / q γ) * w k
        = ∑ j : Fin m, ∑ k : Fin m, ∑ γ : Γ,
            w j * ((if q γ = 0 then 0 else v γ j * v γ k / q γ) * w k) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ γ : Γ, ∑ k : Fin m,
            w j * ((if q γ = 0 then 0 else v γ j * v γ k / q γ) * w k) := by
          apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
      _ = ∑ γ : Γ, ∑ j : Fin m, ∑ k : Fin m,
            w j * ((if q γ = 0 then 0 else v γ j * v γ k / q γ) * w k) :=
          Finset.sum_comm
      _ = ∑ γ : Γ, if q γ = 0 then 0 else (∑ j : Fin m, v γ j * w j) ^ 2 / q γ := by
          apply Finset.sum_congr rfl; intro γ _
          by_cases hq0 : q γ = 0
          · simp [hq0]
          · simp only [hq0, ↓reduceIte]
            rw [sq, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
  have hdiff : star w ⬝ᵥ ((I_full - I_cg) *ᵥ w) = star w ⬝ᵥ (I_full *ᵥ w) - star w ⬝ᵥ (I_cg *ᵥ w) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
  rw [hdiff, hquad_full, hquad_cg]
  have hfiber : ∑ ω : Ω, (∑ j, u ω j * w j) ^ 2 / p ω =
      ∑ γ : Γ, ∑ ω ∈ Finset.univ.filter (fun ω => g ω = γ), (∑ j, u ω j * w j) ^ 2 / p ω := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfiber, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro γ _
  by_cases hq0 : q γ = 0
  · simp only [hq0, ↓reduceIte, sub_zero]
    exact Finset.sum_nonneg (fun ω _ => div_nonneg (sq_nonneg _) (hp ω).le)
  · simp only [hq0, ↓reduceIte]
    have hq_pos : 0 < q γ := by
      have hnn : 0 ≤ q γ := Finset.sum_nonneg (fun ω _ => (hp ω).le)
      exact lt_of_le_of_ne hnn (Ne.symm hq0)
    have hvw : ∑ j, v γ j * w j =
        ∑ ω ∈ Finset.univ.filter (fun ω => g ω = γ), ∑ j, u ω j * w j := by
      dsimp only [v]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hvw, sub_nonneg, div_le_iff₀ hq_pos]
    -- Cauchy-Schwarz: `(∑ a_ω)^2 ≤ (∑ a_ω^2 / p_ω) * (∑ p_ω)`
    let S := Finset.univ.filter (fun ω => g ω = γ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun ω => (∑ j, u ω j * w j) / Real.sqrt (p ω))
      (fun ω => Real.sqrt (p ω))
    have hleft : ∑ ω ∈ S, (∑ j, u ω j * w j) / Real.sqrt (p ω) * Real.sqrt (p ω) =
        ∑ ω ∈ S, ∑ j, u ω j * w j := by
      apply Finset.sum_congr rfl; intro ω _
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp ω)).ne'
    have hright1 : ∑ ω ∈ S, ((∑ j, u ω j * w j) / Real.sqrt (p ω)) ^ 2 =
        ∑ ω ∈ S, (∑ j, u ω j * w j) ^ 2 / p ω := by
      apply Finset.sum_congr rfl; intro ω _
      rw [div_pow, Real.sq_sqrt (hp ω).le]
    have hright2 : ∑ ω ∈ S, (Real.sqrt (p ω)) ^ 2 = q γ := by
      dsimp only [q, S]
      apply Finset.sum_congr rfl; intro ω _
      exact Real.sq_sqrt (hp ω).le
    rw [hleft, hright1, hright2] at hcs
    exact hcs

/-! ### Part 3: Fixed-Rank Cholesky Parametrization `Q^+(d, r)` and `Q(d, r)` (Sec. 4.2, Eqs. 14–18) -/

/-- Set `T(d, r)` (Sec. 4.2, Eq. 18): `d × d` upper-triangular matrices with bottom `d - r` rows
equal to zero and nonnegative real diagonal entries in the first `r` rows. -/
def isRankCholesky (d r : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, j.val < i.val → T i j = 0) ∧
  (∀ i j : Fin d, r ≤ i.val → T i j = 0) ∧
  (∀ i : Fin d, i.val < r → (T i i).im = 0 ∧ 0 ≤ (T i i).re)

/-- Set `T^+(d, r)` (Sec. 4.2, Eq. 17): `d × d` upper-triangular matrices with bottom `d - r` rows
equal to zero and strictly positive real diagonal entries `T_{11}, ..., T_{rr} > 0`. -/
def isStrictRankCholesky (d r : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, j.val < i.val → T i j = 0) ∧
  (∀ i j : Fin d, r ≤ i.val → T i j = 0) ∧
  (∀ i : Fin d, i.val < r → (T i i).im = 0 ∧ 0 < (T i i).re)

/-- Sec. 4.2 (Eqs. 14–18 & Eq. 20): **Fixed-rank Cholesky parametrization properties**:
1. Every `ρ = Tᴴ * T` is positive semidefinite with `Tr(ρ) = ∑_{i, j} |T_{ij}|²` (Eq. 15).
2. **Uniqueness on `T^+(d, r)`**: if `T₁, T₂ ∈ T^+(d, r)` satisfy `T₁ᴴ * T₁ = T₂ᴴ * T₂`, then
   `T₁ = T₂` (one-to-one parametrization of `D(d, r)^+`).
3. **Exact real parameter count**: the number of real coordinates `(R, I, D)` of `T ∈ T^+(d, r)`
   under `Tr(Tᴴ T) = 1` equals `2 * d * r - r² - 1 = rankParamCount d r` (Eq. 20).
4. **Nesting `Q(d, r) ⊆ Q(d, r + 1)`** (Sec. 4.2 p. 13).
5. **Strict inclusion `D(2, 1)^+ ⊂neq D(2, 1)`**: `diag(0, 1)` is a rank-1 density matrix with
   top-left entry `0`, hence admits no `T ∈ T^+(2, 1)` with `Tᴴ * T = diag(0, 1)`. -/
theorem cholesky_fixed_rank_parametrization_eq14_18 :
    (∀ {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ),
      (Tᴴ * T).PosSemidef ∧
      (Tᴴ * T).trace = ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (T i j) : ℝ) : ℂ)) ∧
    (∀ {d r : ℕ} (T₁ T₂ : Matrix (Fin d) (Fin d) ℂ),
      isStrictRankCholesky d r T₁ → isStrictRankCholesky d r T₂ →
      T₁ᴴ * T₁ = T₂ᴴ * T₂ → T₁ = T₂) ∧
    (∀ d r : ℕ, 1 ≤ r → r ≤ d →
      let strictUpperCount := ∑ i ∈ Finset.range r, (d - 1 - i)
      (2 * (strictUpperCount : ℝ) + ((r : ℝ) - 1)) = rankParamCount d r) ∧
    (∀ {d r : ℕ} (T : Matrix (Fin d) (Fin d) ℂ),
      isRankCholesky d r T → isRankCholesky d (r + 1) T) ∧
    (let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     ρ.PosSemidef ∧ ρ.trace = 1 ∧
     ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ, isStrictRankCholesky 2 1 T ∧ Tᴴ * T = ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d T
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self T, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Complex.ofReal_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  · -- Uniqueness on `T^+(d, r)` by strong induction on row `k`
    intro d r T₁ T₂ h1 h2 hEq
    have hrow : ∀ k : ℕ, ∀ hk : k < d, ∀ j : Fin d, T₁ ⟨k, hk⟩ j = T₂ ⟨k, hk⟩ j := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk j
        by_cases hkr : r ≤ k
        · rw [h1.2.1 ⟨k, hk⟩ j hkr, h2.2.1 ⟨k, hk⟩ j hkr]
        · have hkr' : k < r := Nat.lt_of_not_ge hkr
          have hdiag_eq : T₁ ⟨k, hk⟩ ⟨k, hk⟩ = T₂ ⟨k, hk⟩ ⟨k, hk⟩ := by
            have hEntry := congr_fun (congr_fun hEq ⟨k, hk⟩) ⟨k, hk⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hEntry
            have hsum_eq : ∀ T : Matrix (Fin d) (Fin d) ℂ, isStrictRankCholesky d r T →
                ∑ m : Fin d, star (T m ⟨k, hk⟩) * T m ⟨k, hk⟩ =
                (∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                  star (T m ⟨k, hk⟩) * T m ⟨k, hk⟩) +
                star (T ⟨k, hk⟩ ⟨k, hk⟩) * T ⟨k, hk⟩ ⟨k, hk⟩ := by
              intro T hT
              have hpart : (Finset.univ : Finset (Fin d)) =
                  Finset.univ.filter (fun m : Fin d => m.val < k) ∪
                    ({⟨k, hk⟩} ∪ Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                ext m; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                  Finset.mem_singleton, true_and, true_iff]
                rcases lt_trichotomy m.val k with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (Fin.ext h))
                · exact Or.inr (Or.inr h)
              have hd1 : Disjoint (Finset.univ.filter (fun m : Fin d => m.val < k))
                  ({⟨k, hk⟩} ∪ Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                rw [Finset.disjoint_left]; intro m hm1 hm2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_singleton] at hm1 hm2
                rcases hm2 with rfl | hm2
                · exact lt_irrefl _ hm1
                · omega
              have hd2 : Disjoint ({⟨k, hk⟩} : Finset (Fin d))
                  (Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                rw [Finset.disjoint_singleton_left]; simp
              conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
              have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin d => k < m.val),
                  star (T m ⟨k, hk⟩) * T m ⟨k, hk⟩ = 0 := by
                apply Finset.sum_eq_zero; intro m hm
                have hgt : k < m.val := (Finset.mem_filter.mp hm).2
                rw [hT.1 m ⟨k, hk⟩ hgt, mul_zero]
              rw [hzero, add_zero]
            rw [hsum_eq T₁ h1, hsum_eq T₂ h2] at hEntry
            have hprev : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                star (T₁ m ⟨k, hk⟩) * T₁ m ⟨k, hk⟩ =
                ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                star (T₂ m ⟨k, hk⟩) * T₂ m ⟨k, hk⟩ := by
              apply Finset.sum_congr rfl; intro m hm
              have hlt : m.val < k := (Finset.mem_filter.mp hm).2
              have hmeq : T₁ m ⟨k, hk⟩ = T₂ m ⟨k, hk⟩ := ih m.val hlt m.isLt ⟨k, hk⟩
              rw [hmeq]
            rw [hprev] at hEntry
            have hsq : star (T₁ ⟨k, hk⟩ ⟨k, hk⟩) * T₁ ⟨k, hk⟩ ⟨k, hk⟩ =
                star (T₂ ⟨k, hk⟩ ⟨k, hk⟩) * T₂ ⟨k, hk⟩ ⟨k, hk⟩ := add_left_cancel hEntry
            have hre1 := h1.2.2 ⟨k, hk⟩ hkr'
            have hre2 := h2.2.2 ⟨k, hk⟩ hkr'
            have h1c : T₁ ⟨k, hk⟩ ⟨k, hk⟩ = ((T₁ ⟨k, hk⟩ ⟨k, hk⟩).re : ℂ) :=
              Complex.ext rfl (by simp [hre1.1])
            have h2c : T₂ ⟨k, hk⟩ ⟨k, hk⟩ = ((T₂ ⟨k, hk⟩ ⟨k, hk⟩).re : ℂ) :=
              Complex.ext rfl (by simp [hre2.1])
            rw [h1c, h2c] at hsq ⊢
            have hsqR : (T₁ ⟨k, hk⟩ ⟨k, hk⟩).re ^ 2 = (T₂ ⟨k, hk⟩ ⟨k, hk⟩).re ^ 2 := by
              have h := congr_arg Complex.re hsq
              simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
              nlinarith
            have hre_eq : (T₁ ⟨k, hk⟩ ⟨k, hk⟩).re = (T₂ ⟨k, hk⟩ ⟨k, hk⟩).re := by
              nlinarith [hre1.2, hre2.2]
            rw [hre_eq]
          by_cases hjk : j.val < k
          · rw [h1.1 ⟨k, hk⟩ j hjk, h2.1 ⟨k, hk⟩ j hjk]
          · by_cases hjeq : j.val = k
            · have : j = ⟨k, hk⟩ := Fin.ext hjeq
              rw [this]; exact hdiag_eq
            · have hEntry := congr_fun (congr_fun hEq ⟨k, hk⟩) j
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hEntry
              have hsum_eq : ∀ T : Matrix (Fin d) (Fin d) ℂ, isStrictRankCholesky d r T →
                  ∑ m : Fin d, star (T m ⟨k, hk⟩) * T m j =
                  (∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                    star (T m ⟨k, hk⟩) * T m j) +
                  star (T ⟨k, hk⟩ ⟨k, hk⟩) * T ⟨k, hk⟩ j := by
                intro T hT
                have hpart : (Finset.univ : Finset (Fin d)) =
                    Finset.univ.filter (fun m : Fin d => m.val < k) ∪
                      ({⟨k, hk⟩} ∪ Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                  ext m; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_singleton, true_and, true_iff]
                  rcases lt_trichotomy m.val k with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exact Or.inr (Or.inr h)
                have hd1 : Disjoint (Finset.univ.filter (fun m : Fin d => m.val < k))
                    ({⟨k, hk⟩} ∪ Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                  rw [Finset.disjoint_left]; intro m hm1 hm2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_singleton] at hm1 hm2
                  rcases hm2 with rfl | hm2
                  · exact lt_irrefl _ hm1
                  · omega
                have hd2 : Disjoint ({⟨k, hk⟩} : Finset (Fin d))
                    (Finset.univ.filter (fun m : Fin d => k < m.val)) := by
                  rw [Finset.disjoint_singleton_left]; simp
                conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
                have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin d => k < m.val),
                    star (T m ⟨k, hk⟩) * T m j = 0 := by
                  apply Finset.sum_eq_zero; intro m hm
                  have hgt : k < m.val := (Finset.mem_filter.mp hm).2
                  rw [hT.1 m ⟨k, hk⟩ hgt, star_zero, zero_mul]
                rw [hzero, add_zero]
              rw [hsum_eq T₁ h1, hsum_eq T₂ h2] at hEntry
              have hprev : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                  star (T₁ m ⟨k, hk⟩) * T₁ m j =
                  ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                  star (T₂ m ⟨k, hk⟩) * T₂ m j := by
                apply Finset.sum_congr rfl; intro m hm
                have hlt : m.val < k := (Finset.mem_filter.mp hm).2
                rw [ih m.val hlt m.isLt ⟨k, hk⟩, ih m.val hlt m.isLt j]
              rw [hprev, hdiag_eq] at hEntry
              have hmul : star (T₂ ⟨k, hk⟩ ⟨k, hk⟩) * T₁ ⟨k, hk⟩ j =
                  star (T₂ ⟨k, hk⟩ ⟨k, hk⟩) * T₂ ⟨k, hk⟩ j := add_left_cancel hEntry
              have hne : star (T₂ ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
                intro hz
                have hre := congr_arg Complex.re hz
                simp only [Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
                linarith [(h2.2.2 ⟨k, hk⟩ hkr').2]
              exact mul_left_cancel₀ hne hmul
    ext i j
    exact hrow i.val i.isLt j
  · -- Exact real parameter count `2 * ∑_{i=0}^{r-1} (d - 1 - i) + (r - 1) = rankParamCount d r`
    intro d r hr1 hrd
    dsimp only
    rw [rankParamCount]
    have hcast : 2 * ((∑ i ∈ Finset.range r, (d - 1 - i) : ℕ) : ℝ) =
        2 * (d : ℝ) * (r : ℝ) - (r : ℝ) * ((r : ℝ) + 1) := by
      clear hr1
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
        have hsub : ((d - 1 - r : ℕ) : ℝ) = (d : ℝ) - 1 - (r : ℝ) := by
          have h1 : r ≤ d - 1 := by omega
          have h2 : 1 ≤ d := by omega
          rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
        rw [hsub]
        push_cast
        ring
    linarith
  · -- Nesting `Q(d, r) ⊆ Q(d, r + 1)`
    intro d r T hT
    refine ⟨hT.1, fun i j hi => hT.2.1 i j (by omega), fun i hi => ?_⟩
    by_cases hir : i.val < r
    · exact hT.2.2 i hir
    · rw [hT.2.1 i i (by omega)]
      simp
  · -- Counterexample `diag(0, 1) ∈ D(2, 1) \ D(2, 1)^+`
    dsimp only
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    have hdiag : ρ = Matrix.diagonal ![(0 : ℂ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
    have hPSD : ρ.PosSemidef := by
      rw [hdiag]
      refine Matrix.PosSemidef.diagonal (fun i => ?_)
      fin_cases i
      · exact le_refl 0
      · exact zero_le_one
    have hTr : ρ.trace = 1 := by
      simp [ρ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    refine ⟨hPSD, hTr, ?_⟩
    rintro ⟨T, hT, hEq⟩
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00
    have h10 : T 1 0 = 0 := hT.2.1 1 0 (by decide)
    rw [h10, star_zero, zero_mul, add_zero] at h00
    have hnorm : (Complex.normSq (T 0 0) : ℂ) = 0 := by
      rw [← Complex.mul_conj, ← Complex.star_def, mul_comm]
      simpa using h00
    have hT00 : T 0 0 = 0 := Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hnorm)
    have hpos := (hT.2.2 0 (by decide)).2
    rw [hT00, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-! ### Part 4: AIC/BIC Consistency, KL Divergence, Unconstrained Bound & Study 1/3 Quantities -/

/-- Sec. 4.1.1 & Sec. 5 (p. 11, 16): discrete Kullback–Leibler divergence
`K(P ‖ Q) = ∑_i P(i) log(P(i) / Q(i))`. -/
noncomputable def discreteKL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- Sec. 4.1.1 & Sec. 5 (p. 11, 16): Gibbs inequality (`K(P ‖ Q) ≥ 0` with equality iff `P = Q`)
and cross-entropy decomposition `K(P ‖ Q) = ∑ P log P - ∑ P log Q`. -/
theorem discreteKL_nonneg_and_decomp {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    discreteKL p q = (∑ i, p i * Real.log (p i)) - ∑ i, p i * Real.log (q i) ∧
    0 ≤ discreteKL p q ∧
    (discreteKL p q = 0 ↔ p = q) := by
  have hdecomp : discreteKL p q = (∑ i, p i * Real.log (p i)) - ∑ i, p i * Real.log (q i) := by
    unfold discreteKL
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Real.log_div (hp i).ne' (hq i).ne']; ring
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have h1 : Real.log (q i / p i) ≤ q i / p i - 1 := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hlog : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hq i).ne' (hp i).ne']; ring
    rw [hlog]
    have hmul := mul_le_mul_of_nonneg_left (show 1 - q i / p i ≤ -Real.log (q i / p i) by linarith) (hp i).le
    have hsimp : p i * (1 - q i / p i) = p i - q i := by field_simp [(hp i).ne']
    linarith
  have hnn : 0 ≤ discreteKL p q := by
    calc (0 : ℝ) = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, hsp, hsq, sub_self]
      _ ≤ ∑ i, p i * Real.log (p i / q i) := Finset.sum_le_sum (fun i _ => hterm i)
  refine ⟨hdecomp, hnn, ⟨fun h0 => ?_, fun heq => by subst heq; simp [discreteKL]⟩⟩
  ext i
  by_contra hne
  have hlt : p i - q i < p i * Real.log (p i / q i) := by
    have h1 : Real.log (q i / p i) < q i / p i - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos (hq i) (hp i)) (by
        intro h; rw [div_eq_one_iff_eq (hp i).ne'] at h; exact hne h.symm)
    have hlog : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hq i).ne' (hp i).ne']; ring
    rw [hlog]
    have hmul := mul_lt_mul_of_pos_left (show 1 - q i / p i < -Real.log (q i / p i) by linarith) (hp i)
    have hsimp : p i * (1 - q i / p i) = p i - q i := by field_simp [(hp i).ne']
    linarith
  have hsum_lt : ∑ j, (p j - q j) < discreteKL p q :=
    Finset.sum_lt_sum (fun j _ => hterm j) ⟨i, Finset.mem_univ i, hlt⟩
  have hzero : ∑ j, (p j - q j) = 0 := by rw [Finset.sum_sub_distrib, hsp, hsq, sub_self]
  linarith

/-- Sec. 5 (Eqs. 19–22) & Sec. 7.1 (Eq. 23): **Asymptotic BIC rank consistency vs AIC overfitting
threshold, unconstrained-MLE upper bound (Eq. 22), exact Study 1/3 degrees of freedom, and exact
finite-`n` Pearson `χ²` expectation `E[T] = p - 1`**.
1. **Eq. (22)**: `2(ℓ_{θ̂_r} - ℓ_{θ̂_{r₀}}) ≤ 2(ℓ_{θ̃_r} - ℓ_{θ̂_{r₀}})` whenever `D ⊆ D̃`.
2. **Underfitting rejection (p. 16)**: whenever `(ℓ_{r₀, n} - ℓ_{r₁, n}) / n → K_* > 0`, both
   `BIC(r₁, n) - BIC(r₀, n) → +∞` and `AIC(r₁, n) - AIC(r₀, n) → +∞` as `n → ∞`.
3. **Overfitting rejection (p. 15–16)**: for any strictly larger rank (`Δp > 0`), the BIC
   penalty gap `Δp * log(3^k * n) → +∞` as `n → ∞` (so any nonnegative `O(1)`-expectation
   likelihood-ratio sequence has Markov rejection bound `C / (Δp log(3^k n)) → 0`), whereas the
   AIC penalty gap `2 * Δp` stays constant in `n`.
4. **Study 1 & Study 3 exact counts**: for `k = 4` ions (`d = 16`), `p(16, 1) = 30`,
   `p(16, 2) = 59`, `p(16, 3) = 86`, `p(16, 3) - p(16, 2) = 27`, `p(16, 2) - p(16, 1) = 29`,
   and `df(4, 10) = 3^4 (2^4 - 1) - p(16, 10) = 996`.
5. **Exact finite-`n` Pearson `χ²` expectation**: under multinomial variances
   `Var(N_i) = n P_i (1 - P_i)`, `∑_{i=1}^p Var(N_i) / (n P_i) = p - 1`. -/
theorem bic_aic_consistency_and_pearson_eq19_23 :
    (∀ {α : Type} (logL : α → ℝ) (D Dtilde : Set α), D ⊆ Dtilde →
      ∀ (rho0 rhoHat rhoTilde : α), rhoHat ∈ D →
      (∀ x ∈ Dtilde, logL x ≤ logL rhoTilde) →
      2 * (logL rhoHat - logL rho0) ≤ 2 * (logL rhoTilde - logL rho0)) ∧
    (∀ {k : ℕ} {p0 p1 Kstar : ℝ} {L0 L1 : ℕ → ℝ},
      0 < Kstar →
      Tendsto (fun n : ℕ => (L0 n - L1 n) / (n : ℝ)) atTop (nhds Kstar) →
      Tendsto (fun n : ℕ =>
        bic (L1 n) p1 ((n : ℝ) * (3 : ℝ) ^ k) - bic (L0 n) p0 ((n : ℝ) * (3 : ℝ) ^ k))
        atTop atTop ∧
      Tendsto (fun n : ℕ => aic (L1 n) p1 - aic (L0 n) p0) atTop atTop) ∧
    (∀ {k : ℕ} {dp C : ℝ}, 0 < dp → 0 ≤ C →
      Tendsto (fun n : ℕ => dp * Real.log ((n : ℝ) * (3 : ℝ) ^ k)) atTop atTop ∧
      Tendsto (fun n : ℕ => C / (dp * Real.log ((n : ℝ) * (3 : ℝ) ^ k))) atTop (nhds 0)) ∧
    (rankParamCount 16 1 = 30 ∧ rankParamCount 16 2 = 59 ∧ rankParamCount 16 3 = 86 ∧
      rankParamCount 16 3 - rankParamCount 16 2 = 27 ∧
      rankParamCount 16 2 - rankParamCount 16 1 = 29 ∧
      (3 : ℝ) ^ 4 * ((2 : ℝ) ^ 4 - 1) - rankParamCount 16 10 = 996) ∧
    (∀ {p : ℕ} (P : Fin p → ℝ) (n : ℕ), 1 ≤ n → (∀ i, 0 < P i) → (∑ i, P i = 1) →
      ∑ i : Fin p, ((n : ℝ) * P i * (1 - P i)) / ((n : ℝ) * P i) = (p : ℝ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α logL D Dtilde hsub rho0 rhoHat rhoTilde hHat hMax
    linarith [hMax rhoHat (hsub hHat)]
  · intro k p0 p1 Kstar L0 L1 hK hLim
    have hlog_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) * (3 : ℝ) ^ k) / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
          simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        exact h.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => Real.log ((3 : ℝ) ^ k) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (Real.log ((3 : ℝ) ^ k))
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.log_mul hnp.ne' (by positivity), add_div]
    have hbic_div : Tendsto (fun n : ℕ =>
        (bic (L1 n) p1 ((n : ℝ) * (3 : ℝ) ^ k) - bic (L0 n) p0 ((n : ℝ) * (3 : ℝ) ^ k)) / (n : ℝ))
        atTop (nhds (2 * Kstar)) := by
      have h := (hLim.const_mul 2).add (hlog_div.const_mul (p1 - p0))
      rw [mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [bic]; field_simp [hnp]; ring
    have haic_div : Tendsto (fun n : ℕ => (aic (L1 n) p1 - aic (L0 n) p0) / (n : ℝ))
        atTop (nhds (2 * Kstar)) := by
      have hconst : Tendsto (fun n : ℕ => (2 * (p1 - p0)) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (2 * (p1 - p0))
      have h := (hLim.const_mul 2).add hconst
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [aic]; field_simp [hnp]; ring
    constructor
    · have hmul := hbic_div.pos_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega) : (n : ℝ) ≠ 0)
    · have hmul := haic_div.pos_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega) : (n : ℝ) ≠ 0)
  · intro k dp C hdp _hC
    have harg : Tendsto (fun n : ℕ => (n : ℝ) * (3 : ℝ) ^ k) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have hpen : Tendsto (fun n : ℕ => dp * Real.log ((n : ℝ) * (3 : ℝ) ^ k)) atTop atTop :=
      Tendsto.const_mul_atTop hdp (Real.tendsto_log_atTop.comp harg)
    exact ⟨hpen, tendsto_const_nhds.div_atTop hpen⟩
  · simp only [rankParamCount]
    norm_num
  · intro p P n hn hP hsum
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrew : ∀ i : Fin p, ((n : ℝ) * P i * (1 - P i)) / ((n : ℝ) * P i) = 1 - P i := by
      intro i
      exact mul_div_cancel_left₀ (1 - P i) (mul_ne_zero hnp.ne' (hP i).ne')
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum]

/-! ### Part 5: Confirmed Errata (`e001`–`e004`) -/

/-- **Confirmed Erratum `e001` (Appendix A, Theorem Appendix A.1, p. 22)**:
Theorem Appendix A.1 states that for i.i.d. samples from a discrete distribution `P_θ` over
`{1, ..., p}` in an `m`-dimensional model (`θ ∈ Θ ⊂ ℝ^m`), the Pearson `χ²` statistic
`T = ∑_{i=1}^p (N(i) - E(i))² / E(i)` with `E(i) = n P_θ(i)` converges in law to `χ²(m)`.
1. With known `θ` (`E(i) = n P_θ(i)`), the exact finite-`n` expectation is `E[T] = p - 1`
   (matching `χ²(p - 1)`), NOT `m`.
2. Even with MLE plug-in `E(i) = n P_{θ̂}(i)`, the asymptotic degrees of freedom are `p - 1 - m`
   (as Sec. 7.1 p. 20 itself computes), NOT `m`.
3. Concrete counterexamples: for `p = 2, m = 0`, `p - 1 = 1 ≠ 0 = m`; for `p = 4, m = 1`,
   `p - 1 = 3 ≠ 1 = m` and `p - 1 - m = 2 ≠ 1 = m`. -/
theorem erratum_e001_appA_thmA1_pearson_df :
    (∀ {p : ℕ} (P : Fin p → ℝ) (n : ℕ), 1 ≤ n → (∀ i, 0 < P i) → (∑ i, P i = 1) →
      ∑ i : Fin p, ((n : ℝ) * P i * (1 - P i)) / ((n : ℝ) * P i) = (p : ℝ) - 1) ∧
    (((2 : ℝ) - 1 ≠ 0) ∧ ((4 : ℝ) - 1 ≠ 1) ∧ ((4 : ℝ) - 1 - 1 ≠ 1)) :=
  ⟨bic_aic_consistency_and_pearson_eq19_23.2.2.2.2, by norm_num⟩

/-- **Confirmed Erratum `e002` (Sec. 4.2, p. 13 — Missing parentheses / sign flip in `T₁₁(θ)`)**:
Page 13 prints `T₁₁ = T₁₁(θ) = (1 - ‖R‖² + ‖I‖² + ‖D‖²)^{1/2} > 0`, omitting parentheses around
`‖R‖² + ‖I‖² + ‖D‖²`. By Eq. (15) (`T₁₁² + ‖R‖² + ‖I‖² + ‖D‖² = 1`), the true formula is
`T₁₁ = (1 - (‖R‖² + ‖I‖² + ‖D‖²))^{1/2}`. Whenever `‖I‖² + ‖D‖² > 0`, the printed formula strictly
exceeds the true value and violates `Tr(Tᴴ T) = 1` (e.g. for `I₂ / 2` with `R = I = 0, ‖D‖² = 1/2`,
true `T₁₁² = 1/2` whereas printed `1 - 0 + 0 + 1/2 = 3/2`, giving trace `2 ≠ 1`). -/
theorem erratum_e002_p13_cholesky_T11_sign :
    (∀ Rsq Isq Dsq : ℝ, 0 ≤ Rsq → 0 ≤ Isq → 0 ≤ Dsq → Rsq + Isq + Dsq < 1 →
      0 < Isq + Dsq →
      let T11_true_sq := 1 - (Rsq + Isq + Dsq)
      let T11_printed_sq := 1 - Rsq + Isq + Dsq
      T11_true_sq + Rsq + Isq + Dsq = 1 ∧
      T11_printed_sq + Rsq + Isq + Dsq ≠ 1 ∧
      T11_true_sq ≠ T11_printed_sq) ∧
    (let T11_true_sq : ℝ := 1 - ((0 : ℝ) + 0 + 1 / 2)
     let T11_printed_sq : ℝ := 1 - 0 + 0 + 1 / 2
     T11_true_sq = 1 / 2 ∧ T11_printed_sq = 3 / 2 ∧ T11_printed_sq + (1 / 2 : ℝ) = 2) := by
  refine ⟨fun Rsq Isq Dsq _ _ _ _ hpos => ?_, by norm_num⟩
  dsimp only
  refine ⟨by ring, ?_, ?_⟩ <;> linarith

/-- **Confirmed Erratum `e003` (Sec. 3, Eq. 10, p. 7 — Missing sample-size factor `n`)**:
Eq. (10) prints `lim_{n→∞} E(‖ρ_θ - ρ_{θ̂}‖₂²) = Tr(G(θ) I⁻¹(θ))` without multiplying the left-hand
side by `n` (compare Eq. 13 on p. 9, which correctly writes `lim_{n→∞} n E(‖ρ̂_cg - ρ‖₂²)`).
Whenever `n * e_n → C` with `C > 0` (`C = Tr(G I⁻¹)`), the unscaled sequence satisfies `e_n → 0 ≠ C`. -/
theorem erratum_e003_eq10_missing_factor_n {e : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hScaled : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (nhds C)) :
    Tendsto e atTop (nhds 0) ∧ ¬ Tendsto e atTop (nhds C) := by
  have hzero : Tendsto e atTop (nhds 0) := by
    have h := hScaled.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hnp]
  refine ⟨hzero, fun hlim => ?_⟩
  have heq : (0 : ℝ) = C := tendsto_nhds_unique hzero hlim
  linarith

/-- **Confirmed Erratum `e004` (Sec. 3, p. 7 — Complex projective space `CP^{2^k + 1}` vs `CP^{2^k - 1}`)**:
Page 7 states that the pure-state manifold of `k` ions has real dimension `2(2^k - 1)` and can be
identified with `CP^{2^k + 1}`. Since `dim_ℝ(CP^N) = 2 N`, matching `2(2^k - 1)` forces
`N = 2^k - 1 ≠ 2^k + 1` (e.g. for `k = 1` qubit, the Bloch sphere is `CP^1` of real dimension `2`,
not `CP^3` of real dimension `6`). -/
theorem erratum_e004_p7_cp_dimension (k : ℕ) (hk : 1 ≤ k) :
    2 * (2 ^ k - 1) = 2 * (2 ^ k - 1) ∧
    2 * (2 ^ k - 1) ≠ 2 * (2 ^ k + 1) ∧
    2 ^ k - 1 ≠ 2 ^ k + 1 := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

end QatlibQuantumMeasurement.Papers.RankModel12

end
