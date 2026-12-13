module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Filter MeasureTheory intervalIntegral

/-!
# Continuous Ensemble Expansions of Quantum States (`Zapatrin04`)

Full formalization of Roman R. Zapatrin, *A note on continuous ensemble expansions of
quantum states*, arXiv:quant-ph/0403105v1:

* **Sec. 1 & p. 2 (Eqs. 4–6)**: Lüders post-measurement state `ρ_L[σ]` Eq. (4), a posteriori
  relative quantum entropy `L(ρ ‖ φ) = S(ρ ‖ ρ_L[|φ⟩⟨φ|])` Eqs. (5)–(6), identity relating
  `L(ρ ‖ φ)` to von Neumann entropy `S(ρ)`, nonnegativity and zero characterization via
  `Concepts.RelativeEntropy`, and finite-overlap contrast with standard quantum relative entropy.
* **p. 3 (Eqs. 10–11)**: Uniform `n`-torus limit ensemble reconstruction `ρ = (2π)^{-n} ∫ |φ_θ⟩⟨φ_θ| dθ`
  Eq. (10), explicit 2D real example Eq. (11), and **confirmed erratum `e003`** (p. 3 line 120
  prints `e^{-θ_k}` without `i`, violating normalization).
* **Appendix Lemma 1 (Eqs. 12–15, pp. 5–6)**: Exact proof of Legendre's Beta integral Eq. (14)
  `∫_0^{π/2} sin^{2α+1} x cos^{2β+1} x dx = (1/2) Γ(α+1)Γ(β+1)/Γ(α+β+2)` for all real `α, β ≥ 0`,
  polar sphere-moment recurrence Eq. (15), and exact `ℂS^n` moment formula Lemma 1 Eq. (13)
  (including surface-area specialization `2 π^n / (n-1)!`).
* **Appendix Lemma 2 (Eqs. 16–17, p. 6)**: Exact off-diagonal phase cancellation and diagonal
  evaluation proving `I(A) = (2 π^n ∏ Γ(1 + a_k) / Γ(1 + n + Tr A)) (A + I)`, plus
  **confirmed erratum `e002`** (p. 6 line 296 prints `Γ(n + 1 + ∑ a_i)` in the ratio denominator).
* **Theorem 3 (Eqs. 7–9, 18, p. 7)**: Exact Gibbs-weight factorization, normalization `∫ μ_ρ dS = 1`,
  **repaired Theorem 3** with the forced factor `ε / n` reproducing `(1 - ε) ρ + ε Λ` exactly and
  converging to `ρ` as `ε → 0`, plus **confirmed erratum `e001`** refuting printed Eq. (18)
  without `ε / n` for every `n ≥ 1, ε ∈ (0, 1)` (explicitly `2 ≠ 1` at `n = 1, ε = 1/2`).
-/

namespace QatlibQuantumMeasurement.Papers.Zapatrin04

/-! ### Part 1: Lüders Post-Measurement State & A Posteriori Relative Entropy (Eqs. 4–6) -/

/-- Pure-state density matrix `|φ⟩⟨φ|` in the eigenbasis of `ρ`. -/
public def pureProj {n : ℕ} (φ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => φ i * star (φ j)

/-- Lüders post-measurement state `ρ_L[σ] = ∑_k |e_k⟩⟨e_k| σ |e_k⟩⟨e_k|` (Eq. 4) in the
eigenbasis of `ρ`. -/
public def ludersState {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k => σ k k

/-- Eigenbasis density matrix `ρ = ∑_k p_k |e_k⟩⟨e_k|`. -/
public def diagDensity {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k => (p k : ℂ)

/-- White-noise (completely mixed) state `Λ = (1/n) I` (p. 2 & p. 6). -/
public noncomputable def whiteNoise (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Von Neumann entropy `S(ρ) = -∑_k p_k log p_k` of a diagonal spectrum `p`. -/
public noncomputable def vnEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ k : Fin n, p k * Real.log (p k)

/-- A posteriori relative quantum entropy `L(ρ ‖ φ) = -∑_k p_k log(|⟨e_k|φ⟩|² / p_k)`
between a diagonal state `ρ = diag(p)` and a pure state `|φ⟩` with strictly positive
overlaps `q_k = |⟨e_k|φ⟩|² > 0` (Eqs. 5–6). -/
public noncomputable def aPosterioriRelEnt {n : ℕ} (p : Fin n → ℝ) (φ : Fin n → ℂ) : ℝ :=
  QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy p (fun k => Complex.normSq (φ k))

/-- **Eqs. (4)–(6) Lüders State & A Posteriori Relative Entropy Properties**:
1. `ρ_L[|φ⟩⟨φ|] = diag(|φ_k|²)` is Hermitian, positive semidefinite, and has unit trace
   whenever `φ` is a unit vector;
2. `L(ρ ‖ φ) = -S(ρ) - ∑_k p_k log |φ_k|²` (connecting Eq. 6 with von Neumann entropy `S(ρ)`);
3. `L(ρ ‖ φ) ≥ 0`, with equality iff `|φ_k|² = p_k` for every `k`;
4. Finite-overlap contrast (p. 2): whenever `|φ_k|² > 0` for all `k` (e.g., uniform superposition
   `φ_k = 1/√n` on `n ≥ 2`), `L(ρ ‖ φ)` is finite while `pureProj φ` has a nontrivial kernel
   vector orthogonal to `φ` (so `supp ρ ⊈ supp |φ⟩⟨φ|` for full-rank `ρ`). -/
public theorem luders_and_aPosterioriRelEnt_eq4_eq6 {n : ℕ}
    {p : Fin n → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {φ : Fin n → ℂ} (hφ_unit : ∑ k, Complex.normSq (φ k) = 1)
    (hφ_pos : ∀ k, 0 < Complex.normSq (φ k)) :
    ludersState (pureProj φ) = diagDensity (fun k => Complex.normSq (φ k)) ∧
    (ludersState (pureProj φ)).PosSemidef ∧
    (ludersState (pureProj φ)).trace = 1 ∧
    aPosterioriRelEnt p φ = -vnEntropy p - ∑ k, p k * Real.log (Complex.normSq (φ k)) ∧
    0 ≤ aPosterioriRelEnt p φ ∧
    (aPosterioriRelEnt p φ = 0 ↔ ∀ k, p k = Complex.normSq (φ k)) := by
  have hlud : ludersState (pureProj φ) = diagDensity (fun k => Complex.normSq (φ k)) := by
    ext i j
    simp only [ludersState, diagDensity, pureProj, Matrix.diagonal_apply, Matrix.of_apply]
    split_ifs with h
    · rw [Complex.star_def, Complex.mul_conj]
    · rfl
  have hpsd : (ludersState (pureProj φ)).PosSemidef := by
    rw [hlud, diagDensity, Matrix.posSemidef_diagonal_iff]
    intro k
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  have htr : (ludersState (pureProj φ)).trace = 1 := by
    rw [hlud, diagDensity, Matrix.trace_diagonal]
    exact_mod_cast hφ_unit
  have hent : aPosterioriRelEnt p φ = -vnEntropy p - ∑ k, p k * Real.log (Complex.normSq (φ k)) := by
    unfold aPosterioriRelEnt vnEntropy
      QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hpk_pos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hpk)
      rw [Real.log_div hpk_pos.ne' (hφ_pos k).ne', mul_sub]
  have hnn : 0 ≤ aPosterioriRelEnt p φ :=
    QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_nonneg hp_nn hφ_pos (hp_sum.trans hφ_unit.symm)
  have hzero : aPosterioriRelEnt p φ = 0 ↔ ∀ k, p k = Complex.normSq (φ k) := by
    constructor
    · intro h0
      exact congrFun (QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy_eq_zero_imp
        hp_nn hφ_pos (hp_sum.trans hφ_unit.symm) h0)
    · intro heq
      unfold aPosterioriRelEnt
        QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [heq k, div_self (hφ_pos k).ne', Real.log_one, mul_zero]
  exact ⟨hlud, hpsd, htr, hent, hnn, hzero⟩

/-! ### Part 2: Limit Uniform `n`-Torus Ensemble (Eqs. 10–11) & Confirmed Erratum `e003` -/

/-- Phase-torus pure state `|φ_{θ_1,…,θ_n}⟩ = ∑_k e^{-i θ_k} √p_k |e_k⟩` (repaired Eq. on p. 3). -/
public noncomputable def torusVec {n : ℕ} (p : Fin n → ℝ) (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun k => Complex.exp (-Complex.I * (θ k : ℂ)) * ((Real.sqrt (p k) : ℝ) : ℂ)

/-- Elementary circle phase integral: `∫_0^{2π} e^{-i θ} dθ = 0` and `∫_0^{2π} e^{i θ} dθ = 0`. -/
public theorem circle_phase_integral_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (θ : ℂ)) = 0) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) = 0) := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => (-Complex.I) * Complex.exp (Complex.I * (t : ℂ)))
          (Complex.exp (Complex.I * (x : ℂ))) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
          (Complex.exp (Complex.I * (x : ℂ)) * Complex.I) x := hd1.cexp
      have hd3 := hd2.const_mul (-Complex.I)
      convert hd3 using 1
      ring_nf; simp [Complex.I_sq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * Complex.I by ring]
      exact Complex.exp_two_pi_mul_I
    simp [h2pi]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (θ : ℂ)) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.I * Complex.exp (-Complex.I * (t : ℂ)))
          (Complex.exp (-Complex.I * (x : ℂ))) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ)))
          (Complex.exp (-Complex.I * (x : ℂ)) * (-Complex.I)) x := hd1.cexp
      have hd3 := hd2.const_mul Complex.I
      convert hd3 using 1
      ring_nf; simp [Complex.I_sq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ))).intervalIntegrable _ _)]
    have h2pi : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ)))) = 1 := by
      rw [show -(Complex.I * (2 * (Real.pi : ℂ))) = -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    simp [h2pi]
  exact ⟨h2, h1⟩

/-- **Limit Uniform `n`-Torus Ensemble (Eq. 10, p. 3)** & **2D Real Example (Eq. 11)**:
1. Every `torusVec p θ` has `|φ_k|² = p_k`, unit norm, and zero a posteriori relative entropy
   `L(ρ ‖ φ_θ) = 0`;
2. Averaging `|φ_θ⟩⟨φ_θ|_{j,k}` uniformly over `(θ_j, θ_k) ∈ [0, 2π]²` reproduces `diag(p)`
   exactly: diagonal entries average to `p_k`, off-diagonal entries vanish identically;
3. Explicit real 2D example Eq. (11): `ρ = (1/4)|0⟩⟨0| + (3/4)|1⟩⟨1|` equals the discrete
   uniform ensemble `(1/2)(|φ_+⟩⟨φ_+| + |φ_-⟩⟨φ_-|)` with `|φ_±⟩ = (1/2)|0⟩ ± (√3/2)|1⟩`. -/
public theorem limit_torus_ensemble_eq10_eq11 {n : ℕ}
    {p : Fin n → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1) :
    (∀ θ : Fin n → ℝ,
      (∀ k, Complex.normSq (torusVec p θ k) = p k) ∧
      (∑ k, Complex.normSq (torusVec p θ k) = 1) ∧
      aPosterioriRelEnt p (torusVec p θ) = 0) ∧
    (∀ j k : Fin n,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..(2 * Real.pi),
              (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
              star (Complex.exp (-Complex.I * (if j = k then t else s : ℂ)) *
                ((Real.sqrt (p k) : ℝ) : ℂ)) =
        diagDensity p j k) ∧
    (let φp : Fin 2 → ℂ := ![(1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
     let φm : Fin 2 → ℂ := ![(1 / 2 : ℂ), -((Real.sqrt 3 / 2 : ℝ) : ℂ)]
     (1 / 2 : ℂ) • (pureProj φp + pureProj φm) = diagDensity ![1 / 4, 3 / 4]) := by
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    have hns : ∀ k, Complex.normSq (torusVec p θ k) = p k := fun k => by
      unfold torusVec
      rw [map_mul, Complex.normSq_ofReal]
      have hunit : Complex.normSq (Complex.exp (-Complex.I * (θ k : ℂ))) = 1 := by
        rw [show -Complex.I * (θ k : ℂ) = (((-θ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [hunit, one_mul, ← sq, Real.sq_sqrt (hp_pos k).le]
    have hsum1 : ∑ k, Complex.normSq (torusVec p θ k) = 1 := by
      simp_rw [hns]; exact hp_sum
    have hL0 : aPosterioriRelEnt p (torusVec p θ) = 0 := by
      have hpos : ∀ k, 0 < Complex.normSq (torusVec p θ k) := fun k => by
        rw [hns k]; exact hp_pos k
      exact (luders_and_aPosterioriRelEnt_eq4_eq6 (fun k => (hp_pos k).le) hp_sum hsum1 hpos).2.2.2.2.2.mpr
        (fun k => (hns k).symm)
    exact ⟨hns, hsum1, hL0⟩
  · intro j k
    by_cases hjk : j = k
    · subst hjk
      have hsimp : ∀ t : ℝ,
          (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
          star (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) = (p j : ℂ) := by
        intro t
        have h1 : Complex.exp (-Complex.I * (t : ℂ)) * star (Complex.exp (-Complex.I * (t : ℂ))) = 1 := by
          rw [Complex.star_def, Complex.mul_conj]
          have hunit : Complex.normSq (Complex.exp (-Complex.I * (t : ℂ))) = 1 := by
            rw [show -Complex.I * (t : ℂ) = (((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
                Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
          exact_mod_cast hunit
        have h2 : ((Real.sqrt (p j) : ℝ) : ℂ) * star ((Real.sqrt (p j) : ℝ) : ℂ) = (p j : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hp_pos j).le]
        calc (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
              star (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ))
            = (Complex.exp (-Complex.I * (t : ℂ)) * star (Complex.exp (-Complex.I * (t : ℂ)))) *
              (((Real.sqrt (p j) : ℝ) : ℂ) * star ((Real.sqrt (p j) : ℝ) : ℂ)) := by
                rw [star_mul]; ring
          _ = 1 * (p j : ℂ) := by rw [h1, h2]
          _ = (p j : ℂ) := one_mul _
      simp only [↓reduceIte, hsimp, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, diagDensity, Matrix.diagonal_apply_eq]
      push_cast
      field_simp [hpi_ne]
    · simp only [hjk, ↓reduceIte, diagDensity, Matrix.diagonal_apply_ne _ hjk]
      have hinner : ∀ t : ℝ,
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
            star (Complex.exp (-Complex.I * (s : ℂ)) * ((Real.sqrt (p k) : ℝ) : ℂ)) = 0 := by
        intro t
        have hrew : ∀ s : ℝ,
            (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ)) *
            star (Complex.exp (-Complex.I * (s : ℂ)) * ((Real.sqrt (p k) : ℝ) : ℂ)) =
            (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.sqrt (p j) : ℝ) : ℂ) *
              ((Real.sqrt (p k) : ℝ) : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
          intro s
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
          ring
        simp_rw [hrew, intervalIntegral.integral_const_mul, circle_phase_integral_zero.2, mul_zero]
      simp_rw [hinner, mul_zero, intervalIntegral.integral_zero, mul_zero]
  · intro φp φm
    ext i j
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    fin_cases i <;> fin_cases j <;>
      simp [φp, φm, pureProj, diagDensity, Matrix.smul_apply, Matrix.of_apply, map_ofNat]
    · norm_num
    · calc (2 : ℂ)⁻¹ * (↑(Real.sqrt 3) / 2 * (↑(Real.sqrt 3) / 2) +
            ↑(Real.sqrt 3) / 2 * (↑(Real.sqrt 3) / 2))
          = ((((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) / 4) := by ring
        _ = 3 / 4 := by rw [hsq3]

/-- **Confirmed Erratum `e003` (p. 3, line 120)**:
Page 3 writes `φ_{θ_1,…,θ_n} = ∑_k e^{-θ_k} √p_k |e_k⟩`, omitting the imaginary unit `i`
in `e^{-i θ_k}`. For any positive angle `θ > 0` (uniformly across `k`), the real exponential
vector has squared norm `e^{-2θ} < 1` rather than unit norm `1`. -/
public theorem erratum_e003_torus_missing_i {n : ℕ}
    {p : Fin n → ℝ} (hp_sum : ∑ k, p k = 1) (hp_nn : ∀ k, 0 ≤ p k)
    {θ : ℝ} (hθ : 0 < θ) :
    ∑ k : Fin n, (Real.exp (-θ) * Real.sqrt (p k)) ^ 2 = Real.exp (-2 * θ) ∧
    Real.exp (-2 * θ) < 1 := by
  have hsum : ∑ k : Fin n, (Real.exp (-θ) * Real.sqrt (p k)) ^ 2 = Real.exp (-2 * θ) := by
    have h1 : ∀ k, (Real.exp (-θ) * Real.sqrt (p k)) ^ 2 = Real.exp (-2 * θ) * p k := fun k => by
      rw [mul_pow, Real.sq_sqrt (hp_nn k), ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [h1, ← Finset.mul_sum, hp_sum, mul_one]
  exact ⟨hsum, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-! ### Part 3: Legendre Beta Integral (Eq. 14) & Sphere Moment Formula Lemma 1 (Eqs. 12–15) -/

/-- Exact real Beta integral `∫_0^1 u^α (1 - u)^β du = Γ(α + 1) Γ(β + 1) / Γ(α + β + 2)`
for all real `α, β ≥ 0` (derived from `Complex.Gamma_mul_Gamma_eq_betaIntegral`). -/
public theorem real_beta_integral {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫ u in (0 : ℝ)..1, u ^ α * (1 - u) ^ β =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2) := by
  have hs : 0 < (((α + 1 : ℝ) : ℂ)).re := by simp; linarith
  have ht : 0 < (((β + 1 : ℝ) : ℂ)).re := by simp; linarith
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have hst : ((α + 1 : ℝ) : ℂ) + ((β + 1 : ℝ) : ℂ) = ((α + β + 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hGne : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbeta_eq : Complex.betaIntegral ((α + 1 : ℝ) : ℂ) ((β + 1 : ℝ) : ℂ) =
      ((∫ u in (0 : ℝ)..1, u ^ α * (1 - u) ^ β : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_nn : 0 ≤ u := hu.1.le
    have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h1 : ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) := by push_cast; ring
    have h2 : ((β + 1 : ℝ) : ℂ) - 1 = (β : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow hu_nn, show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow h1u_nn, ← Complex.ofReal_mul]
  rw [hst, hbeta_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hC
  have hR : Real.Gamma (α + 1) * Real.Gamma (β + 1) =
      Real.Gamma (α + β + 2) * ∫ u in (0 : ℝ)..1, u ^ α * (1 - u) ^ β := by
    exact_mod_cast hC
  exact eq_div_of_mul_eq hGne (by linarith)

/-- **Legendre's Integral Formula (Eq. 14, p. 5)**:
For all real `α, β ≥ 0`,
`∫_0^{π/2} (sin x)^{2α + 1} (cos x)^{2β + 1} dx = (1 / 2) * Γ(α + 1) Γ(β + 1) / Γ(α + β + 2)`. -/
public theorem legendre_beta_integral_eq14 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∫ x in (0 : ℝ)..(Real.pi / 2),
      (Real.sin x) ^ (2 * α + 1) * (Real.cos x) ^ (2 * β + 1) =
      (1 / 2 : ℝ) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)) := by
  let g : ℝ → ℝ := fun x => (Real.sin x) ^ 2
  let g' : ℝ → ℝ := fun x => 2 * Real.sin x * Real.cos x
  let f : ℝ → ℝ := fun u => (1 / 2 : ℝ) * (u ^ α * (1 - u) ^ β)
  have hg_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' x) x := fun x _ => by
    have h := (Real.hasDerivAt_sin x).pow 2
    convert h using 1
    dsimp only [g']; ring
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 (Real.pi / 2)) := by
    unfold g'; fun_prop
  have hf_cont : ContinuousOn f (g '' Set.uIcc 0 (Real.pi / 2)) := by
    intro u hu
    rcases hu with ⟨x, _, rfl⟩
    unfold f
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => t ^ α) (g x) :=
      Real.continuousAt_rpow_const (g x) α (Or.inr hα)
    have h2 : ContinuousAt (fun t : ℝ => (1 - t) ^ β) (g x) :=
      (Real.continuousAt_rpow_const (1 - g x) β (Or.inr hβ)).comp
        (continuousAt_const.sub continuousAt_id)
    exact continuousAt_const.mul (h1.mul h2)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont
  have hga : g 0 = 0 := by simp [g]
  have hgb : g (Real.pi / 2) = 1 := by simp [g]
  rw [hga, hgb] at hsub
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlhs : ∫ x in (0 : ℝ)..(Real.pi / 2),
      (Real.sin x) ^ (2 * α + 1) * (Real.cos x) ^ (2 * β + 1) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), (f ∘ g) x * g' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, hpi_pos])
    have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, hpi_pos], hx.2⟩
    have h1ms : 1 - g x = (Real.cos x) ^ 2 := by
      dsimp only [g]; linarith [Real.sin_sq_add_cos_sq x]
    have hs1 : (Real.sin x) ^ (2 * α + 1) = ((Real.sin x) ^ 2) ^ α * Real.sin x := by
      by_cases hs0 : Real.sin x = 0
      · have hpos : 2 * α + 1 ≠ 0 := by linarith
        simp [hs0, Real.zero_rpow hpos]
      · have hs_pos : 0 < Real.sin x := lt_of_le_of_ne hsin_nn (Ne.symm hs0)
        rw [Real.rpow_add hs_pos, Real.rpow_one, Real.rpow_mul hsin_nn, Real.rpow_two]
    have hc1 : (Real.cos x) ^ (2 * β + 1) = ((Real.cos x) ^ 2) ^ β * Real.cos x := by
      by_cases hc0 : Real.cos x = 0
      · have hpos : 2 * β + 1 ≠ 0 := by linarith
        simp [hc0, Real.zero_rpow hpos]
      · have hc_pos : 0 < Real.cos x := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
        rw [Real.rpow_add hc_pos, Real.rpow_one, Real.rpow_mul hcos_nn, Real.rpow_two]
    simp only [Function.comp_apply, f, g']
    rw [h1ms, hs1, hc1]
    dsimp only [g]
    ring
  rw [hlhs, hsub]
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul, real_beta_integral hα hβ]

/-- Recursive polar integral `I_{n+1}^{a_0,…,a_n} = ∫_{ℂS^{n+1}} ∏ |⟨e_k|z⟩|^{2 a_k} dS`
matching Zapatrin's exact polar coordinates on `ℂ^{n+1} ≅ ℝ^{2(n+1)}` (Eqs. 12 & 15, pp. 5–6):
- Base `n = 0` (`ℂS^1`): `I_1^{a_0} = ∫_0^{2π} 1 dφ = 2π`;
- Step `n + 1 → n + 2`: `I_{n+2}^{a} = 2π (∫_0^{π/2} sin^{2 a_last + 1} α cos^{2 (∑_{k<last} a_k + n) + 1} α dα) I_{n+1}^{a|_init}`. -/
public noncomputable def sphereMomentIntegral : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, _ => ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)
  | n + 1, a =>
      let aInit : Fin (n + 1) → ℝ := fun k => a k.castSucc
      let aLast : ℝ := a (Fin.last (n + 1))
      (2 * Real.pi) *
        (∫ α in (0 : ℝ)..(Real.pi / 2),
          (Real.sin α) ^ (2 * aLast + 1) *
          (Real.cos α) ^ (2 * (∑ k : Fin (n + 1), aInit k + (n : ℝ)) + 1)) *
        sphereMomentIntegral n aInit

/-- **Eq. (15) Recurrence & Lemma 1 (Eq. 13, pp. 5–6)**:
For every dimension `N = n + 1 ≥ 1` and all real exponents `a_k ≥ 0`:
1. `sphereMomentIntegral n a = (2 * π^{n+1} * ∏ k, Γ(a k + 1)) / Γ((n + 1) + ∑ k, a k)` (Eq. 13);
2. Recurrence Eq. (15):
   `I_{n+2}(a) = π * (Γ(a_last + 1) * Γ(n + 1 + ∑_{k < last} a_k) / Γ(n + 2 + ∑ a_k)) * I_{n+1}(a|_init)`;
3. Surface-area specialization (`a = 0`): `Vol(ℂS^{n+1}) = 2 π^{n+1} / n!`
   (`2π` on `ℂS^1` and `2π²` on `ℂS^2`). -/
public theorem sphere_moment_lemma1_eq13_eq15 :
    (∀ (n : ℕ) (a : Fin (n + 1) → ℝ), (∀ k, 0 ≤ a k) →
      sphereMomentIntegral n a =
        2 * Real.pi ^ (n + 1) * (∏ k : Fin (n + 1), Real.Gamma (a k + 1)) /
          Real.Gamma ((n + 1 : ℝ) + ∑ k : Fin (n + 1), a k)) ∧
    (∀ (n : ℕ) (a : Fin (n + 2) → ℝ), (∀ k, 0 ≤ a k) →
      let aInit : Fin (n + 1) → ℝ := fun k => a k.castSucc
      let aLast : ℝ := a (Fin.last (n + 1))
      sphereMomentIntegral (n + 1) a =
        Real.pi *
          (Real.Gamma (aLast + 1) * Real.Gamma ((n + 1 : ℝ) + ∑ k, aInit k) /
            Real.Gamma ((n + 2 : ℝ) + ∑ k : Fin (n + 2), a k)) *
          sphereMomentIntegral n aInit) ∧
    (∀ n : ℕ,
      sphereMomentIntegral n (fun _ => 0) = 2 * Real.pi ^ (n + 1) / (Nat.factorial n : ℝ)) := by
  have hrec : ∀ (n : ℕ) (a : Fin (n + 2) → ℝ), (∀ k, 0 ≤ a k) →
      let aInit : Fin (n + 1) → ℝ := fun k => a k.castSucc
      let aLast : ℝ := a (Fin.last (n + 1))
      sphereMomentIntegral (n + 1) a =
        Real.pi *
          (Real.Gamma (aLast + 1) * Real.Gamma ((n + 1 : ℝ) + ∑ k, aInit k) /
            Real.Gamma ((n + 2 : ℝ) + ∑ k : Fin (n + 2), a k)) *
          sphereMomentIntegral n aInit := by
    intro n a ha aInit aLast
    dsimp only [sphereMomentIntegral]
    have hα : 0 ≤ aLast := ha (Fin.last (n + 1))
    have hβ : 0 ≤ ∑ k : Fin (n + 1), aInit k + (n : ℝ) :=
      add_nonneg (Finset.sum_nonneg fun k _ => ha k.castSucc) (Nat.cast_nonneg n)
    rw [legendre_beta_integral_eq14 hα hβ]
    have hsum_all : ∑ k : Fin (n + 2), a k = ∑ k : Fin (n + 1), aInit k + aLast := by
      simpa [aInit, aLast] using Fin.sum_univ_castSucc a
    have harg1 : ∑ k : Fin (n + 1), aInit k + (n : ℝ) + 1 =
        (n + 1 : ℝ) + ∑ k : Fin (n + 1), aInit k := by ring
    have harg2 : aLast + (∑ k : Fin (n + 1), aInit k + (n : ℝ)) + 2 =
        (n + 2 : ℝ) + ∑ k : Fin (n + 2), a k := by rw [hsum_all]; ring
    rw [harg1, harg2]
    ring
  have hmain : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), (∀ k, 0 ≤ a k) →
      sphereMomentIntegral n a =
        2 * Real.pi ^ (n + 1) * (∏ k : Fin (n + 1), Real.Gamma (a k + 1)) /
          Real.Gamma ((n + 1 : ℝ) + ∑ k : Fin (n + 1), a k) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      simp only [sphereMomentIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_one, Nat.cast_zero, zero_add, pow_one]
      have hp1 : ∏ k : Fin (0 + 1), Real.Gamma (a k + 1) = Real.Gamma (a 0 + 1) := Fin.prod_univ_one _
      have hs1 : ∑ k : Fin (0 + 1), a k = a 0 := Fin.sum_univ_one _
      rw [hp1, hs1]
      have hGne : Real.Gamma (1 + a 0) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [ha 0])).ne'
      rw [show a 0 + 1 = 1 + a 0 by ring]
      field_simp [hGne]
    | succ n ih =>
      intro a ha
      rw [hrec n a ha]
      let aInit : Fin (n + 1) → ℝ := fun k => a k.castSucc
      let aLast : ℝ := a (Fin.last (n + 1))
      rw [ih aInit (fun k => ha k.castSucc)]
      have hprod : ∏ k : Fin (n + 2), Real.Gamma (a k + 1) =
          (∏ k : Fin (n + 1), Real.Gamma (aInit k + 1)) * Real.Gamma (aLast + 1) := by
        simpa [aInit, aLast] using Fin.prod_univ_castSucc (fun k => Real.Gamma (a k + 1))
      have hGmid_pos : 0 < Real.Gamma ((n + 1 : ℝ) + ∑ k : Fin (n + 1), aInit k) := by
        apply Real.Gamma_pos_of_pos
        have hsn : 0 ≤ ∑ k : Fin (n + 1), aInit k := Finset.sum_nonneg fun k _ => ha k.castSucc
        positivity
      have hGden_pos : 0 < Real.Gamma ((n + 2 : ℝ) + ∑ k : Fin (n + 2), a k) := by
        apply Real.Gamma_pos_of_pos
        have hsn : 0 ≤ ∑ k : Fin (n + 2), a k := Finset.sum_nonneg fun k _ => ha k
        positivity
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
      rw [hcast, hprod]
      dsimp only [aInit, aLast] at hGmid_pos ⊢
      field_simp [hGmid_pos.ne', hGden_pos.ne']
      ring
  have hvol : ∀ n : ℕ,
      sphereMomentIntegral n (fun _ => 0) = 2 * Real.pi ^ (n + 1) / (Nat.factorial n : ℝ) := by
    intro n
    rw [hmain n (fun _ => 0) (fun _ => le_rfl)]
    simp only [zero_add, Real.Gamma_one, Finset.prod_const_one, mul_one,
      Finset.sum_const_zero, add_zero]
    rw [show (n + 1 : ℝ) = ((n : ℝ) + 1) by ring, Real.Gamma_nat_eq_factorial]
  exact ⟨hmain, hrec, hvol⟩

/-! ### Part 4: Operator Integral Lemma 2 (Eqs. 16–17) & Confirmed Erratum `e002` -/

/-- Operator integral `I(A) = ∫_{ℂS^{n+1}} (∏ |⟨e_k|φ⟩|^{2 a_k}) |φ⟩⟨φ| dS` (Eq. 16, p. 6)
in the eigenbasis of `A = diag(a)`:
- Diagonal `(k, k)` entry equals `sphereMomentIntegral n (Function.update a k (a k + 1))`;
- Off-diagonal `(j, k)` entry (`j ≠ k`) carries the exact angular phase factor
  `(∫_0^{2π} e^{i φ_j} dφ_j) * (∫_0^{2π} e^{-i φ_k} dφ_k) = 0`. -/
public noncomputable def opIntegral {n : ℕ} (a : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k =>
    if j = k then
      (sphereMomentIntegral n (Function.update a k (a k + 1)) : ℂ)
    else
      (∫ φj in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (φj : ℂ))) *
      (∫ φk in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (φk : ℂ)))

/-- **Lemma 2 (Eq. 17, p. 6)**:
For every `N = n + 1 ≥ 1` and every positive semidefinite diagonal operator `A = diag(a)`
(`a_k ≥ 0`):
1. Every off-diagonal entry of `opIntegral a` vanishes by phase cancellation;
2. Diagonal ratio: `I_N^{a_1…(a_k+1)…a_N} = I_N^{a_1…a_N} * (a_k + 1) / (N + ∑_i a_i)`;
3. Exact matrix formula Eq. (17):
   `I(A) = ((2 π^N ∏ Γ(1 + a_k)) / Γ(1 + N + Tr A)) • (A + I)`. -/
public theorem opIntegral_lemma2_eq17 {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ k, 0 ≤ a k) :
    (∀ j k : Fin (n + 1), j ≠ k → opIntegral a j k = 0) ∧
    (∀ k : Fin (n + 1),
      sphereMomentIntegral n (Function.update a k (a k + 1)) =
        sphereMomentIntegral n a * ((a k + 1) / ((n + 1 : ℝ) + ∑ i, a i))) ∧
    opIntegral a =
      (((2 * Real.pi ^ (n + 1) * (∏ i : Fin (n + 1), Real.Gamma (a i + 1))) /
        Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) : ℝ) : ℂ) •
        (Matrix.diagonal (fun k => (a k : ℂ)) + 1) := by
  have hoff : ∀ j k : Fin (n + 1), j ≠ k → opIntegral a j k = 0 := fun j k hjk => by
    simp [opIntegral, hjk, circle_phase_integral_zero.2]
  have hS_pos : 0 < (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i := by
    have hsn : 0 ≤ ∑ i : Fin (n + 1), a i := Finset.sum_nonneg fun i _ => ha i
    positivity
  have hGS_pos : 0 < Real.Gamma ((n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) :=
    Real.Gamma_pos_of_pos hS_pos
  have hGS1_eq : Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) =
      ((n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) *
        Real.Gamma ((n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) := by
    rw [show 1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i =
        ((n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) + 1 by ring]
    exact Real.Gamma_add_one hS_pos.ne'
  have hdiag_val : ∀ k : Fin (n + 1),
      sphereMomentIntegral n (Function.update a k (a k + 1)) =
        (2 * Real.pi ^ (n + 1) * (∏ i : Fin (n + 1), Real.Gamma (a i + 1))) /
          Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) * (a k + 1) := by
    intro k
    have hau : ∀ i, 0 ≤ Function.update a k (a k + 1) i := fun i => by
      by_cases hik : i = k
      · subst hik; simp; linarith [ha i]
      · simp [Function.update_of_ne hik, ha i]
    rw [sphere_moment_lemma1_eq13_eq15.1 n _ hau]
    have hsum_u : ∑ i : Fin (n + 1), Function.update a k (a k + 1) i =
        (∑ i : Fin (n + 1), a i) + 1 := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)
      linarith
    have hprod_u : ∏ i : Fin (n + 1), Real.Gamma (Function.update a k (a k + 1) i + 1) =
        (∏ i : Fin (n + 1), Real.Gamma (a i + 1)) * (a k + 1) := by
      have h1 := Finset.mul_prod_erase Finset.univ
        (fun i => Real.Gamma (Function.update a k (a k + 1) i + 1)) (Finset.mem_univ k)
      have h2 := Finset.mul_prod_erase Finset.univ
        (fun i => Real.Gamma (a i + 1)) (Finset.mem_univ k)
      have hrest : ∏ i ∈ Finset.univ.erase k, Real.Gamma (Function.update a k (a k + 1) i + 1) =
          ∏ i ∈ Finset.univ.erase k, Real.Gamma (a i + 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hGk : Real.Gamma (a k + 1 + 1) = (a k + 1) * Real.Gamma (a k + 1) :=
        Real.Gamma_add_one (by linarith [ha k])
      rw [← h1, Function.update_self, hGk, hrest]
      calc (a k + 1) * Real.Gamma (a k + 1) * ∏ i ∈ Finset.univ.erase k, Real.Gamma (a i + 1)
          = (Real.Gamma (a k + 1) * ∏ i ∈ Finset.univ.erase k, Real.Gamma (a i + 1)) * (a k + 1) := by ring
        _ = (∏ i : Fin (n + 1), Real.Gamma (a i + 1)) * (a k + 1) := by rw [h2]
    rw [hprod_u, hsum_u, show (n + 1 : ℝ) + ((∑ i : Fin (n + 1), a i) + 1) =
        1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i by ring]
    ring
  have hratio : ∀ k : Fin (n + 1),
      sphereMomentIntegral n (Function.update a k (a k + 1)) =
        sphereMomentIntegral n a * ((a k + 1) / ((n + 1 : ℝ) + ∑ i, a i)) := by
    intro k
    rw [hdiag_val k, sphere_moment_lemma1_eq13_eq15.1 n a ha, hGS1_eq]
    field_simp [hS_pos.ne', hGS_pos.ne']
  have hmat : opIntegral a =
      (((2 * Real.pi ^ (n + 1) * (∏ i : Fin (n + 1), Real.Gamma (a i + 1))) /
        Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) : ℝ) : ℂ) •
        (Matrix.diagonal (fun k => (a k : ℂ)) + 1) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [opIntegral, ↓reduceIte, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul, hdiag_val j]
      push_cast; rfl
    · rw [hoff j k hjk]
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hjk,
            Matrix.one_apply_ne hjk]
  exact ⟨hoff, hratio, hmat⟩

/-- **Confirmed Erratum `e002` (Appendix Lemma 2 proof, p. 6, line 296)**:
Page 6 prints `I_n^{a_1…(a_k+1)…a_n} = I_n^{a_1…a_n} * (a_k + 1) / Γ(n + 1 + ∑ a_i)`
with an extraneous `Γ` around the denominator (the true ratio factor is
`(a_k + 1) / (n + ∑ a_i)`). At `n = 3, a = 0`, the true ratio is `1/3`, whereas the printed
formula gives `1 / Γ(4) = 1/6 ≠ 1/3`. -/
public theorem erratum_e002_lemma2_ratio_extra_gamma :
    let a : Fin 3 → ℝ := fun _ => 0
    sphereMomentIntegral 2 (Function.update a 0 (a 0 + 1)) / sphereMomentIntegral 2 a = 1 / 3 ∧
    (a 0 + 1) / Real.Gamma ((3 : ℝ) + 1 + ∑ i, a i) = 1 / 6 ∧
    (1 / 3 : ℝ) ≠ 1 / 6 := by
  intro a
  have hpos : 0 < sphereMomentIntegral 2 a := by
    rw [sphere_moment_lemma1_eq13_eq15.2.2 2]
    positivity
  have hr := (opIntegral_lemma2_eq17 a (fun _ => le_rfl)).2.1 0
  have hdiv : sphereMomentIntegral 2 (Function.update a 0 (a 0 + 1)) / sphereMomentIntegral 2 a = 1 / 3 := by
    rw [hr, mul_div_cancel_left₀ _ hpos.ne']
    simp [a]; norm_num
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    have h := Real.Gamma_nat_eq_factorial 3
    rw [show ((3 : ℕ) : ℝ) + 1 = (4 : ℝ) by norm_num, Nat.factorial] at h
    simpa using h
  refine ⟨hdiv, ?_, by norm_num⟩
  simp only [a, Finset.sum_const_zero, add_zero, zero_add]
  norm_num [hG4]

/-! ### Part 5: Repaired Theorem 3 (Eqs. 7–9, 18) & Confirmed Erratum `e001` -/

/-- Repaired Gibbs normalization constant for Theorem 3 (Eq. 18 with forced factor `ε / N`):
`K(ρ, ε) = (ε / N) * Γ(1 + N/ε) * exp(-(N(1-ε)/ε) S(ρ)) / (2 π^N ∏ Γ(1 + N(1-ε) p_k / ε))`. -/
public noncomputable def repairedGibbsNorm {n : ℕ} (p : Fin (n + 1) → ℝ) (ε : ℝ) : ℝ :=
  let N : ℝ := (n + 1 : ℝ)
  (ε / N) *
    (Real.Gamma (1 + N / ε) * Real.exp (-(N * (1 - ε) / ε) * vnEntropy p) /
      (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (1 + N * (1 - ε) * p k / ε)))

/-- **Repaired Theorem 3 (Eqs. 7–9 & repaired Eq. 18, p. 7)**:
For every dimension `N = n + 1 ≥ 1`, every full-rank state `ρ = diag(p)` (`p_k > 0`, `∑ p_k = 1`),
and every `ε ∈ (0, 1)`, setting `a_k = N (1 - ε) p_k / ε`:
1. **Exact Gibbs-weight factorization**: for every pure state `φ` with `|φ_k|² > 0`,
   `exp(-(N(1-ε)/ε) S(ρ)) * exp(-(N(1-ε)/ε) L(ρ ‖ φ)) = ∏_k (|φ_k|²)^{a_k}`;
2. **Exact probability normalization (`∫ μ_ρ(φ) dS = 1`)**:
   `repairedGibbsNorm p ε * exp((N(1-ε)/ε) S(ρ)) * sphereMomentIntegral n a = 1`;
3. **Exact Gibbs-ensemble reconstruction (`repaired Eq. 18` = Eq. 9)**:
   `(repairedGibbsNorm p ε * exp((N(1-ε)/ε) S(ρ))) • opIntegral a = (1 - ε) • diagDensity p + ε • whiteNoise (n + 1)`;
4. **Small-`ε` limit**: `(1 - ε) • diagDensity p + ε • whiteNoise (n + 1) → diagDensity p` as `ε → 0`. -/
public theorem gibbs_ensemble_theorem3_repaired {n : ℕ}
    {p : Fin (n + 1) → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let N : ℝ := (n + 1 : ℝ)
      let a : Fin (n + 1) → ℝ := fun k => N * (1 - ε) * p k / ε
      (∀ φ : Fin (n + 1) → ℂ, (∀ k, 0 < Complex.normSq (φ k)) →
        Real.exp (-(N * (1 - ε) / ε) * vnEntropy p) *
          Real.exp (-(N * (1 - ε) / ε) * aPosterioriRelEnt p φ) =
          ∏ k : Fin (n + 1), (Complex.normSq (φ k)) ^ (a k)) ∧
      repairedGibbsNorm p ε * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) *
        sphereMomentIntegral n a = 1 ∧
      (((repairedGibbsNorm p ε * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) : ℝ) : ℂ) •
        opIntegral a =
        ((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1))) ∧
    Filter.Tendsto
      (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1))
      (nhds 0) (nhds (diagDensity p)) := by
  refine ⟨?_, ?_⟩
  · intro ε hε0 hε1 N a
    have hN_pos : 0 < N := by dsimp only [N]; positivity
    have ha_nn : ∀ k, 0 ≤ a k := fun k => by
      dsimp only [a]
      have hpk : 0 < p k := hp_pos k
      have h1e : 0 < 1 - ε := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hN_pos.le h1e.le) hpk.le) hε0.le
    have hsum_a : ∑ k : Fin (n + 1), a k = N * (1 - ε) / ε := by
      have hrew : ∀ k, a k = (N * (1 - ε) / ε) * p k := fun k => by dsimp only [a]; ring
      simp_rw [hrew, ← Finset.mul_sum, hp_sum, mul_one]
    have hN_add_sum : N + ∑ k : Fin (n + 1), a k = N / ε := by
      rw [hsum_a]; field_simp [hε0.ne']; ring
    have hprod_pos : 0 < ∏ k : Fin (n + 1), Real.Gamma (a k + 1) :=
      Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (by linarith [ha_nn k])
    have hden_pos : 0 < 2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1) := by
      have := Real.pi_pos; positivity
    have hG_rec : Real.Gamma (1 + N / ε) = (N / ε) * Real.Gamma (N / ε) := by
      rw [add_comm 1 (N / ε)]
      exact Real.Gamma_add_one (div_pos hN_pos hε0).ne'
    have hG_pos : 0 < Real.Gamma (N / ε) := Real.Gamma_pos_of_pos (div_pos hN_pos hε0)
    have hG1_pos : 0 < Real.Gamma (1 + N / ε) := Real.Gamma_pos_of_pos (by positivity)
    have hexp_cancel : Real.exp (-(N * (1 - ε) / ε) * vnEntropy p) *
        Real.exp ((N * (1 - ε) / ε) * vnEntropy p) = 1 := by
      rw [← Real.exp_add]; simp
    have hprod_eq : ∏ k : Fin (n + 1), Real.Gamma (1 + N * (1 - ε) * p k / ε) =
        ∏ k : Fin (n + 1), Real.Gamma (a k + 1) := by
      refine Finset.prod_congr rfl fun k _ => ?_; dsimp only [a]; congr 1; ring
    have hpref : repairedGibbsNorm p ε * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) =
        (ε / N) * (Real.Gamma (1 + N / ε) /
          (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1))) := by
      unfold repairedGibbsNorm
      dsimp only [N]
      rw [hprod_eq]
      calc (ε / (n + 1 : ℝ)) *
            (Real.Gamma (1 + (n + 1 : ℝ) / ε) * Real.exp (-((n + 1 : ℝ) * (1 - ε) / ε) * vnEntropy p) /
              (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1))) *
            Real.exp (((n + 1 : ℝ) * (1 - ε) / ε) * vnEntropy p)
          = (ε / (n + 1 : ℝ)) *
            (Real.Gamma (1 + (n + 1 : ℝ) / ε) /
              (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1))) *
            (Real.exp (-((n + 1 : ℝ) * (1 - ε) / ε) * vnEntropy p) *
              Real.exp (((n + 1 : ℝ) * (1 - ε) / ε) * vnEntropy p)) := by ring
        _ = (ε / (n + 1 : ℝ)) *
            (Real.Gamma (1 + (n + 1 : ℝ) / ε) /
              (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1))) := by
              rw [hexp_cancel, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ_pos
      rw [← Real.exp_add]
      have hL : -(N * (1 - ε) / ε) * vnEntropy p +
          -(N * (1 - ε) / ε) * aPosterioriRelEnt p φ =
          ∑ k : Fin (n + 1), a k * Real.log (Complex.normSq (φ k)) := by
        have hrel : aPosterioriRelEnt p φ =
            -vnEntropy p - ∑ k, p k * Real.log (Complex.normSq (φ k)) := by
          unfold aPosterioriRelEnt vnEntropy
            QatlibQuantumMeasurement.Concepts.RelativeEntropy.relEntropy
          rw [neg_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.log_div (hp_pos k).ne' (hφ_pos k).ne', mul_sub]
        rw [hrel]
        have h1 : -(N * (1 - ε) / ε) * vnEntropy p +
            -(N * (1 - ε) / ε) * (-vnEntropy p - ∑ k, p k * Real.log (Complex.normSq (φ k))) =
            (N * (1 - ε) / ε) * ∑ k, p k * Real.log (Complex.normSq (φ k)) := by ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [a]; ring
      rw [hL, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Real.rpow_def_of_pos (hφ_pos k), mul_comm]
    · rw [hpref, sphere_moment_lemma1_eq13_eq15.1 n a ha_nn]
      rw [show (n + 1 : ℝ) + ∑ k, a k = N / ε from hN_add_sum, hG_rec]
      field_simp [hN_pos.ne', hε0.ne', hden_pos.ne', hG_pos.ne']
    · rw [hpref, (opIntegral_lemma2_eq17 a ha_nn).2.2, smul_smul]
      have hscalar :
          (((ε / N) * (Real.Gamma (1 + N / ε) /
              (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (a k + 1))) : ℝ) : ℂ) *
          (((2 * Real.pi ^ (n + 1) * ∏ i : Fin (n + 1), Real.Gamma (a i + 1)) /
              Real.Gamma (1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i) : ℝ) : ℂ) =
          ((ε / N : ℝ) : ℂ) := by
        rw [show 1 + (n + 1 : ℝ) + ∑ i : Fin (n + 1), a i = 1 + N / ε by
              linarith [hN_add_sum]]
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hN_pos.ne', hden_pos.ne', hG1_pos.ne']
      rw [hscalar]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, diagDensity, whiteNoise, smul_eq_mul]
        dsimp only [a, N]
        have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
        have hNc' : ((n : ℂ) + 1) ≠ 0 := by
          have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          simpa using this
        push_cast
        field_simp [hNc', hεc]
      · simp [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
              Matrix.one_apply_ne hij, diagDensity, whiteNoise]
  · have hcont : Continuous (fun ε : ℝ =>
        ((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1)) := by
      fun_prop
    simpa using hcont.tendsto 0

/-- **Confirmed Erratum `e001` (Appendix Theorem 3, Eq. 18, p. 7)**:
Eq. (18) omits the prefactor `ε / n` forced when dividing line 352's `(n(1-ε)/ε) ρ + I` by `n / ε`.
Consequently, for EVERY `N = n + 1 ≥ 1`, every full-rank `ρ = diag(p)`, and every `ε ∈ (0, 1)`,
the printed RHS of Eq. (18) equals `(N / ε) • ((1 - ε) ρ + ε Λ)` (having trace `N / ε > 1`),
strictly differing from the true LHS `(1 - ε) ρ + ε Λ` (explicitly `2 ≠ 1` at `N = 1, ε = 1/2`). -/
public theorem erratum_e001_theorem3_eq18_missing_eps_div_n :
    (∀ (n : ℕ) (p : Fin (n + 1) → ℝ), (∀ k, 0 < p k) → ∑ k, p k = 1 →
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
        let N : ℝ := (n + 1 : ℝ)
        let a : Fin (n + 1) → ℝ := fun k => N * (1 - ε) * p k / ε
        let K_printed : ℝ :=
          Real.Gamma (1 + N / ε) * Real.exp (-(N * (1 - ε) / ε) * vnEntropy p) /
            (2 * Real.pi ^ (n + 1) * ∏ k : Fin (n + 1), Real.Gamma (1 + N * (1 - ε) * p k / ε))
        (((K_printed * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) : ℝ) : ℂ) • opIntegral a).trace =
          ((N / ε : ℝ) : ℂ) ∧
        1 < N / ε ∧
        (((K_printed * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) : ℝ) : ℂ) • opIntegral a ≠
          ((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1))) ∧
    (Real.Gamma (1 + (1 : ℝ) / (1 / 2)) / (2 * Real.pi * Real.Gamma (1 + 1 * (1 - 1 / 2) * 1 / (1 / 2))) *
      (2 * Real.pi) = 2 ∧ (2 : ℝ) ≠ 1) := by
  refine ⟨?_, ?_⟩
  · intro n p hp_pos hp_sum ε hε0 hε1 N a K_printed
    have hN_pos : 0 < N := by dsimp only [N]; positivity
    have hN_ge1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_pos n
    have hratio_gt1 : 1 < N / ε := (one_lt_div hε0).mpr (lt_of_lt_of_le hε1 hN_ge1)
    have hK_rel : K_printed = (N / ε) * repairedGibbsNorm p ε := by
      dsimp only [K_printed, repairedGibbsNorm, N]
      field_simp [hN_pos.ne', hε0.ne']
    have hrep := (gibbs_ensemble_theorem3_repaired hp_pos hp_sum).1 hε0 hε1
    have hrhs_eq : (((K_printed * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) : ℝ) : ℂ) • opIntegral a) =
        ((N / ε : ℝ) : ℂ) • (((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1)) := by
      rw [hK_rel, mul_assoc, Complex.ofReal_mul, mul_smul]
      exact congrArg (((N / ε : ℝ) : ℂ) • ·) hrep.2.2
    have htr_lhs : (((1 - ε : ℝ) : ℂ) • diagDensity p + (ε : ℂ) • whiteNoise (n + 1)).trace = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, diagDensity, Matrix.trace_diagonal,
          whiteNoise, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      have hpC : ∑ k : Fin (n + 1), (p k : ℂ) = 1 := by exact_mod_cast hp_sum
      have hNc : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hpC]
      simp only [smul_eq_mul, mul_one]
      push_cast
      field_simp [hNc]
      ring
    have htr_printed :
        (((K_printed * Real.exp ((N * (1 - ε) / ε) * vnEntropy p) : ℝ) : ℂ) • opIntegral a).trace =
          ((N / ε : ℝ) : ℂ) := by
      rw [hrhs_eq, Matrix.trace_smul, htr_lhs, smul_eq_mul, mul_one]
    refine ⟨htr_printed, hratio_gt1, fun heq => ?_⟩
    have htr_eq := congrArg Matrix.trace heq
    rw [htr_printed, htr_lhs] at htr_eq
    have hreal : N / ε = 1 := by exact_mod_cast htr_eq
    linarith
  · have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    refine ⟨?_, by norm_num⟩
    have h1 : (1 : ℝ) + 1 / (1 / 2) = 3 := by norm_num
    have h2 : (1 : ℝ) + 1 * (1 - 1 / 2) * 1 / (1 / 2) = 2 := by norm_num
    rw [h1, h2, hG3, hG2]
    field_simp [hpi]

end QatlibQuantumMeasurement.Papers.Zapatrin04
