module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Order.Basic

/-!
# Efficient Multimode Wigner Tomography (DEMESST)

Formalization of He, Yuan, Wong, Chakram, Seif, Jiang, and Schuster,
*Efficient multimode Wigner tomography*, arXiv:2309.10145v1 (2023).

## Contents
1. **Generalized Wigner Function & DEMESST Importance Sampling (`c001`)**:
   - Exact Eq. (4) → Eq. (7) generalized-parity normalization constant
     `C_M = ∏_{m=1}^M [2 (1 - cos θ_m) / π]` and conjugate symmetry / unit bound Eq. (5);
   - Exact 2D Gaussian phase-space integrals for the vacuum generalized Wigner function
     `W̃_{|0⟩⟨0|}(α, θ) = exp(-|α|² (1 - e^{i θ}))`, yielding `C_1 Z_{|0⟩⟨0|} = 2` and
     `C_1 ∫ |W̃_{|0⟩⟨0|}|² d²α = 1 = Tr(|0⟩⟨0|²)`;
   - Exact Cauchy–Schwarz variance optimality of DEMESST importance sampling `p_D(α) = |W̃_O|/Z_O`
     (Eqs. (9)–(12)) and proof that `W²` single-shot variance diverges on non-compact phase space;
   - Exact orthonormal Hermitian Fock basis `{O_{n,n}, O^R_{n,n'}, O^I_{n,n'}}` of size `D²`,
     expectation extraction, density-matrix reconstruction Eq. (1)/(15), and Parseval identity.
2. **Bounded-Photon Subspace Combinatorics & Projected Trace Reduction (`c002`)**:
   - Exact stars-and-bars dimension `|{n : ∑ n_m ≤ N}| = C(M + N, N)` and basis cardinality
     `C(M + N, N)²`;
   - Active-mode support bound `|S̄| ≤ 2 N` (`|S| ≥ M - 2 N`) and exact tensor factorization
     `O = (⨂_{m ∈ S} |0⟩⟨0|_m) ⊗ O_{S̄}` (Eq. (16));
   - Exact exponential unprojected overhead `C_M Z_O = 2^{M - |S̄|} C_{S̄} Z_{O_{S̄}}` (Eqs. (17)–(18));
   - Exact projected-state trace reduction `Tr[ρ O] = Tr_{S̄}[ρ_{S̄} O_{S̄}]` with `ρ_{S̄} = Tr_S[ρ P_S]`
     (Eqs. (19)–(20)), positivity, and subnormalization `0 ≤ Tr[ρ_{S̄}] ≤ 1`.
3. **Finite-Sample Hoeffding Bounds, Reconstruction Accuracy & Exponential Separation (`c003`)**:
   - Measure-theoretic Hoeffding concentration Eqs. (13)–(14), (21)–(22) and union bound Eq. (24)/(26);
   - Frobenius norm distance bound `‖ρ̂ - ρ‖_F ≤ C(M + N, N) ε_2` (Eq. (27)) and pure-state
     fidelity bound `|F(ρ̂, ρ) - 1| ≤ C(M + N, N) ε_2` (Eq. (28));
   - Total sample complexity `N_tot = C(M + N, N)⁴ (f_max / ε²) ln(2 C(M + N, N)² / δ)` (Eqs. (29)–(31)),
     polynomial bound `C(M + N, N) ≤ (M + N)^N`, and strict asymptotic exponential separation
     `N_tot(M) / (N + 1)^{2M} → 0` as `M → ∞` against OLI (Fig. 1(b)).
4. **Dispersive Ramsey Generalized-Parity Circuit & `|f⟩`-Level Projection (`c004`)**:
   - Exact 2-level Ramsey generalized-parity circuit Eqs. (32)–(33);
   - Exact 3-level transmon `|f⟩`-level subsystem projection Eqs. (34)–(36), unrandomized bias
     `Tr[ρ_{S̄}] - 1`, and randomized-sign exact unbiasedness `𝔼[s A] = Re[e^{iφ} W̃_{ρ_{S̄}}(α_{S̄}, -θ_{S̄})]`;
   - Exact W-state `k`-mode subspace trace self-consistency `= k / M` (`= 1/2` for `M = 4, k = 2`, Fig. 4(d)).
-/

open scoped Matrix ComplexOrder
open Filter Topology MeasureTheory ProbabilityTheory

namespace QatlibQuantumMeasurement.Papers.MultiWigner23.DemesstWigner

/-! ### Section 1: Generalized Wigner Function, Vacuum Integrals & DEMESST Optimality (`c001`) -/

/-- Multimode generalized Wigner normalization constant `C_M = ∏_{m=1}^M [2(1 - cos θ_m)/π]`
(Eq. (7), Supp. Sec. IV). -/
public noncomputable def genWignerConst (M : ℕ) (θ : Fin M → ℝ) : ℝ :=
  ∏ m : Fin M, 2 * (1 - Real.cos (θ m)) / Real.pi

/-- Exact single-mode vacuum generalized Wigner function
`W̃_{|0⟩⟨0|}(α, θ) = ⟨0| D(α) e^{i θ a† a} D†(α) |0⟩ = exp(-|α|² (1 - e^{i θ}))`
(Eq. (5), Supp. Sec. III). -/
public noncomputable def vacuumGenWigner (α : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (-((Complex.normSq α : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * θ)))

/-- Finite-dimensional generalized Wigner function
`W̃_ρ(α, θ) = Tr[ρ D(α) exp(i θ N̂) D†(α)]` (Eq. (5)) for a finite Fock-cutoff displacement
unitary `D` and diagonal phase operator `diag(n ↦ exp(i θ n))`. -/
public noncomputable def finiteGenWigner {d : ℕ}
    (ρ D : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : ℂ :=
  (ρ * D * Matrix.diagonal (fun n : Fin d => Complex.exp (Complex.I * (θ * (n : ℕ)))) * Dᴴ).trace

/-- Generalized Wigner normalization identity (Eq. (4) → Eq. (7)), conjugate symmetry and unit
bound (Eq. (5)), and exact 2D Gaussian phase-space integrals for the vacuum state (Eqs. (7), (8),
(12), (18)):
1. For every `θ` with `sin(θ/2) ≠ 0`,
   `(2 / (1 + i cot(θ/2))) * (2 / (1 + i cot(-θ/2))) = 2 (1 - cos θ)`, yielding `C_M` in Eq. (7);
2. For every `α : ℂ, θ : ℝ`, `star (W̃_{|0⟩⟨0|}(α, -θ)) = W̃_{|0⟩⟨0|}(α, θ)` and
   `‖W̃_{|0⟩⟨0|}(α, θ)‖ = exp(-|α|² (1 - cos θ)) ≤ 1`;
3. For every `θ` with `cos θ < 1`, the exact 2D phase-space integrals satisfy
   `∫_{ℝ²} |W̃_{|0⟩⟨0|}(α, θ)| d²α = π / (1 - cos θ)` (hence `C_1 Z_{|0⟩⟨0|} = 2`) and
   `C_1 ∫_{ℝ²} |W̃_{|0⟩⟨0|}(α, θ)|² d²α = 1 = Tr(|0⟩⟨0|²)`;
4. On any finite Fock truncation `Fin d`, for any Hermitian `ρ` and unitary `D`,
   `star (W̃_ρ(D, -θ)) = W̃_ρ(D, θ)`, and if `ρ` is a density matrix (`ρ.PosSemidef ∧ ρ.trace = 1`),
   then `‖W̃_ρ(D, θ)‖ ≤ 1`. -/
public theorem generalized_wigner_norm_and_vacuum_integrals_eq4_eq7_eq12 :
    -- 1. Eq. (4) → Eq. (7) complex denominator identity
    (∀ θ : ℝ, Real.sin (θ / 2) ≠ 0 →
      ((2 : ℂ) / (1 + Complex.I * ((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ))) *
      ((2 : ℂ) / (1 + Complex.I * ((Real.cos ((-θ) / 2) / Real.sin ((-θ) / 2) : ℝ) : ℂ))) =
      ((2 * (1 - Real.cos θ) : ℝ) : ℂ)) ∧
    -- 2. Vacuum generalized Wigner conjugate symmetry and exact Gaussian modulus ≤ 1
    (∀ (α : ℂ) (θ : ℝ),
      star (vacuumGenWigner α (-θ)) = vacuumGenWigner α θ ∧
      ‖vacuumGenWigner α θ‖ = Real.exp (-Complex.normSq α * (1 - Real.cos θ)) ∧
      ‖vacuumGenWigner α θ‖ ≤ 1) ∧
    -- 3. Exact 2D Gaussian phase-space integrals: C_1 Z_{|0⟩⟨0|} = 2 and C_1 ∫ |W̃|² = 1
    (∀ θ : ℝ, Real.cos θ < 1 →
      (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖) = Real.pi / (1 - Real.cos θ) ∧
      (2 * (1 - Real.cos θ) / Real.pi) * (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖) = 2 ∧
      (2 * (1 - Real.cos θ) / Real.pi) * (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ ^ 2) = 1) ∧
    -- 4. Finite-dimensional conjugate symmetry and unit bound Eq. (5)
    (∀ {d : ℕ} (ρ D : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ),
      Dᴴ * D = 1 → D * Dᴴ = 1 →
      (ρ.IsHermitian → star (finiteGenWigner ρ D (-θ)) = finiteGenWigner ρ D θ) ∧
      (ρ.PosSemidef → ρ.trace = 1 → ‖finiteGenWigner ρ D θ‖ ≤ 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hsin
    set s := Real.sin (θ / 2)
    set c := Real.cos (θ / 2)
    have hcos_neg : Real.cos ((-θ) / 2) = c := by
      rw [neg_div, Real.cos_neg]
    have hsin_neg : Real.sin ((-θ) / 2) = -s := by
      rw [neg_div, Real.sin_neg]
    have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hdouble : 1 - Real.cos θ = 2 * s ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      nlinarith
    rw [hcos_neg, hsin_neg, div_neg]
    have hd1 : (1 : ℂ) + Complex.I * ((c / s : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hd2 : (1 : ℂ) + Complex.I * ((-(c / s) : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd1 hd2)]
    have hprod : ((1 : ℂ) + Complex.I * ((c / s : ℝ) : ℂ)) *
        ((1 : ℂ) + Complex.I * ((-(c / s) : ℝ) : ℂ)) =
        (((1 + (c / s) ^ 2 : ℝ) : ℂ)) := by
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(c / s : ℂ) ^ 2) * hI
    rw [hprod, ← Complex.ofReal_mul]
    have hreal : 2 * (1 - Real.cos θ) * (1 + (c / s) ^ 2) = 4 := by
      rw [hdouble]
      field_simp [hsin]
      linear_combination 4 * hpyth
    rw [hreal]
    norm_num
  · intro α θ
    have hre : (-((Complex.normSq α : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * θ))).re =
        -Complex.normSq α * (1 - Real.cos θ) := by
      have hexp : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.mul_re, hexp]
    refine ⟨?_, ?_, ?_⟩
    · unfold vacuumGenWigner
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      rw [map_mul, map_neg, Complex.conj_ofReal, map_sub, map_one, ← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · unfold vacuumGenWigner
      rw [Complex.norm_exp, hre]
    · unfold vacuumGenWigner
      rw [Complex.norm_exp, hre]
      have hle : -Complex.normSq α * (1 - Real.cos θ) ≤ 0 := by
        have h1 : 0 ≤ Complex.normSq α := Complex.normSq_nonneg α
        have h2 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
        nlinarith
      exact Real.exp_le_one_iff.mpr hle
  · intro θ hcos
    set a : ℝ := 1 - Real.cos θ
    have ha : 0 < a := sub_pos.mpr hcos
    have hnorm : ∀ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ =
        Real.exp (-a * x.1 ^ 2) * Real.exp (-a * x.2 ^ 2) := by
      intro x
      have hre : (-((Complex.normSq (⟨x.1, x.2⟩ : ℂ) : ℝ) : ℂ) *
          (1 - Complex.exp (Complex.I * θ))).re = -a * (x.1 ^ 2 + x.2 ^ 2) := by
        have hexp : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
          rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp [Complex.mul_re, Complex.normSq_apply, hexp, a]; ring
      unfold vacuumGenWigner
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      congr 1; ring
    have hI1 : (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖) = Real.pi / a := by
      simp_rw [hnorm]
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := fun t : ℝ => Real.exp (-a * t ^ 2))
          (g := fun t : ℝ => Real.exp (-a * t ^ 2)),
        integral_gaussian a, ← sq, Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
    have hI2 : (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ ^ 2) = Real.pi / (2 * a) := by
      have hsq : ∀ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ ^ 2 =
          Real.exp (-(2 * a) * x.1 ^ 2) * Real.exp (-(2 * a) * x.2 ^ 2) := by
        intro x
        rw [hnorm x, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1 <;> congr 1 <;> ring
      simp_rw [hsq]
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := fun t : ℝ => Real.exp (-(2 * a) * t ^ 2))
          (g := fun t : ℝ => Real.exp (-(2 * a) * t ^ 2)),
        integral_gaussian (2 * a), ← sq,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))]
    refine ⟨hI1, ?_, ?_⟩
    · rw [hI1]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hane : a ≠ 0 := ne_of_gt ha
      field_simp [hpi, hane]
    · rw [hI2]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hane : a ≠ 0 := ne_of_gt ha
      field_simp [hpi, hane]
  · intro d ρ D θ hDU hDU'
    let P : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
      Matrix.diagonal (fun n : Fin d => Complex.exp (Complex.I * (t * (n : ℕ))))
    have hPconj : (P (-θ))ᴴ = P θ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
          ← Complex.exp_conj]
        congr 1
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    have hPU : (P θ)ᴴ * P θ = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have : starRingEnd ℂ (Complex.I * ((θ : ℂ) * (i : ℕ))) +
              Complex.I * ((θ : ℂ) * (i : ℕ)) = 0 := by
            simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
          rw [this, Complex.exp_zero]
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    constructor
    · intro hH
      unfold finiteGenWigner
      change star (ρ * D * P (-θ) * Dᴴ).trace = (ρ * D * P θ * Dᴴ).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, hPconj]
      calc (D * (P θ * (Dᴴ * ρ))).trace
          = ((D * P θ) * (Dᴴ * ρ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Dᴴ * ρ) * (D * P θ)).trace := Matrix.trace_mul_comm _ _
        _ = (Dᴴ * (ρ * D * P θ)).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * D * P θ * Dᴴ).trace := Matrix.trace_mul_comm _ _
    · intro hpsd htr
      -- Spectral decomposition of ρ = Q * diag(ev) * Qᴴ with ev_i ≥ 0 and ∑ ev_i = 1
      let hH : ρ.IsHermitian := hpsd.isHermitian
      let Q : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have hQU : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
      have hQU' : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
      let ev : Fin d → ℝ := hH.eigenvalues
      have hspec : ρ = Q * Matrix.diagonal (RCLike.ofReal ∘ ev) * Qᴴ := by
        simpa [Q, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hH.spectral_theorem
      have hev_nn : ∀ i : Fin d, 0 ≤ ev i := hpsd.eigenvalues_nonneg
      have htr_ev : ∑ i : Fin d, ev i = 1 := by
        have h1 : ρ.trace = ∑ i : Fin d, (ev i : ℂ) := by
          rw [hspec, Matrix.trace_mul_cycle, hQU, Matrix.one_mul]
          simp [Matrix.trace, Matrix.diag]
        have hre := congrArg Complex.re (h1.symm.trans htr)
        simpa using hre
      -- W := Qᴴ * D * P(θ) * Dᴴ * Q is unitary, hence ‖W i i‖ ≤ 1
      let W : Matrix (Fin d) (Fin d) ℂ := Qᴴ * D * P θ * Dᴴ * Q
      have hWU : Wᴴ * W = 1 := by
        dsimp only [W]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        calc Qᴴ * (D * ((P θ)ᴴ * (Dᴴ * (Q * (Qᴴ * (D * (P θ * (Dᴴ * Q))))))))
            = Qᴴ * (D * ((P θ)ᴴ * (Dᴴ * ((Q * Qᴴ) * (D * (P θ * (Dᴴ * Q))))))) := by
                simp only [Matrix.mul_assoc]
          _ = Qᴴ * (D * ((P θ)ᴴ * ((Dᴴ * D) * (P θ * (Dᴴ * Q))))) := by
                rw [hQU', Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Qᴴ * (D * (((P θ)ᴴ * P θ) * (Dᴴ * Q))) := by
                rw [hDU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Qᴴ * ((D * Dᴴ) * Q) := by
                rw [hPU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDU', Matrix.one_mul, hQU]
      have hW_le : ∀ i : Fin d, ‖W i i‖ ≤ 1 := by
        intro i
        have hcol : ∑ k : Fin d, ‖W k i‖ ^ 2 = 1 := by
          have h1 := congrFun (congrFun hWU i) i
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have hre := congrArg Complex.re h1
          rw [Complex.re_sum, Complex.one_re] at hre
          have hterm : ∀ k : Fin d, (star (W k i) * W k i).re = ‖W k i‖ ^ 2 := by
            intro k
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          simpa only [hterm] using hre
        have hsq : ‖W i i‖ ^ 2 ≤ 1 := by
          rw [← hcol]
          exact Finset.single_le_sum (f := fun k => ‖W k i‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith [norm_nonneg (W i i)]
      have htrace_eq : finiteGenWigner ρ D θ = ∑ i : Fin d, (ev i : ℂ) * W i i := by
        unfold finiteGenWigner
        change (ρ * D * P θ * Dᴴ).trace = _
        rw [hspec]
        have hcyc : (Q * Matrix.diagonal (RCLike.ofReal ∘ ev) * Qᴴ * D * P θ * Dᴴ).trace =
            (Matrix.diagonal (RCLike.ofReal ∘ ev) * W).trace := by
          dsimp only [W]
          calc (Q * Matrix.diagonal (RCLike.ofReal ∘ ev) * Qᴴ * D * P θ * Dᴴ).trace
              = (Q * (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Qᴴ * D * P θ * Dᴴ))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Qᴴ * D * P θ * Dᴴ) * Q).trace :=
                  Matrix.trace_mul_comm _ _
            _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Qᴴ * D * P θ * Dᴴ * Q)).trace := by
                  simp only [Matrix.mul_assoc]
        rw [hcyc]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [htrace_eq]
      calc ‖∑ i : Fin d, (ev i : ℂ) * W i i‖
          ≤ ∑ i : Fin d, ‖(ev i : ℂ) * W i i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ev i * ‖W i i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hev_nn i)]
        _ ≤ ∑ i : Fin d, ev i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hW_le i) (hev_nn i)
        _ = 1 := by simp [htr_ev]

/-- Exact Cauchy–Schwarz variance optimality of DEMESST importance sampling (Eqs. (9)–(12),
Supp. Sec. IV) and single-shot variance divergence of `W²` sampling on non-compact phase space:
1. On any measure space `(Ω, μ)`, for any nonnegative integrable weight `w` (`Z := ∫ w > 0`) and
   any probability density `p` (`p ≥ 0`, `∫ p = 1`, `w ≠ 0 → p > 0`) with `w²/p` integrable,
   `(C_M Z)² - μ_O² ≤ C_M² ∫ (w²/p) - μ_O²` (Eq. (10));
2. DEMESST sampling `p_D := w / Z` (Eq. (11)) is a valid probability density attaining the exact
   Cauchy–Schwarz lower bound `(C_M Z)² - μ_O²`, and makes `C_M Z_O A` unbiased (Eqs. (9), (20));
3. For `W²` sampling on `ℝ × ℝ` (`p_{W²}(α) = C_1 |W̃_{|0⟩⟨0|}(α, θ)|²`), the second-moment
   integrand `p_{W²}(α) (|W̃_{|0⟩⟨0|}(α, θ)| / p_{W²}(α))² = 1 / C_1` is strictly positive and
   constant everywhere, hence NOT integrable on `ℝ × ℝ` (single-shot variance diverges, p. 10). -/
public theorem demesst_variance_optimality_eq9_eq12 :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (w p : Ω → ℝ) (CM μO : ℝ),
      0 ≤ CM →
      (∀ x, 0 ≤ w x) → Integrable w μ →
      (∀ x, 0 ≤ p x) → Integrable p μ → (∫ x, p x ∂μ) = 1 →
      (∀ x, w x ≠ 0 → 0 < p x) →
      Integrable (fun x => w x ^ 2 / p x) μ →
      let Z := ∫ x, w x ∂μ
      0 < Z →
      -- 1. Cauchy–Schwarz lower bound Eq. (10)
      (CM * Z) ^ 2 - μO ^ 2 ≤ CM ^ 2 * (∫ x, w x ^ 2 / p x ∂μ) - μO ^ 2 ∧
      -- 2. Attainment by p_D = w / Z (Eq. (11)) & unbiasedness (Eq. (9))
      (let pD : Ω → ℝ := fun x => w x / Z
       (∀ x, 0 ≤ pD x) ∧
       (∫ x, pD x ∂μ) = 1 ∧
       CM ^ 2 * (∫ x, pD x * (w x / pD x) ^ 2 ∂μ) - μO ^ 2 = (CM * Z) ^ 2 - μO ^ 2 ∧
       (∀ g : Ω → ℝ, CM * (∫ x, w x * g x ∂μ) = CM * Z * (∫ x, pD x * g x ∂μ)))) ∧
    -- 3. W² single-shot variance divergence on non-compact ℝ × ℝ (Supp. Sec. IV p. 10)
    (∀ θ : ℝ, Real.cos θ < 1 →
      let C1 : ℝ := 2 * (1 - Real.cos θ) / Real.pi
      let pW2 : ℝ × ℝ → ℝ := fun x => C1 * ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ ^ 2
      (∀ x : ℝ × ℝ, pW2 x * (‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ / pW2 x) ^ 2 = 1 / C1) ∧
      ¬ Integrable (fun x : ℝ × ℝ => pW2 x * (‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ / pW2 x) ^ 2) volume) := by
  constructor
  · intro Ω _ μ w p CM μO hCM hw hw_int hp hp_int hp1 hsupp hratio_int Z hZ
    have hZ_ne : Z ≠ 0 := ne_of_gt hZ
    have hpt : ∀ x, 0 ≤ w x ^ 2 / p x - 2 * Z * w x + Z ^ 2 * p x := by
      intro x
      by_cases hpx : p x = 0
      · have hwx : w x = 0 := by
          by_contra hne
          exact ne_of_gt (hsupp x hne) hpx
        simp [hpx, hwx]
      · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
        have heq : w x ^ 2 / p x - 2 * Z * w x + Z ^ 2 * p x = (w x - Z * p x) ^ 2 / p x := by
          field_simp [hpx]; ring
        rw [heq]; positivity
    have hsub_int : Integrable (fun x => w x ^ 2 / p x - 2 * Z * w x) μ :=
      hratio_int.sub (hw_int.const_mul (2 * Z))
    have hnn : 0 ≤ ∫ x, (w x ^ 2 / p x - 2 * Z * w x + Z ^ 2 * p x) ∂μ :=
      integral_nonneg hpt
    have hlin : (∫ x, (w x ^ 2 / p x - 2 * Z * w x + Z ^ 2 * p x) ∂μ) =
        (∫ x, w x ^ 2 / p x ∂μ) - 2 * Z * Z + Z ^ 2 * 1 := by
      rw [integral_add hsub_int (hp_int.const_mul (Z ^ 2)),
        integral_sub hratio_int (hw_int.const_mul (2 * Z)),
        integral_const_mul, integral_const_mul, hp1]
    have hcs : Z ^ 2 ≤ ∫ x, w x ^ 2 / p x ∂μ := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hCM2 : 0 ≤ CM ^ 2 := sq_nonneg CM
      nlinarith
    · intro x; exact div_nonneg (hw x) hZ.le
    · simp only [div_eq_mul_inv, integral_mul_const]
      exact mul_inv_cancel₀ hZ_ne
    · have hsimp : ∀ x, (w x / Z) * (w x / (w x / Z)) ^ 2 = Z * w x := by
        intro x
        by_cases hwx : w x = 0
        · simp [hwx]
        · field_simp [hZ_ne, hwx]
      simp_rw [hsimp]
      rw [integral_const_mul]
      change CM ^ 2 * (Z * Z) - μO ^ 2 = (CM * Z) ^ 2 - μO ^ 2
      ring
    · intro g
      have hfactor : ∀ x, (w x / Z) * g x = Z⁻¹ * (w x * g x) := fun x => by ring
      simp_rw [hfactor]
      rw [integral_const_mul]
      field_simp [hZ_ne]
  · intro θ hcos C1 pW2
    have hC1 : 0 < C1 := by
      dsimp only [C1]
      have h1 : 0 < 1 - Real.cos θ := sub_pos.mpr hcos
      positivity
    have hw_pos : ∀ x : ℝ × ℝ, 0 < ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ := by
      intro x
      unfold vacuumGenWigner
      rw [Complex.norm_exp]
      exact Real.exp_pos _
    have hconst : ∀ x : ℝ × ℝ, pW2 x * (‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ / pW2 x) ^ 2 = 1 / C1 := by
      intro x
      dsimp only [pW2]
      have hne1 : C1 ≠ 0 := ne_of_gt hC1
      have hne2 : ‖vacuumGenWigner ⟨x.1, x.2⟩ θ‖ ≠ 0 := ne_of_gt (hw_pos x)
      field_simp [hne1, hne2]
    refine ⟨hconst, ?_⟩
    simp_rw [hconst]
    rw [integrable_const_iff]
    rintro (h0 | hfin)
    · exact absurd h0 (ne_of_gt (div_pos one_pos hC1))
    · have huniv : (volume (Set.univ : Set (ℝ × ℝ))) = ⊤ := by
        rw [MeasureTheory.Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
          Real.volume_univ]
        simp
      exact lt_irrefl ⊤ (huniv ▸ hfin.measure_univ_lt_top)

/-- Diagonal Hermitian Fock basis operator `O_{a,a} = |a⟩⟨a|` (Eq. (15)). -/
public def fockDiagOp {ι : Type*} [DecidableEq ι] (a : ι) : Matrix ι ι ℂ :=
  Matrix.single a a 1

/-- Real symmetric off-diagonal Hermitian Fock basis operator
`O^R_{a,b} = (|a⟩⟨b| + |b⟩⟨a|) / √2` (Eq. (15)). -/
public noncomputable def fockRealOp {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1)

/-- Imaginary antisymmetric off-diagonal Hermitian Fock basis operator
`O^I_{a,b} = i (|a⟩⟨b| - |b⟩⟨a|) / √2` (Eq. (15)). -/
public noncomputable def fockImagOp {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1)

/-- Orthonormal Hermitian Fock operator basis (Eqs. (1) & (15), Supp. Sec. V):
For any finite linearly ordered index type `ι` of cardinality `D = Fintype.card ι`:
1. Every `O_{a,a}`, `O^R_{a,b}`, `O^I_{a,b}` (`a < b`) is Hermitian (`Oᴴ = O`) with unit Frobenius
   norm `Tr[Oᴴ O] = 1`;
2. All distinct pairs across the three families are Hilbert–Schmidt orthogonal (`Tr[O₁ᴴ O₂] = 0`);
3. The total count of basis operators is `D + 2 · |{(a, b) | a < b}| = D²`;
4. For every Hermitian matrix `ρ : Matrix ι ι ℂ`, the expectation values extract the matrix
   elements (`Tr[ρ O_{a,a}] = ρ_{aa}`, `Tr[ρ O^R_{a,b}] = √2 Re(ρ_{ab})`,
   `Tr[ρ O^I_{a,b}] = √2 Im(ρ_{ab})`), reconstruct `ρ` identically (Eq. (1)), and obey the
   exact Parseval/Frobenius identity `∑_{a,b} ‖ρ_{ab}‖² = ∑_a ‖Tr[ρ O_{a,a}]‖² + ∑_{a<b} (‖Tr[ρ O^R_{a,b}]‖² + ‖Tr[ρ O^I_{a,b}]‖²)`. -/
public theorem orthonormal_hermitian_fock_basis_eq1_eq15
    {ι : Type*} [Fintype ι] [LinearOrder ι] :
    let upper : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 < p.2)
    -- 1. Hermiticity & unit Frobenius norm
    (∀ a : ι, (fockDiagOp a).IsHermitian ∧ ((fockDiagOp a)ᴴ * fockDiagOp a).trace = 1) ∧
    (∀ a b : ι, a < b →
      (fockRealOp a b).IsHermitian ∧ ((fockRealOp a b)ᴴ * fockRealOp a b).trace = 1 ∧
      (fockImagOp a b).IsHermitian ∧ ((fockImagOp a b)ᴴ * fockImagOp a b).trace = 1) ∧
    -- 2. Pairwise Hilbert–Schmidt orthogonality
    (∀ a b : ι, a ≠ b → ((fockDiagOp a)ᴴ * fockDiagOp b).trace = 0) ∧
    (∀ c a b : ι, a < b →
      ((fockDiagOp c)ᴴ * fockRealOp a b).trace = 0 ∧
      ((fockDiagOp c)ᴴ * fockImagOp a b).trace = 0) ∧
    (∀ a b c d : ι, a < b → c < d →
      ((fockRealOp a b)ᴴ * fockImagOp c d).trace = 0 ∧
      ((a, b) ≠ (c, d) →
        ((fockRealOp a b)ᴴ * fockRealOp c d).trace = 0 ∧
        ((fockImagOp a b)ᴴ * fockImagOp c d).trace = 0)) ∧
    -- 3. Exact basis count D + 2 |upper| = D²
    (Fintype.card ι + 2 * upper.card = Fintype.card ι ^ 2) ∧
    -- 4. Exact element extraction, reconstruction Eq. (1), and Parseval identity for Hermitian ρ
    (∀ ρ : Matrix ι ι ℂ, ρ.IsHermitian →
      (∀ a : ι, (ρ * fockDiagOp a).trace = ρ a a) ∧
      (∀ a b : ι, a < b →
        (ρ * fockRealOp a b).trace = ((Real.sqrt 2 * (ρ a b).re : ℝ) : ℂ) ∧
        (ρ * fockImagOp a b).trace = ((Real.sqrt 2 * (ρ a b).im : ℝ) : ℂ)) ∧
      (ρ = (∑ a : ι, (ρ * fockDiagOp a).trace • fockDiagOp a) +
        ∑ p ∈ upper, ((ρ * fockRealOp p.1 p.2).trace • fockRealOp p.1 p.2 +
          (ρ * fockImagOp p.1 p.2).trace • fockImagOp p.1 p.2)) ∧
      (∑ a : ι, ∑ b : ι, ‖ρ a b‖ ^ 2 =
        (∑ a : ι, ‖(ρ * fockDiagOp a).trace‖ ^ 2) +
        ∑ p ∈ upper, (‖(ρ * fockRealOp p.1 p.2).trace‖ ^ 2 +
          ‖(ρ * fockImagOp p.1 p.2).trace‖ ^ 2))) := by
  intro upper
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hR : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hR]; push_cast; rfl
  have htr_single : ∀ (A : Matrix ι ι ℂ) (a b : ι), (A * Matrix.single a b (1 : ℂ)).trace = A b a := by
    intro A a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hib
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hib]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hsingleH : ∀ a b : ι, (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
    intro a b
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : b = i ∧ a = j
    · simp [h.1, h.2]
    · have h' : ¬ (a = j ∧ b = i) := fun h2 => h ⟨h2.2, h2.1⟩
      simp [h, h']
  have hsingle_tr : ∀ a b c d : ι,
      (Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ)).trace = if b = c ∧ a = d then 1 else 0 := by
    intro a b c d
    rw [htr_single, Matrix.single_apply]
    by_cases h : b = c ∧ a = d
    · simp [h.1, h.2]
    · have h' : ¬ (a = d ∧ b = c) := fun h2 => h ⟨h2.2, h2.1⟩
      simp [h, h']
  have hdiagH : ∀ a : ι, (fockDiagOp a).IsHermitian := fun a => by
    change (Matrix.single a a (1 : ℂ))ᴴ = Matrix.single a a 1
    exact hsingleH a a
  have hrealH : ∀ a b : ι, (fockRealOp a b).IsHermitian := fun a b => by
    change (((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1))ᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hsingleH, hsingleH,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  have himagH : ∀ a b : ι, (fockImagOp a b).IsHermitian := fun a b => by
    change ((Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1))ᴴ =
      (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hsingleH, hsingleH]
    have hs : star (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        -(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨hdiagH a, ?_⟩
    rw [(hdiagH a).eq]
    unfold fockDiagOp
    rw [hsingle_tr]; simp
  · intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    refine ⟨hrealH a b, ?_, himagH a b, ?_⟩
    · rw [(hrealH a b).eq]
      unfold fockRealOp
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hsingle_tr, hne, Ne.symm hne,
        ↓reduceIte, and_self]
      linear_combination 2 * hsq2
    · rw [(himagH a b).eq]
      unfold fockImagOp
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hsingle_tr, hne, Ne.symm hne,
        ↓reduceIte, and_self]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hprod : (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = -(1 / 2 : ℂ) := by
        calc (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
            = (Complex.I * Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
          _ = -(1 / 2 : ℂ) := by rw [hI, hsq2]; ring
      linear_combination (-2 : ℂ) * hprod
  · intro a b hab
    rw [(hdiagH a).eq]
    unfold fockDiagOp
    rw [hsingle_tr]; simp [hab]
  · intro c a b hab
    have hne : a ≠ b := ne_of_lt hab
    rw [(hdiagH c).eq]
    constructor
    · unfold fockDiagOp fockRealOp
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
        hsingle_tr]
      have h1 : ¬ (c = a ∧ c = b) := fun h => hne (h.1.symm.trans h.2)
      have h2 : ¬ (c = b ∧ c = a) := fun h => hne (h.2.symm.trans h.1)
      simp [h1, h2]
    · unfold fockDiagOp fockImagOp
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
        hsingle_tr]
      have h1 : ¬ (c = a ∧ c = b) := fun h => hne (h.1.symm.trans h.2)
      have h2 : ¬ (c = b ∧ c = a) := fun h => hne (h.2.symm.trans h.1)
      simp [h1, h2]
  · intro a b c d hab hcd
    rw [(hrealH a b).eq, (himagH a b).eq]
    have hba : ¬ (b = c ∧ a = d) := fun h => not_lt_of_gt hab (h.1 ▸ h.2 ▸ hcd)
    have hab_dc : ¬ (a = d ∧ b = c) := fun h => not_lt_of_gt hab (h.1 ▸ h.2 ▸ hcd)
    refine ⟨?_, fun hne => ⟨?_, ?_⟩⟩
    · unfold fockRealOp fockImagOp
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.add_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, hsingle_tr,
        hba, hab_dc, ↓reduceIte]
      have hiff : (b = d ∧ a = c) ↔ (a = c ∧ b = d) := and_comm
      by_cases heq : a = c ∧ b = d
      · simp [heq.1, heq.2]
      · have heq' : ¬ (b = d ∧ a = c) := fun h => heq ⟨h.2, h.1⟩
        simp [heq, heq']
    · have hnot : ¬ (a = c ∧ b = d) := fun h => hne (Prod.ext h.1 h.2)
      have hnot' : ¬ (b = d ∧ a = c) := fun h => hne (Prod.ext h.2 h.1)
      unfold fockRealOp
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hsingle_tr, hba, hab_dc, hnot, hnot',
        ↓reduceIte, add_zero, mul_zero]
    · have hnot : ¬ (a = c ∧ b = d) := fun h => hne (Prod.ext h.1 h.2)
      have hnot' : ¬ (b = d ∧ a = c) := fun h => hne (Prod.ext h.2 h.1)
      unfold fockImagOp
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hsingle_tr, hba, hab_dc, hnot, hnot',
        ↓reduceIte, sub_zero, mul_zero]
  · -- Partition Finset.univ : Finset (ι × ι) into diag ⊔ upper ⊔ lower
    let diag : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 = p.2)
    let lower : Finset (ι × ι) := Finset.univ.filter (fun p => p.2 < p.1)
    have hdiag_card : diag.card = Fintype.card ι := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p1 hp1 p2 hp2 h1
        have hp1' : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
        have hp2' : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h1 (hp1'.symm.trans (h1.trans hp2'))
      · intro a _
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hlower_card : lower.card = upper.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    have hdisj1 : Disjoint diag upper := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact ne_of_lt (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hdisj2 : Disjoint (diag ∪ upper) lower := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hlt : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact ne_of_gt hlt (Finset.mem_filter.mp h).2
      · exact lt_asymm hlt (Finset.mem_filter.mp h).2
    have hunion : diag ∪ upper ∪ lower = (Finset.univ : Finset (ι × ι)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, diag,
        upper, lower]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hdiag_card, hlower_card, Finset.card_univ, Fintype.card_prod] at htot
    rw [sq]; omega
  · intro ρ hρ
    have hρ_conj : ∀ a b : ι, ρ b a = star (ρ a b) := fun a b => by
      have h := congrFun (congrFun hρ.eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hdiag_ext : ∀ a : ι, (ρ * fockDiagOp a).trace = ρ a a := fun a => htr_single ρ a a
    have hreal_ext : ∀ a b : ι, a < b →
        (ρ * fockRealOp a b).trace = ((Real.sqrt 2 * (ρ a b).re : ℝ) : ℂ) := by
      intro a b _
      unfold fockRealOp
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
        htr_single, htr_single, hρ_conj a b, smul_eq_mul, Complex.star_def, add_comm,
        Complex.add_conj]
      have hsq2_pos : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hreal : (1 / Real.sqrt 2) * (2 * (ρ a b).re) = Real.sqrt 2 * (ρ a b).re := by
        field_simp [hsq2_pos]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Complex.ofReal_mul, hreal]
    have himag_ext : ∀ a b : ι, a < b →
        (ρ * fockImagOp a b).trace = ((Real.sqrt 2 * (ρ a b).im : ℝ) : ℂ) := by
      intro a b _
      unfold fockImagOp
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
        htr_single, htr_single, hρ_conj a b, smul_eq_mul, Complex.star_def]
      have hdiff : starRingEnd ℂ (ρ a b) - ρ a b = -((2 * (ρ a b).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [hdiff]
      have hsq2_pos : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hreal : (1 / Real.sqrt 2) * (2 * (ρ a b).im) = Real.sqrt 2 * (ρ a b).im := by
        field_simp [hsq2_pos]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-((2 * (ρ a b).im : ℝ) : ℂ) * Complex.I)
          = -(Complex.I * Complex.I) * (((1 / Real.sqrt 2) * (2 * (ρ a b).im) : ℝ) : ℂ) := by
              push_cast; ring
        _ = ((Real.sqrt 2 * (ρ a b).im : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, hreal]; push_cast; ring
    refine ⟨hdiag_ext, fun a b hab => ⟨hreal_ext a b hab, himag_ext a b hab⟩, ?_, ?_⟩
    · ext i j
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hdiag0 : ∑ a : ι, (ρ * fockDiagOp a).trace * fockDiagOp a i j = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ (a = i ∧ a = j) := fun h => ne_of_lt hij (h.1.symm.trans h.2)
          simp [fockDiagOp, hnot]
        rw [hdiag0, zero_add, Finset.sum_eq_single (i, j)]
        · rw [hreal_ext i j hij, himag_ext i j hij]
          have hne : j ≠ i := ne_of_gt hij
          simp only [fockRealOp, fockImagOp, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.single_apply, smul_eq_mul, ↓reduceIte, hne, false_and, and_self, add_zero,
            sub_zero]
          have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
            mul_inv_cancel₀ (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num))
          push_cast
          linear_combination (Complex.re_add_im (ρ i j)).symm -
            ((ρ i j).re : ℂ) * hsqC - ((ρ i j).im : ℂ) * Complex.I * hsqC
        · intro p hp hne
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have h1 : ¬ (p.1 = i ∧ p.2 = j) := fun h => hne (Prod.ext h.1 h.2)
          have h2 : ¬ (p.2 = i ∧ p.1 = j) := fun h => lt_asymm hij (h.1 ▸ h.2 ▸ hlt)
          simp [fockRealOp, fockImagOp, h1, h2]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hmem
      · have hoff0 : ∑ p ∈ upper,
            ((ρ * fockRealOp p.1 p.2).trace * fockRealOp p.1 p.2 i i +
             (ρ * fockImagOp p.1 p.2).trace * fockImagOp p.1 p.2 i i) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have h1 : ¬ (p.1 = i ∧ p.2 = i) := fun h => ne_of_lt hlt (h.1.trans h.2.symm)
          have h2 : ¬ (p.2 = i ∧ p.1 = i) := fun h => ne_of_lt hlt (h.2.trans h.1.symm)
          simp [fockRealOp, fockImagOp, h1, h2]
        rw [hoff0, add_zero, Finset.sum_eq_single i]
        · rw [hdiag_ext i]; simp [fockDiagOp]
        · intro a _ hai; simp [fockDiagOp, hai]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · have hdiag0 : ∑ a : ι, (ρ * fockDiagOp a).trace * fockDiagOp a i j = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ (a = i ∧ a = j) := fun h => ne_of_gt hji (h.1.symm.trans h.2)
          simp [fockDiagOp, hnot]
        rw [hdiag0, zero_add, Finset.sum_eq_single (j, i)]
        · rw [hreal_ext j i hji, himag_ext j i hji, hρ_conj j i]
          have hne : j ≠ i := ne_of_lt hji
          simp only [fockRealOp, fockImagOp, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.single_apply, smul_eq_mul, ↓reduceIte, hne, false_and, and_self, zero_add,
            zero_sub]
          have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
            mul_inv_cancel₀ (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num))
          have hre_im : star (ρ j i) = ((ρ j i).re : ℂ) - ((ρ j i).im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          push_cast
          linear_combination hre_im - ((ρ j i).re : ℂ) * hsqC +
            ((ρ j i).im : ℂ) * Complex.I * hsqC
        · intro p hp hne
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have h1 : ¬ (p.1 = i ∧ p.2 = j) := fun h => lt_asymm hji (h.1 ▸ h.2 ▸ hlt)
          have h2 : ¬ (p.2 = i ∧ p.1 = j) := fun h => hne (Prod.ext h.2 h.1)
          simp [fockRealOp, fockImagOp, h1, h2]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hji⟩) hmem
    · -- Exact Parseval / Frobenius norm identity
      have hpair : ∀ a b : ι, a < b →
          ‖(ρ * fockRealOp a b).trace‖ ^ 2 + ‖(ρ * fockImagOp a b).trace‖ ^ 2 =
          ‖ρ a b‖ ^ 2 + ‖ρ b a‖ ^ 2 := by
        intro a b hab
        rw [hreal_ext a b hab, himag_ext a b hab, hρ_conj a b, Complex.star_def, Complex.norm_conj]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hns : ‖ρ a b‖ ^ 2 = (ρ a b).re ^ 2 + (ρ a b).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linarith
      have hrhs : ∑ p ∈ upper, (‖(ρ * fockRealOp p.1 p.2).trace‖ ^ 2 +
          ‖(ρ * fockImagOp p.1 p.2).trace‖ ^ 2) =
          ∑ p ∈ upper, (‖ρ p.1 p.2‖ ^ 2 + ‖ρ p.2 p.1‖ ^ 2) :=
        Finset.sum_congr rfl fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
      rw [hrhs]
      simp_rw [hdiag_ext]
      let diag : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 = p.2)
      let lower : Finset (ι × ι) := Finset.univ.filter (fun p => p.2 < p.1)
      have hdisj1 : Disjoint diag upper := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact ne_of_lt (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
      have hdisj2 : Disjoint (diag ∪ upper) lower := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hlt : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h | h
        · exact ne_of_gt hlt (Finset.mem_filter.mp h).2
        · exact lt_asymm hlt (Finset.mem_filter.mp h).2
      have hunion : diag ∪ upper ∪ lower = (Finset.univ : Finset (ι × ι)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, diag,
          upper, lower]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hlhs : (∑ a : ι, ∑ b : ι, ‖ρ a b‖ ^ 2) =
          ∑ p : ι × ι, ‖ρ p.1 p.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      rw [hlhs, ← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hsum_diag : ∑ p ∈ diag, ‖ρ p.1 p.2‖ ^ 2 = ∑ a : ι, ‖ρ a a‖ ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p1 hp1 p2 hp2 h1
          have hp1' : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
          have hp2' : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext h1 (hp1'.symm.trans (h1.trans hp2'))
        · intro a _
          exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          rw [hp']
      have hsum_lower : ∑ p ∈ lower, ‖ρ p.1 p.2‖ ^ 2 = ∑ p ∈ upper, ‖ρ p.2 p.1‖ ^ 2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro p1 _ p2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
      rw [hsum_diag, hsum_lower, Finset.sum_add_distrib]
      ring

/-! ### Section 2: Bounded-Photon Subspace Combinatorics & Projected Trace Reduction (`c002`) -/

/-- The bounded-photon multimode Fock subspace `{n : Fin M → Fin (N + 1) | ∑ m, n_m ≤ N}`
(Supp. Sec. V, Eq. (15)). -/
public def fockSubspace (M N : ℕ) : Finset (Fin M → Fin (N + 1)) :=
  Finset.univ.filter (fun n => ∑ m : Fin M, (n m : ℕ) ≤ N)

/-- Vacuum mode set `S(n, n') = {m | n_m = 0 ∧ n'_m = 0}` for a pair of multimode Fock states
(Supp. Sec. V, Eq. (16)). -/
public def vacuumModes {M d : ℕ} (n n' : Fin M → Fin d) : Finset (Fin M) :=
  Finset.univ.filter (fun m => (n m : ℕ) = 0 ∧ (n' m : ℕ) = 0)

/-- Active (non-vacuum) mode set `S̄(n, n') = {1, ..., M} \ S(n, n')` (Supp. Sec. V, Eq. (16)). -/
public def activeModes {M d : ℕ} (n n' : Fin M → Fin d) : Finset (Fin M) :=
  (vacuumModes n n')ᶜ

/-- Hockey-stick binomial identity `∑_{k=0}^N C(M + k, k) = C(M + 1 + N, N)`. -/
private theorem sum_choose_hockey_stick (M N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose (M + k) k = Nat.choose (M + 1 + N) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : M + 1 + (N + 1) = (M + 1 + N) + 1 := by omega
    have h2 : M + (N + 1) = M + 1 + N := by omega
    rw [h1, h2, Nat.choose_succ_succ]

/-- Stars-and-bars subspace cardinality and active-mode support bound (Supp. Sec. V, Eqs. (15)–(16)):
1. For every `M, N : ℕ`, the bounded-photon Fock subspace has exact dimension
   `|(fockSubspace M N)| = Nat.choose (M + N) N` and Hermitian operator basis size
   `Nat.choose (M + N) N ^ 2`;
2. For every pair `n, n' ∈ fockSubspace M N`, the active-mode set `S̄(n, n')` has cardinality
   `|S̄(n, n')| ≤ 2 * N` (independent of `M`), and the vacuum-mode set `S(n, n')` has at least
   `M - 2 * N` modes (`M - 2 * N ≤ |S(n, n')|`). -/
public theorem fock_subspace_cardinality_and_active_modes_eq15_eq16 (M N : ℕ) :
    (fockSubspace M N).card = Nat.choose (M + N) N ∧
    (fockSubspace M N).card ^ 2 = Nat.choose (M + N) N ^ 2 ∧
    (∀ n ∈ fockSubspace M N, ∀ n' ∈ fockSubspace M N,
      (activeModes n n').card ≤ 2 * N ∧
      M - 2 * N ≤ (vacuumModes n n').card) := by
  have hcard : ∀ m k : ℕ, (fockSubspace m k).card = Nat.choose (m + k) k := by
    intro m
    induction m with
    | zero =>
      intro k
      have huniv : fockSubspace 0 k = Finset.univ := by
        ext f; simp [fockSubspace]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        pow_zero, Nat.zero_add, Nat.choose_self]
    | succ m ih =>
      intro k
      -- Partition fockSubspace (m+1) k by the value j = n 0 ∈ {0, ..., k}, leaving remaining budget k - j
      have hpart : (fockSubspace (m + 1) k).card =
          ∑ j ∈ Finset.range (k + 1), (fockSubspace m (k - j)).card := by
        have hfib : (fockSubspace (m + 1) k).card =
            ∑ j ∈ Finset.range (k + 1),
              ((fockSubspace (m + 1) k).filter (fun f => (f 0 : ℕ) = j)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext f
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            constructor
            · intro hf
              exact ⟨(f 0 : ℕ), (f 0).isLt, hf, rfl⟩
            · rintro ⟨_, _, hf, _⟩; exact hf
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro f hf1 hf2
            exact hab ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
        rw [hfib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine Finset.card_bij
          (fun f hf => fun i : Fin m =>
            ⟨(f i.succ : ℕ), by
              have hle : ∑ t : Fin (m + 1), (f t : ℕ) ≤ k :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
              have h0 : (f 0 : ℕ) = j := (Finset.mem_filter.mp hf).2
              rw [Fin.sum_univ_succ, h0] at hle
              have hi : (f i.succ : ℕ) ≤ ∑ t : Fin m, (f t.succ : ℕ) :=
                Finset.single_le_sum (f := fun t : Fin m => (f t.succ : ℕ)) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ i)
              omega⟩)
          ?_ ?_ ?_
        · intro f hf
          have hle : ∑ t : Fin (m + 1), (f t : ℕ) ≤ k :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have h0 : (f 0 : ℕ) = j := (Finset.mem_filter.mp hf).2
          rw [Fin.sum_univ_succ, h0] at hle
          simp only [fockSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro f1 hf1 f2 hf2 hEq
          have h01 : (f1 0 : ℕ) = j := (Finset.mem_filter.mp hf1).2
          have h02 : (f2 0 : ℕ) = j := (Finset.mem_filter.mp hf2).2
          funext i
          refine Fin.cases ?_ ?_ i
          · exact Fin.ext (h01.trans h02.symm)
          · intro r
            exact Fin.ext (by simpa using congrArg Fin.val (congrFun hEq r))
        · intro g hg
          have hg_le : ∑ t : Fin m, (g t : ℕ) ≤ k - j := (Finset.mem_filter.mp hg).2
          let f : Fin (m + 1) → Fin (k + 1) :=
            Fin.cons ⟨j, Nat.lt_succ_of_le hjk⟩ (fun r => ⟨(g r : ℕ), by omega⟩)
          refine ⟨f, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [Fin.sum_univ_succ]
            change j + ∑ t : Fin m, (g t : ℕ) ≤ k
            omega
          · funext r; exact Fin.ext rfl
      rw [hpart]
      simp_rw [ih]
      have hrev : ∑ j ∈ Finset.range (k + 1), Nat.choose (m + (k - j)) (k - j) =
          ∑ r ∈ Finset.range (k + 1), Nat.choose (m + r) r := by
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        · intro j1 hj1 j2 hj2 h
          have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hrev, sum_choose_hockey_stick]
  have hM := hcard M N
  refine ⟨hM, by rw [hM], ?_⟩
  intro n hn n' hn'
  have hsn : ∑ m : Fin M, (n m : ℕ) ≤ N := (Finset.mem_filter.mp hn).2
  have hsn' : ∑ m : Fin M, (n' m : ℕ) ≤ N := (Finset.mem_filter.mp hn').2
  let pos1 : Finset (Fin M) := Finset.univ.filter (fun m => 0 < (n m : ℕ))
  let pos2 : Finset (Fin M) := Finset.univ.filter (fun m => 0 < (n' m : ℕ))
  have hsub : activeModes n n' ⊆ pos1 ∪ pos2 := by
    intro m hm
    simp only [activeModes, vacuumModes, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and_or] at hm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pos1, pos2]
    rcases hm with h | h
    · exact Or.inl (Nat.pos_of_ne_zero h)
    · exact Or.inr (Nat.pos_of_ne_zero h)
  have hcard1 : pos1.card ≤ N := by
    calc pos1.card = ∑ _m ∈ pos1, 1 := by simp
      _ ≤ ∑ m ∈ pos1, (n m : ℕ) := Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2
      _ ≤ ∑ m : Fin M, (n m : ℕ) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ N := hsn
  have hcard2 : pos2.card ≤ N := by
    calc pos2.card = ∑ _m ∈ pos2, 1 := by simp
      _ ≤ ∑ m ∈ pos2, (n' m : ℕ) := Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2
      _ ≤ ∑ m : Fin M, (n' m : ℕ) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ N := hsn'
  have hact : (activeModes n n').card ≤ 2 * N := by
    calc (activeModes n n').card ≤ (pos1 ∪ pos2).card := Finset.card_le_card hsub
      _ ≤ pos1.card + pos2.card := Finset.card_union_le _ _
      _ ≤ 2 * N := by omega
  have hcompl : (vacuumModes n n').card + (activeModes n n').card = M := by
    unfold activeModes
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  exact ⟨hact, by omega⟩

/-- Combine a configuration on `S` and a configuration on `Sᶜ` into a full `M`-mode Fock configuration. -/
public def combineConfig {M d : ℕ} (S : Finset (Fin M))
    (xS : S → Fin d) (xA : ↥(Sᶜ) → Fin d) : Fin M → Fin d :=
  fun m => if hm : m ∈ S then xS ⟨m, hm⟩ else xA ⟨m, Finset.mem_compl.mpr hm⟩

/-- Vacuum projector `P_S = ⨂_{m ∈ S} |0⟩⟨0|_m` acting on the `M`-mode truncated Fock space
(Supp. Sec. V, Eq. (19)). -/
public def vacProjS {M d : ℕ} [NeZero d] (S : Finset (Fin M)) :
    Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ :=
  Matrix.diagonal (fun n => if ∀ m ∈ S, n m = 0 then 1 else 0)

/-- Tensor-factorized operator `O = (⨂_{m ∈ S} |0⟩⟨0|_m) ⊗ O_{S̄}` (Eq. (16), Supp. Sec. V). -/
public def tensorVacOp {M d : ℕ} [NeZero d] (S : Finset (Fin M))
    (O_act : Matrix (↥(Sᶜ) → Fin d) (↥(Sᶜ) → Fin d) ℂ) :
    Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ :=
  Matrix.of fun n n' =>
    if (∀ m ∈ S, n m = 0) ∧ (∀ m ∈ S, n' m = 0) then
      O_act (fun m => n m.1) (fun m => n' m.1)
    else 0

/-- Partial trace `Tr_S[X]` over the vacuum-mode subsystem `S`, returning an operator on `Sᶜ`. -/
public def partialTraceS {M d : ℕ} (S : Finset (Fin M))
    (X : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :
    Matrix (↥(Sᶜ) → Fin d) (↥(Sᶜ) → Fin d) ℂ :=
  Matrix.of fun a b => ∑ c : S → Fin d, X (combineConfig S c a) (combineConfig S c b)

/-- Projected subsystem density operator `ρ_{S̄} = Tr_S[ρ P_S]` supported strictly on `S̄ = Sᶜ`
(Eq. (19), Supp. Sec. V). -/
public def projectedState {M d : ℕ} [NeZero d] (S : Finset (Fin M))
    (ρ : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :
    Matrix (↥(Sᶜ) → Fin d) (↥(Sᶜ) → Fin d) ℂ :=
  Matrix.of fun a b => ρ (combineConfig S (fun _ => 0) a) (combineConfig S (fun _ => 0) b)

/-- Exact projected-state trace reduction, basis operator factorization, and unprojected overhead
(Supp. Sec. V, Eqs. (16)–(20)):
1. **Eq. (16) basis factorization**: for any `n, n' ∈ fockSubspace M N` with `S = vacuumModes n n'`,
   the full `M`-mode Hermitian basis operators `O_{n,n}`, `O^R_{n,n'}`, `O^I_{n,n'}` equal
   `tensorVacOp S O_{S̄}` for explicit basis operators `O_{S̄}` on `S̄ = Sᶜ` (`|S̄| ≤ 2N`);
2. **Eqs. (17)–(18) unprojected exponential overhead**: on `S` with `cos(θ_m) < 1`,
   `C_M * (∏_{m ∈ S} ∫ |W̃_{|0⟩⟨0|}(α_m, θ_m)| d²α_m) * Z_{S̄} = 2^{M - |S̄|} C_{S̄} Z_{S̄}`;
3. **Eq. (19) exact projected trace reduction**: for ANY `M`-mode matrix `ρ`, ANY subset `S`,
   and ANY operator `O_{S̄}` on `S̄ = Sᶜ`,
   `Tr_S[ρ P_S] = projectedState S ρ` and
   `Tr[ρ * ((⨂_{m ∈ S} |0⟩⟨0|_m) ⊗ O_{S̄})] = Tr_{S̄}[ρ_{S̄} * O_{S̄}]`;
4. **Positivity and subnormalization of `ρ_{S̄}`**: if `ρ.PosSemidef`, then
   `(projectedState S ρ).PosSemidef`, `0 ≤ (projectedState S ρ).trace.re`, and if `ρ.trace = 1`,
   then `(projectedState S ρ).trace.re ≤ 1`. -/
public theorem projected_trace_reduction_and_overhead_eq16_eq20 :
    -- 1. Eq. (16) exact basis factorization
    (∀ (M N : ℕ) (n n' : Fin M → Fin (N + 1)),
      let S := vacuumModes n n'
      let rn : ↥(Sᶜ) → Fin (N + 1) := fun m => n m.1
      let rn' : ↥(Sᶜ) → Fin (N + 1) := fun m => n' m.1
      fockDiagOp n = tensorVacOp (vacuumModes n n) (fockDiagOp (fun m : ↥((vacuumModes n n)ᶜ) => n m.1)) ∧
      fockRealOp n n' = tensorVacOp S (fockRealOp rn rn') ∧
      fockImagOp n n' = tensorVacOp S (fockImagOp rn rn')) ∧
    -- 2. Eqs. (17)–(18) exact unprojected exponential factor 2^{M - |S̄|}
    (∀ (M : ℕ) (S : Finset (Fin M)) (θ : Fin M → ℝ) (Zact : ℝ),
      (∀ m ∈ S, Real.cos (θ m) < 1) →
      genWignerConst M θ *
          (∏ m ∈ S, ∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ (θ m)‖) * Zact =
        (2 : ℝ) ^ (M - Sᶜ.card) *
          (∏ m ∈ Sᶜ, 2 * (1 - Real.cos (θ m)) / Real.pi) * Zact) ∧
    -- 3. Eq. (19) exact projected trace reduction Tr[ρ O] = Tr[ρ_{S̄} O_{S̄}]
    (∀ {M d : ℕ} [NeZero d] (S : Finset (Fin M))
      (ρ : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ)
      (O_act : Matrix (↥(Sᶜ) → Fin d) (↥(Sᶜ) → Fin d) ℂ),
      partialTraceS S (ρ * vacProjS S) = projectedState S ρ ∧
      (ρ * tensorVacOp S O_act).trace = (projectedState S ρ * O_act).trace) ∧
    -- 4. Positivity and subnormalization 0 ≤ Tr[ρ_{S̄}] ≤ 1
    (∀ {M d : ℕ} [NeZero d] (S : Finset (Fin M))
      (ρ : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ),
      ρ.PosSemidef →
      (projectedState S ρ).PosSemidef ∧
      0 ≤ (projectedState S ρ).trace.re ∧
      (ρ.trace = 1 → (projectedState S ρ).trace.re ≤ 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N n n' S rn rn'
    have hvac_n : ∀ m ∈ S, n m = 0 := fun m hm => Fin.ext (Finset.mem_filter.mp hm).2.1
    have hvac_n' : ∀ m ∈ S, n' m = 0 := fun m hm => Fin.ext (Finset.mem_filter.mp hm).2.2
    have hvac_nn : ∀ m ∈ vacuumModes n n, n m = 0 := fun m hm => Fin.ext (Finset.mem_filter.mp hm).2.1
    have hsingle_eq : ∀ (a b : Fin M → Fin (N + 1)) (T : Finset (Fin M)),
        (∀ m ∈ T, a m = 0) → (∀ m ∈ T, b m = 0) →
        Matrix.single a b (1 : ℂ) =
          tensorVacOp T (Matrix.single (fun m : ↥(Tᶜ) => a m.1) (fun m : ↥(Tᶜ) => b m.1) (1 : ℂ)) := by
      intro a b T haT hbT
      ext u v
      simp only [Matrix.single_apply, tensorVacOp, Matrix.of_apply]
      by_cases h1 : a = u ∧ b = v
      · have h2 : (∀ m ∈ T, u m = 0) ∧ (∀ m ∈ T, v m = 0) :=
          ⟨fun m hm => h1.1 ▸ haT m hm, fun m hm => h1.2 ▸ hbT m hm⟩
        have h3 : (fun m : ↥(Tᶜ) => a m.1) = (fun m : ↥(Tᶜ) => u m.1) ∧
            (fun m : ↥(Tᶜ) => b m.1) = (fun m : ↥(Tᶜ) => v m.1) :=
          ⟨funext fun m => congrFun h1.1 m.1, funext fun m => congrFun h1.2 m.1⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right h1]
        by_cases h2 : (∀ m ∈ T, u m = 0) ∧ (∀ m ∈ T, v m = 0)
        · rw [ite_eq_left h2]
          have h3 : ¬ ((fun m : ↥(Tᶜ) => a m.1) = (fun m : ↥(Tᶜ) => u m.1) ∧
              (fun m : ↥(Tᶜ) => b m.1) = (fun m : ↥(Tᶜ) => v m.1)) := by
            intro h3
            apply h1
            constructor
            · funext m
              by_cases hm : m ∈ T
              · exact (haT m hm).trans (h2.1 m hm).symm
              · exact congrFun h3.1 ⟨m, Finset.mem_compl.mpr hm⟩
            · funext m
              by_cases hm : m ∈ T
              · exact (hbT m hm).trans (h2.2 m hm).symm
              · exact congrFun h3.2 ⟨m, Finset.mem_compl.mpr hm⟩
          rw [ite_eq_right h3]
        · rw [ite_eq_right h2]
    refine ⟨hsingle_eq n n (vacuumModes n n) hvac_nn hvac_nn, ?_, ?_⟩
    · ext u v
      have h1 := congrFun (congrFun (hsingle_eq n n' S hvac_n hvac_n') u) v
      have h2 := congrFun (congrFun (hsingle_eq n' n S hvac_n' hvac_n) u) v
      simp only [fockRealOp, tensorVacOp, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
        smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      by_cases h : (∀ m ∈ S, u m = 0) ∧ (∀ m ∈ S, v m = 0)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero, mul_zero]
    · ext u v
      have h1 := congrFun (congrFun (hsingle_eq n n' S hvac_n hvac_n') u) v
      have h2 := congrFun (congrFun (hsingle_eq n' n S hvac_n' hvac_n) u) v
      simp only [fockImagOp, tensorVacOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
        smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      by_cases h : (∀ m ∈ S, u m = 0) ∧ (∀ m ∈ S, v m = 0)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero, mul_zero]
  · intro M S θ Zact hcos
    unfold genWignerConst
    rw [← Finset.prod_mul_prod_compl S (fun m => 2 * (1 - Real.cos (θ m)) / Real.pi)]
    have hvac2 : (∏ m ∈ S, 2 * (1 - Real.cos (θ m)) / Real.pi) *
        (∏ m ∈ S, ∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ (θ m)‖) = (2 : ℝ) ^ S.card := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ m ∈ S,
          (2 * (1 - Real.cos (θ m)) / Real.pi) *
            (∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ (θ m)‖) = 2 := fun m hm =>
        (generalized_wigner_norm_and_vacuum_integrals_eq4_eq7_eq12.2.2.1 (θ m) (hcos m hm)).2.1
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hcard : S.card = M - Sᶜ.card := by
      have h := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at h
      omega
    calc (∏ x ∈ S, 2 * (1 - Real.cos (θ x)) / Real.pi) *
            (∏ x ∈ Sᶜ, 2 * (1 - Real.cos (θ x)) / Real.pi) *
            (∏ m ∈ S, ∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ (θ m)‖) * Zact
        = ((∏ x ∈ S, 2 * (1 - Real.cos (θ x)) / Real.pi) *
            (∏ m ∈ S, ∫ x : ℝ × ℝ, ‖vacuumGenWigner ⟨x.1, x.2⟩ (θ m)‖)) *
            (∏ x ∈ Sᶜ, 2 * (1 - Real.cos (θ x)) / Real.pi) * Zact := by ring
      _ = (2 : ℝ) ^ (M - Sᶜ.card) *
            (∏ m ∈ Sᶜ, 2 * (1 - Real.cos (θ m)) / Real.pi) * Zact := by rw [hvac2, hcard]
  · intro M d _ S ρ O_act
    have hcomb_S : ∀ (c : S → Fin d) (a : ↥(Sᶜ) → Fin d) (m : Fin M) (hm : m ∈ S),
        combineConfig S c a m = c ⟨m, hm⟩ := fun c a m hm => by simp [combineConfig, hm]
    have hcomb_Sc : ∀ (c : S → Fin d) (a : ↥(Sᶜ) → Fin d) (m : ↥(Sᶜ)),
        combineConfig S c a m.1 = a m := fun c a m => by
      have hnot : m.1 ∉ S := Finset.mem_compl.mp m.2
      simp [combineConfig, hnot]
    constructor
    · ext a b
      simp only [partialTraceS, projectedState, Matrix.of_apply, Matrix.mul_apply, vacProjS,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (fun _ : S => (0 : Fin d))]
      · rw [Finset.sum_eq_single (combineConfig S (fun _ => 0) b)]
        · have hzero : ∀ m ∈ S, combineConfig S (fun _ => 0) b m = 0 := fun m hm => by
            simp [combineConfig, hm]
          simp only [↓reduceIte]
          rw [ite_eq_left hzero, mul_one]
        · intro n _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro c _ hc
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hnb : n = combineConfig S c b
        · subst hnb
          have hnot : ¬ ∀ m ∈ S, combineConfig S c b m = 0 := by
            intro hall
            apply hc
            funext m
            simpa [combineConfig, m.2] using hall m.1 m.2
          simp [hnot]
        · simp [hnb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · -- Eq. (19): (ρ * tensorVacOp S O_act).trace = (projectedState S ρ * O_act).trace
      let e : (Fin M → Fin d) ≃ (S → Fin d) × (↥(Sᶜ) → Fin d) :=
        { toFun := fun n => (fun m => n m.1, fun m => n m.1)
          invFun := fun p => combineConfig S p.1 p.2
          left_inv := fun n => by
            funext m; by_cases hm : m ∈ S <;> simp [combineConfig, hm]
          right_inv := fun p => by
            ext m
            · simp [combineConfig, m.2]
            · simp [combineConfig, Finset.mem_compl.mp m.2] }
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorVacOp, projectedState,
        Matrix.of_apply]
      rw [Fintype.sum_equiv e _ (fun p => ∑ n' : Fin M → Fin d,
        ρ (combineConfig S p.1 p.2) n' *
          if (∀ m ∈ S, n' m = 0) ∧ (∀ m ∈ S, combineConfig S p.1 p.2 m = 0) then
            O_act (fun m => n' m.1) (fun m => combineConfig S p.1 p.2 m.1) else 0)
        (fun n => by
          refine Finset.sum_congr rfl fun n' _ => ?_
          have hinv : combineConfig S (e n).1 (e n).2 = n := e.left_inv n
          rw [hinv])]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ : S => (0 : Fin d))]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_equiv e _ (fun q =>
          ρ (combineConfig S (fun _ => 0) b) (combineConfig S q.1 q.2) *
            if (∀ m ∈ S, combineConfig S q.1 q.2 m = 0) ∧
               (∀ m ∈ S, combineConfig S (fun _ => 0) b m = 0) then
              O_act (fun m => combineConfig S q.1 q.2 m.1) (fun m => combineConfig S (fun _ => 0) b m.1)
            else 0)
          (fun n' => by
            have hinv : combineConfig S (e n').1 (e n').2 = n' := e.left_inv n'
            rw [hinv])]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ : S => (0 : Fin d))]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hz1 : ∀ m ∈ S, combineConfig S (fun _ => 0) a m = 0 := fun m hm => by simp [combineConfig, hm]
          have hz2 : ∀ m ∈ S, combineConfig S (fun _ => 0) b m = 0 := fun m hm => by simp [combineConfig, hm]
          dsimp only
          have ha : (fun m : ↥(Sᶜ) => combineConfig S (fun _ => 0) a m.1) = a := funext (hcomb_Sc _ a)
          have hb : (fun m : ↥(Sᶜ) => combineConfig S (fun _ => 0) b m.1) = b := funext (hcomb_Sc _ b)
          rw [ite_eq_left ⟨hz1, hz2⟩, ha, hb]
        · intro c _ hc
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ ∀ m ∈ S, combineConfig S c a m = 0 := by
            intro hall; apply hc; funext m; simpa [combineConfig, m.2] using hall m.1 m.2
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro c _ hc
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n' _ => ?_
        have hnot : ¬ ∀ m ∈ S, combineConfig S c b m = 0 := by
          intro hall; apply hc; funext m; simpa [combineConfig, m.2] using hall m.1 m.2
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro M d _ S ρ hpsd
    have hsub_psd : (projectedState S ρ).PosSemidef := by
      -- projectedState S ρ = ρ.submatrix (combineConfig S 0) (combineConfig S 0)
      have heq : projectedState S ρ =
          ρ.submatrix (combineConfig S (fun _ => 0)) (combineConfig S (fun _ => 0)) := rfl
      rw [heq]
      exact hpsd.submatrix (combineConfig S (fun _ => 0))
    have hdiag_nn : ∀ n : Fin M → Fin d, 0 ≤ (ρ n n).re := fun n => by
      have h := hpsd.diag_nonneg (i := n)
      exact (RCLike.nonneg_iff.mp h).1
    have htr_nn : 0 ≤ (projectedState S ρ).trace.re := by
      simp only [Matrix.trace, Matrix.diag, projectedState, Matrix.of_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun a _ => hdiag_nn _
    refine ⟨hsub_psd, htr_nn, ?_⟩
    intro htr1
    have htr_re1 : ∑ n : Fin M → Fin d, (ρ n n).re = 1 := by
      have := congrArg Complex.re htr1
      simpa [Matrix.trace, Matrix.diag] using this
    rw [← htr_re1]
    simp only [Matrix.trace, Matrix.diag, projectedState, Matrix.of_apply, Complex.re_sum]
    have hinj : Function.Injective (combineConfig S (fun _ : S => (0 : Fin d))) := by
      intro a b hab
      funext m
      have h := congrFun hab m.1
      simpa [combineConfig, Finset.mem_compl.mp m.2] using h
    calc ∑ a : ↥(Sᶜ) → Fin d, (ρ (combineConfig S (fun _ => 0) a) (combineConfig S (fun _ => 0) a)).re
        = ∑ n ∈ Finset.univ.image (combineConfig S (fun _ => 0)), (ρ n n).re := by
            rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      _ ≤ ∑ n : Fin M → Fin d, (ρ n n).re :=
            Finset.sum_le_univ_sum_of_nonneg hdiag_nn

/-! ### Section 3: Hoeffding Bounds, Frobenius/Fidelity Guarantees & Asymptotic Scaling (`c003`) -/

/-- Exact finite-sample Hoeffding concentration (Eqs. (13)–(14), (21)–(22)) and union bound across
`D² = C(M + N, N)²` Hermitian basis operators (Eq. (24)):
1. For any probability space `(Ω, μ)` and `N_spl ≥ 1` independent random variables `A_k` taking
   values almost surely in `[-1, 1]` with identical expectation `μ_A`, and any scale `CZ > 0`,
   accuracy `ε > 0`, failure probability `δ ∈ (0, 2]`:
   - `μ.real {ω | ε ≤ |(CZ / N_spl) ∑ A_k ω - CZ * μ_A|} ≤ 2 exp(-N_spl * ε² / (2 CZ²))`;
   - Whenever `(2 * CZ² / ε²) * ln(2 / δ) ≤ N_spl`, the failure probability is at most `δ`;
2. Union bound (Eq. (24)): for any finite family of events `{E_k}_{k ∈ I}` with `μ.real (E_k) ≤ δ_2`,
   `μ.real (⋃ k, E_k) ≤ |I| * δ_2` and `1 - |I| * δ_2 ≤ μ.real (⋂ k, (E_k)ᶜ)`. -/
public theorem hoeffding_and_union_bound_eq13_eq14_eq21_eq26 :
    -- 1. Two-sided Hoeffding inequality & exact sample-size sufficiency Eqs. (13)–(14), (21)–(22)
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Nspl : ℕ) (_ : 0 < Nspl) (A : Fin Nspl → Ω → ℝ) (μA CZ ε δ : ℝ),
      0 < CZ → 0 < ε → 0 < δ →
      iIndepFun A μ →
      (∀ k : Fin Nspl, AEMeasurable (A k) μ) →
      (∀ k : Fin Nspl, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ k : Fin Nspl, μ[A k] = μA) →
      μ.real {ω | ε ≤ |(CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA|} ≤
        2 * Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) ∧
      ((2 * CZ ^ 2 / ε ^ 2) * Real.log (2 / δ) ≤ (Nspl : ℝ) →
        μ.real {ω | ε ≤ |(CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA|} ≤ δ)) ∧
    -- 2. Union bound over D² = C(M + N, N)² basis operators (Eq. (24))
    (∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : ι → Set Ω) (δ2 : ℝ),
      (∀ i : ι, MeasurableSet (E i)) →
      (∀ i : ι, μ.real (E i) ≤ δ2) →
      μ.real (⋃ i : ι, E i) ≤ (Fintype.card ι : ℝ) * δ2 ∧
      1 - (Fintype.card ι : ℝ) * δ2 ≤ μ.real (⋂ i : ι, (E i)ᶜ)) := by
  constructor
  · intro Ω _ μ _ Nspl hN A μA CZ ε δ hCZ hε hδ hindep hmeas hbd hmean
    have hNpos : (0 : ℝ) < Nspl := Nat.cast_pos.mpr hN
    set X : Fin Nspl → Ω → ℝ := fun k ω => A k ω - μA
    set Y : Fin Nspl → Ω → ℝ := fun k ω => -(A k ω - μA)
    have hsubX : ∀ k : Fin Nspl, HasSubgaussianMGF (X k) 1 μ := by
      intro k
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas k) (hbd k)
      rw [hmean k] at h
      have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
        ext; norm_num
      rw [hc] at h
      exact h
    have hsubY : ∀ k : Fin Nspl, HasSubgaussianMGF (Y k) 1 μ := by
      intro k
      have hneg_bd : ∀ᵐ ω ∂μ, (-A k) ω ∈ Set.Icc (-1 : ℝ) 1 := by
        filter_upwards [hbd k] with ω hω
        simp only [Pi.neg_apply, Set.mem_Icc] at hω ⊢
        exact ⟨by linarith, by linarith⟩
      have hneg_mean : μ[-A k] = -μA := by
        rw [show (-A k) = fun ω => -(A k ω) from rfl, integral_neg, hmean k]
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas k).neg hneg_bd
      rw [hneg_mean] at h
      have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
        ext; norm_num
      have hfun : (fun ω => (-A k) ω - (-μA)) = Y k := by
        funext ω; dsimp only [Y]; simp [sub_eq_add_neg]; ring
      rw [hfun, hc] at h
      exact h
    have hindX : iIndepFun X μ :=
      hindep.comp (fun _ x => x - μA) (fun _ => measurable_id.sub_const μA)
    have hindY : iIndepFun Y μ :=
      hindep.comp (fun _ x => -(x - μA)) (fun _ => (measurable_id.sub_const μA).neg)
    set t : ℝ := (Nspl : ℝ) * ε / CZ
    have ht : 0 ≤ t := by positivity
    have hpos_tail : μ.real {ω | t ≤ ∑ k : Fin Nspl, X k ω} ≤
        Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) := by
      have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hindX (s := Finset.univ) (c := fun _ => (1 : NNReal)) (fun k _ => hsubX k) ht
      have harg : -t ^ 2 / (2 * ↑(∑ _k : Fin Nspl, (1 : NNReal))) =
          -(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          NNReal.coe_natCast, t]
        field_simp [ne_of_gt hCZ, ne_of_gt hNpos]
      rw [harg] at h
      exact h
    have hneg_tail : μ.real {ω | t ≤ ∑ k : Fin Nspl, Y k ω} ≤
        Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) := by
      have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hindY (s := Finset.univ) (c := fun _ => (1 : NNReal)) (fun k _ => hsubY k) ht
      have harg : -t ^ 2 / (2 * ↑(∑ _k : Fin Nspl, (1 : NNReal))) =
          -(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          NNReal.coe_natCast, t]
        field_simp [ne_of_gt hCZ, ne_of_gt hNpos]
      rw [harg] at h
      exact h
    have hset_sub : {ω | ε ≤ |(CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA|} ⊆
        {ω | t ≤ ∑ k : Fin Nspl, X k ω} ∪ {ω | t ≤ ∑ k : Fin Nspl, Y k ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have hsumX : ∑ k : Fin Nspl, X k ω = (∑ k : Fin Nspl, A k ω) - (Nspl : ℝ) * μA := by
        simp [X, Finset.sum_sub_distrib]
      have hsumY : ∑ k : Fin Nspl, Y k ω = -(∑ k : Fin Nspl, X k ω) := by
        simp [X, Y]
      have hscale : (CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA =
          (CZ / Nspl) * (∑ k : Fin Nspl, X k ω) := by
        rw [hsumX]; field_simp [ne_of_gt hNpos]
      rw [hscale, abs_mul, abs_of_pos (div_pos hCZ hNpos)] at hω
      have habs : t ≤ |∑ k : Fin Nspl, X k ω| := by
        dsimp only [t]
        rw [div_le_iff₀ hCZ]
        have h1 : (Nspl : ℝ) * ε ≤ CZ * |∑ k : Fin Nspl, X k ω| := by
          have := mul_le_mul_of_nonneg_left hω hNpos.le
          have hsimp : (Nspl : ℝ) * (CZ / Nspl * |∑ k : Fin Nspl, X k ω|) =
              CZ * |∑ k : Fin Nspl, X k ω| := by field_simp [ne_of_gt hNpos]
          linarith
        linarith
      rcases le_abs.mp habs with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith [hsumY])
    have htwo : μ.real {ω | ε ≤ |(CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA|} ≤
        2 * Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) := by
      calc μ.real {ω | ε ≤ |(CZ / Nspl) * (∑ k : Fin Nspl, A k ω) - CZ * μA|}
          ≤ μ.real ({ω | t ≤ ∑ k : Fin Nspl, X k ω} ∪ {ω | t ≤ ∑ k : Fin Nspl, Y k ω}) :=
              measureReal_mono hset_sub
        _ ≤ μ.real {ω | t ≤ ∑ k : Fin Nspl, X k ω} + μ.real {ω | t ≤ ∑ k : Fin Nspl, Y k ω} :=
              measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) := by linarith
    refine ⟨htwo, fun hN_lb => ?_⟩
    have hexp_le : Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) ≤ δ / 2 := by
      have harg : -(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2) ≤ Real.log (δ / 2) := by
        have hlog : Real.log (δ / 2) = -Real.log (2 / δ) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog]
        have hden : 0 < 2 * CZ ^ 2 := by positivity
        have hnum : 0 < ε ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hN_lb (div_nonneg hnum.le hden.le)
        have hsimp : (2 * CZ ^ 2 / ε ^ 2) * Real.log (2 / δ) * (ε ^ 2 / (2 * CZ ^ 2)) =
            Real.log (2 / δ) := by field_simp [ne_of_gt hCZ, ne_of_gt hε]
        have hsimp2 : (Nspl : ℝ) * (ε ^ 2 / (2 * CZ ^ 2)) =
            (Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2) := by ring
        have hneg : -(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2) = -((Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2)) := by ring
        linarith
      calc Real.exp (-(Nspl : ℝ) * ε ^ 2 / (2 * CZ ^ 2))
          ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr harg
        _ = δ / 2 := Real.exp_log (by positivity)
    linarith
  · intro Ω ι _ _ μ _ E δ2 hE_meas hE_le
    have hunion : μ.real (⋃ i : ι, E i) ≤ (Fintype.card ι : ℝ) * δ2 := by
      calc μ.real (⋃ i : ι, E i)
          = μ.real (⋃ i ∈ (Finset.univ : Finset ι), E i) := by simp
        _ ≤ ∑ i : ι, μ.real (E i) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i : ι, δ2 := Finset.sum_le_sum fun i _ => hE_le i
        _ = (Fintype.card ι : ℝ) * δ2 := by simp
    refine ⟨hunion, ?_⟩
    have hcompl : (⋂ i : ι, (E i)ᶜ) = (⋃ i : ι, E i)ᶜ := by rw [Set.compl_iUnion]
    have hmeas_u : MeasurableSet (⋃ i : ι, E i) := MeasurableSet.iUnion hE_meas
    rw [hcompl, probReal_compl_eq_one_sub hmeas_u]
    linarith

/-- Total DEMESST sample complexity (Eq. (29), Supp. Sec. V):
`N_tot(M, N, f_max, ε, δ) = C(M + N, N)⁴ * (f_max / ε²) * ln(2 C(M + N, N)² / δ)`. -/
public noncomputable def demesstTotalSamples (M N : ℕ) (fmax ε δ : ℝ) : ℝ :=
  (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
    Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ)

/-- Frobenius norm bound (Eq. (27)), pure-state fidelity bound (Eq. (28)), total sample complexity
(Eqs. (29)–(31)), polynomial scaling in mode number `M`, and strict asymptotic exponential
separation against OLI (Fig. 1(b)):
1. **Eq. (27) Frobenius norm bound**: if Hermitian `ρ, ρ̂ : Matrix ι ι ℂ` satisfy Eq. (26)
   (`|Δ_{aa}| ≤ ε_2`, `|Re Δ_{ab}| ≤ ε_2 / √2`, `|Im Δ_{ab}| ≤ ε_2 / √2` for `a ≠ b`), then
   `√(∑_{a,b} ‖ρ̂_{ab} - ρ_{ab}‖²) ≤ D * ε_2`;
2. **Eq. (28) pure-state fidelity bound**: if in addition `ρ` is pure (`ρᴴ = ρ`, `∑_{a,b} ‖ρ_{ab}‖² = 1`),
   then `‖Tr[(ρ̂ - ρ) ρ]‖ ≤ D * ε_2`;
3. **Eqs. (29)–(31) exact sample complexity identity**: setting `ε_2 = ε / D` and `δ_2 = δ / D²`
   with `D = C(M + N, N)` gives `D² * (f_max / ε_2²) * ln(2 / δ_2) = demesstTotalSamples M N f_max ε δ`;
4. **Polynomial scaling & exponential separation vs OLI (`N_tot(M) / (N + 1)^{2M} → 0`)**:
   for every `M, N : ℕ`, `Nat.choose (M + N) N ≤ (M + N) ^ N`, and for every fixed `N ≥ 1`,
   `f_max > 0`, `ε > 0`, `δ ∈ (0, 1]`,
   `demesstTotalSamples M N f_max ε δ / (N + 1 : ℝ) ^ (2 * M) → 0` as `M → ∞`. -/
public theorem frobenius_fidelity_and_asymptotic_scaling_eq27_eq31 :
    -- 1. Eq. (27) Frobenius norm bound & Eq. (28) pure-state fidelity bound
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ ρhat : Matrix ι ι ℂ) (ε2 : ℝ),
      0 ≤ ε2 →
      (∀ a : ι, ‖ρhat a a - ρ a a‖ ≤ ε2) →
      (∀ a b : ι, a ≠ b →
        |(ρhat a b - ρ a b).re| ≤ ε2 / Real.sqrt 2 ∧
        |(ρhat a b - ρ a b).im| ≤ ε2 / Real.sqrt 2) →
      Real.sqrt (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ε2 ∧
      (ρ.IsHermitian → (∑ a : ι, ∑ b : ι, ‖ρ a b‖ ^ 2 = 1) →
        ‖((ρhat - ρ) * ρ).trace‖ ≤ (Fintype.card ι : ℝ) * ε2)) ∧
    -- 2. Exact Eq. (29) substitution identity with ε_2 = ε / D and δ_2 = δ / D²
    (∀ (M N : ℕ) (fmax ε δ : ℝ), 0 < ε → 0 < δ →
      let D : ℝ := (Nat.choose (M + N) N : ℝ)
      D ^ 2 * (fmax / (ε / D) ^ 2) * Real.log (2 / (δ / D ^ 2)) =
        demesstTotalSamples M N fmax ε δ) ∧
    -- 3. Polynomial upper bound C(M + N, N) ≤ (M + N)^N
    (∀ M N : ℕ, Nat.choose (M + N) N ≤ (M + N) ^ N) ∧
    -- 4. Asymptotic exponential separation vs OLI: N_tot(M) / (N + 1)^{2M} → 0 as M → ∞
    (∀ (N : ℕ), 1 ≤ N → ∀ (fmax ε δ : ℝ), 0 < fmax → 0 < ε → 0 < δ →
      Tendsto (fun M : ℕ => demesstTotalSamples M N fmax ε δ / ((N + 1 : ℝ) ^ (2 * M)))
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ _ ρ ρhat ε2 hε2 hdiag hoff
    have hentry : ∀ a b : ι, ‖ρhat a b - ρ a b‖ ^ 2 ≤ ε2 ^ 2 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        exact sq_le_sq' (by linarith [norm_nonneg (ρhat a a - ρ a a)]) (hdiag a)
      · obtain ⟨hre, him⟩ := hoff a b hab
        have hns : ‖ρhat a b - ρ a b‖ ^ 2 = (ρhat a b - ρ a b).re ^ 2 + (ρhat a b - ρ a b).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hnn_rhs : 0 ≤ ε2 / Real.sqrt 2 := div_nonneg hε2 (Real.sqrt_nonneg 2)
        have hre2 : (ρhat a b - ρ a b).re ^ 2 ≤ (ε2 / Real.sqrt 2) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ((ρhat a b - ρ a b).re)]) hre
        have him2 : (ρhat a b - ρ a b).im ^ 2 ≤ (ε2 / Real.sqrt 2) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ((ρhat a b - ρ a b).im)]) him
        have hhalf : (ε2 / Real.sqrt 2) ^ 2 = ε2 ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
    have hsum_le : ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * ε2) ^ 2 := by
      calc ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2
          ≤ ∑ _a : ι, ∑ _b : ι, ε2 ^ 2 :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
        _ = ((Fintype.card ι : ℝ) * ε2) ^ 2 := by simp; ring
    have hfrob : Real.sqrt (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ε2 := by
      calc Real.sqrt (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2)
          ≤ Real.sqrt (((Fintype.card ι : ℝ) * ε2) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = (Fintype.card ι : ℝ) * ε2 := Real.sqrt_sq (by positivity)
    refine ⟨hfrob, fun hH hpure => ?_⟩
    -- Cauchy–Schwarz: |Tr[(ρhat - ρ) ρ]| ≤ ∑ |Δ_{ab}| |ρ_{ba}| ≤ √(∑ |Δ|²) √(∑ |ρ|²) = ‖Δ‖_F
    have htr_le : ‖((ρhat - ρ) * ρ).trace‖ ≤ ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
      calc ‖∑ a : ι, ∑ b : ι, (ρhat a b - ρ a b) * ρ b a‖
          ≤ ∑ a : ι, ‖∑ b : ι, (ρhat a b - ρ a b) * ρ b a‖ := norm_sum_le _ _
        _ ≤ ∑ a : ι, ∑ b : ι, ‖(ρhat a b - ρ a b) * ρ b a‖ :=
              Finset.sum_le_sum fun a _ => norm_sum_le _ _
        _ = ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖ := by
              simp_rw [norm_mul]
    have hcs_sq : (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖) ^ 2 ≤
        (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2) * (∑ a : ι, ∑ b : ι, ‖ρ b a‖ ^ 2) := by
      have h1 : (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖) =
          ∑ p : ι × ι, ‖ρhat p.1 p.2 - ρ p.1 p.2‖ * ‖ρ p.2 p.1‖ := by
        rw [Fintype.sum_prod_type]
      have h2 : (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2) =
          ∑ p : ι × ι, ‖ρhat p.1 p.2 - ρ p.1 p.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      have h3 : (∑ a : ι, ∑ b : ι, ‖ρ b a‖ ^ 2) =
          ∑ p : ι × ι, ‖ρ p.2 p.1‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      rw [h1, h2, h3]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hρ_swap : ∑ a : ι, ∑ b : ι, ‖ρ b a‖ ^ 2 = 1 := by
      rw [Finset.sum_comm]
      exact hpure
    rw [hρ_swap, mul_one] at hcs_sq
    have hcs : ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖ ≤
        Real.sqrt (∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ ^ 2) := by
      have hnn : 0 ≤ ∑ a : ι, ∑ b : ι, ‖ρhat a b - ρ a b‖ * ‖ρ b a‖ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hcs_sq
    exact le_trans htr_le (le_trans hcs hfrob)
  · intro M N fmax ε δ hε hδ D
    unfold demesstTotalSamples
    have hDpos : 0 < D := by
      dsimp only [D]
      exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left N M))
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hlog_arg : 2 / (δ / D ^ 2) = 2 * D ^ 2 / δ := by field_simp [hδne, hDne]
    rw [hlog_arg]
    dsimp only [D]
    set L : ℝ := Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ)
    field_simp [hDne, hεne]
  · intro M N
    -- C(n, k) ≤ n^k by induction on k (since C(n, k) * k! = n.descFactorial k ≤ n^k)
    have hfac : ∀ n k : ℕ, Nat.choose n k ≤ n ^ k := by
      intro n k
      have hdesc : n.descFactorial k = k.factorial * Nat.choose n k := Nat.descFactorial_eq_factorial_mul_choose n k
      have hle : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
      have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
      calc Nat.choose n k = 1 * Nat.choose n k := (one_mul _).symm
        _ ≤ k.factorial * Nat.choose n k := Nat.mul_le_mul_right _ hpos
        _ = n.descFactorial k := hdesc.symm
        _ ≤ n ^ k := hle
    exact hfac (M + N) N
  · intro N hN fmax ε δ hfmax hε hδ
    -- Show 0 ≤ demesstTotalSamples M N ... / (N+1)^{2M} ≤ K * (M + N)^{6N} / ((N+1)^2)^M → 0
    have hbase_gt : (1 : ℝ) < ((N + 1 : ℝ) ^ 2) := by
      have hN1 : (2 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 by omega)
      nlinarith
    have hchoose_le : ∀ M : ℕ, (Nat.choose (M + N) N : ℝ) ≤ ((M + N : ℕ) : ℝ) ^ N := by
      intro M
      have hfac : Nat.choose (M + N) N ≤ (M + N) ^ N := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (M + N) N
        have hle := Nat.descFactorial_le_pow (M + N) N
        have hpos : 1 ≤ N.factorial := Nat.factorial_pos N
        calc Nat.choose (M + N) N = 1 * Nat.choose (M + N) N := (one_mul _).symm
          _ ≤ N.factorial * Nat.choose (M + N) N := Nat.mul_le_mul_right _ hpos
          _ = (M + N).descFactorial N := hdesc.symm
          _ ≤ (M + N) ^ N := hle
      exact_mod_cast hfac
    -- Upper bound: log x ≤ x for x > 0, so N_tot(M) ≤ (fmax/ε²) * (2/δ) * (M + N)^{6N}
    let K : ℝ := (fmax / ε ^ 2) * (2 / δ)
    have hK_nn : 0 ≤ K := by positivity
    have hzero_top : Tendsto (fun M : ℕ =>
        K * (((M + N : ℕ) : ℝ) ^ (6 * N) / (((N + 1 : ℝ) ^ 2) ^ M))) atTop (𝓝 0) := by
      -- (M + N)^{6N} / b^M = b^N * ((M + N)^{6N} / b^{M + N}) → 0
      have hcore : Tendsto (fun k : ℕ => (k : ℝ) ^ (6 * N) / (((N + 1 : ℝ) ^ 2) ^ k)) atTop (𝓝 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt (6 * N) hbase_gt
      have hshift : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ) ^ (6 * N) / (((N + 1 : ℝ) ^ 2) ^ (M + N)))
          atTop (𝓝 0) :=
        hcore.comp (tendsto_add_atTop_nat N)
      have hmul := hshift.const_mul (K * ((N + 1 : ℝ) ^ 2) ^ N)
      rw [mul_zero] at hmul
      refine hmul.congr fun M => ?_
      have hbne : ((N + 1 : ℝ) ^ 2) ^ N ≠ 0 := by positivity
      rw [pow_add]
      field_simp [hbne]
    have hchoose_ge : ∀ M : ℕ, M + 1 ≤ Nat.choose (M + N) N := by
      intro M
      have hgen : ∀ n : ℕ, 1 ≤ n → M + 1 ≤ Nat.choose (M + n) n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ k _ ih =>
          rw [show M + (k + 1) = (M + k) + 1 by omega, Nat.choose_succ_succ]
          exact le_trans ih (Nat.le_add_right _ _)
      exact hgen N hN
    refine squeeze_zero_norm' ?_ hzero_top
    filter_upwards [eventually_ge_atTop (Nat.ceil δ + 1)] with M hM
    have hD_ge : (M + 1 : ℝ) ≤ (Nat.choose (M + N) N : ℝ) := by exact_mod_cast hchoose_ge M
    have hD_pos : (0 : ℝ) < (Nat.choose (M + N) N : ℝ) :=
      lt_of_lt_of_le (by positivity) hD_ge
    have hD_gt_δ : δ < (Nat.choose (M + N) N : ℝ) := by
      have h1 : δ ≤ (Nat.ceil δ : ℝ) := Nat.le_ceil δ
      have h2 : (Nat.ceil δ + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have harg_ge1 : (1 : ℝ) ≤ 2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ := by
      rw [one_le_div hδ]
      have hD_ge1 : (1 : ℝ) ≤ (Nat.choose (M + N) N : ℝ) := by linarith
      nlinarith
    have hlog_nn : 0 ≤ Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) :=
      Real.log_nonneg harg_ge1
    have hlog_le : Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) ≤
        2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ := by
      linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one harg_ge1)]
    have hden_pos : (0 : ℝ) < (N + 1 : ℝ) ^ (2 * M) := by positivity
    have hpow_eq : (N + 1 : ℝ) ^ (2 * M) = ((N + 1 : ℝ) ^ 2) ^ M := by rw [pow_mul]
    unfold demesstTotalSamples
    have hval_nn : 0 ≤ (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
        Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) / (N + 1 : ℝ) ^ (2 * M) := by positivity
    rw [Real.norm_of_nonneg hval_nn, hpow_eq]
    have hnum_le : (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
        Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) ≤
        K * ((M + N : ℕ) : ℝ) ^ (6 * N) := by
      have hD6 : (Nat.choose (M + N) N : ℝ) ^ 6 ≤ ((M + N : ℕ) : ℝ) ^ (6 * N) := by
        rw [show 6 * N = N * 6 by ring, pow_mul]
        exact pow_le_pow_left₀ hD_pos.le (hchoose_le M) 6
      calc (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
            Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ)
          ≤ (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
              (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = K * (Nat.choose (M + N) N : ℝ) ^ 6 := by dsimp only [K]; ring
        _ ≤ K * ((M + N : ℕ) : ℝ) ^ (6 * N) := mul_le_mul_of_nonneg_left hD6 hK_nn
    calc (Nat.choose (M + N) N : ℝ) ^ 4 * (fmax / ε ^ 2) *
            Real.log (2 * (Nat.choose (M + N) N : ℝ) ^ 2 / δ) / ((N + 1 : ℝ) ^ 2) ^ M
        ≤ (K * ((M + N : ℕ) : ℝ) ^ (6 * N)) / ((N + 1 : ℝ) ^ 2) ^ M :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = K * (((M + N : ℕ) : ℝ) ^ (6 * N) / ((N + 1 : ℝ) ^ 2) ^ M) := by ring

/-! ### Section 4: Dispersive Ramsey Parity Circuit, `|f⟩`-Level Projection & W-State Trace (`c004`) -/

/-- First Ramsey qubit `π/2` pulse `exp(-i (π/4) σ_y)` embedded in the 3-level transmon
`{|g⟩, |e⟩, |f⟩}` (`Fin 3`, acting as identity on `|f⟩`). -/
public noncomputable def transmonRyPiHalf : Matrix (Fin 3) (Fin 3) ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  !![s, -s, 0;
     s,  s, 0;
     0,  0, 1]

/-- Second Ramsey qubit `π/2` pulse `exp(-i (π/4) (-sin φ σ_x - cos φ σ_y))` embedded in the
3-level transmon `{|g⟩, |e⟩, |f⟩}` (`Fin 3`, acting as identity on `|f⟩`; Eqs. (32), (35)–(36)). -/
public noncomputable def transmonRphiPiHalf (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  !![s, s * Complex.exp (Complex.I * φ), 0;
     -s * Complex.exp (-Complex.I * φ), s, 0;
     0, 0, 1]

/-- Dispersive Ramsey generalized-parity circuit (Eqs. (32)–(33)), three-level transmon `|f⟩`-level
subsystem projection with randomized-sign bias cancellation (Eqs. (34)–(36)), and W-state subspace
trace self-consistency (Fig. 4):
1. Both transmon Ramsey pulses `Ry(π/2)` and `R_φ(π/2)` are exact `3 × 3` unitaries leaving `|f⟩`
   invariant;
2. **Eqs. (32)–(33) full-space Ramsey circuit**: starting from `|ψ_D⟩ |g⟩` (`‖ψ_D‖² = 1`), applying
   `Ry(π/2)`, dispersive conditional phase `U = diag(e^{-i ∑ θ_m n_m})` on `|e⟩`, and `R_φ(π/2)`
   produces the exact Eq. (32) amplitudes `(1/2)(ψ_D + e^{iφ} U ψ_D)` on `|g⟩` and
   `(1/2)(-e^{-iφ} ψ_D + U ψ_D)` on `|e⟩`, with readout probability
   `P_g(φ) = (1 + Re[e^{iφ} ⟨ψ_D| U |ψ_D⟩]) / 2` (Eq. (33)) and `𝔼[A] = 2 P_g(φ) - 1 = Re[e^{iφ} ⟨ψ_D| U |ψ_D⟩]`;
3. **Eqs. (34)–(36) `|f⟩`-level projection & randomized-sign unbiasedness**: starting from
   `P_S |ψ⟩ |g⟩ + (I - P_S) |ψ⟩ |f⟩` (Eq. (34)) with `p_S := ‖P_S ψ‖² = Tr[ρ_{S̄}]`, applying the
   same `|g⟩–|e⟩` Ramsey sequence on `S̄` leaves the `|f⟩` branch untouched and yields:
   - `P_{g, φ} = (p_S + Re[e^{iφ} ⟨ψ_S| U |ψ_S⟩]) / 2` (Eq. (35)),
   - `P_{g, φ + π} = (p_S - Re[e^{iφ} ⟨ψ_S| U |ψ_S⟩]) / 2` (Eq. (36)),
   - unrandomized estimator bias `2 P_{g, φ} - 1 = Re[e^{iφ} ⟨ψ_S| U |ψ_S⟩] + (p_S - 1)`,
   - randomized-sign `s ∈ {+1, -1}` (`1/2` each) exact unbiasedness
     `(1/2)(2 P_{g, φ} - 1) - (1/2)(2 P_{g, φ + π} - 1) = Re[e^{iφ} ⟨ψ_S| U |ψ_S⟩]`;
4. **Fig. 4 W-state trace self-consistency**: for any `M`-mode W state (`M ≥ 1`) with arbitrary
   phases `φ_m`, the trace reconstructed on any `k`-mode Fock subspace (`0 ≤ k ≤ M`) equals `k / M`;
   in particular, on any 2-mode subspace of a 4-mode W state (Fig. 4(d)), the trace is `1 / 2`. -/
public theorem ramsey_generalized_parity_and_f_level_projection_eq32_eq36 :
    -- 1. Unitarity of transmon Ramsey pulses on {|g⟩, |e⟩, |f⟩}
    (transmonRyPiHalfᴴ * transmonRyPiHalf = 1 ∧
     ∀ φ : ℝ, (transmonRphiPiHalf φ)ᴴ * transmonRphiPiHalf φ = 1) ∧
    -- 2. Eqs. (32)–(33) & Eqs. (34)–(36) unified 3-level Ramsey + |f⟩-projection circuit
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ψS ψF : ι → ℂ) (U : Matrix ι ι ℂ) (φ : ℝ),
      Uᴴ * U = 1 →
      let ψg : ℝ → ι → ℂ := fun α i =>
        transmonRphiPiHalf α 0 0 * (transmonRyPiHalf 0 0 * ψS i) +
        transmonRphiPiHalf α 0 1 * (transmonRyPiHalf 1 0 * (U *ᵥ ψS) i)
      let ψe : ℝ → ι → ℂ := fun α i =>
        transmonRphiPiHalf α 1 0 * (transmonRyPiHalf 0 0 * ψS i) +
        transmonRphiPiHalf α 1 1 * (transmonRyPiHalf 1 0 * (U *ᵥ ψS) i)
      let ψf : ℝ → ι → ℂ := fun α i =>
        transmonRphiPiHalf α 2 2 * (transmonRyPiHalf 2 2 * ψF i)
      let pS : ℝ := ∑ i : ι, ‖ψS i‖ ^ 2
      let w : ℂ := star ψS ⬝ᵥ (U *ᵥ ψS)
      let Pg : ℝ → ℝ := fun α => ∑ i : ι, ‖ψg α i‖ ^ 2
      -- Exact Eq. (32) amplitudes and |f⟩ invariance
      (∀ i, ψg φ i = (1 / 2 : ℂ) * (ψS i + Complex.exp (Complex.I * φ) * (U *ᵥ ψS) i) ∧
            ψe φ i = (1 / 2 : ℂ) * (-Complex.exp (-Complex.I * φ) * ψS i + (U *ᵥ ψS) i) ∧
            ψf φ i = ψF i) ∧
      -- Exact Eqs. (35) & (36) probabilities (specializing to Eq. (33) when pS = 1)
      Pg φ = (pS + (Complex.exp (Complex.I * φ) * w).re) / 2 ∧
      Pg (φ + Real.pi) = (pS - (Complex.exp (Complex.I * φ) * w).re) / 2 ∧
      -- Unrandomized bias (pS - 1) and randomized-sign exact unbiasedness
      2 * Pg φ - 1 = (Complex.exp (Complex.I * φ) * w).re + (pS - 1) ∧
      (1 / 2 : ℝ) * (2 * Pg φ - 1) + (1 / 2 : ℝ) * (-(2 * Pg (φ + Real.pi) - 1)) =
        (Complex.exp (Complex.I * φ) * w).re) ∧
    -- 3. Fig. 4 W-state k-mode subspace trace = k / M (and 1 / 2 for M = 4, k = 2)
    (∀ (M : ℕ), 0 < M → ∀ (φ : Fin M → ℝ) (A : Finset (Fin M)),
      let amp : Fin M → ℂ := fun m => ((1 / Real.sqrt M : ℝ) : ℂ) * Complex.exp (Complex.I * φ m)
      (∑ m : Fin M, ‖amp m‖ ^ 2 = 1) ∧
      (∑ m ∈ A, ‖amp m‖ ^ 2 = (A.card : ℝ) / (M : ℝ))) ∧
    (∀ (φ : Fin 4 → ℝ) (A : Finset (Fin 4)), A.card = 2 →
      let amp : Fin 4 → ℂ := fun m => ((1 / Real.sqrt 4 : ℝ) : ℂ) * Complex.exp (Complex.I * φ m)
      ∑ m ∈ A, ‖amp m‖ ^ 2 = 1 / 2) := by
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hR : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hR]; push_cast; rfl
  have hsq2_c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; norm_num
  have hexp_conj_pos : ∀ α : ℝ,
      (starRingEnd ℂ) (Complex.exp (Complex.I * α)) = Complex.exp (-(Complex.I * α)) := fun α => by
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp_conj_neg : ∀ α : ℝ,
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * α))) = Complex.exp (Complex.I * α) := fun α => by
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp_cancel : ∀ α : ℝ, Complex.exp (-(Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := fun α => by
    rw [← Complex.exp_add]; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, transmonRyPiHalf, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Fin.sum_univ_three, star_neg, star_zero, star_one, Fin.isValue, one_div]
        all_goals (try norm_num)
        all_goals (try linear_combination 2 * hsq2_c)
  · intro φ
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, transmonRphiPiHalf, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Fin.sum_univ_three, Complex.star_def, map_mul, map_neg, map_zero, map_one,
          Complex.conj_ofReal, neg_mul, hexp_conj_pos, hexp_conj_neg, Fin.isValue, one_div]
        all_goals (try norm_num)
        all_goals (try ring)
        all_goals (try linear_combination 2 * hsq2_c + (1 / 2 : ℂ) * hexp_cancel φ +
          (Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ) - 1) * hsq2_c)
  · intro ι _ _ ψS ψF U φ hUU ψg ψe ψf pS w Pg
    have hψg_eq : ∀ α i, ψg α i = (1 / 2 : ℂ) * (ψS i + Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) := by
      intro α i
      simp only [ψg, transmonRphiPiHalf, transmonRyPiHalf, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      linear_combination (ψS i + Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) * hsq2
    have hψe_eq : ∀ α i, ψe α i = (1 / 2 : ℂ) * (-Complex.exp (-Complex.I * α) * ψS i + (U *ᵥ ψS) i) := by
      intro α i
      simp only [ψe, transmonRphiPiHalf, transmonRyPiHalf, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      linear_combination (-Complex.exp (-Complex.I * α) * ψS i + (U *ᵥ ψS) i) * hsq2
    have hψf_eq : ∀ α i, ψf α i = ψF i := by
      intro α i
      simp [ψf, transmonRphiPiHalf, transmonRyPiHalf]
    -- Unitary preserves norm squared: ∑ ‖(U *ᵥ ψS) i‖² = ∑ ‖ψS i‖² = pS
    have hUnorm : ∑ i : ι, ‖(U *ᵥ ψS) i‖ ^ 2 = pS := by
      have hdot : star (U *ᵥ ψS) ⬝ᵥ (U *ᵥ ψS) = star ψS ⬝ᵥ ψS := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
          Matrix.vecMul_one]
      have hre := congrArg Complex.re hdot
      have hterm : ∀ v : ι → ℂ, (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := fun v => by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simpa only [pS, hterm] using hre
    have hPg_eval : ∀ α : ℝ, Pg α = (pS + (Complex.exp (Complex.I * α) * w).re) / 2 := by
      intro α
      have hexp_norm : ‖Complex.exp (Complex.I * α)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hterm : ∀ i : ι, ‖ψg α i‖ ^ 2 =
          (‖ψS i‖ ^ 2 + ‖(U *ᵥ ψS) i‖ ^ 2 +
            2 * (Complex.exp (Complex.I * α) * (star (ψS i) * (U *ᵥ ψS) i)).re) / 4 := by
        intro i
        rw [hψg_eq α i, norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hns : ‖ψS i + Complex.exp (Complex.I * α) * (U *ᵥ ψS) i‖ ^ 2 =
            ‖ψS i‖ ^ 2 + ‖(U *ᵥ ψS) i‖ ^ 2 +
              2 * (Complex.exp (Complex.I * α) * (star (ψS i) * (U *ᵥ ψS) i)).re := by
          have h1 := congrArg Complex.re (show star (ψS i + Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) *
              (ψS i + Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) =
              star (ψS i) * ψS i +
              star (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) *
                (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) +
              (star (ψS i) * (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) +
                star (star (ψS i) * (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i))) by
            simp only [star_add, star_mul', star_star]; ring)
          have hsq_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          have hcross : (star (ψS i) * (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) +
              star (star (ψS i) * (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i))).re =
              2 * (Complex.exp (Complex.I * α) * (star (ψS i) * (U *ᵥ ψS) i)).re := by
            have : star (ψS i) * (Complex.exp (Complex.I * α) * (U *ᵥ ψS) i) =
                Complex.exp (Complex.I * α) * (star (ψS i) * (U *ᵥ ψS) i) := by ring
            rw [this, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
          simp only [Complex.add_re, hsq_re, hcross, norm_mul, hexp_norm, one_mul] at h1
          exact h1
        rw [hns]; ring
      dsimp only [Pg]
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hUnorm,
        ← Finset.mul_sum]
      have hw_re : (∑ i : ι, (Complex.exp (Complex.I * α) * (star (ψS i) * (U *ᵥ ψS) i)).re) =
          (Complex.exp (Complex.I * α) * w).re := by
        dsimp only [w, dotProduct]
        rw [Finset.mul_sum, Complex.re_sum]
        rfl
      rw [hw_re]; ring
    have hPg_phi := hPg_eval φ
    have hPg_pi : Pg (φ + Real.pi) = (pS - (Complex.exp (Complex.I * φ) * w).re) / 2 := by
      rw [hPg_eval (φ + Real.pi)]
      have hpi : Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * φ) := by
        push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I Real.pi, Complex.exp_pi_mul_I]
        ring
      rw [hpi, neg_mul, Complex.neg_re]; ring
    refine ⟨fun i => ⟨hψg_eq φ i, hψe_eq φ i, hψf_eq φ i⟩, hPg_phi, hPg_pi, ?_, ?_⟩
    · linarith
    · linarith
  · intro M hM φ A amp
    have hnorm : ∀ m : Fin M, ‖amp m‖ ^ 2 = 1 / (M : ℝ) := by
      intro m
      dsimp only [amp]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show ‖Complex.exp (Complex.I * φ m)‖ = 1 by rw [Complex.norm_exp]; simp, mul_one,
        div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    simp_rw [hnorm]
    constructor
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
      field_simp [hMne]
    · simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · intro φ A hA amp
    have hnorm : ∀ m : Fin 4, ‖amp m‖ ^ 2 = 1 / 4 := by
      intro m
      dsimp only [amp]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show ‖Complex.exp (Complex.I * φ m)‖ = 1 by rw [Complex.norm_exp]; simp, mul_one,
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
    simp_rw [hnorm]
    rw [Finset.sum_const, hA]; norm_num

end QatlibQuantumMeasurement.Papers.MultiWigner23.DemesstWigner
