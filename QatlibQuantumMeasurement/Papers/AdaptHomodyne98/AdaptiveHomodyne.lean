module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Adaptive Homodyne Tomography

Formalizes the core theoretical results of G. M. D'Ariano and M. G. A. Paris,
*Adaptive quantum tomography* (`quant-ph/9812028v1`), covering:

* **Section 1 (`c001`, Secs. II–III, Eqs. (6)–(30))**:
  - Null-function classes `G^+` and `G^-` (`nullBasisPlus n k x φ = x^k e^{i (k + 2 + 2 n) φ}`),
    exact multiplicative closure of `G^+` and `G^-` (Eq. (7)), exact `[0, π]` Fourier integral
    identity Eq. (11), and exact Wilcox quadrature-moment vanishing theorem Eqs. (10)–(13) for all
    `n, k : ℕ` (covering Types I, II, and III, Eqs. (14)–(16));
  - Exact real-kernel variance expansion Eq. (18) for arbitrary `M` null functions, and **repaired**
    Hermitian variance minimization theorem: solving `Aᵀ *ᵥ μ₀ = b` (equivalently `A *ᵥ star μ₀ =
    star b`, repairing Eqs. (19)–(20)) globally minimizes the variance over all `μ : Fin M → ℂ`
    for any Hermitian positive-semidefinite Gram matrix `A`, with exact variance reduction
    `Δ²[Ô] = 2 ∑ μ₀_k A_{kl} μ₀_l* = 2 ∑ b_k (A⁻¹)_{kl} b_l* ≥ 0` (Eq. (23));
  - State-independent Type-II Gram identity `A^{II}_{kl} = δ_{kl}` (Eq. (24)) and Fock-state
    zero-improvement vanishing theorem (Eq. (30)) for phase-invariant even marginals.
* **Section 2 (`c002`, Sec. IV, Eqs. (31)–(54))**:
  - Richter kernel specializations Eq. (31) to intensity `R[a† a] = 2 x² - 1/2` (Eq. (32)),
    quadrature `R[x̂] = 2 x cos φ`, and complex amplitude `R[a] = 2 x e^{i φ}`;
  - Exact all-orders Type-I coherent-state solution `μ = (b_0, 0, ...)` of the repaired system
    `Aᵀ μ = b` (Eq. (36)), intensity variance reduction `Δ²[a† a] = (1/2) |⟨a²⟩|²` (Eq. (37)),
    and coherent-state noise-ratio saturation `δn_K = √(2 + 1 / (2 |α|²)) → √2` (Eqs. (38)–(40));
  - Coherent-state quadrature variance reduction `Δ²[x̂] = (1/2) |α|²` attaining constant noise
    ratio `δx_K = √2` (Eqs. (43)–(44)), and **repaired** complex field-amplitude covariance trace
    `Δ_* K²[a] = (1/2)(⟨|K[a]|²⟩ - |⟨K[a]⟩|²)` with coherent-state variance reduction
    `Δ_*²[a] = (1/2) |α|²` attaining the ideal heterodyne Heisenberg noise limit `Δ_* K²[a] = 1/2`,
    `δa_K = 1` (repaired Eqs. (47)–(54)).
* **Section 3 (Confirmed source errata witnesses `e001`–`e003`, strictly separated)**:
  - `e001` (PDF p. 5, Eqs. (19)–(20)): prints `∑_l A_{kl} μ_l = b_k` (`A μ = b`) instead of
    `∑_l A_{lk} μ_l = b_k` (`Aᵀ μ = b`), directly refuted by the paper's own Eq. (36) intensity
    solution `μ = (1/2, 0)` on the coherent state `|α = i⟩` (`(A μ)_1 = +i/4 ≠ -i/4 = b_1`);
  - `e002` (PDF p. 9, Eqs. (41)–(42) & Eq. (45)): Eqs. (41)–(42) use `e^{+2 i φ}` instead of
    `e^{-2 i φ}` (contradicting Eq. (31)), and Eq. (45) prints `⟨a†²⟩ + ⟨a†²⟩` instead of
    `⟨a†²⟩ + ⟨a²⟩` (strictly non-real imaginary part `-2 ≠ 0` at `α = e^{i π / 4}`);
  - `e003` (PDF p. 10, Eqs. (46), (47), and (50)): Eq. (46) puts intensity variance `ΔK²[a† a]` in
    the numerator of `δx_K`, Eq. (47) writes `|⟨K²[a]⟩|²` instead of `|⟨K[a]⟩|²` (yielding `-6 < 0`
    on constant `K ≡ 2`), and Eq. (50) omits the factor `1/2` (giving `|α|² ≠ (1/2) |α|²` in Eq. (51)).
-/

namespace QatlibQuantumMeasurement.Papers.AdaptHomodyne98

open MeasureTheory

/-! ### Section 1: Null Functions, Wilcox Vanishing & Repaired Optimization (`c001`, Eqs. (6)–(30)) -/

/-- Monomial basis of the positive null-function space `G^+` of Eq. (7) in `quant-ph/9812028v1`:
`F_{n,k}(x, φ) = x^k exp(i (k + 2 + 2 n) φ)`. Choosing `n = 0` yields Type I (Eq. (14)),
choosing `k = 0` yields Type II (Eq. (15)), and general `(n, k)` yields Type III (Eq. (16)). -/
public noncomputable def nullBasisPlus (n k : ℕ) (x φ : ℝ) : ℂ :=
  (x : ℂ) ^ k * Complex.exp (Complex.I * (((k + 2 + 2 * n : ℕ) : ℝ) : ℂ) * (φ : ℂ))

/-- Exact `[0, π]` Fourier average `(1 / π) ∫_0^π e^{i q φ} dφ` of Eq. (11) in `quant-ph/9812028v1`. -/
private lemma fourier_avg_pi (q : ℤ) :
    ((Real.pi : ℂ)⁻¹) * (∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) =
      if q = 0 then 1
      else if Even q then 0
      else (2 * Complex.I) / ((Real.pi : ℂ) * (q : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  by_cases hq : q = 0
  · subst hq
    simp [hpi]
  · simp only [hq, ↓reduceIte]
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hIq : Complex.I * (q : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hqC
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
          (Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) φ := by
      intro φ _
      have hlin : HasDerivAt (fun t : ℝ => (Complex.I * (q : ℂ)) * (t : ℂ)) (Complex.I * (q : ℂ)) φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (q : ℂ))
      have hexp := hlin.cexp
      simpa [mul_div_cancel_right₀ _ hIq] using hexp.div_const (Complex.I * (q : ℂ))
    have hcont : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))) volume 0 Real.pi := by
      exact (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hexp_pi : Complex.exp (Complex.I * (q : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ q := by
      have harg : Complex.I * (q : ℂ) * (Real.pi : ℂ) = (q : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hexp_pi]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    by_cases hev : Even q
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨m, rfl⟩
      have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul]
        norm_num
      rw [hpow]
      simp
    · simp only [hev, ↓reduceIte]
      have hodd : Odd q := Int.not_even_iff_odd.mp hev
      rcases hodd with ⟨m, rfl⟩
      have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
      rw [hpow]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, hqC, hI]
      ring_nf; rw [Complex.I_sq]; ring

/-- Eqs. (7)–(16) of `quant-ph/9812028v1`:
(1) Multiplicative closure of `G^+` and `G^-`: the product of any two `G^+` monomials
    `nullBasisPlus n₁ k₁` and `nullBasisPlus n₂ k₂` equals `nullBasisPlus (n₁ + n₂ + 1) (k₁ + k₂)`,
    and similarly for their complex conjugates in `G^-`;
(2) Exact `[0, π]` Fourier integral identity Eq. (11) for every integer `q : ℤ`;
(3) Exact Wilcox quadrature-moment null-mean theorem Eqs. (10)–(13): for every `n, k : ℕ` and any
    normally ordered moment table `M : ℕ → ℕ → ℂ`, both positive (`+`) and negative (`-`)
    null-function phase averages against the Wilcox decomposition Eq. (10) of `⟨x̂_φ^k⟩` vanish
    identically. -/
public theorem null_function_algebra_and_wilcox_vanishing_eq7_eq16 :
    (∀ n₁ k₁ n₂ k₂ : ℕ, ∀ x φ : ℝ,
      nullBasisPlus n₁ k₁ x φ * nullBasisPlus n₂ k₂ x φ =
        nullBasisPlus (n₁ + n₂ + 1) (k₁ + k₂) x φ ∧
      star (nullBasisPlus n₁ k₁ x φ) * star (nullBasisPlus n₂ k₂ x φ) =
        star (nullBasisPlus (n₁ + n₂ + 1) (k₁ + k₂) x φ)) ∧
    (∀ q : ℤ,
      ((Real.pi : ℂ)⁻¹) * (∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) =
        if q = 0 then 1
        else if Even q then 0
        else (2 * Complex.I) / ((Real.pi : ℂ) * (q : ℂ))) ∧
    (∀ (n k : ℕ) (M : ℕ → ℕ → ℂ),
      let xkMoment (φ : ℝ) : ℂ :=
        ((Nat.factorial k : ℂ) / (2 : ℂ) ^ k) *
          ∑ p ∈ Finset.range (k / 2 + 1), ∑ s ∈ Finset.range (k - 2 * p + 1),
            (M s (k - 2 * p - s) /
              ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial s : ℂ) *
                (Nat.factorial (k - 2 * p - s) : ℂ))) *
            Complex.exp (Complex.I * (((2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (φ : ℂ))
      (((Real.pi : ℂ)⁻¹) *
          (∫ φ in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (((k + 2 + 2 * n : ℕ) : ℝ) : ℂ) * (φ : ℂ)) * xkMoment φ) = 0) ∧
      (((Real.pi : ℂ)⁻¹) *
          (∫ φ in (0 : ℝ)..Real.pi,
            Complex.exp (-Complex.I * (((k + 2 + 2 * n : ℕ) : ℝ) : ℂ) * (φ : ℂ)) * xkMoment φ) = 0)) := by
  refine ⟨?_, fourier_avg_pi, ?_⟩
  · intro n₁ k₁ n₂ k₂ x φ
    have hmul : nullBasisPlus n₁ k₁ x φ * nullBasisPlus n₂ k₂ x φ =
        nullBasisPlus (n₁ + n₂ + 1) (k₁ + k₂) x φ := by
      unfold nullBasisPlus
      rw [mul_mul_mul_comm, ← pow_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    exact ⟨hmul, by rw [← star_mul', hmul]⟩
  · intro n k M
    dsimp only
    have hterm_zero : ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
        ∀ p ∈ Finset.range (k / 2 + 1), ∀ s ∈ Finset.range (k - 2 * p + 1),
          ((Real.pi : ℂ)⁻¹) *
            (∫ φ in (0 : ℝ)..Real.pi,
              Complex.exp (Complex.I * ((sgn * ((k + 2 + 2 * n : ℕ) : ℤ) +
                (2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (φ : ℂ))) = 0 := by
      intro sgn hsgn p hp s hs
      have hp_le : p ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hs_le : s ≤ k - 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h2p : 2 * p ≤ k := by omega
      set q : ℤ := sgn * ((k + 2 + 2 * n : ℕ) : ℤ) + (2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ))
      have hq_ne : q ≠ 0 := by
        rcases hsgn with rfl | rfl <;> dsimp only [q] <;> omega
      have hq_even : Even q := by
        rcases hsgn with rfl | rfl
        · refine ⟨(n : ℤ) + (p : ℤ) + (s : ℤ) + 1, ?_⟩; dsimp only [q]; push_cast; ring
        · refine ⟨(p : ℤ) + (s : ℤ) - (k : ℤ) - (n : ℤ) - 1, ?_⟩; dsimp only [q]; push_cast; ring
      rw [fourier_avg_pi q]
      simp only [hq_ne, hq_even, ↓reduceIte]
    have hboth : ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
        ((Real.pi : ℂ)⁻¹) *
          (∫ φ in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * ((sgn : ℂ) * (((k + 2 + 2 * n : ℕ) : ℝ) : ℂ)) * (φ : ℂ)) *
              (((Nat.factorial k : ℂ) / (2 : ℂ) ^ k) *
                ∑ p ∈ Finset.range (k / 2 + 1), ∑ s ∈ Finset.range (k - 2 * p + 1),
                  (M s (k - 2 * p - s) /
                    ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial s : ℂ) *
                      (Nat.factorial (k - 2 * p - s) : ℂ))) *
                  Complex.exp (Complex.I * (((2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (φ : ℂ)))) = 0 := by
      intro sgn hsgn
      have hrew : (fun φ : ℝ =>
          Complex.exp (Complex.I * ((sgn : ℂ) * (((k + 2 + 2 * n : ℕ) : ℝ) : ℂ)) * (φ : ℂ)) *
            (((Nat.factorial k : ℂ) / (2 : ℂ) ^ k) *
              ∑ p ∈ Finset.range (k / 2 + 1), ∑ s ∈ Finset.range (k - 2 * p + 1),
                (M s (k - 2 * p - s) /
                  ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial s : ℂ) *
                    (Nat.factorial (k - 2 * p - s) : ℂ))) *
                Complex.exp (Complex.I * (((2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (φ : ℂ)))) =
        fun φ : ℝ => ((Nat.factorial k : ℂ) / (2 : ℂ) ^ k) *
          ∑ p ∈ Finset.range (k / 2 + 1), ∑ s ∈ Finset.range (k - 2 * p + 1),
            (M s (k - 2 * p - s) /
              ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial s : ℂ) *
                (Nat.factorial (k - 2 * p - s) : ℂ))) *
            Complex.exp (Complex.I * ((sgn * ((k + 2 + 2 * n : ℕ) : ℤ) +
              (2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (φ : ℂ)) := by
        ext φ
        rw [← mul_assoc, mul_comm (Complex.exp _) ((Nat.factorial k : ℂ) / (2 : ℂ) ^ k), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, mul_comm (Complex.exp _) (M s _ / _), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_finsetSum fun p _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi]
      have hinner : ∀ p ∈ Finset.range (k / 2 + 1),
          (∫ φ in (0 : ℝ)..Real.pi,
            ∑ s ∈ Finset.range (k - 2 * p + 1),
              (M s (k - 2 * p - s) /
                ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial s : ℂ) *
                  (Nat.factorial (k - 2 * p - s) : ℂ))) *
              Complex.exp (Complex.I * ((sgn * ((k + 2 + 2 * n : ℕ) : ℤ) +
                (2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (φ : ℂ))) = 0 := by
        intro p hp
        rw [intervalIntegral.integral_finsetSum fun s _ =>
          Continuous.intervalIntegrable (by fun_prop) 0 Real.pi]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [intervalIntegral.integral_const_mul]
        have hz := hterm_zero sgn hsgn p hp s hs
        have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
        have hint0 : (∫ φ in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * ((sgn * ((k + 2 + 2 * n : ℕ) : ℤ) +
              (2 * (p : ℤ) + 2 * (s : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (φ : ℂ))) = 0 :=
          (mul_eq_zero.mp hz).resolve_left hpi
        rw [hint0, mul_zero]
      rw [Finset.sum_eq_zero hinner, mul_zero, mul_zero]
    constructor
    · simpa using hboth 1 (Or.inl rfl)
    · have h := hboth (-1) (Or.inr rfl)
      convert h using 3
      ext φ
      congr 2
      push_cast; ring

/-- Quadratic variance shift `Q(A, b, μ) = ∑_{k,l} μ_k μ_l* A_{kl} - ∑_k μ_k b_k* - ∑_k μ_k* b_k`
appearing inside Eq. (18) of `quant-ph/9812028v1` (where `ΔK²[Ô] = ΔR²[Ô] + 2 Q(A, b, μ)`). -/
public def varianceShiftQuad {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (b μ : Fin M → ℂ) : ℂ :=
  (∑ k : Fin M, ∑ l : Fin M, μ k * star (μ l) * A k l) -
    (∑ k : Fin M, μ k * star (b k)) - (∑ k : Fin M, star (μ k) * b k)

/-- Eq. (18) and **repaired** Eqs. (19)–(23) of `quant-ph/9812028v1`:
(1) Pointwise real-kernel expansion Eq. (17)–(18): for any real kernel `R` and complex null
    functions `F_k`, the modified kernel `K = R + ∑ (μ_k F_k + μ_k* F_k*)` is real-valued and its
    square expands identically as
    `K² = R² + 2 (∑_{k,l} μ_k μ_l* F_k F_l* + ∑_k μ_k R F_k + ∑_k μ_k* R F_k*) +
      (∑_{k,l} μ_k μ_l F_k F_l + ∑_{k,l} μ_k* μ_l* F_k* F_l*)`
    (whose last two terms have vanishing expectation by multiplicative closure of `G^+` and `G^-`);
(2) **Repaired global minimization** (repaired Eqs. (19)–(20) & Eq. (23)): for ANY Hermitian
    positive-semidefinite matrix `A : Matrix (Fin M) (Fin M) ℂ` (`Aᴴ = A`, `∀ v, 0 ≤ (∑ v_k* A_{kl} v_l).re`)
    and ANY vector `b : Fin M → ℂ`, if `μ₀` solves the **repaired** linear system
    **`Aᵀ *ᵥ μ₀ = b`** (equivalently `A *ᵥ (star μ₀) = star b`), then:
    - for EVERY `μ : Fin M → ℂ`,
      `varianceShiftQuad A b μ = varianceShiftQuad A b μ₀ + ∑_{k,l} (μ k - μ₀ k) * star (μ l - μ₀ l) * A k l`,
      hence `(varianceShiftQuad A b μ₀).re ≤ (varianceShiftQuad A b μ).re` (global minimum!);
    - the optimal variance decrease `Δ² := -2 * varianceShiftQuad A b μ₀` satisfies
      `Δ² = 2 * ∑_{k,l} μ₀ k * A k l * star (μ₀ l) = 2 * ∑_k b k * star (μ₀ k)`, with `0 ≤ Δ².re`
      and `Δ².im = 0`;
    - whenever `A` has an inverse `Ainv` (`A * Ainv = 1`), `star μ₀ = Ainv *ᵥ star b` and
      `Δ² = 2 * ∑_{k,l} b k * Ainv k l * star (b l)` (matching Eq. (23)). -/
public theorem repaired_hermitian_variance_optimization_eq18_eq23 :
    (∀ {M : ℕ} (R : ℝ) (F μ : Fin M → ℂ),
      let K : ℂ := (R : ℂ) + ∑ k : Fin M, (μ k * F k + star (μ k) * star (F k))
      K.im = 0 ∧
      K ^ 2 = ((R : ℂ) ^ 2) +
        2 * ((∑ k : Fin M, ∑ l : Fin M, μ k * star (μ l) * (F k * star (F l))) +
          (∑ k : Fin M, μ k * ((R : ℂ) * F k)) +
          (∑ k : Fin M, star (μ k) * ((R : ℂ) * star (F k)))) +
        ((∑ k : Fin M, ∑ l : Fin M, μ k * μ l * (F k * F l)) +
          (∑ k : Fin M, ∑ l : Fin M, star (μ k) * star (μ l) * (star (F k) * star (F l))))) ∧
    (∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (b μ₀ : Fin M → ℂ),
      (∀ k l, A l k = star (A k l)) →
      (∀ v : Fin M → ℂ, 0 ≤ (∑ k : Fin M, ∑ l : Fin M, star (v k) * A k l * v l).re) →
      (∀ k : Fin M, ∑ l : Fin M, A l k * μ₀ l = b k) →
      (∀ μ : Fin M → ℂ,
        varianceShiftQuad A b μ =
          varianceShiftQuad A b μ₀ +
            ∑ k : Fin M, ∑ l : Fin M, (μ k - μ₀ k) * star (μ l - μ₀ l) * A k l) ∧
      (∀ μ : Fin M → ℂ, (varianceShiftQuad A b μ₀).re ≤ (varianceShiftQuad A b μ).re) ∧
      (-2 * varianceShiftQuad A b μ₀ =
          2 * ∑ k : Fin M, ∑ l : Fin M, μ₀ k * A k l * star (μ₀ l) ∧
        -2 * varianceShiftQuad A b μ₀ = 2 * ∑ k : Fin M, b k * star (μ₀ k) ∧
        0 ≤ (-2 * varianceShiftQuad A b μ₀).re ∧
        (-2 * varianceShiftQuad A b μ₀).im = 0) ∧
      (∀ Ainv : Matrix (Fin M) (Fin M) ℂ, Ainv * A = 1 →
        -2 * varianceShiftQuad A b μ₀ =
          2 * ∑ k : Fin M, ∑ l : Fin M, b k * Ainv k l * star (b l))) := by
  refine ⟨?_, ?_⟩
  · intro M R F μ
    dsimp only
    constructor
    · rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hconj : star (μ k) * star (F k) = star (μ k * F k) := by
        rw [star_mul', mul_comm]
      rw [hconj, Complex.add_im, Complex.star_def, Complex.conj_im]
      ring
    · set S₁ : ℂ := ∑ k : Fin M, μ k * F k
      set S₂ : ℂ := ∑ k : Fin M, star (μ k) * star (F k)
      have hK : (R : ℂ) + ∑ k : Fin M, (μ k * F k + star (μ k) * star (F k)) = (R : ℂ) + S₁ + S₂ := by
        rw [Finset.sum_add_distrib]; ring
      rw [hK]
      have hS1S2 : S₁ * S₂ = ∑ k : Fin M, ∑ l : Fin M, μ k * star (μ l) * (F k * star (F l)) := by
        dsimp only [S₁, S₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have hS1sq : S₁ ^ 2 = ∑ k : Fin M, ∑ l : Fin M, μ k * μ l * (F k * F l) := by
        rw [sq]; dsimp only [S₁]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have hS2sq : S₂ ^ 2 = ∑ k : Fin M, ∑ l : Fin M, star (μ k) * star (μ l) * (star (F k) * star (F l)) := by
        rw [sq]; dsimp only [S₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have hRS1 : (R : ℂ) * S₁ = ∑ k : Fin M, μ k * ((R : ℂ) * F k) := by
        dsimp only [S₁]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hRS2 : (R : ℂ) * S₂ = ∑ k : Fin M, star (μ k) * ((R : ℂ) * star (F k)) := by
        dsimp only [S₂]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [← hS1S2, ← hS1sq, ← hS2sq, ← hRS1, ← hRS2]
      ring
  · intro M A b μ₀ hHerm hPSD hsol
    -- Equivalent conjugate system: `∑_l A k l * star (μ₀ l) = star (b k)`
    have hsol_conj : ∀ k : Fin M, ∑ l : Fin M, A k l * star (μ₀ l) = star (b k) := by
      intro k
      have h := congrArg star (hsol k)
      rw [star_sum] at h
      have hterm : ∀ l : Fin M, star (A l k * μ₀ l) = A k l * star (μ₀ l) := by
        intro l
        rw [star_mul', hHerm k l, star_star, mul_comm]
      simpa [hterm] using h
    -- Completion of squares identity
    have hcomp : ∀ μ : Fin M → ℂ,
        varianceShiftQuad A b μ =
          varianceShiftQuad A b μ₀ +
            ∑ k : Fin M, ∑ l : Fin M, (μ k - μ₀ k) * star (μ l - μ₀ l) * A k l := by
      intro μ
      unfold varianceShiftQuad
      have hcross1 :
          ∑ k : Fin M, ∑ l : Fin M, μ k * star (μ₀ l) * A k l = ∑ k : Fin M, μ k * star (b k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hsol_conj k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hcross2 :
          ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ l) * A k l = ∑ l : Fin M, star (μ l) * b l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hsol l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h00_1 :
          ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l = ∑ k : Fin M, μ₀ k * star (b k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hsol_conj k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have h00_2 :
          ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l = ∑ l : Fin M, star (μ₀ l) * b l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hsol l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hexp :
          ∑ k : Fin M, ∑ l : Fin M, (μ k - μ₀ k) * star (μ l - μ₀ l) * A k l =
            (∑ k : Fin M, ∑ l : Fin M, μ k * star (μ l) * A k l) -
            (∑ k : Fin M, ∑ l : Fin M, μ k * star (μ₀ l) * A k l) -
            (∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ l) * A k l) +
            (∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l) := by
        have hpt : ∀ k l : Fin M,
            (μ k - μ₀ k) * star (μ l - μ₀ l) * A k l =
              μ k * star (μ l) * A k l - μ k * star (μ₀ l) * A k l -
              μ₀ k * star (μ l) * A k l + μ₀ k * star (μ₀ l) * A k l := by
          intro k l; rw [star_sub]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hexp, hcross1, hcross2, ← h00_1, ← h00_2]
      ring
    -- Nonnegativity of quadratic form for arbitrary `w` via `v := star w`
    have hquad_nonneg : ∀ w : Fin M → ℂ,
        0 ≤ (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l).re ∧
        (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l).im = 0 := by
      intro w
      have heq_v : (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l) =
          ∑ k : Fin M, ∑ l : Fin M, star (star (w k)) * A k l * star (w l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_star]; ring
      have hre : 0 ≤ (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l).re := by
        rw [heq_v]; exact hPSD (fun k => star (w k))
      have hreal : star (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l) =
          ∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l := by
        rw [star_sum]
        simp_rw [star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul', star_mul', star_star, hHerm k l, star_star]; ring
      have him : (∑ k : Fin M, ∑ l : Fin M, w k * star (w l) * A k l).im = 0 := by
        have h := congrArg Complex.im hreal
        rw [Complex.star_def, Complex.conj_im] at h
        change (∑ k : Fin M, ∑ l : Fin M, w k * (starRingEnd ℂ) (w l) * A k l).im = 0
        linarith
      exact ⟨hre, him⟩
    have h00_1 :
        ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l = ∑ k : Fin M, μ₀ k * star (b k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hsol_conj k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have h00_2 :
        ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l = ∑ l : Fin M, star (μ₀ l) * b l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hsol l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ0 : -2 * varianceShiftQuad A b μ₀ =
        2 * ∑ k : Fin M, ∑ l : Fin M, μ₀ k * star (μ₀ l) * A k l := by
      unfold varianceShiftQuad
      rw [← h00_1, ← h00_2]; ring
    have hQ0' : -2 * varianceShiftQuad A b μ₀ =
        2 * ∑ k : Fin M, ∑ l : Fin M, μ₀ k * A k l * star (μ₀ l) := by
      rw [hQ0]; congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hQ0_b : -2 * varianceShiftQuad A b μ₀ = 2 * ∑ k : Fin M, b k * star (μ₀ k) := by
      rw [hQ0, h00_2]; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    refine ⟨hcomp, ?_, ⟨hQ0', hQ0_b, ?_, ?_⟩, ?_⟩
    · intro μ
      rw [hcomp μ, Complex.add_re]
      linarith [(hquad_nonneg (fun k => μ k - μ₀ k)).1]
    · rw [hQ0]
      have h := (hquad_nonneg μ₀).1
      simpa [Complex.mul_re] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h
    · rw [hQ0, Complex.mul_im, (hquad_nonneg μ₀).2]
      simp
    · intro Ainv hAinv
      rw [hQ0_b]
      have hstar_sol : ∀ k : Fin M, star (μ₀ k) = ∑ l : Fin M, Ainv k l * star (b l) := by
        intro k
        have h1 : ∑ j : Fin M, Ainv k j * star (b j) =
            ∑ j : Fin M, Ainv k j * (∑ l : Fin M, A j l * star (μ₀ l)) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hsol_conj j]
        rw [h1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmat : ∀ l : Fin M,
            ∑ j : Fin M, Ainv k j * (A j l * star (μ₀ l)) =
              (Ainv * A) k l * star (μ₀ l) := by
          intro l
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hmat, hAinv, Matrix.one_apply]
        simp
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hstar_sol k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring

/-- Eqs. (24) and (30) of `quant-ph/9812028v1`:
(1) Type-II Gram matrix identity Eq. (24): for Type-II null functions `F_k^{II}(φ) = e^{2 i (1+k) φ}`,
    the state-independent phase average `(1/π) ∫_0^π F_k^{II}(φ) (F_l^{II}(φ))* dφ = δ_{kl}`;
(2) Fock-state zero-improvement vanishing Eq. (30): for any phase-invariant even marginal `p(x)`
    (`p(-x) = p(x)`) and any kernel `R(x, φ) = f(x) e^{i m φ}` with parity `f(-x) = (-1)^{|m|} f(x)`
    (covering all diagonal Fock projectors `m = 0`, intensity `a† a`, diagonal moments `a†^s a^s`,
    and quadrature `x̂` with `|m| ≤ 1`), the coupling `b = -(1/π) ∫_0^π dφ ∫ dx p(x) R(x, φ) F*(x, φ)`
    against any Type I/II/III null basis function `F = nullBasisPlus n k` vanishes identically
    whenever `m ≠ (k + 2 + 2 n : ℤ)` (and in particular for all `m ≤ 1` and all `n, k : ℕ`). -/
public theorem type_ii_identity_and_fock_zero_improvement_eq24_eq30 :
    (∀ k l : ℕ,
      ((Real.pi : ℂ)⁻¹) *
        (∫ φ in (0 : ℝ)..Real.pi,
          nullBasisPlus k 0 1 φ * star (nullBasisPlus l 0 1 φ)) =
        if k = l then 1 else 0) ∧
    (∀ (p f : ℝ → ℂ) (m : ℤ) (n k : ℕ),
      (∀ x : ℝ, p (-x) = p x) →
      (∀ x : ℝ, f (-x) = (-1 : ℂ) ^ m.natAbs * f x) →
      m ≠ ((k + 2 + 2 * n : ℕ) : ℤ) →
      -((Real.pi : ℂ)⁻¹) *
        (∫ φ in (0 : ℝ)..Real.pi,
          (∫ x : ℝ, p x * (f x * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
            star (nullBasisPlus n k x φ))) = 0) := by
  refine ⟨?_, ?_⟩
  · intro k l
    have hrew : (fun φ : ℝ => nullBasisPlus k 0 1 φ * star (nullBasisPlus l 0 1 φ)) =
        fun φ : ℝ => Complex.exp (Complex.I * ((2 * ((k : ℤ) - (l : ℤ)) : ℤ) : ℂ) * (φ : ℂ)) := by
      ext φ
      unfold nullBasisPlus
      simp only [pow_zero, one_mul, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hrew, fourier_avg_pi (2 * ((k : ℤ) - (l : ℤ)))]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : (2 * ((k : ℤ) - (l : ℤ))) ≠ 0 := by omega
      have hev : Even (2 * ((k : ℤ) - (l : ℤ))) := ⟨(k : ℤ) - (l : ℤ), by ring⟩
      simp only [hne, hev, hkl, ↓reduceIte]
  · intro p f m n k hp hf hm_ne
    set q : ℤ := m - ((k + 2 + 2 * n : ℕ) : ℤ)
    have hfactor : ∀ φ : ℝ,
        (∫ x : ℝ, p x * (f x * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
            star (nullBasisPlus n k x φ)) =
          Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * (∫ x : ℝ, p x * f x * (x : ℂ) ^ k) := by
      intro φ
      have hpt : (fun x : ℝ => p x * (f x * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
          star (nullBasisPlus n k x φ)) =
        fun x : ℝ => Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * (p x * f x * (x : ℂ) ^ k) := by
        ext x
        unfold nullBasisPlus
        rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        calc
          p x * (f x * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
              ((x : ℂ) ^ k * Complex.exp (-Complex.I * ((((k + 2 + 2 * n : ℕ) : ℝ) : ℂ)) * (φ : ℂ)))
            = (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
                Complex.exp (-Complex.I * ((((k + 2 + 2 * n : ℕ) : ℝ) : ℂ)) * (φ : ℂ))) *
              (p x * f x * (x : ℂ) ^ k) := by ring
          _ = Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * (p x * f x * (x : ℂ) ^ k) := by
              rw [← Complex.exp_add]; congr 2; dsimp only [q]; push_cast; ring
      rw [hpt, integral_const_mul]
    simp_rw [hfactor]
    rw [intervalIntegral.integral_mul_const]
    by_cases hev : Even q
    · have hq_ne : q ≠ 0 := by dsimp only [q]; omega
      have h0 : ((Real.pi : ℂ)⁻¹) * (∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) = 0 := by
        rw [fourier_avg_pi q]
        simp only [hq_ne, hev, ↓reduceIte]
      calc
        -((Real.pi : ℂ)⁻¹) *
            ((∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ))) *
              (∫ x : ℝ, p x * f x * (x : ℂ) ^ k))
          = -((((Real.pi : ℂ)⁻¹) *
                (∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)))) *
              (∫ x : ℝ, p x * f x * (x : ℂ) ^ k)) := by ring
        _ = 0 := by rw [h0, zero_mul, neg_zero]
    · -- `q = m - (k + 2 + 2n)` is odd, so `m.natAbs + k` is odd, making `p(x) f(x) x^k` odd in `x`!
      have hodd_q : Odd q := Int.not_even_iff_odd.mp hev
      have hodd_sum : Odd (m.natAbs + k) := by
        rcases hodd_q with ⟨r, hr⟩
        have hm_par : (m.natAbs : ℤ) % 2 = m % 2 := by
          cases Int.natAbs_eq m with
          | inl h => exact congrArg (· % 2) h.symm
          | inr h => omega
        have hmod : ((m.natAbs + k : ℕ) : ℤ) % 2 = 1 := by
          dsimp only [q] at hr; omega
        exact Nat.odd_iff.mpr (by omega)
      have hx_odd : ∀ x : ℝ, p (-x) * f (-x) * ((-x : ℝ) : ℂ) ^ k = -(p x * f x * (x : ℂ) ^ k) := by
        intro x
        rw [hp x, hf x, Complex.ofReal_neg, neg_pow (x : ℂ) k]
        have hpow : (-1 : ℂ) ^ m.natAbs * (-1 : ℂ) ^ k = -1 := by
          rw [← pow_add]
          exact hodd_sum.neg_one_pow
        calc
          p x * ((-1 : ℂ) ^ m.natAbs * f x) * ((-1 : ℂ) ^ k * (x : ℂ) ^ k)
            = ((-1 : ℂ) ^ m.natAbs * (-1 : ℂ) ^ k) * (p x * f x * (x : ℂ) ^ k) := by ring
          _ = -(p x * f x * (x : ℂ) ^ k) := by rw [hpow]; ring
      have hx_zero : (∫ x : ℝ, p x * f x * (x : ℂ) ^ k) = 0 := by
        have hneg : (∫ x : ℝ, p (-x) * f (-x) * ((-x : ℝ) : ℂ) ^ k) =
            ∫ x : ℝ, p x * f x * (x : ℂ) ^ k := by
          have h := Measure.integral_comp_mul_left (g := fun x : ℝ => p x * f x * (x : ℂ) ^ k) (-1 : ℝ)
          simpa using h
        simp_rw [hx_odd] at hneg
        rw [integral_neg] at hneg
        have h2 : (2 : ℂ) * (∫ x : ℝ, p x * f x * (x : ℂ) ^ k) = 0 := by
          linear_combination -hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hx_zero, mul_zero, mul_zero]

/-! ### Section 2: Observable Optimization — Intensity, Quadrature & Amplitude (`c002`, Eqs. (31)–(54)) -/

/-- Physicists' Hermite polynomial `H_n(y)` used in Richter's formula Eq. (31) of `quant-ph/9812028v1`. -/
public def hermitePhys : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => 2 * y
  | n + 2, y => 2 * y * hermitePhys (n + 1) y - 2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n y

/-- Richter kernel `R[a†^n a^m](x; φ) = e^{i (m - n) φ} H_{n+m}(√2 x) / (√(2^{n+m}) C(n+m, n))`
of Eq. (31) in `quant-ph/9812028v1`. -/
public noncomputable def richterKernel (n m : ℕ) (x φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (φ : ℂ)) *
    ((hermitePhys (n + m) (Real.sqrt 2 * x) /
      (Real.sqrt ((2 : ℝ) ^ (n + m)) * ((Nat.choose (n + m) n : ℕ) : ℝ)) : ℝ) : ℂ)

/-- Coherent-state Type-I Gram matrix entry `A^I_{kl}(α)` from Eq. (25) in `quant-ph/9812028v1`:
`A^I_{kl}(α) = ((k + l)! / 2^{k+l}) ∑_{p=0}^{min(k,l)} (α*)^{l-p} α^{k-p} / (2^p p! (l-p)! (k-p)!)`. -/
public noncomputable def coherentGramTypeI (α : ℂ) (k l : ℕ) : ℂ :=
  ((Nat.factorial (k + l) : ℂ) / (2 : ℂ) ^ (k + l)) *
    ∑ p ∈ Finset.range (min k l + 1),
      (star α) ^ (l - p) * α ^ (k - p) /
        ((2 : ℂ) ^ p * (Nat.factorial p : ℂ) * (Nat.factorial (l - p) : ℂ) *
          (Nat.factorial (k - p) : ℂ))

/-- Eqs. (31)–(40) of `quant-ph/9812028v1` (Adaptive intensity tomography):
(1) Richter formula Eq. (31) reproduces `R[a† a](x, φ) = 2 x² - 1/2` (Eq. (32)),
    `R[a](x, φ) = 2 x e^{i φ}`, and `(R[a] + R[a†]) / 2 = 2 x cos φ`;
(2) On a coherent state `|α⟩`, the first row of the Type-I Gram matrix Eq. (25) is
    `A^I_{0 l}(α) = (α*)^l / 2^l`, so the single-null vector `μ_0 = b_0 = -(α*)² / 2`, `μ_k = 0`
    (`k ≥ 1`) of Eq. (36) solves the **repaired** linear system `(Aᵀ μ)_l = b^I_l = -(α*)^{l+2} / 2^{l+1}`
    to ALL orders `l : ℕ`, with variance reduction `Δ²[a† a] = 2 |b_0|² = (1/2) |α|⁴` (Eq. (37));
(3) Noise-ratio saturation Eqs. (38)–(40): for `|α| > 0`, subtracting `Δ²[a† a] = (1/2) |α|⁴`
    from `ΔR²[a† a] = |α|² + (1/2)(|α|⁴ + 2 |α|² + 1)` yields `ΔK²[a† a] = 2 |α|² + 1/2`,
    `δn_R = √(2 + (1/2)(|α|² + |α|⁻²))`, `δn_K = √(2 + 1 / (2 |α|²))`, and strict improvement
    `√2 < δn_K < δn_R`. -/
public theorem intensity_adaptive_optimization_and_noise_ratio_eq32_eq40 :
    (∀ x φ : ℝ,
      richterKernel 1 1 x φ = (((2 * x ^ 2 - 1 / 2 : ℝ) : ℂ)) ∧
      richterKernel 0 1 x φ = 2 * (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∧
      (richterKernel 0 1 x φ + richterKernel 1 0 x φ) / 2 =
        (((2 * x * Real.cos φ : ℝ) : ℂ))) ∧
    (∀ (α : ℂ) (l : ℕ),
      coherentGramTypeI α 0 l = (star α) ^ l / (2 : ℂ) ^ l ∧
      coherentGramTypeI α 0 l * (-(star α) ^ 2 / 2) = -((star α) ^ (l + 2) / (2 : ℂ) ^ (l + 1)) ∧
      2 * (-(star α) ^ 2 / 2) * star (-(star α) ^ 2 / 2) = (((‖α‖ ^ 4 / 2 : ℝ) : ℂ))) ∧
    (∀ {r : ℝ} (_ : 0 < r),
      let n2 := r ^ 2
      let dR2 := n2 + (n2 ^ 2 + 2 * n2 + 1) / 2
      let delta2 := n2 ^ 2 / 2
      let dK2 := dR2 - delta2
      let δnR := Real.sqrt (dR2 / n2)
      let δnK := Real.sqrt (dK2 / n2)
      dK2 = 2 * n2 + 1 / 2 ∧
      δnR = Real.sqrt (2 + (n2 + n2⁻¹) / 2) ∧
      δnK = Real.sqrt (2 + 1 / (2 * n2)) ∧
      Real.sqrt 2 < δnK ∧
      δnK < δnR) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · intro x φ
    have h11 : richterKernel 1 1 x φ = (((2 * x ^ 2 - 1 / 2 : ℝ) : ℂ)) := by
      simp only [richterKernel, hermitePhys, Nat.cast_one, sub_self, Int.cast_zero, mul_zero,
        zero_mul, Complex.exp_zero, one_mul]
      have hval : (2 * (Real.sqrt 2 * x) * (2 * (Real.sqrt 2 * x)) - 2 * ((0 + 1 : ℕ) : ℝ) * 1) /
          (Real.sqrt ((2 : ℝ) ^ (1 + 1)) * ((Nat.choose (1 + 1) 1 : ℕ) : ℝ)) = 2 * x ^ 2 - 1 / 2 := by
        have hch : (Nat.choose (1 + 1) 1 : ℝ) = 2 := by norm_num [Nat.choose]
        rw [hch, show (1 + 1 : ℕ) = 2 by rfl, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          (2 * (Real.sqrt 2 * x) * (2 * (Real.sqrt 2 * x)) - 2 * ((0 + 1 : ℕ) : ℝ) * 1) / (2 * 2)
            = (4 * Real.sqrt 2 ^ 2 * x ^ 2 - 2) / 4 := by push_cast; ring
          _ = (4 * 2 * x ^ 2 - 2) / 4 := by rw [hsq2]
          _ = 2 * x ^ 2 - 1 / 2 := by ring
      rw [hval]
    have h01 : richterKernel 0 1 x φ = 2 * (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
      simp only [richterKernel, hermitePhys, zero_add, Nat.cast_one, Nat.cast_zero, sub_zero,
        Int.cast_one, mul_one, pow_one, Nat.choose_zero_right]
      have hdiv : 2 * (Real.sqrt 2 * x) / Real.sqrt 2 = 2 * x := by
        field_simp [hrt2]
      rw [hdiv]; push_cast; ring
    have h10 : richterKernel 1 0 x φ = 2 * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
      simp only [richterKernel, hermitePhys, add_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
        Int.cast_neg, Int.cast_one, mul_neg, mul_one, pow_one, Nat.choose_self]
      have hdiv : 2 * (Real.sqrt 2 * x) / Real.sqrt 2 = 2 * x := by
        field_simp [hrt2]
      rw [hdiv]; push_cast; ring
    refine ⟨h11, h01, ?_⟩
    rw [h01, h10]
    have hcos : Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
        2 * (Real.cos φ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := mul_comm _ _
      have h2 : -(φ : ℂ) * Complex.I = -Complex.I * (φ : ℂ) := by ring
      rw [h1, h2]; ring
    calc
      (2 * (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
          2 * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) / 2
        = (x : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = (x : ℂ) * (2 * (Real.cos φ : ℂ)) := by rw [hcos]
      _ = ((2 * x * Real.cos φ : ℝ) : ℂ) := by push_cast; ring
  · intro α l
    have hA0 : coherentGramTypeI α 0 l = (star α) ^ l / (2 : ℂ) ^ l := by
      unfold coherentGramTypeI
      simp only [zero_add, Nat.zero_min, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
      have hfac : (Nat.factorial l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have h2 : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
      field_simp [hfac, h2]
    refine ⟨hA0, ?_, ?_⟩
    · rw [hA0]
      rw [pow_add, pow_add, pow_one]
      have h2l : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
      field_simp [h2l]
    · rw [star_div₀, star_neg, star_pow, star_star, star_ofNat]
      have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        2 * (-(star α) ^ 2 / 2) * (-(α ^ 2) / 2)
          = (star α * α) ^ 2 / 2 := by ring
        _ = (((‖α‖ ^ 2 : ℝ) : ℂ)) ^ 2 / 2 := by rw [hnorm]
        _ = ((‖α‖ ^ 4 / 2 : ℝ) : ℂ) := by push_cast; ring
  · intro r hr
    dsimp only
    have hn2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero (ne_of_gt hr)
    have hn2_ne : r ^ 2 ≠ 0 := ne_of_gt hn2_pos
    have hdK2 : r ^ 2 + ((r ^ 2) ^ 2 + 2 * r ^ 2 + 1) / 2 - (r ^ 2) ^ 2 / 2 = 2 * r ^ 2 + 1 / 2 := by ring
    have hR : (r ^ 2 + ((r ^ 2) ^ 2 + 2 * r ^ 2 + 1) / 2) / r ^ 2 = 2 + (r ^ 2 + (r ^ 2)⁻¹) / 2 := by
      field_simp [hn2_ne]; ring
    have hK : (r ^ 2 + ((r ^ 2) ^ 2 + 2 * r ^ 2 + 1) / 2 - (r ^ 2) ^ 2 / 2) / r ^ 2 =
        2 + 1 / (2 * r ^ 2) := by
      field_simp [hn2_ne]; ring
    refine ⟨hdK2, by rw [hR], by rw [hK], ?_, ?_⟩
    · rw [hK]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos (one_pos : (0 : ℝ) < 1) (mul_pos (by norm_num : (0 : ℝ) < 2) hn2_pos)])
    · rw [hK, hR]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hdiff : (2 + (r ^ 2 + (r ^ 2)⁻¹) / 2) - (2 + 1 / (2 * r ^ 2)) = r ^ 2 / 2 := by
        field_simp [hn2_ne]; ring
      linarith [div_pos hn2_pos (by norm_num : (0 : ℝ) < 2)]

/-- Eqs. (43)–(44) and **repaired** Eqs. (47)–(54) of `quant-ph/9812028v1` (Adaptive quadrature and
complex field-amplitude tomography):
(1) Coherent-state quadrature optimization Eqs. (43)–(44): `μ = (b_0, 0, ...)` with `b_0 = -α* / 2`
    solves the repaired all-orders Type-I system `Aᵀ μ = b` (`b_l = -(α*)^{l+1} / 2^{l+1}`),
    yielding `Δ²[x̂] = 2 |b_0|² = (1/2) |α|²`, `ΔK²[x̂] = ΔR²[x̂] - Δ²[x̂] = 1/2`, and constant
    noise ratio `δx_K = √(ΔK²[x̂] / (1/4)) = √2` (strictly below `δx_R = √(2 + 2 |α|²)` for `α ≠ 0`);
(2) Repaired complex amplitude covariance trace Eq. (47): `Δ_* K²[a] = (1/2)(⟨|K[a]|²⟩ - |⟨K[a]⟩|²)`;
    adding a single pair `μ_0 e^{2 i φ} + ν_0 e^{-2 i φ}` to `R[a] = 2 x e^{i φ}` on a coherent
    state `|α⟩` gives exact phase averages `⟨R[a] e^{-2 i φ}⟩ = α*` (`b_0 = -α*`) and
    `⟨R[a] e^{+2 i φ}⟩ = 0` (`c_0 = 0`), yielding **repaired Eq. (50)–(51)** variance reduction
    `Δ_*²[a] = (1/2) |b_0|² = (1/2) |α|²`, reducing `Δ_* R²[a] = 1/2 + (1/2) |α|²` (Eq. (52))
    to the ideal heterodyne Heisenberg floor `Δ_* K²[a] = 1/2` and `δa_K = 1` (Eq. (54)). -/
public theorem quadrature_and_repaired_amplitude_optimization_eq43_eq54 :
    (∀ (α : ℂ) (l : ℕ),
      coherentGramTypeI α 0 l * (-(star α) / 2) = -((star α) ^ (l + 1) / (2 : ℂ) ^ (l + 1)) ∧
      2 * (-(star α) / 2) * star (-(star α) / 2) = (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) ∧
      ((1 / 4 + ‖α‖ ^ 2 / 2 + 1 / 4 : ℝ) - ‖α‖ ^ 2 / 2 = 1 / 2) ∧
      Real.sqrt ((1 / 2 : ℝ) / (1 / 4 : ℝ)) = Real.sqrt 2 ∧
      (α ≠ 0 → Real.sqrt 2 < Real.sqrt ((1 / 4 + ‖α‖ ^ 2 / 2 + 1 / 4 : ℝ) / (1 / 4 : ℝ)))) ∧
    (∀ α : ℂ,
      let xMean (φ : ℝ) : ℂ :=
        (α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2
      (((Real.pi : ℂ)⁻¹) *
        (∫ φ in (0 : ℝ)..Real.pi,
          (2 * Complex.exp (Complex.I * (φ : ℂ)) * xMean φ) *
            Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))) = star α) ∧
      (((Real.pi : ℂ)⁻¹) *
        (∫ φ in (0 : ℝ)..Real.pi,
          (2 * Complex.exp (Complex.I * (φ : ℂ)) * xMean φ) *
            Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) = 0) ∧
      (∀ μ₀ ν₀ : ℂ,
        let dR2 : ℝ := 1 / 2 + ‖α‖ ^ 2 / 2
        let dK2 : ℝ := dR2 + (1 / 2) * (‖μ₀‖ ^ 2 + ‖ν₀‖ ^ 2 + 2 * (star μ₀ * star α).re)
        dK2 = 1 / 2 + (1 / 2) * (‖μ₀ + star α‖ ^ 2 + ‖ν₀‖ ^ 2) ∧
        (1 / 2 : ℝ) ≤ dK2) ∧
      (let dR2 : ℝ := 1 / 2 + ‖α‖ ^ 2 / 2
        let delta2 : ℝ := ‖-(star α)‖ ^ 2 / 2
        delta2 = ‖α‖ ^ 2 / 2 ∧
        dR2 - delta2 = 1 / 2 ∧
        Real.sqrt ((dR2 - delta2) / (1 / 2 : ℝ)) = 1)) := by
  refine ⟨?_, ?_⟩
  · intro α l
    have hA0 : coherentGramTypeI α 0 l = (star α) ^ l / (2 : ℂ) ^ l :=
      (intensity_adaptive_optimization_and_noise_ratio_eq32_eq40.2.1 α l).1
    refine ⟨?_, ?_, by ring, ?_, ?_⟩
    · rw [hA0, pow_add, pow_add, pow_one, pow_one]
      have h2l : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
      field_simp [h2l]
    · rw [star_div₀, star_neg, star_star, star_ofNat]
      have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        2 * (-(star α) / 2) * (-α / 2) = (star α * α) / 2 := by ring
        _ = ((‖α‖ ^ 2 / 2 : ℝ) : ℂ) := by rw [hnorm]; push_cast; ring
    · norm_num
    · intro hα
      have hpos : 0 < ‖α‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hα)
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · intro α
    dsimp only
    have hbm :
        ((Real.pi : ℂ)⁻¹) *
          (∫ φ in (0 : ℝ)..Real.pi,
            (2 * Complex.exp (Complex.I * (φ : ℂ)) *
                ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
              Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))) = star α := by
      have hrew : (fun φ : ℝ =>
          (2 * Complex.exp (Complex.I * (φ : ℂ)) *
              ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
            Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))) =
        fun φ : ℝ => α * Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (φ : ℂ)) +
            star α * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ)) := by
        ext φ
        have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ)) =
            Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ)) =
            Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc
          (2 * Complex.exp (Complex.I * (φ : ℂ)) *
              ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
              Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))
            = α * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
                Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))) +
              star α * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp (-Complex.I * (2 : ℂ) * (φ : ℂ))) := by ring
          _ = α * Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (φ : ℂ)) +
              star α * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ)) := by rw [h1, h2]
      rw [hrew, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
      have hf1 := fourier_avg_pi (-2)
      have hf0 := fourier_avg_pi 0
      simp only [show (-2 : ℤ) ≠ 0 by omega, ↓reduceIte, show Even (-2 : ℤ) from ⟨-1, by omega⟩] at hf1
      simp only [↓reduceIte] at hf0
      calc
        (Real.pi : ℂ)⁻¹ * (α * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (φ : ℂ))) +
            (Real.pi : ℂ)⁻¹ * (star α * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ)))
          = α * ((Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (φ : ℂ))) +
            star α * ((Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ))) := by
            ring
        _ = star α := by rw [hf1, hf0]; ring
    have hcm :
        ((Real.pi : ℂ)⁻¹) *
          (∫ φ in (0 : ℝ)..Real.pi,
            (2 * Complex.exp (Complex.I * (φ : ℂ)) *
                ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
              Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) = 0 := by
      have hrew : (fun φ : ℝ =>
          (2 * Complex.exp (Complex.I * (φ : ℂ)) *
              ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
            Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) =
        fun φ : ℝ => α * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ)) +
            star α * Complex.exp (Complex.I * ((4 : ℤ) : ℂ) * (φ : ℂ)) := by
        ext φ
        have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)) =
            Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)) =
            Complex.exp (Complex.I * ((4 : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc
          (2 * Complex.exp (Complex.I * (φ : ℂ)) *
              ((α * Complex.exp (-Complex.I * (φ : ℂ)) + star α * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
              Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))
            = α * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
                Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) +
              star α * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ))) := by ring
          _ = α * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ)) +
              star α * Complex.exp (Complex.I * ((4 : ℤ) : ℂ) * (φ : ℂ)) := by rw [h1, h2]
      rw [hrew, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
      have hf2 := fourier_avg_pi 2
      have hf4 := fourier_avg_pi 4
      simp only [show (2 : ℤ) ≠ 0 by omega, ↓reduceIte, show Even (2 : ℤ) from ⟨1, by omega⟩] at hf2
      simp only [show (4 : ℤ) ≠ 0 by omega, ↓reduceIte, show Even (4 : ℤ) from ⟨2, by omega⟩] at hf4
      calc
        (Real.pi : ℂ)⁻¹ * (α * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ))) +
            (Real.pi : ℂ)⁻¹ * (star α * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((4 : ℤ) : ℂ) * (φ : ℂ)))
          = α * ((Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ))) +
            star α * ((Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((4 : ℤ) : ℂ) * (φ : ℂ))) := by
            ring
        _ = 0 := by rw [hf2, hf4]; ring
    refine ⟨hbm, hcm, ?_, ?_⟩
    · intro μ₀ ν₀
      have hsq : ‖μ₀ + star α‖ ^ 2 = ‖μ₀‖ ^ 2 + ‖α‖ ^ 2 + 2 * (star μ₀ * star α).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      constructor
      · linarith [hsq]
      · linarith [sq_nonneg ‖μ₀ + star α‖, sq_nonneg ‖ν₀‖, hsq]
    · have hn : ‖-(star α)‖ ^ 2 = ‖α‖ ^ 2 := by simp
      refine ⟨by rw [hn], by rw [hn]; ring, ?_⟩
      rw [hn]
      norm_num

/-! ### Section 3: Confirmed Source Errata Witnesses (Strictly Separated from Positive Claims) -/

/-- **Confirmed source erratum `e001`** (PDF p. 5, Sec. II, Eqs. (19)–(20) of `quant-ph/9812028v1`):
Eqs. (19)–(20) write the optimization condition for Eq. (18) as `∑_l A_{kl} μ_l = b_k` (`A μ = b`,
with `A_{kl} = ⟨F_k F_l*⟩`, `b_k = -⟨R F_k*⟩`) instead of the true stationarity condition
`∑_l A_{lk} μ_l = b_k` (`Aᵀ μ = b`). Directly refuted on the paper's OWN Eq. (36) optimal
intensity solution `μ = (1/2, 0)` for the coherent state `|α = i⟩` with the `2 × 2` Type-I Gram
matrix `A = [[1, -i/2], [i/2, 3/4]]` and vector `b = (1/2, -i/4)`:
- `A` is Hermitian (`Aᴴ = A`) and strictly positive definite;
- `μ = (1/2, 0)` satisfies the repaired system `Aᵀ *ᵥ μ = b`;
- printed Eq. (20) FAILS: `(A *ᵥ μ) 1 = +i/4 ≠ -i/4 = b 1`, so `A *ᵥ μ ≠ b`;
- moreover, the unique solution `μ_bad = (1, -i)` of printed Eq. (20) (`A *ᵥ μ_bad = b`) yields
  a strictly LARGER (worse) Eq. (18) variance than `μ` (`Q(μ_bad).re = +5/4 > -1/4 = Q(μ).re`,
  actually INCREASING the variance above the unoptimized Richter kernel!). -/
public theorem erratum_e001_p5_eq19_eq20_transpose_error :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => coherentGramTypeI Complex.I i.val j.val
    let b : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), -Complex.I / 4]
    let μOpt : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    let μPrinted : Fin 2 → ℂ := ![1, -Complex.I]
    (∀ k l : Fin 2, A l k = star (A k l)) ∧
    (∀ k : Fin 2, ∑ l : Fin 2, A l k * μOpt l = b k) ∧
    (∑ l : Fin 2, A 1 l * μOpt l = Complex.I / 4 ∧ ∑ l : Fin 2, A 1 l * μOpt l ≠ b 1) ∧
    (∀ k : Fin 2, ∑ l : Fin 2, A k l * μPrinted l = b k) ∧
    ((varianceShiftQuad A b μOpt).re = -1 / 4 ∧
      (varianceShiftQuad A b μPrinted).re = 5 / 4 ∧
      (varianceShiftQuad A b μOpt).re < (varianceShiftQuad A b μPrinted).re) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => coherentGramTypeI Complex.I i.val j.val
  have hA00 : A 0 0 = 1 := by
    simp [A, coherentGramTypeI]
  have hA01 : A 0 1 = -Complex.I / 2 := by
    simp [A, coherentGramTypeI]; ring
  have hA10 : A 1 0 = Complex.I / 2 := by
    simp [A, coherentGramTypeI]; ring
  have hA11 : A 1 1 = 3 / 4 := by
    simp [A, coherentGramTypeI, Finset.sum_range_succ]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [hA00, hA01, hA10, hA11]
  · intro k
    fin_cases k
    · simp [Fin.sum_univ_two, hA00, hA10]
    · simp [Fin.sum_univ_two, hA01, hA11]; ring
  · have hv : ∑ l : Fin 2, A 1 l * (![((1 / 2 : ℝ) : ℂ), 0] l) = Complex.I / 4 := by
      simp [Fin.sum_univ_two, hA10, hA11]; ring
    refine ⟨hv, ?_⟩
    rw [hv]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  · intro k
    fin_cases k
    · simp [Fin.sum_univ_two, hA00, hA01]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [Fin.sum_univ_two, hA10, hA11]
      ring
  · have hQopt : varianceShiftQuad A ![((1 / 2 : ℝ) : ℂ), -Complex.I / 4] ![((1 / 2 : ℝ) : ℂ), 0] = -1 / 4 := by
      unfold varianceShiftQuad
      simp [Fin.sum_univ_two, hA00, hA10, map_ofNat]
      ring
    have hQpr : varianceShiftQuad A ![((1 / 2 : ℝ) : ℂ), -Complex.I / 4] ![1, -Complex.I] = 5 / 4 := by
      unfold varianceShiftQuad
      simp [Fin.sum_univ_two, hA00, hA01, hA10, hA11, map_ofNat]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hQopt, hQpr]
    norm_num

/-- **Confirmed source erratum `e002`** (PDF p. 9, Sec. IV, Eqs. (41)–(42) & Eq. (45) of
`quant-ph/9812028v1`):
(1) Eq. (41) prints `e^{+2 i φ} R[a†^n a^n](x) = (n/(n+1)) R[a†^{n+1} a^{n-1}](x)` with the WRONG
    phase sign relative to Eq. (31) (`R[a†^{n+1} a^{n-1}]` has phase `e^{-2 i φ}`): at `n = 1,
    x = 1, φ = π / 4`, the LHS equals `+(3/2) i` while the RHS equals `-(3/2) i ≠ +(3/2) i`;
(2) Eq. (45) prints `|⟨a⟩|² (⟨a†²⟩ + ⟨a†²⟩ + 1/2 + ⟨a† a⟩) + |⟨a²⟩|²` (repeating `⟨a†²⟩ + ⟨a†²⟩`
    instead of `⟨a†²⟩ + ⟨a²⟩`), which is strictly non-real at coherent amplitude `α = e^{i π / 4}`
    (imaginary part `-2 ≠ 0`), contradicting `Δ²[x̂] ∈ ℝ_{≥ 0}`. -/
public theorem erratum_e002_p9_eq41_eq42_phase_sign_and_eq45_nonreal :
    (Complex.exp (Complex.I * (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) * richterKernel 1 1 1 (Real.pi / 4) =
        (3 / 2 : ℂ) * Complex.I ∧
      ((1 : ℂ) / 2) * richterKernel 2 0 1 (Real.pi / 4) = -(3 / 2 : ℂ) * Complex.I ∧
      Complex.exp (Complex.I * (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) * richterKernel 1 1 1 (Real.pi / 4) ≠
        ((1 : ℂ) / 2) * richterKernel 2 0 1 (Real.pi / 4)) ∧
    (let α : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
      let printedEq45 : ℂ :=
        ((‖α‖ ^ 2 : ℝ) : ℂ) * ((star α) ^ 2 + (star α) ^ 2 + 1 / 2 + ((‖α‖ ^ 2 : ℝ) : ℂ)) +
          ((‖α ^ 2‖ ^ 2 : ℝ) : ℂ)
      printedEq45.im = -2 ∧ printedEq45.im ≠ 0) := by
  have hpi2_pos : Complex.exp (Complex.I * (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    have harg : Complex.I * (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp
  have hpi2_neg : Complex.exp (Complex.I * (((0 : ℤ) - (2 : ℤ) : ℤ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    have harg : Complex.I * (((0 : ℤ) - (2 : ℤ) : ℤ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, neg_mul, Complex.exp_neg, Complex.exp_mul_I]
    simp
  refine ⟨?_, ?_⟩
  · have h11 : richterKernel 1 1 1 (Real.pi / 4) = (3 / 2 : ℂ) := by
      have h := (intensity_adaptive_optimization_and_noise_ratio_eq32_eq40.1 1 (Real.pi / 4)).1
      rw [h]; norm_num
    have h20 : richterKernel 2 0 1 (Real.pi / 4) = -(3 : ℂ) * Complex.I := by
      simp only [richterKernel, hermitePhys, add_zero, Nat.cast_zero, Nat.cast_ofNat,
        Nat.choose_self, Nat.cast_one, mul_one]
      rw [hpi2_neg]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hval : (2 * Real.sqrt 2 * (2 * Real.sqrt 2) - 2 * ((0 + 1 : ℕ) : ℝ)) / Real.sqrt (2 ^ 2) = 3 := by
        rw [Real.sqrt_sq (by norm_num)]
        calc
          (2 * Real.sqrt 2 * (2 * Real.sqrt 2) - 2 * ((0 + 1 : ℕ) : ℝ)) / 2
            = (4 * Real.sqrt 2 ^ 2 - 2) / 2 := by push_cast; ring
          _ = (4 * 2 - 2) / 2 := by rw [hsq2]
          _ = 3 := by norm_num
      rw [hval]; push_cast; ring
    refine ⟨by rw [hpi2_pos, h11]; ring, by rw [h20]; ring, ?_⟩
    rw [hpi2_pos, h11, h20]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  · dsimp only
    set α : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    have hnorm : ‖α‖ = 1 := by
      dsimp only [α]
      have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hstar_sq : (star α) ^ 2 = -Complex.I := by
      dsimp only [α]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have harg : (2 : ℕ) * (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_mul_I]
      simp
    rw [hnorm, hstar_sq]
    simp only [one_pow, Complex.ofReal_one, one_mul, norm_pow, Complex.add_im,
      Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im]
    norm_num

/-- **Confirmed source erratum `e003`** (PDF p. 10, Sec. IV, Eqs. (46), (47), and (50) of
`quant-ph/9812028v1`):
(1) Eq. (46) prints `δx_K = √(ΔK²[a† a] / ⟨Δx̂²⟩)` with intensity variance `ΔK²[a† a]` instead of
    quadrature variance `ΔK²[x̂]`: at `|α| = 1`, printed Eq. (46) evaluates to `√10 ≠ √2 = δx_K`;
(2) Eq. (47) defines `Δ_* K²[a] = (1/2) (⟨|K[a]|²⟩ - |⟨K²[a]⟩|²)` with `K²[a]` inside `|⟨·⟩|²`
    instead of `K[a]`: for the deterministic constant kernel `K[a] ≡ 2`, printed Eq. (47) gives
    `(1/2)(4 - 16) = -6 < 0`, violating nonnegativity of variance;
(3) Eq. (50) omits the factor `1/2` from Eq. (47), yielding `Δ_*²[a] = |α|²` for a coherent state
    (`A_{00} = 1, b_0 = -α*, c_0 = 0`), contradicting the paper's own Eq. (51) `(1/2) |α|²` by a
    factor of `2` for every `α ≠ 0`. -/
public theorem erratum_e003_p10_eq46_eq47_eq50_amplitude_errors :
    (Real.sqrt ((2 * (1 : ℝ) ^ 2 + 1 / 2) / (1 / 4 : ℝ)) = Real.sqrt 10 ∧
      Real.sqrt ((2 * (1 : ℝ) ^ 2 + 1 / 2) / (1 / 4 : ℝ)) ≠ Real.sqrt 2) ∧
    (((1 / 2 : ℝ) * (‖(2 : ℂ)‖ ^ 2 - ‖(2 : ℂ) ^ 2‖ ^ 2) = -6) ∧
      ((1 / 2 : ℝ) * (‖(2 : ℂ)‖ ^ 2 - ‖(2 : ℂ) ^ 2‖ ^ 2) < 0)) ∧
    (∀ {α : ℂ}, α ≠ 0 →
      ‖-(star α)‖ ^ 2 = 2 * (‖α‖ ^ 2 / 2) ∧ ‖-(star α)‖ ^ 2 ≠ ‖α‖ ^ 2 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h10 : (2 * (1 : ℝ) ^ 2 + 1 / 2) / (1 / 4 : ℝ) = 10 := by norm_num
    rw [h10]
    refine ⟨rfl, ?_⟩
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · norm_num
  · intro α hα
    have hn : ‖-(star α)‖ ^ 2 = ‖α‖ ^ 2 := by simp
    rw [hn]
    have hpos : 0 < ‖α‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hα)
    exact ⟨by ring, by linarith⟩

end QatlibQuantumMeasurement.Papers.AdaptHomodyne98
