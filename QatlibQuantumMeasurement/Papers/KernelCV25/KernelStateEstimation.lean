module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonparametric Learning of Non-Gaussian Continuous-Variable Quantum States

Formalization of Markovich, Liu, and Tura,
*Nonparametric Learning Non-Gaussian Quantum States of Continuous Variable Systems*,
arXiv:2508.06431v1 (2025).

## Main results formalized

- **Symplectic tomogram, characteristic function, Parseval purity, Wigner inversion,
  and quantum affinity bounds (c001)**:
  - Exact normalization of the harmonic-oscillator ground-state tomogram `W₀(x | μ, ν)`
    (Eq. (26)) and its characteristic function `φ₀(t; μ, ν) = exp(-t² (μ² + ν²) / 4)`.
  - Exact 2D noncommutative Parseval purity integral
    `(1/(2π)) ∬ |φ₀(1; μ, ν)|² dμ dν = 1` (Eq. (31)) and coordinate density kernel
    inversion `(1/(2π)) ∫ φ₀(1; μ, y - y') exp(-i μ (y + y') / 2) dμ` (Eq. (36)).
  - Repaired Wigner–CF Radon inversion prefactor `1 / (4 π²)` (repairing Eqs. (46)–(48))
    producing a unit-normalized vacuum Wigner function `W₀(q, p) = (1/π) exp(-(q² + p²))`.
  - Holevo quantum affinity trace-distance bounds Eq. (34) for qubit density matrices:
    `1 - Tr(√ρ₁ √ρ₂) ≤ D(ρ₁, ρ₂) ≤ √(1 - (Tr(√ρ₁ √ρ₂))²)`.
- **KDE MISE/L₁ asymptotics and repaired Gaussian KCFE MSE optimization (c002)**:
  - Repaired AMISE optimal bandwidth `h_opt = (σ_K² / (n μ_K² I))^{1/5}` (repairing
    Eq. (57) without spurious factor `4`) achieving `O(n^{-4/5})`, and repaired `p`-th
    order `L₁` bandwidth `h = O(n^{-1/(2p+1)})` (repairing p. 14 prose below Eq. (59)).
  - Exact KCFE bias–variance–MSE decomposition `MSE(g) = (g - 1)² a + (g² / n)(1 - a)`
    (Eqs. (69)–(73)) and exact repaired Gaussian KCFE minimizer
    `g* = n a / (n a + 1 - a)` yielding `h* = (2 / (|t| √(μ² + ν²))) √(ln(1 + (1-a)/(n a)))`
    and strictly positive minimum MSE `a (1 - a) / (n a + 1 - a) ≤ (1 - a)/n` (repairing
    Eqs. (74)–(77) for all `n ≥ 1, a ∈ (0, 1)`).
- **Noise deconvolution via characteristic functions (c003)**:
  - Multiplicative CF law `φ_Z(t) = φ_X(κ t) φ_Y((1 - κ) t)` (Eq. (80)), exact inversion
    `φ_X(t) = φ_Z(t/κ) / φ_Y((1 - κ)t/κ)` under nonvanishing `φ_Y` (Eq. (81)), and exact
    deconvolved KCFE MSE scaling `MSE(φ̂_X) = |φ_Y((1-κ)t/κ)|^{-2} MSE(φ̂_Z)` (Eq. (82)).
- **KQSE error decomposition, truncation/discretization/estimation bounds, and rates (c004)**:
  - Repaired exponential-tail truncation bound `ε_trunc ≤ (C / (π τ)) exp(-τ μ_max)` under
    `|φ(μ)| ≤ C exp(-τ |μ|)` (repairing Eqs. (102)–(103)).
  - Cauchy–Schwarz KCFE estimation variance bound `ε_K² ≤ μ_max² / (π² n)` (Eqs. (114)–(115)),
    three-term decomposition `|a + b + c|² ≤ 3 (a² + b² + c²)` (Eq. (116)), exact sample
    budget inversion `T_μ = n (log n)² ⟹ (log n)² / n = (log n)⁴ / T_μ` (Eqs. (121)–(122)),
    and Chebyshev purity/trace-distance concentration (Eq. (142)).
- **Confirmed errata (s001–s004)**:
  - `e001` (p. 12 Eqs. (46)–(48) & p. 10 unnumbered formula above Eq. (34)): Mutually
    inconsistent Wigner–CF prefactors `1/(2π)`, `1/(4π²)`, `1/π²` (only `1/(4π²)` integrates
    to `1` on vacuum), plus `Tr(√ρ₁ √ρ₂) ≠ Tr((ρ₁ ρ₂)^{1/2})` on non-commuting pure states.
  - `e002` (p. 13 Eq. (57) & p. 14 prose below Eq. (59)): Spurious factor of `4` in Eq. (57)
    MISE-optimal bandwidth, and wrong `L₁` bandwidth exponent `n^{-1/(p+1)}` vs `n^{-1/(2p+1)}`.
  - `e003` (p. 16 Eqs. (74)–(77)): Dropped factor `2` in variance exponent of Eq. (74),
    missing `√(μ² + ν²)` in Eq. (75), and negative minimum MSE `-9/8 < 0` in Eq. (77) at
    `a = 1/10, n = 1`.
  - `e004` (p. 19 Eqs. (102)–(103), p. 20 Eqs. (107)–(108), p. 21 prose above Eq. (121)):
    Missing `2/τ` factor in Eq. (103) (refuted by `exp(-|μ|/2)` at `τ = 1/2`), false
    "universal ceiling" `1/(2π)` in Eq. (108) refuted on the HO vacuum state `|0⟩` at
    `y = y' = 0, μ_max = 1/2`, and false `n ≈ T_μ / 4` inversion on p. 21 (`n / T_μ = 1/(log n)² → 0`).
-/

namespace QatlibQuantumMeasurement.Papers.KernelCV25.KernelStateEstimation

open scoped Matrix BigOperators
open MeasureTheory

/-! ## Section 1: Symplectic Tomogram, CF, Parseval Purity, Wigner Inversion, and Affinity (c001) -/

/-- Harmonic-oscillator ground-state symplectic tomogram (Eq. (26) of 2508.06431v1):
`W₀(x | μ, ν) = (π (μ² + ν²))^{-1/2} exp(-x² / (μ² + ν²))`. -/
public noncomputable def vacuumTomogram (μ ν x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2)))⁻¹ * Real.exp (-(x ^ 2 / (μ ^ 2 + ν ^ 2)))

/-- Harmonic-oscillator ground-state characteristic function (Eq. (26) / Eq. (67)):
`φ₀(t; μ, ν) = exp(-t² (μ² + ν²) / 4)`. -/
public noncomputable def vacuumCF (t μ ν : ℝ) : ℝ :=
  Real.exp (-(t ^ 2 * (μ ^ 2 + ν ^ 2) / 4))

/-- Ground-state density matrix kernel in position representation:
`ρ₀(y, y') = π^{-1/2} exp(-(y² + y'²) / 2)`. -/
public noncomputable def vacuumDensityKernel (y y' : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-((y ^ 2 + y' ^ 2) / 2))

/-- Ground-state normalized Wigner function `W₀(q, p) = (1/π) exp(-(q² + p²))`. -/
public noncomputable def vacuumWigner (q p : ℝ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-(q ^ 2 + p ^ 2))

/-- Helper: 1D real Gaussian integral `∫ x : ℝ, exp(-(x² / s)) = √(π s)` for `s > 0`. -/
private lemma integral_exp_neg_sq_div {s : ℝ} (_hs : 0 < s) :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / s)) = Real.sqrt (Real.pi * s) := by
  have h1 : ∀ x : ℝ, Real.exp (-(x ^ 2 / s)) = Real.exp (-s⁻¹ * x ^ 2) := fun x => by
    congr 1; ring
  simp_rw [h1]
  rw [integral_gaussian s⁻¹, div_inv_eq_mul]

/-- Helper: 1D real Gaussian cosine Fourier integral
`∫ x : ℝ, exp(-b x²) * cos(k x) = √(π / b) * exp(-k² / (4 b))` for `b > 0`. -/
private lemma integral_gaussian_cos_clean {b : ℝ} (hb : 0 < b) (k : ℝ) :
    ∫ x : ℝ, Real.exp (-(b * x ^ 2)) * Real.cos (k * x) =
      Real.sqrt (Real.pi / b) * Real.exp (-(k ^ 2 / (4 * b))) := by
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have h1 := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (t := (k : ℂ))
  have hre := congr_arg Complex.re h1
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hb).mono ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hre1 : (Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
        rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      have hre2 : (-(b : ℂ) * (x : ℂ) ^ 2).re = -b * x ^ 2 := by
        rw [show -(b : ℂ) * (x : ℂ) ^ 2 = ((-b * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre1, hre2, Real.exp_zero, one_mul]
  have hre_int := (integral_re hint).symm
  change (∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
    ∫ x : ℝ, (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re at hre_int
  rw [hre_int] at hre
  have hcast : ∀ x : ℝ,
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
      Real.exp (-(b * x ^ 2)) * Real.cos (k * x) := fun x => by
    rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(b : ℂ) * (x : ℂ) ^ 2 = ((-(b * x ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  simp_rw [hcast] at hre
  rw [hre]
  have hpb : 0 ≤ Real.pi / b := div_nonneg Real.pi_pos.le hb.le
  have hterm : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpb, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(k : ℂ) ^ 2 / (4 * (b : ℂ))) =
      (Real.exp (-(k ^ 2 / (4 * b))) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hterm, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Helper: 2D separable Gaussian integral `∫ p : ℝ × ℝ, exp(-a p.1²) * exp(-b p.2²)`. -/
private lemma integral_prod_gaussian {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ∫ p : ℝ × ℝ, Real.exp (-(a * p.1 ^ 2)) * Real.exp (-(b * p.2 ^ 2)) =
      Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b) := by
  have hrew : ∀ p : ℝ × ℝ,
      Real.exp (-(a * p.1 ^ 2)) * Real.exp (-(b * p.2 ^ 2)) =
      Real.exp (-a * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) := fun p => by
    congr 2 <;> ring
  simp_rw [hrew]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
      (g := fun y : ℝ => Real.exp (-b * y ^ 2)),
    integral_gaussian a, integral_gaussian b]

/-- Purely algebraic core of the qubit Holevo affinity bounds (Eq. (34)) in square-root
eigenvalue coordinates `p1, q1, p2, q2`. -/
private lemma qubit_holevo_affinity_alg {p1 q1 p2 q2 r₁ r₂ c : ℝ}
    (hp1 : 0 ≤ p1) (hq1 : 0 ≤ q1) (hp2 : 0 ≤ p2) (hq2 : 0 ≤ q2)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hp1sq : p1 ^ 2 = (1 + r₁) / 2) (hq1sq : q1 ^ 2 = (1 - r₁) / 2)
    (hp2sq : p2 ^ 2 = (1 + r₂) / 2) (hq2sq : q2 ^ 2 = (1 - r₂) / 2)
    (hq1le : q1 ≤ p1) (hq2le : q2 ≤ p2) (hq2lep1 : q2 ≤ p1) (hq1lep2 : q1 ≤ p2) :
    let a₁ := (p1 + q1) / 2
    let b₁ := (p1 - q1) / 2
    let a₂ := (p2 + q2) / 2
    let b₂ := (p2 - q2) / 2
    let Q := 2 * (a₁ * a₂ + b₁ * b₂ * c)
    let D2 := (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 4
    0 ≤ 1 - Q ∧ (1 - Q) ^ 2 ≤ D2 ∧ D2 ≤ 1 - Q ^ 2 := by
  intro a₁ b₁ a₂ b₂ Q D2
  have hsum1 : p1 ^ 2 + q1 ^ 2 = 1 := by linarith
  have hdiff1 : p1 ^ 2 - q1 ^ 2 = r₁ := by linarith
  have hsum2 : p2 ^ 2 + q2 ^ 2 = 1 := by linarith
  have hdiff2 : p2 ^ 2 - q2 ^ 2 = r₂ := by linarith
  have hsq1 : a₁ ^ 2 + b₁ ^ 2 = 1 / 2 := by dsimp [a₁, b₁]; linarith [hsum1]
  have hsq2 : a₂ ^ 2 + b₂ ^ 2 = 1 / 2 := by dsimp [a₂, b₂]; linarith [hsum2]
  have ha1b1 : 4 * a₁ * b₁ = r₁ := by dsimp [a₁, b₁]; linarith [hdiff1]
  have ha2b2 : 4 * a₂ * b₂ = r₂ := by dsimp [a₂, b₂]; linarith [hdiff2]
  have hb1 : 0 ≤ b₁ := by dsimp [b₁]; linarith
  have hb2 : 0 ≤ b₂ := by dsimp [b₂]; linarith
  have h1mc : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h1subQ_nn : 0 ≤ 1 - Q := by
    have hid : 1 - Q = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + 2 * b₁ * b₂ * (1 - c) := by
      dsimp [Q]; linarith [hsq1, hsq2]
    rw [hid]
    have h1 : 0 ≤ 2 * b₁ * b₂ * (1 - c) := mul_nonneg (mul_nonneg (by linarith) hb2) (by linarith)
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]
  have hupper : D2 ≤ 1 - Q ^ 2 := by
    have hone : (1 : ℝ) = 4 * (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      rw [hsq1, hsq2]; norm_num
    have hbdiff : b₂ ^ 2 - b₁ ^ 2 = a₁ ^ 2 - a₂ ^ 2 := by linarith [hsq1, hsq2]
    have hid : 1 - Q ^ 2 - D2 = 4 * (a₁ ^ 2 - a₂ ^ 2) ^ 2 + 4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := by
      dsimp [Q, D2]
      rw [← ha1b1, ← ha2b2]
      calc 1 - (2 * (a₁ * a₂ + b₁ * b₂ * c)) ^ 2 -
            ((4 * a₁ * b₁) ^ 2 + (4 * a₂ * b₂) ^ 2 - 2 * (4 * a₁ * b₁) * (4 * a₂ * b₂) * c) / 4
          = 4 * (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) - (2 * (a₁ * a₂ + b₁ * b₂ * c)) ^ 2 -
            ((4 * a₁ * b₁) ^ 2 + (4 * a₂ * b₂) ^ 2 - 2 * (4 * a₁ * b₁) * (4 * a₂ * b₂) * c) / 4 := by
              rw [← hone]
        _ = 4 * (a₁ ^ 2 - a₂ ^ 2) * (b₂ ^ 2 - b₁ ^ 2) + 4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := by ring
        _ = 4 * (a₁ ^ 2 - a₂ ^ 2) ^ 2 + 4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := by rw [hbdiff]; ring
    have ht1 : 0 ≤ 4 * (a₁ ^ 2 - a₂ ^ 2) ^ 2 := by positivity
    have ht2 : 0 ≤ 4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := mul_nonneg (by positivity) h1mc
    linarith
  have hlower_sq : (1 - Q) ^ 2 ≤ D2 := by
    have hfm1 : (1 - 2 * (a₁ * a₂ - b₁ * b₂)) ^ 2 ≤ (r₁ + r₂) ^ 2 / 4 := by
      have hQ : 2 * (a₁ * a₂ - b₁ * b₂) = p1 * q2 + q1 * p2 := by dsimp [a₁, b₁, a₂, b₂]; ring
      have hR : (r₁ + r₂) / 2 = p1 ^ 2 + p2 ^ 2 - 1 := by linarith
      have hdiff : (r₁ + r₂) / 2 - (1 - 2 * (a₁ * a₂ - b₁ * b₂)) =
          q2 * (p1 - q2) + q1 * (p2 - q1) := by
        rw [hQ, hR]; linarith [hsum1, hsum2]
      have hnn1 : 0 ≤ 1 - 2 * (a₁ * a₂ - b₁ * b₂) := by
        rw [hQ]
        have h1 : 0 ≤ (p1 - q2) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (q1 - p2) ^ 2 := sq_nonneg _
        linarith [hsum1, hsum2]
      have hle : 1 - 2 * (a₁ * a₂ - b₁ * b₂) ≤ (r₁ + r₂) / 2 := by
        have hpos1 : 0 ≤ q2 * (p1 - q2) := mul_nonneg hq2 (by linarith)
        have hpos2 : 0 ≤ q1 * (p2 - q1) := mul_nonneg hq1 (by linarith)
        linarith
      have hsq_le : (1 - 2 * (a₁ * a₂ - b₁ * b₂)) ^ 2 ≤ ((r₁ + r₂) / 2) ^ 2 :=
        pow_le_pow_left₀ hnn1 hle 2
      linarith [show ((r₁ + r₂) / 2) ^ 2 = (r₁ + r₂) ^ 2 / 4 by ring]
    have hfp1 : (1 - 2 * (a₁ * a₂ + b₁ * b₂)) ^ 2 ≤ (r₁ - r₂) ^ 2 / 4 := by
      have hQ : 2 * (a₁ * a₂ + b₁ * b₂) = p1 * p2 + q1 * q2 := by dsimp [a₁, b₁, a₂, b₂]; ring
      have hR : (r₁ - r₂) / 2 = p1 ^ 2 - p2 ^ 2 := by linarith
      have hnn1 : 0 ≤ 1 - 2 * (a₁ * a₂ + b₁ * b₂) := by
        rw [hQ]
        have h1 : 0 ≤ (p1 - p2) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (q1 - q2) ^ 2 := sq_nonneg _
        linarith [hsum1, hsum2]
      by_cases hp : p2 ≤ p1
      · have hqsq : q1 ^ 2 ≤ q2 ^ 2 := by
          have : p2 ^ 2 ≤ p1 ^ 2 := pow_le_pow_left₀ hp2 hp 2
          linarith
        have hq : q1 ≤ q2 := by
          by_contra hlt
          push Not at hlt
          have : q2 ^ 2 < q1 ^ 2 := sq_lt_sq' (by linarith) hlt
          linarith
        have hle : 1 - 2 * (a₁ * a₂ + b₁ * b₂) ≤ (r₁ - r₂) / 2 := by
          rw [hQ, hR]
          have : p1 ^ 2 - p2 ^ 2 - (1 - (p1 * p2 + q1 * q2)) =
              p2 * (p1 - p2) + q1 * (q2 - q1) := by linarith [hsum1, hsum2]
          have hpos1 : 0 ≤ p2 * (p1 - p2) := mul_nonneg hp2 (by linarith)
          have hpos2 : 0 ≤ q1 * (q2 - q1) := mul_nonneg hq1 (by linarith)
          linarith
        have hsq_le : (1 - 2 * (a₁ * a₂ + b₁ * b₂)) ^ 2 ≤ ((r₁ - r₂) / 2) ^ 2 :=
          pow_le_pow_left₀ hnn1 hle 2
        linarith [show ((r₁ - r₂) / 2) ^ 2 = (r₁ - r₂) ^ 2 / 4 by ring]
      · push Not at hp
        have hqsq : q2 ^ 2 ≤ q1 ^ 2 := by
          have : p1 ^ 2 ≤ p2 ^ 2 := pow_le_pow_left₀ hp1 hp.le 2
          linarith
        have hq : q2 ≤ q1 := by
          by_contra hlt
          push Not at hlt
          have : q1 ^ 2 < q2 ^ 2 := sq_lt_sq' (by linarith) hlt
          linarith
        have hle : 1 - 2 * (a₁ * a₂ + b₁ * b₂) ≤ -((r₁ - r₂) / 2) := by
          rw [hQ, hR]
          have : -(p1 ^ 2 - p2 ^ 2) - (1 - (p1 * p2 + q1 * q2)) =
              p1 * (p2 - p1) + q2 * (q1 - q2) := by linarith [hsum1, hsum2]
          have hpos1 : 0 ≤ p1 * (p2 - p1) := mul_nonneg hp1 (by linarith)
          have hpos2 : 0 ≤ q2 * (q1 - q2) := mul_nonneg hq2 (by linarith)
          linarith
        have hsq_le : (1 - 2 * (a₁ * a₂ + b₁ * b₂)) ^ 2 ≤ (-((r₁ - r₂) / 2)) ^ 2 :=
          pow_le_pow_left₀ hnn1 hle 2
        linarith [show (-((r₁ - r₂) / 2)) ^ 2 = (r₁ - r₂) ^ 2 / 4 by ring]
    have hconc : D2 - (1 - Q) ^ 2 =
        ((1 + c) / 2) * ((r₁ - r₂) ^ 2 / 4 - (1 - 2 * (a₁ * a₂ + b₁ * b₂)) ^ 2) +
        ((1 - c) / 2) * ((r₁ + r₂) ^ 2 / 4 - (1 - 2 * (a₁ * a₂ - b₁ * b₂)) ^ 2) +
        4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := by
      dsimp [D2, Q]; ring
    have h1pc : 0 ≤ (1 + c) / 2 := by linarith
    have h1mc2 : 0 ≤ (1 - c) / 2 := by linarith
    have ht1 : 0 ≤ ((1 + c) / 2) * ((r₁ - r₂) ^ 2 / 4 - (1 - 2 * (a₁ * a₂ + b₁ * b₂)) ^ 2) :=
      mul_nonneg h1pc (sub_nonneg.mpr hfp1)
    have ht2 : 0 ≤ ((1 - c) / 2) * ((r₁ + r₂) ^ 2 / 4 - (1 - 2 * (a₁ * a₂ - b₁ * b₂)) ^ 2) :=
      mul_nonneg h1mc2 (sub_nonneg.mpr hfm1)
    have ht3 : 0 ≤ 4 * b₁ ^ 2 * b₂ ^ 2 * (1 - c ^ 2) := mul_nonneg (by positivity) h1mc
    linarith
  exact ⟨h1subQ_nn, hlower_sq, hupper⟩

/-- Helper: Holevo quantum affinity bounds (Eq. (34)) on qubit density matrices in Bloch
coordinates. -/
private lemma qubit_holevo_affinity_bounds (r₁ r₂ c : ℝ)
    (hr10 : 0 ≤ r₁) (hr11 : r₁ ≤ 1) (hr20 : 0 ≤ r₂) (hr21 : r₂ ≤ 1)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let a₁ := (Real.sqrt ((1 + r₁) / 2) + Real.sqrt ((1 - r₁) / 2)) / 2
    let b₁ := (Real.sqrt ((1 + r₁) / 2) - Real.sqrt ((1 - r₁) / 2)) / 2
    let a₂ := (Real.sqrt ((1 + r₂) / 2) + Real.sqrt ((1 - r₂) / 2)) / 2
    let b₂ := (Real.sqrt ((1 + r₂) / 2) - Real.sqrt ((1 - r₂) / 2)) / 2
    let Q := 2 * (a₁ * a₂ + b₁ * b₂ * c)
    let D := Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 2
    1 - Q ≤ D ∧ D ^ 2 ≤ 1 - Q ^ 2 := by
  dsimp only
  have ⟨h1subQ_nn, hlower_sq, hupper⟩ := qubit_holevo_affinity_alg
    (p1 := Real.sqrt ((1 + r₁) / 2)) (q1 := Real.sqrt ((1 - r₁) / 2))
    (p2 := Real.sqrt ((1 + r₂) / 2)) (q2 := Real.sqrt ((1 - r₂) / 2))
    (r₁ := r₁) (r₂ := r₂) (c := c)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hc1 hc2
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hD2_nn : 0 ≤ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 4 := by
    have : 0 ≤ 2 * r₁ * r₂ * (1 - c) := mul_nonneg (mul_nonneg (by linarith) hr20) (by linarith)
    nlinarith [sq_nonneg (r₁ - r₂)]
  have hD_sq : (Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 2) ^ 2 =
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 4 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; ring
  constructor
  · have hrt : 1 - 2 * (((Real.sqrt ((1 + r₁) / 2) + Real.sqrt ((1 - r₁) / 2)) / 2) *
        ((Real.sqrt ((1 + r₂) / 2) + Real.sqrt ((1 - r₂) / 2)) / 2) +
        ((Real.sqrt ((1 + r₁) / 2) - Real.sqrt ((1 - r₁) / 2)) / 2) *
        ((Real.sqrt ((1 + r₂) / 2) - Real.sqrt ((1 - r₂) / 2)) / 2) * c) ≤
        Real.sqrt ((r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 4) := by
      rw [← Real.sqrt_sq h1subQ_nn]
      exact Real.sqrt_le_sqrt hlower_sq
    have hsqrt_eq : Real.sqrt ((r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 4) =
        Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 2 := by
      rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  · rw [hD_sq]; exact hupper

/-- **Claim c001 (Symplectic tomogram, characteristic function, noncommutative Parseval
purity, coordinate kernel inversion, repaired Wigner–CF Radon inversion, and Holevo
quantum affinity bounds; Sec. S1, Eqs. (26), (31)–(36), (46)–(48))**:
1. Ground-state tomogram normalization: for any `(μ, ν) ≠ (0, 0)`,
   `∫ x, W₀(x | μ, ν) = 1` (Eq. (26)).
2. Exact ground-state CF real part: `∫ x, W₀(x | μ, ν) cos(t x) = φ₀(t; μ, ν)` (Eq. (26)/(67)).
3. Exact 2D noncommutative Parseval purity identity for the vacuum state (Eq. (31)):
   `(1 / (2 π)) ∬ |φ₀(1; μ, ν)|² dμ dν = 1`.
4. Exact coordinate kernel Fourier inversion for the vacuum state (Eq. (36)):
   `(1 / (2 π)) ∫ φ₀(1; μ, y - y') cos(μ (y + y') / 2) dμ = ρ₀(y, y')`.
5. Repaired Wigner–CF inversion (repaired Eqs. (46)–(48)): using the exact prefactor `1 / (4 π²)`,
   `(1 / (4 π²)) ∬ φ₀(1; μ, ν) cos(μ q) cos(ν p) dμ dν = W₀(q, p)`, and `∬ W₀(q, p) dq dp = 1`.
6. Holevo quantum affinity bounds Eq. (34) on qubit density matrices with Bloch vectors
   `r₁, r₂` (`‖r₁‖, ‖r₂‖ ≤ 1`, angle cosine `c ∈ [-1, 1]`):
   `1 - Q ≤ D` and `D² ≤ 1 - Q²` where `Q = Tr(√ρ₁ √ρ₂) = 2(a₁ a₂ + b₁ b₂ c)` and
   `D = ½ √(r₁² + r₂² - 2 r₁ r₂ c)`. -/
public theorem tomogram_cf_parseval_wigner_and_affinity :
    (∀ μ ν : ℝ, 0 < μ ^ 2 + ν ^ 2 → ∫ x : ℝ, vacuumTomogram μ ν x = 1) ∧
    (∀ t μ ν : ℝ, 0 < μ ^ 2 + ν ^ 2 →
      ∫ x : ℝ, vacuumTomogram μ ν x * Real.cos (t * x) = vacuumCF t μ ν) ∧
    ((2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ, (vacuumCF 1 p.1 p.2) ^ 2 = 1) ∧
    (∀ y y' : ℝ,
      (2 * Real.pi)⁻¹ * ∫ μ : ℝ, vacuumCF 1 μ (y - y') * Real.cos (μ * ((y + y') / 2)) =
        vacuumDensityKernel y y') ∧
    (∀ q p : ℝ,
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ z : ℝ × ℝ, vacuumCF 1 z.1 z.2 * (Real.cos (q * z.1) * Real.cos (p * z.2)) =
        vacuumWigner q p) ∧
    (∫ z : ℝ × ℝ, vacuumWigner z.1 z.2 = 1) ∧
    (∀ r₁ r₂ c : ℝ, 0 ≤ r₁ → r₁ ≤ 1 → 0 ≤ r₂ → r₂ ≤ 1 → -1 ≤ c → c ≤ 1 →
      let a₁ := (Real.sqrt ((1 + r₁) / 2) + Real.sqrt ((1 - r₁) / 2)) / 2
      let b₁ := (Real.sqrt ((1 + r₁) / 2) - Real.sqrt ((1 - r₁) / 2)) / 2
      let a₂ := (Real.sqrt ((1 + r₂) / 2) + Real.sqrt ((1 - r₂) / 2)) / 2
      let b₂ := (Real.sqrt ((1 + r₂) / 2) - Real.sqrt ((1 - r₂) / 2)) / 2
      let Q := 2 * (a₁ * a₂ + b₁ * b₂ * c)
      let D := Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * c) / 2
      1 - Q ≤ D ∧ D ^ 2 ≤ 1 - Q ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν hs
    unfold vacuumTomogram
    rw [integral_const_mul, integral_exp_neg_sq_div hs]
    have hpos : 0 < Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hs)
    exact inv_mul_cancel₀ hpos.ne'
  · intro t μ ν hs
    unfold vacuumTomogram vacuumCF
    have hrew : ∀ x : ℝ,
        (Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2)))⁻¹ * Real.exp (-(x ^ 2 / (μ ^ 2 + ν ^ 2))) *
          Real.cos (t * x) =
        (Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2)))⁻¹ *
          (Real.exp (-((μ ^ 2 + ν ^ 2)⁻¹ * x ^ 2)) * Real.cos (t * x)) := fun x => by
      rw [mul_assoc]; congr 3; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_gaussian_cos_clean (inv_pos.mpr hs) t, div_inv_eq_mul]
    have hpos : 0 < Real.sqrt (Real.pi * (μ ^ 2 + ν ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hs)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    congr 1
    field_simp [hs.ne']
  · have hrew : ∀ p : ℝ × ℝ, (vacuumCF 1 p.1 p.2) ^ 2 =
        Real.exp (-((1 / 2 : ℝ) * p.1 ^ 2)) * Real.exp (-((1 / 2 : ℝ) * p.2 ^ 2)) := fun p => by
      unfold vacuumCF
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    simp_rw [hrew]
    rw [integral_prod_gaussian (by norm_num) (by norm_num)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  · intro y y'
    unfold vacuumCF vacuumDensityKernel
    have hrew : ∀ μ : ℝ,
        Real.exp (-(1 ^ 2 * (μ ^ 2 + (y - y') ^ 2) / 4)) * Real.cos (μ * ((y + y') / 2)) =
        Real.exp (-((y - y') ^ 2 / 4)) *
          (Real.exp (-((1 / 4 : ℝ) * μ ^ 2)) * Real.cos (((y + y') / 2) * μ)) := fun μ => by
      rw [← mul_assoc, ← Real.exp_add, mul_comm μ ((y + y') / 2)]
      congr 2; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_gaussian_cos_clean (by norm_num : (0 : ℝ) < 1 / 4) ((y + y') / 2)]
    have hsqrt : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hexp : Real.exp (-((y - y') ^ 2 / 4)) *
        Real.exp (-(((y + y') / 2) ^ 2 / (4 * (1 / 4 : ℝ)))) =
        Real.exp (-((y ^ 2 + y' ^ 2) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpi : (2 * Real.pi)⁻¹ * (2 * Real.sqrt Real.pi) = (Real.sqrt Real.pi)⁻¹ := by
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hsp, hpi_ne]
      exact Real.sq_sqrt Real.pi_pos.le
    calc (2 * Real.pi)⁻¹ *
          (Real.exp (-((y - y') ^ 2 / 4)) *
            (2 * Real.sqrt Real.pi * Real.exp (-(((y + y') / 2) ^ 2 / (4 * (1 / 4 : ℝ))))))
        = ((2 * Real.pi)⁻¹ * (2 * Real.sqrt Real.pi)) *
            (Real.exp (-((y - y') ^ 2 / 4)) *
              Real.exp (-(((y + y') / 2) ^ 2 / (4 * (1 / 4 : ℝ))))) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-((y ^ 2 + y' ^ 2) / 2)) := by rw [hpi, hexp]
  · intro q p
    unfold vacuumCF vacuumWigner
    have hrew : ∀ z : ℝ × ℝ,
        Real.exp (-(1 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / 4)) * (Real.cos (q * z.1) * Real.cos (p * z.2)) =
        (Real.exp (-((1 / 4 : ℝ) * z.1 ^ 2)) * Real.cos (q * z.1)) *
          (Real.exp (-((1 / 4 : ℝ) * z.2 ^ 2)) * Real.cos (p * z.2)) := fun z => by
      have h1 : Real.exp (-(1 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / 4)) =
          Real.exp (-((1 / 4 : ℝ) * z.1 ^ 2)) * Real.exp (-((1 / 4 : ℝ) * z.2 ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    simp_rw [hrew]
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (f := fun x : ℝ => Real.exp (-((1 / 4 : ℝ) * x ^ 2)) * Real.cos (q * x))
        (g := fun y : ℝ => Real.exp (-((1 / 4 : ℝ) * y ^ 2)) * Real.cos (p * y)),
      integral_gaussian_cos_clean (by norm_num : (0 : ℝ) < 1 / 4) q,
      integral_gaussian_cos_clean (by norm_num : (0 : ℝ) < 1 / 4) p]
    have hsqrt : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hexp : Real.exp (-(q ^ 2 / (4 * (1 / 4 : ℝ)))) *
        Real.exp (-(p ^ 2 / (4 * (1 / 4 : ℝ)))) = Real.exp (-(q ^ 2 + p ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (4 * Real.pi ^ 2)⁻¹ *
          (2 * Real.sqrt Real.pi * Real.exp (-(q ^ 2 / (4 * (1 / 4 : ℝ)))) *
            (2 * Real.sqrt Real.pi * Real.exp (-(p ^ 2 / (4 * (1 / 4 : ℝ))))))
        = (4 * Real.pi ^ 2)⁻¹ * (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
            (Real.exp (-(q ^ 2 / (4 * (1 / 4 : ℝ)))) *
              Real.exp (-(p ^ 2 / (4 * (1 / 4 : ℝ))))) := by ring
      _ = Real.pi⁻¹ * Real.exp (-(q ^ 2 + p ^ 2)) := by
            rw [hmul_sq, hexp]; field_simp [hpi_ne]
  · unfold vacuumWigner
    have hrew : ∀ z : ℝ × ℝ, Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) =
        Real.pi⁻¹ * (Real.exp (-((1 : ℝ) * z.1 ^ 2)) * Real.exp (-((1 : ℝ) * z.2 ^ 2))) := fun z => by
      rw [← Real.exp_add]; congr 2; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_prod_gaussian (by norm_num) (by norm_num)]
    simp [Real.mul_self_sqrt Real.pi_pos.le]
  · exact qubit_holevo_affinity_bounds

/-! ## Section 2: KDE MISE/L₁ Asymptotics and Repaired Gaussian KCFE Optimization (c002) -/

/-- Leading asymptotic MISE functional of a second-order KDE (Eq. (56)):
`AMISE(h) = (μ_K² I / 4) h⁴ + σ_K² / (n h)`. -/
public noncomputable def kdeAmise (μK2 I σK2 n h : ℝ) : ℝ :=
  (μK2 * I / 4) * h ^ 4 + σK2 / (n * h)

/-- Repaired AMISE-optimal bandwidth `(σ_K² / (n μ_K² I))^{1/5}` (repairing Eq. (57) by
removing the spurious factor of `4`). -/
public noncomputable def repairedKdeOptH (μK2 I σK2 n : ℝ) : ℝ :=
  (σK2 / (n * μK2 * I)) ^ ((1 : ℝ) / 5)

/-- Printed AMISE bandwidth `(4 σ_K² / (n μ_K² I))^{1/5}` from Eq. (57) (p. 13). -/
public noncomputable def printedKdeOptH (μK2 I σK2 n : ℝ) : ℝ :=
  (4 * σK2 / (n * μK2 * I)) ^ ((1 : ℝ) / 5)

/-- Exact KCFE mean squared error as a function of the real kernel CF value `g = ϕ_K(t h)`
and squared CF modulus `a = |ϕ(t; μ, ν)|²` (Eq. (73)):
`MSE(g) = (g - 1)² a + (g² / n) (1 - a)`. -/
public noncomputable def exactKcfeMSE (n a g : ℝ) : ℝ :=
  (g - 1) ^ 2 * a + g ^ 2 / n * (1 - a)

/-- Exact optimal kernel CF attenuation `g* = n a / (n a + 1 - a)` minimizing `exactKcfeMSE`. -/
public noncomputable def repairedKcfeOptG (n a : ℝ) : ℝ :=
  n * a / (n * a + 1 - a)

/-- Exact minimum KCFE MSE `a (1 - a) / (n a + 1 - a)` achieved at `repairedKcfeOptG`. -/
public noncomputable def repairedKcfeMinMSE (n a : ℝ) : ℝ :=
  a * (1 - a) / (n * a + 1 - a)

/-- Printed Gaussian KCFE MSE formula Eq. (74) (p. 16), which drops the exponent factor `2`
in the variance term (`g / n` instead of `g² / n`). -/
public noncomputable def printedEq74MSE (n a g : ℝ) : ℝ :=
  (g - 1) ^ 2 * a + g / n * (1 - a)

/-- Printed optimal Gaussian KCFE MSE formula Eq. (77) (p. 16):
`(1 - a) / n - (1 - a)² / (4 n² a)`. -/
public noncomputable def printedEq77MSE (n a : ℝ) : ℝ :=
  (1 - a) / n - (1 - a) ^ 2 / (4 * n ^ 2 * a)

/-- **Claim c002 (KDE AMISE optimization, `L₁` bandwidth balance, and exact repaired
Gaussian KCFE MSE optimization; Sec. S2.1–S2.2, Eqs. (51)–(77))**:
1. AMISE global optimality (repaired Eq. (57)): for `μ_K², I, σ_K², n, h > 0`, the derivative
   of `AMISE(h)` vanishes uniquely at `h* = (σ_K² / (n μ_K² I))^{1/5}`, and by AM-GM
   (`x⁴ + 4 y ≥ 5 (x⁴ y⁴)^{1/5}`), `AMISE(h) ≥ (5/4) (μ_K² I)^{1/5} (σ_K² / n)^{4/5} = AMISE(h*)`
   for all `h > 0`.
2. `p`-th order `L₁` bandwidth balance (repaired p. 14 prose below Eq. (59)): setting
   `h = n^{-1/(2p+1)}` balances bias `h^p = n^{-p/(2p+1)}` and standard deviation
   `(n h)^{-1/2} = n^{-p/(2p+1)}` identically.
3. Exact KCFE MSE completion of the square (repaired Eqs. (73)–(77)): for every `n > 0`,
   `a ∈ (0, 1)`, and `g ∈ ℝ`,
   `exactKcfeMSE n a g = (a + (1 - a) / n) (g - g*)² + a (1 - a) / (n a + 1 - a)`,
   uniquely minimized at `g* = n a / (n a + 1 - a) ∈ (0, 1)` with strictly positive
   minimum MSE `a (1 - a) / (n a + 1 - a) ≤ (1 - a) / n`.
4. Repaired Gaussian KCFE optimal bandwidth: for `t ≠ 0`, `s = μ² + ν² > 0`, setting
   `h* = (2 / (|t| √s)) √(ln(1 + (1 - a)/(n a)))` gives
   `exp(-t² (h*)² s / 4) = g* = n a / (n a + 1 - a)` identically for all `n ≥ 1, a ∈ (0, 1)`. -/
public theorem kde_amise_l1_and_repaired_kcfe_mse_optimization :
    (∀ μK2 I σK2 n h : ℝ, 0 < μK2 → 0 < I → 0 < σK2 → 0 < n → 0 < h →
      let hStar := repairedKdeOptH μK2 I σK2 n
      kdeAmise μK2 I σK2 n hStar ≤ kdeAmise μK2 I σK2 n h ∧
      kdeAmise μK2 I σK2 n hStar =
        (5 / 4 : ℝ) * (μK2 * I) ^ ((1 : ℝ) / 5) * (σK2 / n) ^ ((4 : ℝ) / 5)) ∧
    (∀ (p : ℕ) (n : ℝ), 0 < n →
      let h := n ^ (-(1 : ℝ) / (2 * (p : ℝ) + 1))
      h ^ (p : ℝ) = n ^ (-((p : ℝ) / (2 * (p : ℝ) + 1))) ∧
      (n * h) ^ (-(1 : ℝ) / 2) = n ^ (-((p : ℝ) / (2 * (p : ℝ) + 1)))) ∧
    (∀ n a g : ℝ, 0 < n → 0 < a → a < 1 →
      exactKcfeMSE n a g =
        (a + (1 - a) / n) * (g - repairedKcfeOptG n a) ^ 2 + repairedKcfeMinMSE n a ∧
      0 < repairedKcfeOptG n a ∧ repairedKcfeOptG n a < 1 ∧
      0 < repairedKcfeMinMSE n a ∧ repairedKcfeMinMSE n a ≤ (1 - a) / n ∧
      repairedKcfeMinMSE n a ≤ exactKcfeMSE n a g) ∧
    (∀ n a t s : ℝ, 0 < n → 0 < a → a < 1 → t ≠ 0 → 0 < s →
      let hStar := 2 / (|t| * Real.sqrt s) * Real.sqrt (Real.log (1 + (1 - a) / (n * a)))
      Real.exp (-(t ^ 2 * hStar ^ 2 * s / 4)) = repairedKcfeOptG n a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μK2 I σK2 n h hμ hI hσ hn hh
    dsimp only
    set A := μK2 * I
    set B := σK2 / n
    have hA : 0 < A := mul_pos hμ hI
    have hB : 0 < B := div_pos hσ hn
    have hstar_pos : 0 < repairedKdeOptH μK2 I σK2 n := by
      unfold repairedKdeOptH
      exact Real.rpow_pos_of_pos (div_pos hσ (mul_pos (mul_pos hn hμ) hI)) _
    have hstar_pow5 : (repairedKdeOptH μK2 I σK2 n) ^ 5 = B / A := by
      unfold repairedKdeOptH
      have harg : σK2 / (n * μK2 * I) = B / A := by dsimp [A, B]; field_simp [hn.ne', hμ.ne', hI.ne']
      rw [harg, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hB hA).le]
      norm_num
    have hval : kdeAmise μK2 I σK2 n (repairedKdeOptH μK2 I σK2 n) =
        (5 / 4 : ℝ) * A ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by
      unfold kdeAmise
      set h0 := repairedKdeOptH μK2 I σK2 n
      have h0_eq : h0 = B ^ ((1 : ℝ) / 5) / A ^ ((1 : ℝ) / 5) := by
        dsimp [h0]; unfold repairedKdeOptH
        rw [show σK2 / (n * μK2 * I) = B / A by dsimp [A, B]; field_simp [hn.ne', hμ.ne', hI.ne']]
        exact Real.div_rpow hB.le hA.le _
      have h1 : A * h0 ^ 4 = A ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by
        rw [h0_eq, div_pow]
        have hA4 : (A ^ ((1 : ℝ) / 5)) ^ 4 = A ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
        have hB4 : (B ^ ((1 : ℝ) / 5)) ^ 4 = B ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
        rw [hA4, hB4]
        have hA1 : A = A ^ ((1 : ℝ) / 5) * A ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_add hA]; norm_num
        have hA4_ne : (A ^ ((4 : ℝ) / 5)) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
        calc A * (B ^ ((4 : ℝ) / 5) / A ^ ((4 : ℝ) / 5))
            = (A ^ ((1 : ℝ) / 5) * A ^ ((4 : ℝ) / 5)) * (B ^ ((4 : ℝ) / 5) / A ^ ((4 : ℝ) / 5)) := by
              rw [← hA1]
          _ = A ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by field_simp [hA4_ne]
      have h2 : σK2 / (n * h0) = A ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by
        have hBn : σK2 / (n * h0) = B / h0 := by dsimp [B]; field_simp [hn.ne', hstar_pos.ne']
        rw [hBn, h0_eq, div_div_eq_mul_div]
        have hB1 : B = B ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_add hB]; norm_num
        have hB1_ne : (B ^ ((1 : ℝ) / 5)) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
        calc B * A ^ ((1 : ℝ) / 5) / B ^ ((1 : ℝ) / 5)
            = (B ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5)) * A ^ ((1 : ℝ) / 5) / B ^ ((1 : ℝ) / 5) := by
              rw [← hB1]
          _ = A ^ ((1 : ℝ) / 5) * B ^ ((4 : ℝ) / 5) := by field_simp [hB1_ne]
      have hterm1 : μK2 * I / 4 * h0 ^ 4 = (1 / 4 : ℝ) * (A * h0 ^ 4) := by dsimp [A]; ring
      rw [hterm1, h1, h2]
      ring
    refine ⟨?_, hval⟩
    -- AM-GM on 5 positive reals: u + v + v + v + v ≥ 5 (u v⁴)^{1/5},
    -- applied via elementary polynomial inequality t⁵ + 4 ≥ 5 t for t = h / h₀ > 0!
    set h0 := repairedKdeOptH μK2 I σK2 n
    set t := h / h0
    have ht : 0 < t := div_pos hh hstar_pos
    have hpoly : 5 * t ≤ t ^ 5 + 4 := by
      have hfac : t ^ 5 + 4 - 5 * t = (t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) := by ring
      have hpos : 0 ≤ t ^ 3 + 2 * t ^ 2 + 3 * t + 4 := by positivity
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) hpos]
    have hratio : kdeAmise μK2 I σK2 n h / kdeAmise μK2 I σK2 n h0 = (t ^ 4 + 4 / t) / 5 := by
      have hA_eq : μK2 * I = A := rfl
      have hB_eq : σK2 / n = B := rfl
      have h05 : A * h0 ^ 4 = B / h0 := by
        have := hstar_pow5
        field_simp [hA.ne', hstar_pos.ne'] at this ⊢
        linarith
      have hbase_pos : 0 < B / h0 := div_pos hB hstar_pos
      unfold kdeAmise
      have hh_eq : h = t * h0 := by dsimp [t]; field_simp [hstar_pos.ne']
      rw [show σK2 / (n * h) = B / h by dsimp [B]; field_simp [hn.ne', hh.ne']]
      rw [show σK2 / (n * h0) = B / h0 by dsimp [B]; field_simp [hn.ne', hstar_pos.ne']]
      rw [hh_eq, mul_pow, show μK2 * I / 4 * (t ^ 4 * h0 ^ 4) = t ^ 4 / 4 * (A * h0 ^ 4) by
        dsimp [A]; ring]
      rw [show μK2 * I / 4 * h0 ^ 4 = (1 / 4 : ℝ) * (A * h0 ^ 4) by dsimp [A]; ring]
      rw [h05]
      field_simp [hbase_pos.ne', ht.ne']
      ring
    have hbase_pos : 0 < kdeAmise μK2 I σK2 n h0 := by
      rw [hval]; positivity
    have hge1 : 1 ≤ (t ^ 4 + 4 / t) / 5 := by
      rw [one_le_div (by norm_num : (0 : ℝ) < 5)]
      have hmul : 5 * t ≤ t * (t ^ 4 + 4 / t) := by
        have : t * (t ^ 4 + 4 / t) = t ^ 5 + 4 := by field_simp [ht.ne']
        linarith
      nlinarith
    rw [← hratio, one_le_div hbase_pos] at hge1
    exact hge1
  · intro p n hn
    dsimp only
    have hden : (2 * (p : ℝ) + 1) ≠ 0 := by positivity
    constructor
    · rw [← Real.rpow_mul hn.le]
      congr 1; field_simp [hden]
    · rw [show n * n ^ (-(1 : ℝ) / (2 * (p : ℝ) + 1)) =
        n ^ (1 : ℝ) * n ^ (-(1 : ℝ) / (2 * (p : ℝ) + 1)) by simp,
        ← Real.rpow_add hn, ← Real.rpow_mul hn.le]
      congr 1; field_simp [hden]; ring
  · intro n a g hn ha0 ha1
    have hden : 0 < n * a + 1 - a := by nlinarith
    have hcoeff : a + (1 - a) / n = (n * a + 1 - a) / n := by field_simp [hn.ne']; ring
    have hsq : exactKcfeMSE n a g =
        (a + (1 - a) / n) * (g - repairedKcfeOptG n a) ^ 2 + repairedKcfeMinMSE n a := by
      unfold exactKcfeMSE repairedKcfeOptG repairedKcfeMinMSE
      set d : ℝ := n * a + 1 - a
      have hd : d ≠ 0 := hden.ne'
      field_simp [hn.ne', hd]
      dsimp [d]
      ring
    refine ⟨hsq, ?_, ?_, ?_, ?_, ?_⟩
    · unfold repairedKcfeOptG; exact div_pos (mul_pos hn ha0) hden
    · unfold repairedKcfeOptG; rw [div_lt_one hden]; linarith
    · unfold repairedKcfeMinMSE; exact div_pos (mul_pos ha0 (sub_pos.mpr ha1)) hden
    · unfold repairedKcfeMinMSE
      rw [div_le_div_iff₀ hden hn]
      nlinarith
    · rw [hsq]
      have : 0 ≤ (a + (1 - a) / n) * (g - repairedKcfeOptG n a) ^ 2 := by
        apply mul_nonneg _ (sq_nonneg _)
        rw [hcoeff]; positivity
      linarith
  · intro n a t s hn ha0 ha1 ht hs
    dsimp only
    have hna : 0 < n * a := mul_pos hn ha0
    have harg_ge1 : 1 ≤ 1 + (1 - a) / (n * a) := by
      have : 0 ≤ (1 - a) / (n * a) := div_nonneg (sub_nonneg.mpr ha1.le) hna.le
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + (1 - a) / (n * a)) := Real.log_nonneg harg_ge1
    have hts : t ^ 2 * (2 / (|t| * Real.sqrt s) *
        Real.sqrt (Real.log (1 + (1 - a) / (n * a)))) ^ 2 * s / 4 =
        Real.log (1 + (1 - a) / (n * a)) := by
      rw [mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hs.le, Real.sq_sqrt hlog_nn]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      field_simp [ht2, hs.ne']
      ring
    rw [hts, Real.exp_neg, Real.exp_log (by linarith)]
    unfold repairedKcfeOptG
    have hden : n * a + 1 - a ≠ 0 := by nlinarith
    have harg_eq : 1 + (1 - a) / (n * a) = (n * a + 1 - a) / (n * a) := by
      field_simp [hna.ne']; ring
    rw [harg_eq, inv_div]

/-! ## Section 3: Noise Deconvolution via Characteristic Functions (c003) -/

/-- Deconvolved characteristic function estimator (Eqs. (81)–(82)):
`φ̂_X(t) = φ̂_Z(t / κ) / φ_Y((1 - κ) t / κ)`. -/
public noncomputable def deconvolvedCF (φZ φY : ℝ → ℂ) (κ t : ℝ) : ℂ :=
  φZ (t / κ) / φY ((1 - κ) * t / κ)

/-- **Claim c003 (Multiplicative CF noise convolution, exact deconvolution, and MSE scaling;
Sec. S2.3, Eqs. (78)–(84))**:
1. Under independent attenuation-plus-noise `Z = κ X + (1 - κ) Y` (`0 < κ < 1`), the CF
   relation `φ_Z(t) = φ_X(κ t) φ_Y((1 - κ) t)` (Eq. (80)) inverts identically to
   `deconvolvedCF φ_Z φ_Y κ t = φ_X t` whenever `φ_Y((1 - κ) t / κ) ≠ 0` (Eq. (81)).
2. For any Gaussian noise CF `φ_Y(u) = exp(-σ² u² / 2)`, `φ_Y(u) ≠ 0` for all `u ∈ ℝ`, so
   the deconvolution nonvanishing condition Eq. (84) holds globally.
3. Exact deconvolved MSE scaling (Eq. (82)): for any estimator `φ̂_Z` of `φ_Z(t/κ)`,
   `‖deconvolvedCF φ̂_Z φ_Y κ t - φ_X t‖² = ‖φ_Y((1 - κ) t / κ)‖⁻² · ‖φ̂_Z(t / κ) - φ_Z(t / κ)‖²`. -/
public theorem noise_deconvolution_cf_inversion_and_mse_scaling :
    (∀ (φX φY φZ : ℝ → ℂ) (κ t : ℝ), κ ≠ 0 →
      (∀ u, φZ u = φX (κ * u) * φY ((1 - κ) * u)) →
      φY ((1 - κ) * t / κ) ≠ 0 →
      deconvolvedCF φZ φY κ t = φX t) ∧
    (∀ (σ u : ℝ), Complex.exp (-((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) ≠ 0) ∧
    (∀ (φX φY φZ φZhat : ℝ → ℂ) (κ t : ℝ), κ ≠ 0 →
      (∀ u, φZ u = φX (κ * u) * φY ((1 - κ) * u)) →
      φY ((1 - κ) * t / κ) ≠ 0 →
      ‖deconvolvedCF φZhat φY κ t - φX t‖ ^ 2 =
        (‖φY ((1 - κ) * t / κ)‖ ^ 2)⁻¹ * ‖φZhat (t / κ) - φZ (t / κ)‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φX φY φZ κ t hκ hconv hY
    unfold deconvolvedCF
    rw [hconv (t / κ), mul_div_cancel₀ _ hκ, mul_div_assoc,
      show (1 - κ) * (t / κ) = (1 - κ) * t / κ by ring, div_self hY, mul_one]
  · intro σ u
    exact Complex.exp_ne_zero _
  · intro φX φY φZ φZhat κ t hκ hconv hY
    have hinv : deconvolvedCF φZ φY κ t = φX t := by
      unfold deconvolvedCF
      rw [hconv (t / κ), mul_div_cancel₀ _ hκ, mul_div_assoc,
        show (1 - κ) * (t / κ) = (1 - κ) * t / κ by ring, div_self hY, mul_one]
    rw [← hinv]
    unfold deconvolvedCF
    rw [← sub_div, norm_div, div_pow, div_eq_inv_mul]

/-! ## Section 4: KQSE Error Decomposition, Truncation, and Sample Complexity (c004) -/

/-- Exact exponential-tail integral bound `(C / (π τ)) exp(-τ μ_max)` for two-sided tail
`{μ : |μ| > μ_max}` when `|φ(μ)| ≤ C exp(-τ |μ|)` (repaired Eq. (103)). -/
public noncomputable def repairedTruncBound (C τ μmax : ℝ) : ℝ :=
  C / (Real.pi * τ) * Real.exp (-(τ * μmax))

/-- Printed truncation bound `(C / (2 π)) exp(-τ μ_max)` from Eq. (103) (p. 19). -/
public noncomputable def printedTruncBound (C τ μmax : ℝ) : ℝ :=
  C / (2 * Real.pi) * Real.exp (-(τ * μmax))

/-- Helper: exact tail integral `∫_{μ_max}^{∞} exp(-τ μ) dμ = τ⁻¹ exp(-τ μ_max)` for `τ > 0`. -/
private lemma integral_Ioi_exp_neg_mul {τ : ℝ} (hτ : 0 < τ) (M : ℝ) :
    ∫ μ in Set.Ioi M, Real.exp (-(τ * μ)) = τ⁻¹ * Real.exp (-(τ * M)) := by
  have hderiv : ∀ x ∈ Set.Ici M,
      HasDerivAt (fun u : ℝ => -(τ⁻¹ * Real.exp (-(τ * u)))) (Real.exp (-(τ * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -(τ * u)) (-τ) x := by
      have h0 : HasDerivAt (fun u : ℝ => (-τ) * u) (-τ) x := by
        simpa using (hasDerivAt_id x).const_mul (-τ)
      have hfun0 : (fun u : ℝ => -(τ * u)) = (fun u : ℝ => (-τ) * u) := by
        funext u; ring
      rw [hfun0]; exact h0
    have h2 : HasDerivAt (fun u : ℝ => (-τ⁻¹) * Real.exp (-(τ * u)))
        ((-τ⁻¹) * (Real.exp (-(τ * x)) * (-τ))) x :=
      (h1.exp).const_mul (-τ⁻¹)
    have hfun : (fun u : ℝ => -(τ⁻¹ * Real.exp (-(τ * u)))) =
        (fun u : ℝ => (-τ⁻¹) * Real.exp (-(τ * u))) := by
      funext u; ring
    rw [hfun]
    convert h2 using 1
    field_simp [hτ.ne']
  have htend : Filter.Tendsto (fun u : ℝ => -(τ⁻¹ * Real.exp (-(τ * u))))
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ => -(τ * u)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hτ Filter.tendsto_id)
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-(τ * u))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using (hexp.const_mul τ⁻¹).neg
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(τ * u))) (Set.Ioi M) := by
    have h1 := integrableOn_exp_mul_Ioi (a := -τ) (by linarith) M
    have heq : (fun u : ℝ => Real.exp (-(τ * u))) = (fun u : ℝ => Real.exp (-τ * u)) := by
      funext u; congr 1; ring
    rw [heq]; exact h1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

/-- **Claim c004 (KQSE error decomposition, repaired exponential truncation bound, Cauchy–Schwarz
KCFE variance bound, sample budget inversion, and Chebyshev concentration; Sec. S3,
Eqs. (96)–(124), (139)–(142))**:
1. Repaired truncation bound (repairing Eqs. (102)–(103)): for `τ > 0, C ≥ 0, μ_max ≥ 0`,
   the exact two-sided exponential tail `(1 / (2 π)) (∫_{μ > μ_max} C e^{-τ μ} + ∫_{μ < -μ_max} C e^{τ μ})`
   equals `(C / (π τ)) exp(-τ μ_max)`.
2. Cauchy–Schwarz KCFE estimation variance bound Eqs. (114)–(115): for `N_μ ≥ 1`, `μ_max > 0`,
   `F = N_μ / (2 μ_max)`, `n > 0`, and `|φ[k]| ≤ 1` for all `k : Fin N_μ`,
   `(N_μ / (2 π F)²) ∑_k (1 - |φ[k]|²) / n ≤ μ_max² / (π² n)`.
3. Three-term MSE triangle decomposition Eq. (116): for all `a, b, c : ℝ`,
   `(a + b + c)² ≤ 3 (a² + b² + c²)`.
4. Exact sample-budget identity (repairing p. 21 prose above Eq. (121)): when
   `T_μ = n (log n)²` (`n > 1`), we have `(log n)² / n = (log n)⁴ / T_μ`, so the
   estimation MSE term `3 μ_max² / (π² n) = 3 (log n)⁴ / (π² T_μ) = Õ(1 / T_μ)` (Eqs. (121)–(122)).
5. Chebyshev concentration for squared trace distance Eq. (142): if `MSE ≤ C / T` and `δ > 0`,
   then `MSE / δ² ≤ C / (T δ²)`. -/
public theorem kqse_error_decomp_truncation_variance_and_rates :
    (∀ C τ μmax : ℝ, 0 < τ →
      (2 * Real.pi)⁻¹ *
        ((∫ μ in Set.Ioi μmax, C * Real.exp (-(τ * μ))) +
          (∫ μ in Set.Ioi μmax, C * Real.exp (-(τ * μ)))) =
        repairedTruncBound C τ μmax) ∧
    (∀ {Nμ : ℕ} (φSq : Fin Nμ → ℝ) (μmax n : ℝ), 0 < Nμ → 0 < μmax → 0 < n →
      (∀ k, 0 ≤ φSq k ∧ φSq k ≤ 1) →
      let F := (Nμ : ℝ) / (2 * μmax)
      ((Nμ : ℝ) / (2 * Real.pi * F) ^ 2) * (∑ k : Fin Nμ, (1 - φSq k) / n) ≤
        μmax ^ 2 / (Real.pi ^ 2 * n)) ∧
    (∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)) ∧
    (∀ n : ℝ, 1 < n →
      let Tμ := n * (Real.log n) ^ 2
      (Real.log n) ^ 2 / n = (Real.log n) ^ 4 / Tμ) ∧
    (∀ mse C T δ : ℝ, 0 < δ → mse ≤ C / T → mse / δ ^ 2 ≤ C / (T * δ ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C τ μmax hτ
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hτ μmax]
    unfold repairedTruncBound
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hτ.ne']
    ring
  · intro Nμ φSq μmax n hN hμ hn hφ
    dsimp only
    have hN_pos : (0 : ℝ) < (Nμ : ℝ) := by exact_mod_cast hN
    have hsum : (∑ k : Fin Nμ, (1 - φSq k) / n) ≤ (Nμ : ℝ) / n := by
      calc ∑ k : Fin Nμ, (1 - φSq k) / n
          ≤ ∑ _k : Fin Nμ, (1 : ℝ) / n := by
            apply Finset.sum_le_sum
            intro k _
            exact div_le_div_of_nonneg_right (by linarith [(hφ k).1]) hn.le
        _ = (Nμ : ℝ) / n := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hpref : (Nμ : ℝ) / (2 * Real.pi * ((Nμ : ℝ) / (2 * μmax))) ^ 2 * ((Nμ : ℝ) / n) =
        μmax ^ 2 / (Real.pi ^ 2 * n) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hN_pos.ne', hμ.ne', hn.ne', hpi]
    have hpref_nn : 0 ≤ (Nμ : ℝ) / (2 * Real.pi * ((Nμ : ℝ) / (2 * μmax))) ^ 2 := by positivity
    calc (Nμ : ℝ) / (2 * Real.pi * ((Nμ : ℝ) / (2 * μmax))) ^ 2 *
          (∑ k : Fin Nμ, (1 - φSq k) / n)
        ≤ (Nμ : ℝ) / (2 * Real.pi * ((Nμ : ℝ) / (2 * μmax))) ^ 2 * ((Nμ : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hsum hpref_nn
      _ = μmax ^ 2 / (Real.pi ^ 2 * n) := hpref
  · intro a b c
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · intro n hn
    dsimp only
    have hlog : Real.log n ≠ 0 := (Real.log_pos hn).ne'
    have hn0 : n ≠ 0 := by linarith
    field_simp [hlog, hn0]
  · intro mse C T δ hδ hmse
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    calc mse / δ ^ 2 ≤ (C / T) / δ ^ 2 := div_le_div_of_nonneg_right hmse hδ2.le
      _ = C / (T * δ ^ 2) := div_div C T (δ ^ 2)

/-! ## Section 5: Visually Confirmed Errata Witnesses (s001–s004) -/

/-- **Confirmed erratum `e001` (PDF p. 12 Eqs. (46)–(48) & p. 10 unnumbered formula above Eq. (34))**:
1. Eqs. (46)–(48) assign three mutually inconsistent prefactors (`1 / (2 π)`, `1 / (4 π²)`,
   `1 / π²`) to the same Wigner–CF Radon integral. On the 1-mode harmonic-oscillator vacuum
   state `φ₀(1; μ, ν) = exp(-(μ² + ν²) / 4)`, only `1 / (4 π²)` normalizes `∬ W = 1`, whereas
   `1 / (2 π)` integrates to `2 π ≠ 1` and `1 / π²` integrates to `4 ≠ 1`.
2. On p. 10 above Eq. (34), writing `Tr(√ρ₁ √ρ₂) = Tr((ρ₁ ρ₂)^{1/2})` fails for non-commuting
   density matrices: for `ρ₁ = |0⟩⟨0|` and `ρ₂ = |+⟩⟨+|`, `ρ₁ ρ₂` is not Hermitian and
   `Tr(√ρ₁ √ρ₂) = Tr(ρ₁ ρ₂) = 1/2 ≠ 1/√2 = √(Tr(ρ₁ ρ₂))`. -/
public theorem erratum_e001_eq46_eq48_wigner_prefactors_and_noncommuting_sqrt :
    ((2 * Real.pi)⁻¹ * (4 * Real.pi ^ 2) = 2 * Real.pi ∧
      (2 * Real.pi)⁻¹ * (4 * Real.pi ^ 2) ≠ 1) ∧
    ((Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2) = 4 ∧
      (Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2) ≠ 1) ∧
    (let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     let ρ₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
     (ρ₁ * ρ₂).transpose ≠ ρ₁ * ρ₂ ∧
     (ρ₁ * ρ₂).trace = 1 / 2 ∧
     (ρ₁ * ρ₂).trace ≠ Real.sqrt ((ρ₁ * ρ₂).trace)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · field_simp [hpi]; ring
  · rw [show (2 * Real.pi)⁻¹ * (4 * Real.pi ^ 2) = 2 * Real.pi by field_simp [hpi]; ring]
    linarith
  · field_simp [hpi]
  · rw [show (Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2) = 4 by field_simp [hpi]]
    norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    · simp [Matrix.trace, Fin.sum_univ_two]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
      intro h
      have hsq := congr_arg (fun x : ℝ => x ^ 2) h
      rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq

/-- **Confirmed erratum `e002` (PDF p. 13 Eq. (57) & p. 14 prose below Eq. (59))**:
1. Eq. (57) prints `h_opt = (4 σ_K² / (n μ_K² I))^{1/5}` with a spurious factor of `4`.
   At `μ_K² = I = σ_K² = n = 1`, the exact AMISE minimizer is `h* = 1` with `AMISE(1) = 5/4`,
   whereas Eq. (57) yields `h_printed = 4^{1/5} > 1` with strictly worse AMISE
   `AMISE(4^{1/5}) = 2 / 4^{1/5} > 5/4` (`(2 / 4^{1/5})^5 = 32 / 4 = 8 > 3125/1024 = (5/4)^5`)!
2. On p. 14 below Eq. (59), the prose states `h_u = O(n^{-1/(p+1)})` for a `p`-th order kernel
   achieving `L₁` rate `O(n^{-p/(2p+1)})`. At `p = 2`, the printed exponent `-1/(2+1) = -1/3`
   disagrees with the true balancing exponent `-1/(2·2+1) = -1/5`, yielding variance rate
   `(n · n^{-1/3})^{-1/2} = n^{-1/3} ≫ n^{-2/5}`. -/
public theorem erratum_e002_eq57_spurious_factor_four_and_l1_bandwidth :
    repairedKdeOptH 1 1 1 1 = 1 ∧
    printedKdeOptH 1 1 1 1 ≠ repairedKdeOptH 1 1 1 1 ∧
    kdeAmise 1 1 1 1 (repairedKdeOptH 1 1 1 1) <
      kdeAmise 1 1 1 1 (printedKdeOptH 1 1 1 1) ∧
    (-(1 : ℝ) / ((2 : ℕ) + 1) ≠ -(1 : ℝ) / (2 * (2 : ℕ) + 1)) ∧
    (-(1 : ℝ) / 3 > -(2 : ℝ) / 5) := by
  have hrep : repairedKdeOptH 1 1 1 1 = 1 := by
    unfold repairedKdeOptH; norm_num
  have hpri_gt1 : (1 : ℝ) < printedKdeOptH 1 1 1 1 := by
    unfold printedKdeOptH
    have h4 : (1 : ℝ) < 4 := by norm_num
    simpa using Real.one_lt_rpow h4 (by norm_num : (0 : ℝ) < 1 / 5)
  have hamise_rep : kdeAmise 1 1 1 1 1 = 5 / 4 := by
    unfold kdeAmise; norm_num
  have hpri_pos : 0 < printedKdeOptH 1 1 1 1 := by linarith
  have hpri_pow5 : (printedKdeOptH 1 1 1 1) ^ 5 = 4 := by
    unfold printedKdeOptH
    rw [show (4 * 1 / (1 * 1 * 1) : ℝ) = 4 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hamise_pri : kdeAmise 1 1 1 1 (printedKdeOptH 1 1 1 1) =
      2 / printedKdeOptH 1 1 1 1 := by
    unfold kdeAmise
    set h := printedKdeOptH 1 1 1 1
    have hh4 : h ^ 4 = 4 / h := by
      field_simp [hpri_pos.ne']
      linarith [hpri_pow5]
    rw [hh4]
    field_simp [hpri_pos.ne']
    ring
  have hstrict : kdeAmise 1 1 1 1 1 < kdeAmise 1 1 1 1 (printedKdeOptH 1 1 1 1) := by
    rw [hamise_rep, hamise_pri]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hpri_pos]
    -- Show 5 * h < 8 by raising to the 5th power: (5 h)^5 = 3125 * 4 = 12500 < 32768 = 8^5!
    have h5 : (5 * printedKdeOptH 1 1 1 1) ^ 5 < (8 : ℝ) ^ 5 := by
      rw [mul_pow, hpri_pow5]; norm_num
    by_contra hge
    push Not at hge
    have hge5 : (8 : ℝ) ^ 5 ≤ (5 * printedKdeOptH 1 1 1 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    linarith
  rw [hrep]
  refine ⟨rfl, hpri_gt1.ne', hstrict, by norm_num, by norm_num⟩

/-- **Confirmed erratum `e003` (PDF p. 16, Eqs. (74)–(77))**:
1. Eq. (74) drops the factor of `2` in the Gaussian kernel variance exponent (`g/n` instead of
   `g²/n`), disagreeing with exact Eq. (73) for every `g ∈ (0, 1), a ∈ (0, 1), n > 0`:
   at `n = 1, a = 1/2, g = 1/2`, `exactKcfeMSE = 1/4 ≠ 3/8 = printedEq74MSE`.
2. Eq. (75) omits the square root on `μ² + ν²` in the prefactor `2 / (t (μ² + ν²))` instead of
   `2 / (|t| √(μ² + ν²))`: at `t = 1, μ = 2, ν = 0`, `2 / (1 · 4) = 1/2 ≠ 1 = 2 / (1 · √4)`.
3. Eq. (77) evaluates the erroneous MSE to `(1 - a)/n - (1 - a)²/(4 n² a)`, which is
   strictly negative (`-9/8 < 0`) at `n = 1, a = 1/10`, whereas the exact minimum MSE is
   `9/100 > 0`. -/
public theorem erratum_e003_eq74_eq77_gaussian_kcfe_mse_and_bandwidth :
    exactKcfeMSE 1 (1 / 2) (1 / 2) = 1 / 4 ∧
    printedEq74MSE 1 (1 / 2) (1 / 2) = 3 / 8 ∧
    exactKcfeMSE 1 (1 / 2) (1 / 2) ≠ printedEq74MSE 1 (1 / 2) (1 / 2) ∧
    (2 / ((1 : ℝ) * (2 ^ 2 + 0 ^ 2)) ≠ 2 / ((1 : ℝ) * Real.sqrt (2 ^ 2 + 0 ^ 2))) ∧
    printedEq77MSE 1 (1 / 10) = -(9 / 8) ∧
    printedEq77MSE 1 (1 / 10) < 0 ∧
    repairedKcfeMinMSE 1 (1 / 10) = 9 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold exactKcfeMSE; norm_num
  · unfold printedEq74MSE; norm_num
  · unfold exactKcfeMSE printedEq74MSE; norm_num
  · rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · unfold printedEq77MSE; norm_num
  · unfold printedEq77MSE; norm_num
  · unfold repairedKcfeMinMSE; norm_num

/-- **Confirmed erratum `e004` (PDF p. 19 Eqs. (102)–(103), p. 20 Eqs. (107)–(108), and
p. 21 prose above Eq. (121))**:
1. Eq. (103) omits the factor `2 / τ` in the exponential truncation bound, printing
   `(C / (2 π)) exp(-τ μ_max)` instead of `(C / (π τ)) exp(-τ μ_max)`. At `C = 1, τ = 1/2, μ_max = 1`,
   the exact two-sided tail `(1 / (2 π)) · 2 ∫_1^∞ e^{-μ/2} dμ = (2 / π) e^{-1/2}` is strictly
   four times larger than printed Eq. (103) `(1 / (2 π)) e^{-1/2}`.
2. Eqs. (107)–(108) invoke Eq. (103) to assert a state- and `μ_max`-independent "universal
   ceiling" `|ρ(y, y') - ρ_max(y, y')| ≤ 1 / (2 π)`. On the 1-mode harmonic-oscillator ground
   state `|0⟩` at `y = y' = 0` and `μ_max = 1/2`, `ρ₀(0, 0) = 1 / √π > 1/2` while
   `0 ≤ ρ_max(0, 0) = (1 / (2 π)) ∫_{-1/2}^{1/2} exp(-μ²/4) dμ ≤ 1 / (2 π)`, so
   `|ρ₀(0, 0) - ρ_max(0, 0)| ≥ 1/√π - 1/(2π) > 1/(2π)`.
3. On p. 21 above Eq. (121), from `T_μ = n (log n)²` the paper writes `n ≈ T_μ / 4`, dropping
   the `(log n)²` factor: for every `n > exp 2`, `n < T_μ / 4` (and `n / T_μ = 1 / (log n)²`). -/
public theorem erratum_e004_eq103_eq108_truncation_ceiling_and_lambert_w :
    (printedTruncBound 1 (1 / 2) 1 < repairedTruncBound 1 (1 / 2) 1 ∧
      repairedTruncBound 1 (1 / 2) 1 = 4 * printedTruncBound 1 (1 / 2) 1) ∧
    (let ρmax00 : ℝ := (2 * Real.pi)⁻¹ * ∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vacuumCF 1 μ 0
     ρmax00 ≤ (2 * Real.pi)⁻¹ ∧
     (2 * Real.pi)⁻¹ < |vacuumDensityKernel 0 0 - ρmax00|) ∧
    (∀ n : ℝ, Real.exp 2 < n →
      let Tμ := n * (Real.log n) ^ 2
      n < Tμ / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold printedTruncBound repairedTruncBound
    have hexp : 0 < Real.exp (-((1 / 2 : ℝ) * 1)) := Real.exp_pos _
    have hcoeff : 1 / (2 * Real.pi) < 1 / (Real.pi * (1 / 2 : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact mul_lt_mul_of_pos_right hcoeff hexp
  · unfold printedTruncBound repairedTruncBound
    field_simp [hpi.ne']; ring
  · dsimp only
    have hcf_le1 : ∀ μ : ℝ, vacuumCF 1 μ 0 ≤ 1 := fun μ => by
      unfold vacuumCF
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hcont : Continuous (fun μ : ℝ => vacuumCF 1 μ 0) := by
      unfold vacuumCF; fun_prop
    have hint_le : (∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vacuumCF 1 μ 0) ≤ 1 := by
      have h1 := intervalIntegral.integral_mono_on (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (μ := volume) (by norm_num) (hcont.intervalIntegrable _ _) intervalIntegrable_const
        (fun μ _ => hcf_le1 μ)
      have hconst : (∫ _μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) = 1 := by simp; norm_num
      linarith
    have hrmax_le : (2 * Real.pi)⁻¹ * (∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vacuumCF 1 μ 0) ≤
        (2 * Real.pi)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      simpa using this
    refine ⟨hrmax_le, ?_⟩
    have hrho0 : vacuumDensityKernel 0 0 = (Real.sqrt Real.pi)⁻¹ := by
      unfold vacuumDensityKernel; simp
    have hsqrt_lt2 : Real.sqrt Real.pi < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hpi.le hpi4
    have hrho_gt_half : (1 / 2 : ℝ) < (Real.sqrt Real.pi)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr hpi)]
      exact hsqrt_lt2
    have hinv_lt : (2 * Real.pi)⁻¹ < 1 / 6 := by
      rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
      linarith
    rw [hrho0]
    have hdiff_gt : (2 * Real.pi)⁻¹ < (Real.sqrt Real.pi)⁻¹ -
        (2 * Real.pi)⁻¹ * (∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vacuumCF 1 μ 0) := by
      linarith
    exact lt_of_lt_of_le hdiff_gt (le_abs_self _)
  · intro n hn
    dsimp only
    have hn_pos : 0 < n := lt_trans (Real.exp_pos 2) hn
    have hlog_gt2 : 2 < Real.log n := by
      have h1 := Real.log_lt_log (Real.exp_pos 2) hn
      rwa [Real.log_exp] at h1
    have hsq_gt4 : 4 < (Real.log n) ^ 2 := by nlinarith
    nlinarith

end QatlibQuantumMeasurement.Papers.KernelCV25.KernelStateEstimation
