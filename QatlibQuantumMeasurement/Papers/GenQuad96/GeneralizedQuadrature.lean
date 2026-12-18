module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quantum Tomography with Generalized Quadratures

Formalizes the core theoretical results of G. M. D'Ariano, S. Mancini, V. I. Man'ko, and
P. Tombesi, *Reconstructing the density operator by using generalized field quadratures*
(`quant-ph/9606034v1`), covering:

* **Section 1 (`c001`, Secs. 2–3, Eqs. (1)–(22))**:
  - Shift-invariance of the generalized quadrature marginal `w(X, μ, ν, δ) = w(X - δ, μ, ν, 0)`
    (Eqs. (4)–(6)), exact derivation of the thermal-state marginal Eq. (20) from the thermal
    Wigner function Eq. (19), and exact `z`-independent Fourier inversion Eqs. (7)–(8) recovering
    `W_Λ(q, p)` for every `z ≠ 0` and `Λ > 0` (specializing to the vacuum state at `Λ = 1`);
  - Exact coherent-state matrix element of the invariant kernel `K̂_{μ,ν}` (Eqs. (10)–(11)) and
    rigorous iterated Bochner-integral reconstruction of the thermal-state coherent-state matrix
    element Eq. (21), matching the Fock-series thermal state Eq. (22) and the harmonic-oscillator
    ground state Eq. (15);
  - Repaired Fock-state kernel matrix element (repaired Eq. (12)) proved for all `n, d : ℕ` via
    exact normal-ordered power-series coefficients, coordinate-representation shift-phase group
    law (Eq. (13)), and repaired Schrödinger-cat coherent matrix element (Eq. (16) & repaired
    Eq. (18)).
* **Section 2 (`c002`, Secs. 4–7, Eqs. (23)–(56))**:
  - Exact `z = 1` specialization of `K̂_{μ,ν}` to Eq. (26), polar reduction `μ = -r cos φ,
    ν = -r sin φ` to the standard optical homodyne kernel Eq. (27)–(30), squeezed pre-amplification
    realization Eqs. (46)–(48), and two-mode heterodyne quadrature coefficients Eqs. (49)–(51);
  - Exact `ISp(4, ℝ)` two-mode symplectic form `σ` (Eq. (32)): `σᵀ = -σ`, `σ² = -I`, `det σ = 1`,
    group closure of `Λ σ Λᵀ = σ` preserving canonical commutators, exact two-mode Gaussian
    marginal variance `v = (μ⃗, ν⃗) M (μ⃗, ν⃗)ᵀ` (Eqs. (52)–(54)), and two-mode Schrödinger-cat
    normalization `N_±` (Eqs. (55)–(56)).
* **Section 3 (Confirmed source errata witnesses `e001`–`e003`, strictly separated)**:
  - `e001` (PDF p. 5, Eq. (12)): swaps the exponents `l` and `l + d` on `-(z/√2)(ν - i μ)` and
    `(z/√2)(ν + i μ)`, negating `⟨1|K̂_{0,1}|0⟩` relative to the exact normal-ordered kernel
    Eq. (10);
  - `e002` (PDF p. 5 Eq. (14) & p. 6 Eq. (18)): Eq. (14) prints `[π(μ + ν)]^{-1/2}` instead of
    `[π(μ² + ν²)]^{-1/2}` (singular at `μ + ν = 0` and integrating to `√2 ≠ 1` at `(2, 0)`), and
    Eq. (18) omits the factor `1/2` in the denominator (giving `2 ≠ 1` at `a = b = α = β = 0`);
  - `e003` (PDF p. 14, Eq. (57)): prints `± W_{(-A,-A)}` instead of `+ W_{(-A,-A)}`, making the
    odd two-mode cat Wigner integral strictly negative (`-2 N_-² e^{-2‖A‖²} < 0 ≠ 1`).
-/

namespace QatlibQuantumMeasurement.Papers.GenQuad96

open MeasureTheory
open scoped Matrix

/-! ### Helper Gaussian Integrals -/

private lemma cexp_gaussian_integral {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (∫ x : ℝ, Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) + b * (x : ℂ))) =
      (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (b ^ 2 / (4 * (a : ℂ))) := by
  have hre : (-(a : ℂ)).re < 0 := by simpa using ha
  have h := integral_cexp_quadratic hre b 0
  have hsimp : (fun x : ℝ => Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) + b * (x : ℂ))) =
      fun x : ℝ => Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + b * (x : ℂ) + 0) := by
    ext x; congr 1; ring
  rw [hsimp, h]
  have hsqrt : ((Real.pi : ℂ) / -(-(a : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow]
    have hnonneg : 0 ≤ Real.pi / a := div_nonneg (le_of_lt Real.pi_pos) (le_of_lt ha)
    rw [← Complex.ofReal_div, Complex.ofReal_cpow hnonneg]
    norm_num
  rw [hsqrt]
  congr 2
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  field_simp [ha0]
  ring

private lemma cexp_fourier_gaussian {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Real.exp (-(a * x ^ 2))) =
      (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (-(((ω ^ 2 / (4 * a) : ℝ) : ℂ))) := by
  have heq : (fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
      (Real.exp (-(a * x ^ 2)) : ℂ)) =
      fun x : ℝ => Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) + (Complex.I * (ω : ℂ)) * (x : ℂ)) := by
    ext x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h := cexp_gaussian_integral ha (Complex.I * (ω : ℂ))
  rw [heq, h]
  congr 2
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  push_cast
  field_simp [ha0]
  rw [Complex.I_sq]
  ring

/-! ### Section 1: Generalized Quadratures, Thermal/Ground Marginal & Invariant Kernel (`c001`, Eqs. (1)–(22)) -/

/-- Thermal-state Wigner function `W_Λ(q, p) = 2 Λ exp(-Λ (q² + p²))` of Eq. (19) in
`quant-ph/9606034v1` (normalized to `∫ dq dp W_Λ(q, p) / (2π) = 1`), with `Λ = tanh(ℏω / (2kT))`.
Setting `Λ = 1` gives the harmonic-oscillator ground-state Wigner function `2 exp(-(q² + p²))`. -/
public noncomputable def thermalWigner (Λ q p : ℝ) : ℝ :=
  2 * Λ * Real.exp (-(Λ * (q ^ 2 + p ^ 2)))

/-- Repaired generalized-quadrature marginal distribution `w_Λ(x, μ, ν)` of Eq. (20) (and repaired
Eq. (14) at `Λ = 1`) in `quant-ph/9606034v1`:
`w_Λ(x, μ, ν) = √(Λ / (π (μ² + ν²))) exp(-Λ x² / (μ² + ν²))`. -/
public noncomputable def thermalMarginal (Λ x μ ν : ℝ) : ℝ :=
  Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) * Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2)))

/-- Coherent-state matrix element `⟨α | K̂_{μ,ν}(x; z) | β⟩` of Eq. (11) in `quant-ph/9606034v1`. -/
public noncomputable def coherentKernel (z x μ ν : ℝ) (α β : ℂ) : ℂ :=
  (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
    Complex.exp (-((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ)) * star α) *
    Complex.exp (((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ)) * β) *
    Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
    Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β)

/-- Repaired Fock-state matrix element `⟨n + d | K̂_{μ,ν}(x; z) | n⟩` derived from Eq. (10) in
`quant-ph/9606034v1`: the creation operator `a†` carries exponent `l + d` and the annihilation
operator `a` carries exponent `l` (repairing the swapped exponents in printed p. 5 Eq. (12)). -/
public noncomputable def fockKernelRepaired (z x μ ν : ℝ) (n d : ℕ) : ℂ :=
  let A : ℂ := -((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ))
  let B : ℂ := ((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ))
  (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ) - (((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
    (Real.sqrt ((Nat.factorial n * Nat.factorial (n + d) : ℕ) : ℝ) : ℂ) *
    ∑ l ∈ Finset.range (n + 1),
      A ^ (l + d) * B ^ l /
        ((Nat.factorial (n - l) : ℂ) * (Nat.factorial (l + d) : ℂ) * (Nat.factorial l : ℂ))

/-- Printed Fock-state matrix element of p. 5 Eq. (12) in `quant-ph/9606034v1`, which swaps the
exponents `l` and `l + d` on `-(z/√2)(ν - i μ)` and `(z/√2)(ν + i μ)`. -/
public noncomputable def fockKernelPrinted (z x μ ν : ℝ) (n d : ℕ) : ℂ :=
  let A : ℂ := -((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ))
  let B : ℂ := ((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ))
  (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ) - (((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
    (Real.sqrt ((Nat.factorial n * Nat.factorial (n + d) : ℕ) : ℝ) : ℂ) *
    ∑ l ∈ Finset.range (n + 1),
      A ^ l * B ^ (l + d) /
        ((Nat.factorial (n - l) : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (l + d) : ℂ))

/-- Eqs. (4)–(8) and (19)–(20) of `quant-ph/9606034v1`:
(1) Shift reduction Eqs. (4)–(6): the phase `e^{-i k (X - μ q - ν p - δ)}` depends on `(X, δ)` only
    through the shifted coordinate `x = X - δ`;
(2) Exact thermal marginal derivation Eq. (20): for `Λ > 0` and `μ ≠ 0`, integrating
    `(2π |μ|)⁻¹ W_Λ((x - ν p)/μ, p)` over `p ∈ ℝ` yields `thermalMarginal Λ x μ ν`, which is a
    normalized probability density in `x`;
(3) Exact `z`-independent Fourier inversion Eqs. (7)–(8): for every `z ≠ 0`, `Λ > 0`, and
    `(q, p) ∈ ℝ²`, the iterated `x, μ, ν` Fourier transform of `thermalMarginal Λ x μ ν` multiplied
    by `z²` equals `(2π) W_Λ(q, p)` identically (showing overcomplete `z`-invariance). -/
public theorem marginal_to_wigner_fourier_inversion_eq6_eq8 :
    (∀ k X μ ν δ q p : ℝ,
      Complex.exp (-Complex.I * (k : ℂ) * ((X - μ * q - ν * p - δ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * (((X - δ) - μ * q - ν * p : ℝ) : ℂ))) ∧
    (∀ {Λ μ : ℝ} (_ : 0 < Λ) (_ : μ ≠ 0) (x ν : ℝ),
      (2 * Real.pi * |μ|)⁻¹ * ∫ p : ℝ, thermalWigner Λ ((x - ν * p) / μ) p =
        thermalMarginal Λ x μ ν) ∧
    (∀ {Λ : ℝ} (_ : 0 < Λ) {μ ν : ℝ} (_ : 0 < μ ^ 2 + ν ^ 2),
      ∫ x : ℝ, thermalMarginal Λ x μ ν = 1) ∧
    (∀ {Λ z : ℝ} (_ : 0 < Λ) (_ : z ≠ 0) (q p : ℝ),
      ((z ^ 2 : ℝ) : ℂ) *
        ∫ μ : ℝ, ∫ ν : ℝ,
          Complex.exp (Complex.I * (z : ℂ) * ((μ * q + ν * p : ℝ) : ℂ)) *
            (∫ x : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
              (thermalMarginal Λ x μ ν : ℂ)) =
        ((2 * Real.pi * thermalWigner Λ q p : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k X μ ν δ q p
    congr 1; push_cast; ring
  · intro Λ μ hΛ hμ x ν
    have hr2 : 0 < μ ^ 2 + ν ^ 2 := by nlinarith [sq_pos_of_ne_zero hμ, sq_nonneg ν]
    have ha : 0 < Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2 := div_pos (mul_pos hΛ hr2) (sq_pos_of_ne_zero hμ)
    have hsplit : ∀ p : ℝ,
        thermalWigner Λ ((x - ν * p) / μ) p =
          (2 * Λ * Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2)))) *
            Real.exp (-(Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2) * (p - x * ν / (μ ^ 2 + ν ^ 2)) ^ 2) := by
      intro p
      unfold thermalWigner
      rw [mul_assoc (2 * Λ), ← Real.exp_add]
      congr 2
      have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
      have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
      field_simp [hμ, hμ2, hr2']
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hshift :
        (∫ p : ℝ, Real.exp (-(Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2) * (p - x * ν / (μ ^ 2 + ν ^ 2)) ^ 2)) =
        ∫ u : ℝ, Real.exp (-(Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2) * u ^ 2) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ => Real.exp (-(Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2) * u ^ 2)) _
    rw [hshift, integral_gaussian (Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2)]
    unfold thermalMarginal
    have hsqrt_simp :
        Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2)) =
          |μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2))) := by
      have h1 : Real.pi / (Λ * (μ ^ 2 + ν ^ 2) / μ ^ 2) =
          μ ^ 2 * (Real.pi / (Λ * (μ ^ 2 + ν ^ 2))) := by
        have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
        have hden : Λ * (μ ^ 2 + ν ^ 2) ≠ 0 := ne_of_gt (mul_pos hΛ hr2)
        field_simp [hμ2, hden]
      rw [h1, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
    rw [hsqrt_simp]
    have habs : |μ| ≠ 0 := abs_ne_zero.mpr hμ
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
    have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
    have hsq_rel :
        (2 * Real.pi * |μ|)⁻¹ * (2 * Λ * (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2))))) =
          Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) := by
      have hLHS_pos : 0 < (2 * Real.pi * |μ|)⁻¹ * (2 * Λ * (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2))))) := by
        positivity
      have hRHS_pos : 0 < Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) := by positivity
      have hsq :
          ((2 * Real.pi * |μ|)⁻¹ * (2 * Λ * (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2)))))) ^ 2 =
            (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2)))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [habs, hpi, hΛ0, hr2']
      nlinarith [sq_nonneg ((2 * Real.pi * |μ|)⁻¹ * (2 * Λ * (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2))))) -
        Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))))]
    calc
      (2 * Real.pi * |μ|)⁻¹ *
          (2 * Λ * Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2))) *
            (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2)))))
        = ((2 * Real.pi * |μ|)⁻¹ * (2 * Λ * (|μ| * Real.sqrt (Real.pi / (Λ * (μ ^ 2 + ν ^ 2)))))) *
            Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2))) := by ring
      _ = Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) *
            Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2))) := by rw [hsq_rel]
  · intro Λ hΛ μ ν hr2
    unfold thermalMarginal
    have ha : 0 < Λ / (μ ^ 2 + ν ^ 2) := div_pos hΛ hr2
    have hfun : (fun x : ℝ => Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) *
        Real.exp (-(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2)))) =
      fun x => Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) *
        Real.exp (-(Λ / (μ ^ 2 + ν ^ 2)) * x ^ 2) := by
      ext x; congr 2; ring
    rw [hfun, integral_const_mul, integral_gaussian (Λ / (μ ^ 2 + ν ^ 2))]
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Λ / (Real.pi * (μ ^ 2 + ν ^ 2)) * (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) = 1 := by
      have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
      field_simp [hΛ0, hpi, hr2']
    rw [h1, Real.sqrt_one]
  · intro Λ z hΛ hz q p
    -- Step 1: exact `x`-Fourier integral for every `(μ, ν) ≠ (0, 0)` (holds for all `μ ≠ 0` or `ν ≠ 0`)
    have hx_int : ∀ μ ν : ℝ, 0 < μ ^ 2 + ν ^ 2 →
        (∫ x : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) * (thermalMarginal Λ x μ ν : ℂ)) =
          Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))) := by
      intro μ ν hr2
      have ha : 0 < Λ / (μ ^ 2 + ν ^ 2) := div_pos hΛ hr2
      have hrew : (fun x : ℝ => Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
          (thermalMarginal Λ x μ ν : ℂ)) =
        fun x : ℝ => (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
          (Complex.exp (Complex.I * ((-z : ℝ) : ℂ) * (x : ℂ)) *
            Complex.ofReal (Real.exp (-((Λ / (μ ^ 2 + ν ^ 2)) * x ^ 2)))) := by
        ext x
        unfold thermalMarginal
        have he1 : -Complex.I * (z : ℂ) * (x : ℂ) = Complex.I * ((-z : ℝ) : ℂ) * (x : ℂ) := by
          push_cast; ring
        have he2 : -(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2)) = -((Λ / (μ ^ 2 + ν ^ 2)) * x ^ 2) := by ring
        rw [Complex.ofReal_mul, he1, he2]; ring
      rw [hrew, integral_const_mul, cexp_fourier_gaussian ha (-z)]
      have hnorm : (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
          (Real.sqrt (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        have h1 : Λ / (Real.pi * (μ ^ 2 + ν ^ 2)) * (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) = 1 := by
          have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
          field_simp [hΛ0, hpi, hr2']
        rw [h1, Real.sqrt_one, Complex.ofReal_one]
      rw [← mul_assoc, hnorm, one_mul]
      congr 2
      have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
      have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
      field_simp [hΛ0, hr2']
    -- Step 2: for every `μ ≠ 0`, `μ² + ν² > 0` for all `ν : ℝ`, so evaluate inner `ν`-integral
    have hA : 0 < z ^ 2 / (4 * Λ) := div_pos (sq_pos_of_ne_zero hz) (by positivity)
    have hnu_int : ∀ μ : ℝ, μ ≠ 0 →
        (∫ ν : ℝ, Complex.exp (Complex.I * (z : ℂ) * ((μ * q + ν * p : ℝ) : ℂ)) *
          (∫ x : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
            (thermalMarginal Λ x μ ν : ℂ))) =
        (Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
          Complex.exp (-(((Λ * p ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((z * q : ℝ) : ℂ) * (μ : ℂ)) *
            (Real.exp (-((z ^ 2 / (4 * Λ)) * μ ^ 2)) : ℂ)) := by
      intro μ hμ
      have hpt : ∀ ν : ℝ,
          Complex.exp (Complex.I * (z : ℂ) * ((μ * q + ν * p : ℝ) : ℂ)) *
            (∫ x : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
              (thermalMarginal Λ x μ ν : ℂ)) =
          (Complex.exp (Complex.I * ((z * q : ℝ) : ℂ) * (μ : ℂ)) *
            (Real.exp (-((z ^ 2 / (4 * Λ)) * μ ^ 2)) : ℂ)) *
            (Complex.exp (Complex.I * ((z * p : ℝ) : ℂ) * (ν : ℂ)) *
              (Real.exp (-((z ^ 2 / (4 * Λ)) * ν ^ 2)) : ℂ)) := by
        intro ν
        have hr2 : 0 < μ ^ 2 + ν ^ 2 := by nlinarith [sq_pos_of_ne_zero hμ, sq_nonneg ν]
        rw [hx_int μ ν hr2]
        rw [Complex.ofReal_exp, Complex.ofReal_exp]
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hpt]
      rw [integral_const_mul, cexp_fourier_gaussian hA (z * p)]
      have hexp : (z * p) ^ 2 / (4 * (z ^ 2 / (4 * Λ))) = Λ * p ^ 2 := by
        have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
        have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
        field_simp [hΛ0, hz2]
      rw [hexp]; ring
    -- Replace outer `μ`-integral a.e. using `{0}` has measure 0
    have hae : ∀ᵐ μ : ℝ,
        (∫ ν : ℝ, Complex.exp (Complex.I * (z : ℂ) * ((μ * q + ν * p : ℝ) : ℂ)) *
          (∫ x : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (x : ℂ)) *
            (thermalMarginal Λ x μ ν : ℂ))) =
        (Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
          Complex.exp (-(((Λ * p ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((z * q : ℝ) : ℂ) * (μ : ℂ)) *
            (Real.exp (-((z ^ 2 / (4 * Λ)) * μ ^ 2)) : ℂ)) := by
      have hne0 : ∀ᵐ μ : ℝ, μ ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have hset : {μ : ℝ | ¬μ ≠ 0} = ({0} : Set ℝ) := by ext μ; simp
        rw [hset]; simp
      exact hne0.mono fun μ hμ => hnu_int μ hμ
    rw [integral_congr_ae hae, integral_const_mul, cexp_fourier_gaussian hA (z * q)]
    have hexp_q : (z * q) ^ 2 / (4 * (z ^ 2 / (4 * Λ))) = Λ * q ^ 2 := by
      have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      field_simp [hΛ0, hz2]
    rw [hexp_q]
    unfold thermalWigner
    have hsq_rt :
        (Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
          (Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) =
        ((4 * Real.pi * Λ / z ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      congr 1
      have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      field_simp [hΛ0, hz2]
    calc
      ((z ^ 2 : ℝ) : ℂ) *
          ((Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
            Complex.exp (-(((Λ * p ^ 2 : ℝ) : ℂ))) *
            ((Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
              Complex.exp (-(((Λ * q ^ 2 : ℝ) : ℂ)))))
        = ((z ^ 2 : ℝ) : ℂ) *
            ((Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ) *
              (Real.sqrt (Real.pi / (z ^ 2 / (4 * Λ))) : ℂ)) *
            (Complex.exp (-(((Λ * p ^ 2 : ℝ) : ℂ))) * Complex.exp (-(((Λ * q ^ 2 : ℝ) : ℂ)))) := by
          ring
      _ = ((z ^ 2 : ℝ) : ℂ) * ((4 * Real.pi * Λ / z ^ 2 : ℝ) : ℂ) *
            Complex.exp (-(((Λ * (q ^ 2 + p ^ 2) : ℝ) : ℂ))) := by
          rw [hsq_rt, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = ((2 * Real.pi * (2 * Λ * Real.exp (-(Λ * (q ^ 2 + p ^ 2)))) : ℝ) : ℂ) := by
          have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
          have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzC
          push_cast
          field_simp [hz2, hzC]
          ring

/-- Eqs. (11), (15), (21), and (22) of `quant-ph/9606034v1`:
(1) For every `Λ > 0`, `z ≠ 0`, and coherent-state amplitudes `α, β ∈ ℂ`, the iterated
    tomographic reconstruction `∫ dμ ∫ dν (∫ dx w_Λ(x, μ, ν) ⟨α | K̂_{μ,ν} | β⟩)` evaluates
    identically (independent of `z`) to Eq. (21):
    `(2 Λ / (1 + Λ)) exp(((1 - Λ)/(1 + Λ)) α* β - |α|²/2 - |β|²/2)`;
(2) Specializing to the harmonic-oscillator ground state (`Λ = 1`) recovers Eq. (15):
    `exp(-|α|²/2 - |β|²/2) = ⟨α|0⟩⟨0|β⟩`;
(3) Setting `Λ = tanh(β_T / 2)` (`β_T = ℏω / (k T) > 0`), Eq. (21) equals the exact Fock-series
    thermal matrix element Eq. (22):
    `∑'_{n=0}^∞ (1 - e^{-β_T}) e^{-n β_T} ⟨α|n⟩⟨n|β⟩`. -/
public theorem coherent_kernel_and_gaussian_reconstruction_eq11_eq15_eq21_eq22 :
    (∀ {Λ z : ℝ} (_ : 0 < Λ) (_ : z ≠ 0) (α β : ℂ),
      (∫ μ : ℝ, ∫ ν : ℝ, ∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
        (((2 * Λ / (1 + Λ) : ℝ) : ℂ)) *
          Complex.exp ((((1 - Λ) / (1 + Λ) : ℝ) : ℂ) * star α * β -
            (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)))) ∧
    (∀ {z : ℝ} (_ : z ≠ 0) (α β : ℂ),
      (∫ μ : ℝ, ∫ ν : ℝ, ∫ x : ℝ, (thermalMarginal 1 x μ ν : ℂ) * coherentKernel z x μ ν α β) =
        Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)))) ∧
    (∀ {βT : ℝ} (_ : 0 < βT) (α β : ℂ),
      let Λ := Real.tanh (βT / 2)
      (((2 * Λ / (1 + Λ) : ℝ) : ℂ)) *
        Complex.exp ((((1 - Λ) / (1 + Λ) : ℝ) : ℂ) * star α * β -
          (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) =
      ∑' n : ℕ, (((1 - Real.exp (-βT)) * Real.exp (-(n : ℝ) * βT) : ℝ) : ℂ) *
        (Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ))) * (star α) ^ n / Real.sqrt (Nat.factorial n)) *
        (Complex.exp (-(((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) * β ^ n / Real.sqrt (Nat.factorial n))) := by
  have hmain : ∀ {Λ z : ℝ}, 0 < Λ → z ≠ 0 → ∀ α β : ℂ,
      (∫ μ : ℝ, ∫ ν : ℝ, ∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
        (((2 * Λ / (1 + Λ) : ℝ) : ℂ)) *
          Complex.exp ((((1 - Λ) / (1 + Λ) : ℝ) : ℂ) * star α * β -
            (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) := by
    intro Λ z hΛ hz α β
    have hA : 0 < z ^ 2 * (1 + Λ) / (4 * Λ) := by positivity
    -- Step 1: evaluate `x`-integral for any `(μ, ν)` with `μ² + ν² > 0`
    have hx_eval : ∀ μ ν : ℝ, 0 < μ ^ 2 + ν ^ 2 →
        (∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
          ((((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β)) *
          Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (μ : ℂ) ^ 2) +
            (Complex.I * ((z / Real.sqrt 2 : ℝ) : ℂ) * (star α + β)) * (μ : ℂ)) *
          Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (ν : ℂ) ^ 2) +
            (((z / Real.sqrt 2 : ℝ) : ℂ) * (β - star α)) * (ν : ℂ)) := by
      intro μ ν hr2
      have ha : 0 < Λ / (μ ^ 2 + ν ^ 2) := div_pos hΛ hr2
      let C : ℂ :=
        (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
        Complex.exp (-((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ)) * star α) *
        Complex.exp (((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ)) * β) *
        Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
        Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β)
      have hfac : (fun x : ℝ => (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
          fun x : ℝ => (C * (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ)) *
            (Complex.exp (Complex.I * ((-z : ℝ) : ℂ) * (x : ℂ)) *
              Complex.ofReal (Real.exp (-((Λ / (μ ^ 2 + ν ^ 2)) * x ^ 2)))) := by
        ext x
        unfold thermalMarginal coherentKernel
        dsimp only [C]
        have he1 : -Complex.I * (z : ℂ) * (x : ℂ) = Complex.I * ((-z : ℝ) : ℂ) * (x : ℂ) := by
          push_cast; ring
        have he2 : -(Λ * x ^ 2 / (μ ^ 2 + ν ^ 2)) = -((Λ / (μ ^ 2 + ν ^ 2)) * x ^ 2) := by ring
        rw [Complex.ofReal_mul, he1, he2]; ring
      rw [hfac, integral_const_mul, cexp_fourier_gaussian ha (-z)]
      have hnorm : (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
          (Real.sqrt (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        have h1 : Λ / (Real.pi * (μ ^ 2 + ν ^ 2)) * (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) = 1 := by
          have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
          field_simp [hΛ0, hpi, hr2']
        rw [h1, Real.sqrt_one, Complex.ofReal_one]
      have hC_mul :
          C * (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
            ((Real.sqrt (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) : ℂ) *
              Complex.exp (-((((-z) ^ 2 / (4 * (Λ / (μ ^ 2 + ν ^ 2))) : ℝ) : ℂ)))) =
          C * Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))) := by
        have hexp : (-z) ^ 2 / (4 * (Λ / (μ ^ 2 + ν ^ 2))) = z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) := by
          have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
          have hr2' : μ ^ 2 + ν ^ 2 ≠ 0 := ne_of_gt hr2
          field_simp [hΛ0, hr2']
        rw [hexp]
        calc
          C * (Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
              ((Real.sqrt (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) : ℂ) *
                Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))))
            = C * ((Real.sqrt (Λ / (Real.pi * (μ ^ 2 + ν ^ 2))) : ℂ) *
                (Real.sqrt (Real.pi / (Λ / (μ ^ 2 + ν ^ 2))) : ℂ)) *
                Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))) := by ring
          _ = C * Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))) := by
              rw [hnorm, mul_one]
      rw [hC_mul]
      dsimp only [C]
      have hreord :
          (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
              Complex.exp (-((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ)) * star α) *
              Complex.exp (((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ)) * β) *
              Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
              Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β) *
              Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ))) =
          ((((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
              Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β)) *
            (Complex.exp (-((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) - Complex.I * (μ : ℂ)) * star α) *
              Complex.exp (((z / Real.sqrt 2 : ℝ) : ℂ) * ((ν : ℂ) + Complex.I * (μ : ℂ)) * β) *
              Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / 4 : ℝ) : ℂ))) *
              Complex.exp (-(((z ^ 2 * (μ ^ 2 + ν ^ 2) / (4 * Λ) : ℝ) : ℂ)))) := by ring
      rw [hreord]
      rw [mul_assoc ((((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
        Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β))]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hΛ0 : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΛ)
      push_cast
      field_simp [hΛ0]
      ring
    -- Step 2: evaluate `ν`-integral for every `μ ≠ 0`
    let pref : ℂ := (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
      Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β)
    let bμ : ℂ := Complex.I * ((z / Real.sqrt 2 : ℝ) : ℂ) * (star α + β)
    let bν : ℂ := ((z / Real.sqrt 2 : ℝ) : ℂ) * (β - star α)
    have hnu_eval : ∀ μ : ℝ, μ ≠ 0 →
        (∫ ν : ℝ, ∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
          (pref * (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
            Complex.exp (bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)))) *
          Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (μ : ℂ) ^ 2) + bμ * (μ : ℂ)) := by
      intro μ hμ
      have hpt : ∀ ν : ℝ,
          (∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
            (pref * Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (μ : ℂ) ^ 2) + bμ * (μ : ℂ))) *
              Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (ν : ℂ) ^ 2) + bν * (ν : ℂ)) := by
        intro ν
        have hr2 : 0 < μ ^ 2 + ν ^ 2 := by nlinarith [sq_pos_of_ne_zero hμ, sq_nonneg ν]
        exact hx_eval μ ν hr2
      simp_rw [hpt]
      rw [integral_const_mul, cexp_gaussian_integral hA bν]
      ring
    have hae : ∀ᵐ μ : ℝ,
        (∫ ν : ℝ, ∫ x : ℝ, (thermalMarginal Λ x μ ν : ℂ) * coherentKernel z x μ ν α β) =
          (pref * (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
            Complex.exp (bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)))) *
          Complex.exp (-(((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ) * (μ : ℂ) ^ 2) + bμ * (μ : ℂ)) := by
      have hne0 : ∀ᵐ μ : ℝ, μ ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have hset : {μ : ℝ | ¬μ ≠ 0} = ({0} : Set ℝ) := by ext μ; simp
        rw [hset]; simp
      exact hne0.mono fun μ hμ => hnu_eval μ hμ
    rw [integral_congr_ae hae, integral_const_mul, cexp_gaussian_integral hA bμ]
    -- Step 3: simplify prefactor and exponent to Eq. (21)
    have hsq_rt :
        (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
          (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) =
        ((4 * Real.pi * Λ / (z ^ 2 * (1 + Λ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      congr 1
      have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
      have h1Λ : 1 + Λ ≠ 0 := by linarith
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      field_simp [hΛ0, h1Λ, hz2]
    have hpref_mul :
        (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) * ((4 * Real.pi * Λ / (z ^ 2 * (1 + Λ)) : ℝ) : ℂ) =
          (((2 * Λ / (1 + Λ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have h1Λ : 1 + Λ ≠ 0 := by linarith
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      field_simp [hpi, h1Λ, hz2]
      ring
    have hexp_comb :
        (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β) +
          bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)) +
          bμ ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)) =
        ((((1 - Λ) / (1 + Λ) : ℝ) : ℂ) * star α * β -
          (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) := by
      dsimp only [bμ, bν]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hΛ0 : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΛ)
      have h1Λ : (1 + (Λ : ℂ)) ≠ 0 := by
        have : (1 + (Λ : ℂ)) = ((1 + Λ : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzC
      have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      have hb2 :
          bν ^ 2 + bμ ^ 2 = -((2 : ℂ) * (z : ℂ) ^ 2 * star α * β) := by
        dsimp only [bμ, bν]
        push_cast
        have h1 : ((z : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (z : ℂ) ^ 2 / 2 := by
          rw [div_pow, hsq2]
        calc
          ((z : ℂ) / (Real.sqrt 2 : ℂ) * (β - star α)) ^ 2 +
              (Complex.I * ((z : ℂ) / (Real.sqrt 2 : ℂ)) * (star α + β)) ^ 2
            = ((z : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 *
                ((β - star α) ^ 2 + Complex.I ^ 2 * (star α + β) ^ 2) := by ring
          _ = ((z : ℂ) ^ 2 / 2) * ((β - star α) ^ 2 + (-1) * (star α + β) ^ 2) := by
              rw [h1, Complex.I_sq]
          _ = -((2 : ℂ) * (z : ℂ) ^ 2 * star α * β) := by ring
      have hsum_div :
          bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)) +
            bμ ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)) =
          (bν ^ 2 + bμ ^ 2) / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)) := (add_div _ _ _).symm
      rw [add_assoc, hsum_div, hb2]
      push_cast
      field_simp [hΛ0, h1Λ, hz2, hzC]
      ring
    dsimp only [pref]
    calc
      (((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β) *
          (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
          Complex.exp (bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ))) *
          ((Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
            Complex.exp (bμ ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ))))
        = ((((z ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
            ((Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ) *
              (Real.sqrt (Real.pi / (z ^ 2 * (1 + Λ) / (4 * Λ))) : ℂ))) *
          (Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + star α * β) *
            Complex.exp (bν ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ))) *
            Complex.exp (bμ ^ 2 / (4 * ((z ^ 2 * (1 + Λ) / (4 * Λ) : ℝ) : ℂ)))) := by ring
      _ = (((2 * Λ / (1 + Λ) : ℝ) : ℂ)) *
            Complex.exp ((((1 - Λ) / (1 + Λ) : ℝ) : ℂ) * star α * β -
              (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) := by
          rw [hsq_rt, hpref_mul, ← Complex.exp_add, ← Complex.exp_add, hexp_comb]
  refine ⟨hmain, ?_, ?_⟩
  · intro z hz α β
    have h1 := hmain zero_lt_one hz α β
    rw [h1]
    norm_num
  · intro βT hβT α β
    dsimp only
    have htanh : Real.tanh (βT / 2) = (1 - Real.exp (-βT)) / (1 + Real.exp (-βT)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (-(βT / 2)) * Real.exp (-(βT / 2)) = Real.exp (-βT) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul2 : Real.exp (βT / 2) * Real.exp (-(βT / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hden1 : Real.exp (βT / 2) + Real.exp (-(βT / 2)) ≠ 0 := by positivity
      have hden2 : 1 + Real.exp (-βT) ≠ 0 := by positivity
      field_simp [hden1, hden2]
      calc
        (Real.exp (βT / 2) - Real.exp (-(βT / 2))) * (1 + Real.exp (-βT))
          = (Real.exp (βT / 2) - Real.exp (-(βT / 2))) *
              (Real.exp (βT / 2) * Real.exp (-(βT / 2)) + Real.exp (-(βT / 2)) * Real.exp (-(βT / 2))) := by
            rw [hmul2, hmul]
        _ = (Real.exp (βT / 2) * Real.exp (-(βT / 2)) - Real.exp (-(βT / 2)) * Real.exp (-(βT / 2))) *
              (Real.exp (βT / 2) + Real.exp (-(βT / 2))) := by ring
        _ = (1 - Real.exp (-βT)) * (Real.exp (βT / 2) + Real.exp (-(βT / 2))) := by
            rw [hmul2, hmul]
        _ = (Real.exp (βT / 2) + Real.exp (-(βT / 2))) * (1 - Real.exp (-βT)) := mul_comm _ _
    have h1 : 2 * Real.tanh (βT / 2) / (1 + Real.tanh (βT / 2)) = 1 - Real.exp (-βT) := by
      rw [htanh]
      have hden : 1 + Real.exp (-βT) ≠ 0 := by positivity
      field_simp [hden]; ring
    have h2 : (1 - Real.tanh (βT / 2)) / (1 + Real.tanh (βT / 2)) = Real.exp (-βT) := by
      rw [htanh]
      have hden : 1 + Real.exp (-βT) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [h1, h2]
    have hterm : ∀ n : ℕ,
        (((1 - Real.exp (-βT)) * Real.exp (-(n : ℝ) * βT) : ℝ) : ℂ) *
          (Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ))) * (star α) ^ n / Real.sqrt (Nat.factorial n)) *
          (Complex.exp (-(((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) * β ^ n / Real.sqrt (Nat.factorial n)) =
        ((((1 - Real.exp (-βT) : ℝ) : ℂ) *
          Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))))) *
          (((Real.exp (-βT) : ℂ) * star α * β) ^ n / (Nat.factorial n : ℂ)) := by
      intro n
      have hsq : ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) * ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) =
          (Nat.factorial n : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have hexp_n : Complex.exp (-(n : ℂ) * (βT : ℂ)) = Complex.exp (-(βT : ℂ)) ^ n := by
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hfac_ne : ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))))
      have hnat_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      rw [hexp_n, sub_eq_add_neg (-(↑‖α‖ ^ 2 / 2 : ℂ)), Complex.exp_add]
      field_simp [hfac_ne, hnat_ne]
      rw [show (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ^ 2 = (Nat.factorial n : ℂ) by
        rw [sq]; exact hsq]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left]
    have htsum_exp :
        (∑' n : ℕ, ((Real.exp (-βT) : ℂ) * star α * β) ^ n / (Nat.factorial n : ℂ)) =
          Complex.exp ((Real.exp (-βT) : ℂ) * star α * β) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [htsum_exp]
    calc
      ((1 - Real.exp (-βT) : ℝ) : ℂ) *
          Complex.exp ((Real.exp (-βT) : ℂ) * star α * β -
            (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)))
        = ((1 - Real.exp (-βT) : ℝ) : ℂ) *
            (Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) *
              Complex.exp ((Real.exp (-βT) : ℂ) * star α * β)) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = ((1 - Real.exp (-βT) : ℝ) : ℂ) *
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ))) *
            Complex.exp ((Real.exp (-βT) : ℂ) * star α * β) := by ring

/-- Repaired Eq. (12), Eq. (13), Eq. (16), and repaired Eq. (18) of `quant-ph/9606034v1`:
(1) Normal-ordered Fock matrix element (repaired Eq. (12)): for every `n, d : ℕ` and `A, B : ℂ`,
    extracting the `(α*)^{n+d} β^n` coefficient from `exp(A α*) exp(B β) exp(α* β)` yields
    `∑_{l=0}^n A^{l+d} B^l / ((n - l)! (l + d)! l!)`, confirming that `fockKernelRepaired` matches
    Eq. (10) in the Fock basis (with `A` raised to `l + d` and `B` raised to `l`);
(2) Coordinate-basis kernel composition Eq. (13): the phase-shift operator
    `K_coord(z, μ, ν)(q', q'') = exp(i z² μ ν / 2 + i z μ q') δ(q'' - z ν - q')` obeys the
    Weyl–Heisenberg one-parameter composition law in `z` (`z₁ + z₂`);
(3) Repaired Schrödinger-cat coherent matrix element (Eq. (16) & repaired Eq. (18)): for real
    `a, b` and `|Ψ⟩ = (|a+ib⟩ + |a-ib⟩) / √(2(1 + cos(2 a b) e^{-2 b²}))`, the exact overlap
    `⟨α|Ψ⟩⟨Ψ|β⟩` carries the factor `1/2` in its denominator and normalizes to `1`. -/
public theorem repaired_fock_kernel_and_cat_matrix_element_eq12_eq16_eq18 :
    (∀ (n d : ℕ) (A B : ℂ),
      (∑ p ∈ Finset.range (n + d + 1), ∑ q ∈ Finset.range (n + 1),
        if n + d - p = n - q then
          (A ^ p / (Nat.factorial p : ℂ)) * (B ^ q / (Nat.factorial q : ℂ)) *
            (1 / (Nat.factorial (n - q) : ℂ))
        else 0) =
      ∑ l ∈ Finset.range (n + 1),
        A ^ (l + d) * B ^ l /
          ((Nat.factorial (n - l) : ℂ) * (Nat.factorial (l + d) : ℂ) * (Nat.factorial l : ℂ))) ∧
    (∀ z₁ z₂ μ ν q : ℝ,
      Complex.exp (Complex.I * (((z₁ ^ 2 * μ * ν / 2 + z₁ * μ * q : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((z₂ ^ 2 * μ * ν / 2 + z₂ * μ * (q + z₁ * ν) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((((z₁ + z₂) ^ 2 * μ * ν / 2 + (z₁ + z₂) * μ * q : ℝ) : ℂ)))) ∧
    (∀ (a b : ℝ) (α β : ℂ),
      let z₁ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
      let z₂ : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
      let normSq : ℂ := ((2 * (1 + Real.cos (2 * a * b) * Real.exp (-(2 * b ^ 2))) : ℝ) : ℂ)
      let ov (u v : ℂ) : ℂ := Complex.exp (-(((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) - (((‖v‖ ^ 2 / 2 : ℝ) : ℂ)) + star u * v)
      (ov z₁ z₁ + ov z₁ z₂ + ov z₂ z₁ + ov z₂ z₂ = normSq) ∧
      ((ov α z₁ + ov α z₂) * (ov z₁ β + ov z₂ β) / normSq =
        Complex.exp (-(((a ^ 2 + b ^ 2 : ℝ) : ℂ)) - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) *
          (Complex.exp ((star α + β) * z₁) + Complex.exp (star α * z₁ + β * z₂) +
            Complex.exp (star α * z₂ + β * z₁) + Complex.exp ((star α + β) * z₂)) / normSq)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n d A B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hmem : l + d ∈ Finset.range (n + d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (l + d)]
    · have hcond : n + d - (l + d) = n - l := by omega
      simp only [hcond, ↓reduceIte]
      ring
    · intro p hp hpne
      have hp_le : p ≤ n + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hcond : n + d - p ≠ n - l := by omega
      simp only [hcond, ↓reduceIte]
    · intro hnot; exact absurd hmem hnot
  · intro z₁ z₂ μ ν q
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · intro a b α β
    dsimp only
    have hnorm1 : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have hnorm2 : ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      ring
    have hstar1 : star ((a : ℂ) + Complex.I * (b : ℂ)) = (a : ℂ) - Complex.I * (b : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]; ring
    have hstar2 : star ((a : ℂ) - Complex.I * (b : ℂ)) = (a : ℂ) + Complex.I * (b : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    constructor
    · -- Normalization of `|Ψ⟩` (Eq. (16))
      have h11 : Complex.exp (-(((‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) -
          (((‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) +
          star ((a : ℂ) + Complex.I * (b : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))) = 1 := by
        rw [hnorm1, hstar1]
        have hz : -(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
            ((a : ℂ) - Complex.I * (b : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) = 0 := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hz, Complex.exp_zero]
      have h22 : Complex.exp (-(((‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) -
          (((‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) +
          star ((a : ℂ) - Complex.I * (b : ℂ)) * ((a : ℂ) - Complex.I * (b : ℂ))) = 1 := by
        rw [hnorm2, hstar2]
        have hz : -(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
            ((a : ℂ) + Complex.I * (b : ℂ)) * ((a : ℂ) - Complex.I * (b : ℂ)) = 0 := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hz, Complex.exp_zero]
      have h12 : Complex.exp (-(((‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) -
          (((‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) +
          star ((a : ℂ) + Complex.I * (b : ℂ)) * ((a : ℂ) - Complex.I * (b : ℂ))) =
          (Real.exp (-(2 * b ^ 2)) : ℂ) * Complex.exp (-Complex.I * ((2 * a * b : ℝ) : ℂ)) := by
        rw [hnorm1, hnorm2, hstar1, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have h21 : Complex.exp (-(((‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) -
          (((‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) +
          star ((a : ℂ) - Complex.I * (b : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))) =
          (Real.exp (-(2 * b ^ 2)) : ℂ) * Complex.exp (Complex.I * ((2 * a * b : ℝ) : ℂ)) := by
        rw [hnorm1, hnorm2, hstar2, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h11, h22, h12, h21]
      have hcos : Complex.exp (-Complex.I * ((2 * a * b : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((2 * a * b : ℝ) : ℂ)) = 2 * (Real.cos (2 * a * b) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        have ha1 : ((2 * a * b : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * a * b : ℝ) : ℂ) := mul_comm _ _
        have ha2 : -((2 * a * b : ℝ) : ℂ) * Complex.I = -Complex.I * ((2 * a * b : ℝ) : ℂ) := by ring
        rw [ha1, ha2]; ring
      calc
        1 + (Real.exp (-(2 * b ^ 2)) : ℂ) * Complex.exp (-Complex.I * ((2 * a * b : ℝ) : ℂ)) +
            (Real.exp (-(2 * b ^ 2)) : ℂ) * Complex.exp (Complex.I * ((2 * a * b : ℝ) : ℂ)) + 1
          = 2 + (Real.exp (-(2 * b ^ 2)) : ℂ) *
              (Complex.exp (-Complex.I * ((2 * a * b : ℝ) : ℂ)) +
                Complex.exp (Complex.I * ((2 * a * b : ℝ) : ℂ))) := by ring
        _ = 2 + (Real.exp (-(2 * b ^ 2)) : ℂ) * (2 * (Real.cos (2 * a * b) : ℂ)) := by rw [hcos]
        _ = ((2 * (1 + Real.cos (2 * a * b) * Real.exp (-(2 * b ^ 2))) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
              Complex.ofReal_ofNat]
            ring
    · -- Repaired Eq. (18) numerator identity
      congr 1
      rw [hnorm1, hnorm2, hstar1, hstar2]
      have hm : ∀ u v : ℂ,
          Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) + star α * u) *
            Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) + v * β) =
          Complex.exp (-(((a ^ 2 + b ^ 2 : ℝ) : ℂ)) - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) *
            Complex.exp (star α * u + v * β) := by
        intro u v
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have he1 : star α * ((a : ℂ) + Complex.I * (b : ℂ)) + ((a : ℂ) - Complex.I * (b : ℂ)) * β =
          star α * ((a : ℂ) + Complex.I * (b : ℂ)) + β * ((a : ℂ) - Complex.I * (b : ℂ)) := by ring
      have he2 : star α * ((a : ℂ) + Complex.I * (b : ℂ)) + ((a : ℂ) + Complex.I * (b : ℂ)) * β =
          (star α + β) * ((a : ℂ) + Complex.I * (b : ℂ)) := by ring
      have he3 : star α * ((a : ℂ) - Complex.I * (b : ℂ)) + ((a : ℂ) - Complex.I * (b : ℂ)) * β =
          (star α + β) * ((a : ℂ) - Complex.I * (b : ℂ)) := by ring
      have he4 : star α * ((a : ℂ) - Complex.I * (b : ℂ)) + ((a : ℂ) + Complex.I * (b : ℂ)) * β =
          star α * ((a : ℂ) - Complex.I * (b : ℂ)) + β * ((a : ℂ) + Complex.I * (b : ℂ)) := by ring
      calc
        (Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
              star α * ((a : ℂ) + Complex.I * (b : ℂ))) +
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
              star α * ((a : ℂ) - Complex.I * (b : ℂ)))) *
          (Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
              ((a : ℂ) - Complex.I * (b : ℂ)) * β) +
            Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
              ((a : ℂ) + Complex.I * (b : ℂ)) * β))
          = Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
                star α * ((a : ℂ) + Complex.I * (b : ℂ))) *
              Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
                ((a : ℂ) - Complex.I * (b : ℂ)) * β) +
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
                star α * ((a : ℂ) + Complex.I * (b : ℂ))) *
              Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
                ((a : ℂ) + Complex.I * (b : ℂ)) * β) +
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
                star α * ((a : ℂ) - Complex.I * (b : ℂ))) *
              Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
                ((a : ℂ) - Complex.I * (b : ℂ)) * β) +
            Complex.exp (-(((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) - (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) +
                star α * ((a : ℂ) - Complex.I * (b : ℂ))) *
              Complex.exp (-(((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - (((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) +
                ((a : ℂ) + Complex.I * (b : ℂ)) * β) := by ring
        _ = Complex.exp (-(((a ^ 2 + b ^ 2 : ℝ) : ℂ)) - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) *
              (Complex.exp ((star α + β) * ((a : ℂ) + Complex.I * (b : ℂ))) +
                Complex.exp (star α * ((a : ℂ) + Complex.I * (b : ℂ)) + β * ((a : ℂ) - Complex.I * (b : ℂ))) +
                Complex.exp (star α * ((a : ℂ) - Complex.I * (b : ℂ)) + β * ((a : ℂ) + Complex.I * (b : ℂ))) +
                Complex.exp ((star α + β) * ((a : ℂ) - Complex.I * (b : ℂ)))) := by
            rw [hm, hm, hm, hm, he1, he2, he3, he4]
            ring

/-! ### Section 2: Polar Homodyne Reduction, Two-Mode `ISp(4, ℝ)` & Optical Realizations (`c002`, Eqs. (23)–(56)) -/

/-- Canonical `4 × 4` two-mode symplectic matrix `σ` of Eq. (32) in `quant-ph/9606034v1`:
`σ = [[0, I₂], [-I₂, 0]]`. -/
public def symplecticSigma : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
    else 0

/-- Eqs. (26)–(30) and (46)–(51) of `quant-ph/9606034v1`:
(1) Setting `z = 1` in Eq. (11) produces the Weyl-operator kernel `(1/(2π)) e^{-i x} ⟨α|e^{i(μ q̂ + ν p̂)}|β⟩`
    of Eq. (26), and polar substitution `μ = -r cos φ, ν = -r sin φ` satisfies
    `μ q + ν p = -r (q cos φ + p sin φ)` with `μ² + ν² = r²` and Jacobian determinant `r` (Eqs. (27)–(30));
(2) Squeezed pre-amplification Eqs. (46)–(48): transforming `a ↦ a cosh s - a† e^{i θ} sinh s`
    and phase-locking the local oscillator to `φ = θ/2` yields quadrature coefficients
    `μ = (cosh s - sinh s) cos(θ/2) = e^{-s} cos(θ/2)` and `ν = e^{-s} sin(θ/2)` with
    `μ² + ν² = e^{-2 s} > 0`;
(3) Two-mode balanced heterodyne detection with mode phase shifters Eqs. (49)–(51): the real
    quadrature coefficients `μ⃗ = (E₁ cos φ₁, E₂ cos φ₂)` and `ν⃗ = (E₁ sin φ₁, E₂ sin φ₂)` match
    `(E₁/√2)(e^{i φ₁} a₁† + e^{-i φ₁} a₁) + (E₂/√2)(e^{i φ₂} a₂† + e^{-i φ₂} a₂)` under
    `a_j = (q_j + i p_j)/√2`. -/
public theorem homodyne_polar_reduction_and_optical_realizations_eq26_eq30_eq46_eq51 :
    (∀ x r φ q p : ℝ,
      let μ := -r * Real.cos φ
      let ν := -r * Real.sin φ
      (μ * q + ν * p = -r * (q * Real.cos φ + p * Real.sin φ)) ∧
      (μ ^ 2 + ν ^ 2 = r ^ 2) ∧
      ((-Real.cos φ) * (-r * Real.cos φ) - (r * Real.sin φ) * (-Real.sin φ) = r) ∧
      (coherentKernel 1 x μ ν 0 0 =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (x : ℂ) - (((r ^ 2 / 4 : ℝ) : ℂ))))) ∧
    (∀ s θ q p : ℝ,
      let a : ℂ := ((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)
      let aDag : ℂ := ((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)
      let aS : ℂ := a * (Real.cosh s : ℂ) - aDag * Complex.exp (Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)
      let aSDag : ℂ := aDag * (Real.cosh s : ℂ) - a * Complex.exp (-Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)
      let φ : ℝ := θ / 2
      let μ : ℝ := (Real.cosh s - Real.sinh s) * Real.cos φ
      let ν : ℝ := (Real.cosh s - Real.sinh s) * Real.sin φ
      ((aS * Complex.exp (-Complex.I * (φ : ℂ)) + aSDag * Complex.exp (Complex.I * (φ : ℂ))) / (Real.sqrt 2 : ℂ) =
        ((μ * q + ν * p : ℝ) : ℂ)) ∧
      (μ = Real.exp (-s) * Real.cos φ ∧ ν = Real.exp (-s) * Real.sin φ) ∧
      (μ ^ 2 + ν ^ 2 = Real.exp (-(2 * s)))) ∧
    (∀ E₁ E₂ φ₁ φ₂ q₁ p₁ q₂ p₂ : ℝ,
      let a₁ : ℂ := ((q₁ : ℂ) + Complex.I * (p₁ : ℂ)) / (Real.sqrt 2 : ℂ)
      let a₁Dag : ℂ := ((q₁ : ℂ) - Complex.I * (p₁ : ℂ)) / (Real.sqrt 2 : ℂ)
      let a₂ : ℂ := ((q₂ : ℂ) + Complex.I * (p₂ : ℂ)) / (Real.sqrt 2 : ℂ)
      let a₂Dag : ℂ := ((q₂ : ℂ) - Complex.I * (p₂ : ℂ)) / (Real.sqrt 2 : ℂ)
      ((E₁ : ℂ) / (Real.sqrt 2 : ℂ)) * (Complex.exp (Complex.I * (φ₁ : ℂ)) * a₁Dag +
          Complex.exp (-Complex.I * (φ₁ : ℂ)) * a₁) +
        ((E₂ : ℂ) / (Real.sqrt 2 : ℂ)) * (Complex.exp (Complex.I * (φ₂ : ℂ)) * a₂Dag +
          Complex.exp (-Complex.I * (φ₂ : ℂ)) * a₂) =
      ((E₁ * Real.cos φ₁ * q₁ + E₁ * Real.sin φ₁ * p₁ +
        E₂ * Real.cos φ₂ * q₂ + E₂ * Real.sin φ₂ * p₂ : ℝ) : ℂ)) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have heuler : ∀ φ q p : ℝ,
      (Complex.exp (Complex.I * (φ : ℂ)) * (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)) +
        Complex.exp (-Complex.I * (φ : ℂ)) * (((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ))) /
        (Real.sqrt 2 : ℂ) =
      ((q * Real.cos φ + p * Real.sin φ : ℝ) : ℂ) := by
    intro φ q p
    have hcos : Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
        2 * (Real.cos φ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := mul_comm _ _
      have h2 : -(φ : ℂ) * Complex.I = -Complex.I * (φ : ℂ) := by ring
      rw [h1, h2]; ring
    have hsin : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) =
        2 * Complex.I * (Real.sin φ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := mul_comm _ _
      have h2 : -(φ : ℂ) * Complex.I = -Complex.I * (φ : ℂ) := by ring
      rw [h1, h2]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
    have hnum :
        Complex.exp (Complex.I * (φ : ℂ)) * ((q : ℂ) - Complex.I * (p : ℂ)) +
          Complex.exp (-Complex.I * (φ : ℂ)) * ((q : ℂ) + Complex.I * (p : ℂ)) =
        2 * (((q * Real.cos φ + p * Real.sin φ : ℝ) : ℂ)) := by
      calc
        Complex.exp (Complex.I * (φ : ℂ)) * ((q : ℂ) - Complex.I * (p : ℂ)) +
            Complex.exp (-Complex.I * (φ : ℂ)) * ((q : ℂ) + Complex.I * (p : ℂ))
          = (q : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) -
              Complex.I * (p : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) := by
            ring
        _ = (q : ℂ) * (2 * (Real.cos φ : ℂ)) - Complex.I * (p : ℂ) * (2 * Complex.I * (Real.sin φ : ℂ)) := by
            rw [hcos, hsin]
        _ = 2 * ((q : ℂ) * (Real.cos φ : ℂ) + (p : ℂ) * (Real.sin φ : ℂ)) := by
            ring_nf; rw [Complex.I_sq]; ring
        _ = 2 * (((q * Real.cos φ + p * Real.sin φ : ℝ) : ℂ)) := by
            rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    calc
      (Complex.exp (Complex.I * (φ : ℂ)) * (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)) +
          Complex.exp (-Complex.I * (φ : ℂ)) * (((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ))) /
          (Real.sqrt 2 : ℂ)
        = (Complex.exp (Complex.I * (φ : ℂ)) * ((q : ℂ) - Complex.I * (p : ℂ)) +
            Complex.exp (-Complex.I * (φ : ℂ)) * ((q : ℂ) + Complex.I * (p : ℂ))) /
            ((Real.sqrt 2 : ℂ) ^ 2) := by
          field_simp [hrt2]
      _ = (2 * (((q * Real.cos φ + p * Real.sin φ : ℝ) : ℂ))) / 2 := by rw [hnum, hsq2]
      _ = ((q * Real.cos φ + p * Real.sin φ : ℝ) : ℂ) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro x r φ q p
    dsimp only
    have hr2 : (-r * Real.cos φ) ^ 2 + (-r * Real.sin φ) ^ 2 = r ^ 2 := by
      calc
        (-r * Real.cos φ) ^ 2 + (-r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    refine ⟨by ring, hr2, ?_, ?_⟩
    · calc
        (-Real.cos φ) * (-r * Real.cos φ) - (r * Real.sin φ) * (-Real.sin φ)
          = r * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · unfold coherentKernel
      rw [hr2]
      simp only [one_pow, star_zero, mul_zero, norm_zero, add_zero, Complex.exp_zero, mul_one,
        Complex.ofReal_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Complex.ofReal_zero, neg_zero, sub_zero]
      rw [mul_assoc, ← Complex.exp_add, sub_eq_add_neg]
  · intro s θ q p
    dsimp only
    have hexp_diff : Real.cosh s - Real.sinh s = Real.exp (-s) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have he1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    refine ⟨?_, ⟨by rw [hexp_diff], by rw [hexp_diff]⟩, ?_⟩
    · have hfac :
          ((((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) -
              ((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) *
                Complex.exp (Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)) *
              Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
            (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) -
              ((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) *
                Complex.exp (-Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)) *
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / (Real.sqrt 2 : ℂ) =
          ((Real.cosh s - Real.sinh s : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)) +
              Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                (((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ))) / (Real.sqrt 2 : ℂ)) := by
        calc
          ((((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) -
                ((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) *
                  Complex.exp (Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)) *
                Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) -
                ((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) *
                  Complex.exp (-Complex.I * (θ : ℂ)) * (Real.sinh s : ℂ)) *
                Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / (Real.sqrt 2 : ℂ)
            = (((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) *
                  Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
                ((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.sinh s : ℂ) *
                  (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) +
                ((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.cosh s : ℂ) *
                  Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
                ((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ) * (Real.sinh s : ℂ) *
                  (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)))) /
                (Real.sqrt 2 : ℂ) := by ring
          _ = ((Real.cosh s - Real.sinh s : ℝ) : ℂ) *
                ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                    (((q : ℂ) - Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ)) +
                  Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                    (((q : ℂ) + Complex.I * (p : ℂ)) / (Real.sqrt 2 : ℂ))) / (Real.sqrt 2 : ℂ)) := by
              rw [he1, he2]; push_cast; ring
      rw [hfac, heuler (θ / 2) q p]
      push_cast; ring
    · rw [hexp_diff]
      calc
        (Real.exp (-s) * Real.cos (θ / 2)) ^ 2 + (Real.exp (-s) * Real.sin (θ / 2)) ^ 2
          = Real.exp (-s) ^ 2 * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by ring
        _ = Real.exp (-s) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = Real.exp (-(2 * s)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  · intro E₁ E₂ φ₁ φ₂ q₁ p₁ q₂ p₂
    dsimp only
    have h1 := heuler φ₁ q₁ p₁
    have h2 := heuler φ₂ q₂ p₂
    have ht1 :
        ((E₁ : ℂ) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (Complex.I * (φ₁ : ℂ)) * (((q₁ : ℂ) - Complex.I * (p₁ : ℂ)) / (Real.sqrt 2 : ℂ)) +
            Complex.exp (-Complex.I * (φ₁ : ℂ)) * (((q₁ : ℂ) + Complex.I * (p₁ : ℂ)) / (Real.sqrt 2 : ℂ))) =
        (E₁ : ℂ) * ((q₁ * Real.cos φ₁ + p₁ * Real.sin φ₁ : ℝ) : ℂ) := by
      rw [← h1]; ring
    have ht2 :
        ((E₂ : ℂ) / (Real.sqrt 2 : ℂ)) *
          (Complex.exp (Complex.I * (φ₂ : ℂ)) * (((q₂ : ℂ) - Complex.I * (p₂ : ℂ)) / (Real.sqrt 2 : ℂ)) +
            Complex.exp (-Complex.I * (φ₂ : ℂ)) * (((q₂ : ℂ) + Complex.I * (p₂ : ℂ)) / (Real.sqrt 2 : ℂ))) =
        (E₂ : ℂ) * ((q₂ * Real.cos φ₂ + p₂ * Real.sin φ₂ : ℝ) : ℂ) := by
      rw [← h2]; ring
    rw [ht1, ht2]
    push_cast; ring

/-- Eqs. (31)–(32) and (52)–(56) of `quant-ph/9606034v1`:
(1) Two-mode symplectic form `σ` of Eq. (32) satisfies `σᵀ = -σ`, `σ² = -I`, `det σ = 1`, and the
    symplectic condition `Λ σ Λᵀ = σ` is closed under multiplication (forming `Sp(4, ℝ)`) and
    forces `det Λ ≠ 0`;
(2) Two-mode Gaussian marginal Eq. (54): for any positive variances `v₁, v₂, v₃, v₄ > 0` and
    nonzero quadrature vector `(μ₁, μ₂, ν₁, ν₂)`, the diagonalized two-mode Gaussian Wigner
    characteristic function `∫ (dq⃗ dp⃗ / (2π)²) e^{i k₁ (μ⃗·q⃗ + ν⃗·p⃗)} W_M(q⃗, p⃗)` equals
    `exp(-k₁² v / 2)` where `v = μ₁² v₁ + μ₂² v₂ + ν₁² v₃ + ν₂² v₄ = (μ⃗, ν⃗) M (μ⃗, ν⃗)ᵀ > 0`,
    and the resulting Gaussian marginal `[2π v]^{-1/2} exp(-x₁² / (2 v))` integrates to `1` and has
    the exact same characteristic function;
(3) Two-mode Schrödinger-cat normalization Eq. (56): for `N_+ = e^{‖A‖²/2} / √(2 cosh(‖A‖²))` and
    `N_- = e^{‖A‖²/2} / √(2 sinh(‖A‖²))`, `N_+² (2 + 2 e^{-2‖A‖²}) = 1` for all `A`, and
    `N_-² (2 - 2 e^{-2‖A‖²}) = 1` whenever `‖A‖² > 0`. -/
public theorem two_mode_symplectic_group_and_gaussian_marginal_eq31_eq32_eq52_eq56 :
    (symplecticSigmaᵀ = -symplecticSigma ∧
      symplecticSigma * symplecticSigma = -1 ∧
      symplecticSigma.det = 1 ∧
      (∀ Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ,
        Λ₁ * symplecticSigma * Λ₁ᵀ = symplecticSigma →
        Λ₂ * symplecticSigma * Λ₂ᵀ = symplecticSigma →
        (Λ₁ * Λ₂) * symplecticSigma * (Λ₁ * Λ₂)ᵀ = symplecticSigma) ∧
      (∀ Λ : Matrix (Fin 4) (Fin 4) ℝ,
        Λ * symplecticSigma * Λᵀ = symplecticSigma → Λ.det ≠ 0)) ∧
    (∀ {v₁ v₂ v₃ v₄ : ℝ} (_ : 0 < v₁) (_ : 0 < v₂) (_ : 0 < v₃) (_ : 0 < v₄)
        {μ₁ μ₂ ν₁ ν₂ : ℝ} (_ : 0 < μ₁ ^ 2 * v₁ + μ₂ ^ 2 * v₂ + ν₁ ^ 2 * v₃ + ν₂ ^ 2 * v₄)
        (k₁ : ℝ),
      let v : ℝ := μ₁ ^ 2 * v₁ + μ₂ ^ 2 * v₂ + ν₁ ^ 2 * v₃ + ν₂ ^ 2 * v₄
      ((∫ x₁ : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x₁ ^ 2 / (2 * v)))) = 1) ∧
      ((∫ x₁ : ℝ, Complex.exp (Complex.I * (k₁ : ℂ) * (x₁ : ℂ)) *
          (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x₁ ^ 2 / (2 * v))) : ℝ) : ℂ)) =
        Complex.exp (-(((k₁ ^ 2 * v / 2 : ℝ) : ℂ)))) ∧
      (((((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ : ℝ) : ℂ) *
        (∫ q₁ : ℝ, Complex.exp (Complex.I * ((k₁ * μ₁ : ℝ) : ℂ) * (q₁ : ℂ)) *
          (Real.exp (-(q₁ ^ 2 / (2 * v₁))) : ℂ)) *
        (∫ q₂ : ℝ, Complex.exp (Complex.I * ((k₁ * μ₂ : ℝ) : ℂ) * (q₂ : ℂ)) *
          (Real.exp (-(q₂ ^ 2 / (2 * v₂))) : ℂ)) *
        (∫ p₁ : ℝ, Complex.exp (Complex.I * ((k₁ * ν₁ : ℝ) : ℂ) * (p₁ : ℂ)) *
          (Real.exp (-(p₁ ^ 2 / (2 * v₃))) : ℂ)) *
        (∫ p₂ : ℝ, Complex.exp (Complex.I * ((k₁ * ν₂ : ℝ) : ℂ) * (p₂ : ℂ)) *
          (Real.exp (-(p₂ ^ 2 / (2 * v₄))) : ℂ)) =
        Complex.exp (-(((k₁ ^ 2 * v / 2 : ℝ) : ℂ))))) ∧
    (∀ s : ℝ,
      let Np := Real.exp (s / 2) / (2 * Real.sqrt (Real.cosh s))
      let Nm := Real.exp (s / 2) / (2 * Real.sqrt (Real.sinh s))
      (Np ^ 2 * (2 + 2 * Real.exp (-(2 * s))) = 1) ∧
      (0 < s → Nm ^ 2 * (2 - 2 * Real.exp (-(2 * s))) = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have htr : symplecticSigmaᵀ = -symplecticSigma := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticSigma]
    have hsq : symplecticSigma * symplecticSigma = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, symplecticSigma]
    have hdet : symplecticSigma.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_three, symplecticSigma]
      norm_num [Fin.succAbove]
    refine ⟨htr, hsq, hdet, ?_, ?_⟩
    · intro Λ₁ Λ₂ h1 h2
      rw [Matrix.transpose_mul]
      calc
        Λ₁ * Λ₂ * symplecticSigma * (Λ₂ᵀ * Λ₁ᵀ)
          = Λ₁ * (Λ₂ * symplecticSigma * Λ₂ᵀ) * Λ₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = Λ₁ * symplecticSigma * Λ₁ᵀ := by rw [h2]
        _ = symplecticSigma := h1
    · intro Λ hΛ hzero
      have hd := congrArg Matrix.det hΛ
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, hzero] at hd
      norm_num at hd
  · intro v₁ v₂ v₃ v₄ hv₁ hv₂ hv₃ hv₄ μ₁ μ₂ ν₁ ν₂ hv k₁
    dsimp only
    set v : ℝ := μ₁ ^ 2 * v₁ + μ₂ ^ 2 * v₂ + ν₁ ^ 2 * v₃ + ν₂ ^ 2 * v₄
    have h1d : ∀ {w : ℝ} (_ : 0 < w) (ω : ℝ),
        (∫ u : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (Real.exp (-(u ^ 2 / (2 * w))) : ℂ)) =
          (Real.sqrt (2 * Real.pi * w) : ℂ) * Complex.exp (-(((ω ^ 2 * w / 2 : ℝ) : ℂ))) := by
      intro w hw ω
      have ha : 0 < (2 * w)⁻¹ := by positivity
      have hrew : (fun u : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) *
          Complex.ofReal (Real.exp (-(u ^ 2 / (2 * w))))) =
        fun u : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) *
          Complex.ofReal (Real.exp (-((2 * w)⁻¹ * u ^ 2))) := by
        ext u; congr 3; ring
      rw [hrew, cexp_fourier_gaussian ha ω]
      have harg1 : Real.pi / (2 * w)⁻¹ = 2 * Real.pi * w := by field_simp [ne_of_gt hw]
      have harg2 : ω ^ 2 / (4 * (2 * w)⁻¹) = ω ^ 2 * w / 2 := by field_simp [ne_of_gt hw]; ring
      rw [harg1, harg2]
    refine ⟨?_, ?_, ?_⟩
    · have hrew : (fun x₁ : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x₁ ^ 2 / (2 * v)))) =
          fun x₁ => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(2 * v)⁻¹ * x₁ ^ 2) := by
        ext x₁; congr 2; ring
      rw [hrew, integral_const_mul, integral_gaussian (2 * v)⁻¹]
      have harg : Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v := by field_simp [ne_of_gt hv]
      rw [harg]
      exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    · have hfac :
          (fun x₁ : ℝ => Complex.exp (Complex.I * (k₁ : ℂ) * (x₁ : ℂ)) *
            (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x₁ ^ 2 / (2 * v))) : ℝ) : ℂ)) =
          fun x₁ : ℝ => ((Real.sqrt (2 * Real.pi * v))⁻¹ : ℂ) *
            (Complex.exp (Complex.I * (k₁ : ℂ) * (x₁ : ℂ)) *
              Complex.ofReal (Real.exp (-(x₁ ^ 2 / (2 * v))))) := by
        ext x₁; rw [Complex.ofReal_mul, Complex.ofReal_inv]; ring
      rw [hfac, integral_const_mul, h1d hv k₁, ← mul_assoc]
      have hcan : ((Real.sqrt (2 * Real.pi * v))⁻¹ : ℂ) * (Real.sqrt (2 * Real.pi * v) : ℂ) = 1 :=
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
      rw [hcan, one_mul]
    · rw [h1d hv₁ (k₁ * μ₁), h1d hv₂ (k₁ * μ₂), h1d hv₃ (k₁ * ν₁), h1d hv₄ (k₁ * ν₂)]
      have hpref :
          ((((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ : ℝ) : ℂ) *
            (Real.sqrt (2 * Real.pi * v₁) : ℂ) * (Real.sqrt (2 * Real.pi * v₂) : ℂ) *
            (Real.sqrt (2 * Real.pi * v₃) : ℂ) * (Real.sqrt (2 * Real.pi * v₄) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hr :
            ((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ *
              Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) *
              Real.sqrt (2 * Real.pi * v₃) * Real.sqrt (2 * Real.pi * v₄) = 1 := by
          have hmul :
              Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) *
                Real.sqrt (2 * Real.pi * v₃) * Real.sqrt (2 * Real.pi * v₄) =
              (2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄) := by
            have h2pi : 0 ≤ 2 * Real.pi := by positivity
            rw [Real.sqrt_mul h2pi, Real.sqrt_mul h2pi, Real.sqrt_mul h2pi, Real.sqrt_mul h2pi]
            have hrt2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
              Real.mul_self_sqrt h2pi
            have hrtv :
                Real.sqrt v₁ * Real.sqrt v₂ * Real.sqrt v₃ * Real.sqrt v₄ =
                  Real.sqrt (v₁ * v₂ * v₃ * v₄) := by
              rw [← Real.sqrt_mul (le_of_lt hv₁), ← Real.sqrt_mul (by positivity),
                ← Real.sqrt_mul (by positivity)]
            calc
              Real.sqrt (2 * Real.pi) * Real.sqrt v₁ * (Real.sqrt (2 * Real.pi) * Real.sqrt v₂) *
                  (Real.sqrt (2 * Real.pi) * Real.sqrt v₃) * (Real.sqrt (2 * Real.pi) * Real.sqrt v₄)
                = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                    (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                    (Real.sqrt v₁ * Real.sqrt v₂ * Real.sqrt v₃ * Real.sqrt v₄) := by ring
              _ = (2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄) := by
                  rw [hrt2pi, hrtv]; ring
          calc
            ((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ *
                Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) *
                Real.sqrt (2 * Real.pi * v₃) * Real.sqrt (2 * Real.pi * v₄)
              = ((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ *
                  (Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) *
                    Real.sqrt (2 * Real.pi * v₃) * Real.sqrt (2 * Real.pi * v₄)) := by ring
            _ = ((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ *
                  ((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄)) := by rw [hmul]
            _ = 1 := inv_mul_cancel₀ (by positivity)
        rw [hr, Complex.ofReal_one]
      calc
        ((((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (2 * Real.pi * v₁) : ℂ) * Complex.exp (-((((k₁ * μ₁) ^ 2 * v₁ / 2 : ℝ) : ℂ)))) *
            ((Real.sqrt (2 * Real.pi * v₂) : ℂ) * Complex.exp (-((((k₁ * μ₂) ^ 2 * v₂ / 2 : ℝ) : ℂ)))) *
            ((Real.sqrt (2 * Real.pi * v₃) : ℂ) * Complex.exp (-((((k₁ * ν₁) ^ 2 * v₃ / 2 : ℝ) : ℂ)))) *
            ((Real.sqrt (2 * Real.pi * v₄) : ℂ) * Complex.exp (-((((k₁ * ν₂) ^ 2 * v₄ / 2 : ℝ) : ℂ))))
          = (((((2 * Real.pi) ^ 2 * Real.sqrt (v₁ * v₂ * v₃ * v₄))⁻¹ : ℝ) : ℂ) *
              (Real.sqrt (2 * Real.pi * v₁) : ℂ) * (Real.sqrt (2 * Real.pi * v₂) : ℂ) *
              (Real.sqrt (2 * Real.pi * v₃) : ℂ) * (Real.sqrt (2 * Real.pi * v₄) : ℂ)) *
            (Complex.exp (-((((k₁ * μ₁) ^ 2 * v₁ / 2 : ℝ) : ℂ))) *
              Complex.exp (-((((k₁ * μ₂) ^ 2 * v₂ / 2 : ℝ) : ℂ))) *
              Complex.exp (-((((k₁ * ν₁) ^ 2 * v₃ / 2 : ℝ) : ℂ))) *
              Complex.exp (-((((k₁ * ν₂) ^ 2 * v₄ / 2 : ℝ) : ℂ)))) := by ring
        _ = Complex.exp (-(((k₁ ^ 2 * v / 2 : ℝ) : ℂ))) := by
            rw [hpref, one_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp only [v]; push_cast; ring
  · intro s
    dsimp only
    have hexp_sq : Real.exp (s / 2) ^ 2 = Real.exp s := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_prod : Real.exp s * Real.exp (-(2 * s)) = Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    constructor
    · have hcosh_pos : 0 < Real.cosh s := Real.cosh_pos s
      have hden : Real.exp s + Real.exp (-s) ≠ 0 := by positivity
      have h4cosh : 4 * Real.cosh s = 2 * (Real.exp s + Real.exp (-s)) := by
        rw [Real.cosh_eq]; ring
      rw [div_pow, mul_pow, hexp_sq, Real.sq_sqrt (le_of_lt hcosh_pos)]
      have h4 : (2 : ℝ) ^ 2 * Real.cosh s = 2 * (Real.exp s + Real.exp (-s)) := by linarith
      rw [h4]
      have hnum : Real.exp s * (2 + 2 * Real.exp (-(2 * s))) = 2 * (Real.exp s + Real.exp (-s)) := by
        calc
          Real.exp s * (2 + 2 * Real.exp (-(2 * s)))
            = 2 * Real.exp s + 2 * (Real.exp s * Real.exp (-(2 * s))) := by ring
          _ = 2 * (Real.exp s + Real.exp (-s)) := by rw [hexp_prod]; ring
      calc
        Real.exp s / (2 * (Real.exp s + Real.exp (-s))) * (2 + 2 * Real.exp (-(2 * s)))
          = Real.exp s * (2 + 2 * Real.exp (-(2 * s))) / (2 * (Real.exp s + Real.exp (-s))) := by ring
        _ = 2 * (Real.exp s + Real.exp (-s)) / (2 * (Real.exp s + Real.exp (-s))) := by rw [hnum]
        _ = 1 := div_self (by positivity)
    · intro hs
      have hsinh_pos : 0 < Real.sinh s := by
        rw [Real.sinh_eq]
        have h1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
        have h2 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
        linarith
      have h4sinh : (2 : ℝ) ^ 2 * Real.sinh s = 2 * (Real.exp s - Real.exp (-s)) := by
        rw [Real.sinh_eq]; ring
      have hden : 2 * (Real.exp s - Real.exp (-s)) ≠ 0 := by linarith
      rw [div_pow, mul_pow, hexp_sq, Real.sq_sqrt (le_of_lt hsinh_pos), h4sinh]
      have hnum : Real.exp s * (2 - 2 * Real.exp (-(2 * s))) = 2 * (Real.exp s - Real.exp (-s)) := by
        calc
          Real.exp s * (2 - 2 * Real.exp (-(2 * s)))
            = 2 * Real.exp s - 2 * (Real.exp s * Real.exp (-(2 * s))) := by ring
          _ = 2 * (Real.exp s - Real.exp (-s)) := by rw [hexp_prod]; ring
      calc
        Real.exp s / (2 * (Real.exp s - Real.exp (-s))) * (2 - 2 * Real.exp (-(2 * s)))
          = Real.exp s * (2 - 2 * Real.exp (-(2 * s))) / (2 * (Real.exp s - Real.exp (-s))) := by ring
        _ = 2 * (Real.exp s - Real.exp (-s)) / (2 * (Real.exp s - Real.exp (-s))) := by rw [hnum]
        _ = 1 := div_self hden

/-! ### Section 3: Confirmed Source Errata Witnesses (Strictly Separated from Positive Claims) -/

/-- **Confirmed source erratum `e001`** (PDF p. 5, Sec. 2, Eq. (12) of `quant-ph/9606034v1`):
Eq. (12) writes `⟨n + d | K̂_{μ,ν} | n⟩` with `[-(z/√2)(ν - i μ)]^l [(z/√2)(ν + i μ)]^{l + d}`,
swapping the exponents `l` and `l + d` on the `a†` and `a` coefficients of Eq. (10). At
`n = 0, d = 1, μ = 0, ν = 1, z = √2, x = 0`, the true normal-ordered matrix element is
`fockKernelRepaired = -(1 / π) exp(-1/2)` whereas printed Eq. (12) yields
`fockKernelPrinted = +(1 / π) exp(-1/2) = -fockKernelRepaired ≠ fockKernelRepaired`. -/
public theorem erratum_e001_p5_eq12_swapped_fock_exponents :
    fockKernelRepaired (Real.sqrt 2) 0 0 1 0 1 =
      -(((1 / Real.pi : ℝ) : ℂ)) * Complex.exp (-(((1 / 2 : ℝ) : ℂ))) ∧
    fockKernelPrinted (Real.sqrt 2) 0 0 1 0 1 =
      (((1 / Real.pi : ℝ) : ℂ)) * Complex.exp (-(((1 / 2 : ℝ) : ℂ))) ∧
    fockKernelPrinted (Real.sqrt 2) 0 0 1 0 1 ≠
      fockKernelRepaired (Real.sqrt 2) 0 0 1 0 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrep : fockKernelRepaired (Real.sqrt 2) 0 0 1 0 1 =
      -(((1 / Real.pi : ℝ) : ℂ)) * Complex.exp (-(((1 / 2 : ℝ) : ℂ))) := by
    unfold fockKernelRepaired
    simp [hsq2]
    ring_nf
  have hpr : fockKernelPrinted (Real.sqrt 2) 0 0 1 0 1 =
      (((1 / Real.pi : ℝ) : ℂ)) * Complex.exp (-(((1 / 2 : ℝ) : ℂ))) := by
    unfold fockKernelPrinted
    simp [hsq2]
    ring_nf
  refine ⟨hrep, hpr, ?_⟩
  rw [hrep, hpr]
  intro heq
  have hzero : (2 : ℂ) * (((1 / Real.pi : ℝ) : ℂ)) * Complex.exp (-(((1 / 2 : ℝ) : ℂ))) = 0 := by
    linear_combination heq
  have hpi : ((1 / Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (ne_of_gt Real.pi_pos))
  have hexp : Complex.exp (-(((1 / 2 : ℝ) : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  exact absurd hzero (mul_ne_zero (mul_ne_zero h2 hpi) hexp)

/-- **Confirmed source erratum `e002`** (PDF p. 5 Eq. (14) & p. 6 Eq. (18) of `quant-ph/9606034v1`):
(1) Eq. (14) prints the ground-state marginal as `[π (μ + ν)]^{-1/2} exp(-x² / (μ² + ν²))`,
    omitting the squares on `μ + ν` in the prefactor: at `μ = 1, ν = -1`, `μ + ν = 0` whereas
    `μ² + ν² = 2 > 0`; and at `μ = 2, ν = 0`, integrating the printed density over `ℝ` gives
    `√2 ≠ 1`;
(2) Eq. (18) omits the factor `1/2` from the denominator of the Schrödinger-cat coherent matrix
    element `⟨α|Ψ⟩⟨Ψ|β⟩`: at `a = b = 0, α = β = 0`, the printed RHS equals `2 ≠ 1 = ⟨0|0⟩⟨0|0⟩`. -/
public theorem erratum_e002_p5_eq14_missing_squares_and_p6_eq18_missing_half :
    (((1 : ℝ) + (-1 : ℝ) = 0) ∧ ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 2)) ∧
    ((∫ x : ℝ, (Real.sqrt (Real.pi * (2 + 0)))⁻¹ * Real.exp (-(x ^ 2 / (2 ^ 2 + 0 ^ 2)))) =
        Real.sqrt 2 ∧
      (∫ x : ℝ, (Real.sqrt (Real.pi * (2 + 0)))⁻¹ * Real.exp (-(x ^ 2 / (2 ^ 2 + 0 ^ 2)))) ≠ 1) ∧
    (let printedEq18_at_zero : ℝ :=
        Real.exp (-(0 ^ 2 + 0 ^ 2) - (0 + 0) / 2) * (1 + 1 + 1 + 1) /
          (1 + Real.cos (2 * 0 * 0) * Real.exp (-(2 * 0 ^ 2)));
      printedEq18_at_zero = 2 ∧ printedEq18_at_zero ≠ 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hint :
        (∫ x : ℝ, (Real.sqrt (Real.pi * (2 + 0)))⁻¹ * Real.exp (-(x ^ 2 / (2 ^ 2 + 0 ^ 2)))) =
          Real.sqrt 2 := by
      have hrew :
          (fun x : ℝ => (Real.sqrt (Real.pi * (2 + 0)))⁻¹ * Real.exp (-(x ^ 2 / (2 ^ 2 + 0 ^ 2)))) =
          fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        ext x; ring_nf
      rw [hrew, integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
      have h1 : Real.pi / (1 / 4 : ℝ) = 2 * (2 * Real.pi) := by ring
      have hrt : Real.sqrt (2 * (2 * Real.pi)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi)
      rw [h1, hrt]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 2 * Real.sqrt (2 * Real.pi))
          = Real.sqrt 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) := by ring
        _ = Real.sqrt 2 := by rw [inv_mul_cancel₀ hne, mul_one]
    refine ⟨hint, ?_⟩
    rw [hint]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · dsimp only
    have hval : Real.exp (-(0 ^ 2 + 0 ^ 2) - (0 + 0) / 2) * (1 + 1 + 1 + 1) /
        (1 + Real.cos (2 * 0 * 0) * Real.exp (-(2 * 0 ^ 2))) = 2 := by
      norm_num
    exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Confirmed source erratum `e003`** (PDF p. 14, Sec. 7, Eq. (57) of `quant-ph/9606034v1`):
Eq. (57) prints the two-mode Schrödinger-cat Wigner function as
`W_{A_±} = N_±² [ W_{(A,A)} ± W_{(A,-A)} ± W_{(-A,A)} ± W_{(-A,-A)} ]`, using `±` instead of `+`
on the fourth diagonal term `W_{(-A,-A)}`. Since `∫ W_{(A,A)} = ∫ W_{(-A,-A)} = 1` and
`∫ W_{(A,-A)} = ∫ W_{(-A,A)} = exp(-2 ‖A‖²)`, the repaired `+` sign gives total Wigner integral `1`
for the odd cat (`A ≠ 0`), whereas printed Eq. (57) gives
`-2 N_-² exp(-2 ‖A‖²) < 0 ≠ 1`. -/
public theorem erratum_e003_p14_eq57_odd_cat_fourth_term_sign {s : ℝ} (hs : 0 < s) :
    let Nm : ℝ := Real.exp (s / 2) / (2 * Real.sqrt (Real.sinh s))
    let intRepaired : ℝ := Nm ^ 2 * (1 - Real.exp (-(2 * s)) - Real.exp (-(2 * s)) + 1)
    let intPrinted : ℝ := Nm ^ 2 * (1 - Real.exp (-(2 * s)) - Real.exp (-(2 * s)) - 1)
    intRepaired = 1 ∧
    intPrinted = -(2 * Nm ^ 2 * Real.exp (-(2 * s))) ∧
    intPrinted < 0 ∧
    intPrinted ≠ 1 := by
  dsimp only
  set Nm : ℝ := Real.exp (s / 2) / (2 * Real.sqrt (Real.sinh s))
  have hnorm : Nm ^ 2 * (2 - 2 * Real.exp (-(2 * s))) = 1 :=
    (two_mode_symplectic_group_and_gaussian_marginal_eq31_eq32_eq52_eq56.2.2 s).2 hs
  have hrep : Nm ^ 2 * (1 - Real.exp (-(2 * s)) - Real.exp (-(2 * s)) + 1) = 1 := by
    convert hnorm using 1; ring
  have hpr : Nm ^ 2 * (1 - Real.exp (-(2 * s)) - Real.exp (-(2 * s)) - 1) =
      -(2 * Nm ^ 2 * Real.exp (-(2 * s))) := by ring
  have hsinh_pos : 0 < Real.sinh s := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    have h2 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    linarith
  have hNm_pos : 0 < Nm := div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hsinh_pos))
  have hneg : -(2 * Nm ^ 2 * Real.exp (-(2 * s))) < 0 := neg_lt_zero.mpr (by positivity)
  refine ⟨hrep, hpr, by rw [hpr]; exact hneg, by linarith⟩

end QatlibQuantumMeasurement.Papers.GenQuad96
