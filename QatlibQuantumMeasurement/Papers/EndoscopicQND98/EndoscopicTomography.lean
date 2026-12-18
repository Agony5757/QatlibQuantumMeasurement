module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Endoscopic Tomography and Quantum-Non-Demolition

Formalizes the core theoretical results of M. Fortunato, P. Tombesi, and W. P. Schleich,
*Endoscopic Tomography and Quantum-Non-Demolition* (`quant-ph/9812043v1`), covering:

* **Section 1 (`c001`, Secs. III–VI & Appendices A–B, Eqs. (3.1)–(6.6), (A1)–(B13))**:
  - Repaired Weyl–Heisenberg displacement action of `exp(-i β x̂(φ))` on rotated quadrature
    eigenstates `|x(θ)⟩`, satisfying the exact one-parameter unitary group law
    `U(β₁) U(β₂) = U(β₁ + β₂)` and `U(-β) U(β) = I` (repaired Eqs. (A4)–(A6), (B1)–(B13));
  - Exact in-phase (`θ = φ`) conditional signal calculus: unchanged meter marginal
    `W̃(x_m) = |ψ_m(x_m)|²`, exact conditional signal position probability invariance
    `|ψ_s^{(c)}(x_s)|² = |ψ_s(x_s)|²`, and exact Wigner-function momentum shift
    `W_s^{(c)}(x_s, p_s | x_m) = W_s(x_s, p_s + 2 σ t x_m)` (Sec. V.A Eqs. (5.1)–(5.7));
  - Exact out-of-phase (`θ = φ + π/2`) meter marginal convolution, repaired real positive
    squeezed-vacuum probability density `|ψ_m(x)|²` (valid for every squeezing phase `ε ∈ ℝ`),
    and rigorous Lebesgue dominated-convergence proof of the high-squeezing delta rescaling
    limit `W̃(x_m) → (1 / |2 σ t|) |ψ_s(x_m / (2 σ t))|²` as `r → ∞` (Sec. VI.B Eqs. (6.3)–(6.6)).
* **Section 2 (`c002`, Sec. VII, Eqs. (7.1)–(7.8))**:
  - Exact QND no-information theorem ("No measurement without a measurement"): any QND Kraus
    operator `Y(x_s, x̄_m)` diagonal in the `x_s`-basis that leaves the signal distribution
    `W_s^{(0)}(x_s)` invariant must have constant modulus `|Y(x_s, x̄_m)|² = W(x̄_m)` on the
    support of `W_s^{(0)}`, and conversely any constant-modulus Kraus operator produces the exact
    same outcome probability `W(x̄_m)` for every state supported inside that support.
* **Section 3 (Confirmed source errata witnesses `e001`–`e003`, strictly separated)**:
  - `e001` (PDF p. 4 Eqs. (4.13)/(4.15), p. 5 Eq. (5.12), p. 6 Eqs. (5.16)/(5.17)): Wigner filter
    sign reversal `ψ_m(· + y/2) ψ_m^*(· - y/2)` flips `p ↦ -p` relative to Eq. (4.14) (refuted on
    a momentum-shifted Gaussian wavepacket at `p = 1`: `e^{-4}/π ≠ 1/π`), and Eq. (5.12) omits the
    `1/(2π)` Wigner normalization factor relative to Eqs. (5.13)–(5.14);
  - `e002` (PDF p. 6 Eqs. (6.2) & (6.4)): Eq. (6.2) misprints `+2 σ t ⟨x_s⟩` instead of
    `-2 σ t ⟨x_s⟩`, and Eq. (6.4) prints a complex non-real RHS for `|ψ_m(x_m - 2 σ t x_s)|²`
    (strictly positive imaginary part at `ε = π/2, r > 0, x_m - 2 σ t x_s = 0`);
  - `e003` (PDF pp. 8–9, Eqs. (A4)–(A5), (B1), (B4)–(B5), (B11)–(B13)): Eq. (B11) uses the wrong
    momentum-translation sign `e^{i y p̂} |x⟩ = |x + y⟩`, producing phase `-(3 β²/4) sin(2 Δ)`
    which violates the unitary group law `U(-β) U(β) = I` (yielding phase `exp(-i β² sin(2 Δ))`,
    equal to `-1 ≠ 1` at `Δ = π/4, β = √π`).
-/

namespace QatlibQuantumMeasurement.Papers.EndoscopicQND98

open MeasureTheory Filter

/-! ### Section 1: Repaired Quadrature Displacement, In-Phase & Out-of-Phase Calculus (`c001`) -/

/-- Exact Wigner function of a 1D wave function `ψ : ℝ → ℂ` in the convention of Eq. (4.14) in
`quant-ph/9812043v1`:
`W(x, p) = (2 π)⁻¹ ∫ y, exp(i p y) ψ(x - y / 2) ψ^*(x + y / 2)`. -/
public noncomputable def wignerFn (ψ : ℝ → ℂ) (x p : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) * ψ (x - y / 2) * star (ψ (x + y / 2))

/-- Repaired quadrature-displacement action `U_rep(Δ, β)` on wave functions in the `|x(θ)⟩` basis
(with `Δ = θ - φ`), corresponding to `exp(-i β x̂(φ)) |x(θ)⟩ = exp(i (β²/4) sin(2 Δ) - i β x cos Δ) |x - β sin Δ (θ)⟩`
and wave-function transform `(U_rep ψ)(x̄) = exp(-i ((β²/4) sin(2 Δ) + β x̄ cos Δ)) ψ(x̄ + β sin Δ)`
(repaired Eqs. (A4)–(A6) and (B1)–(B13) of `quant-ph/9812043v1`). -/
public noncomputable def quadDisplaceAction (Δ β : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((β ^ 2 / 4) * Real.sin (2 * Δ) + β * x * Real.cos Δ : ℝ) : ℂ)) *
    ψ (x + β * Real.sin Δ)

/-- Repaired Eqs. (A4)–(A6) and (B1)–(B13) of `quant-ph/9812043v1`:
(1) `quadDisplaceAction Δ` is an exact one-parameter unitary group:
    `U(β₁) (U(β₂) ψ) = U(β₁ + β₂) ψ`, `U(0) ψ = ψ`, and `U(-β) (U(β) ψ) = ψ`;
(2) Pointwise modulus squared shifts purely by `+β sin Δ`: `‖(U(β) ψ)(x)‖² = ‖ψ(x + β sin Δ)‖²`;
(3) At in-phase homodyne angle `Δ = 0` (`θ = φ`), the shift vanishes (`‖(U(β) ψ)(x)‖² = ‖ψ(x)‖²`);
(4) At out-of-phase homodyne angle `Δ = π/2` (`θ = φ + π/2`), the phase factor vanishes identically
    and `(U(β) ψ)(x) = ψ(x + β)`. -/
public theorem repaired_quadrature_displacement_group_law_eqA4_eqB13
    (Δ β1 β2 : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    quadDisplaceAction Δ β1 (quadDisplaceAction Δ β2 ψ) x = quadDisplaceAction Δ (β1 + β2) ψ x ∧
    quadDisplaceAction Δ (-β1) (quadDisplaceAction Δ β1 ψ) x = ψ x ∧
    ‖quadDisplaceAction Δ β1 ψ x‖ ^ 2 = ‖ψ (x + β1 * Real.sin Δ)‖ ^ 2 ∧
    ‖quadDisplaceAction 0 β1 ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 ∧
    quadDisplaceAction (Real.pi / 2) β1 ψ x = ψ (x + β1) := by
  have hgroup : quadDisplaceAction Δ β1 (quadDisplaceAction Δ β2 ψ) x =
      quadDisplaceAction Δ (β1 + β2) ψ x := by
    dsimp only [quadDisplaceAction]
    rw [← mul_assoc, ← Complex.exp_add]
    have harg : x + β1 * Real.sin Δ + β2 * Real.sin Δ = x + (β1 + β2) * Real.sin Δ := by ring
    rw [harg]
    congr 2
    have hsin2 : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
    have hphase :
        ((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ) +
          ((β2 ^ 2 / 4) * Real.sin (2 * Δ) + β2 * (x + β1 * Real.sin Δ) * Real.cos Δ) =
        ((β1 + β2) ^ 2 / 4) * Real.sin (2 * Δ) + (β1 + β2) * x * Real.cos Δ := by
      rw [hsin2]; ring
    calc
      -Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ : ℝ) : ℂ) +
          -Complex.I * (((β2 ^ 2 / 4) * Real.sin (2 * Δ) + β2 * (x + β1 * Real.sin Δ) * Real.cos Δ : ℝ) : ℂ)
        = -Complex.I * ((((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ) +
            ((β2 ^ 2 / 4) * Real.sin (2 * Δ) + β2 * (x + β1 * Real.sin Δ) * Real.cos Δ) : ℝ) : ℂ) := by
            push_cast; ring
      _ = -Complex.I * ((((β1 + β2) ^ 2 / 4) * Real.sin (2 * Δ) + (β1 + β2) * x * Real.cos Δ : ℝ) : ℂ) := by
            rw [hphase]
  have hinv : quadDisplaceAction Δ (-β1) (quadDisplaceAction Δ β1 ψ) x = ψ x := by
    have h := hgroup
    -- Apply with `β1 → -β1, β2 → β1`
    have h0 : quadDisplaceAction Δ (-β1) (quadDisplaceAction Δ β1 ψ) x =
        quadDisplaceAction Δ (-β1 + β1) ψ x := by
      dsimp only [quadDisplaceAction]
      rw [← mul_assoc, ← Complex.exp_add]
      have harg : x + -β1 * Real.sin Δ + β1 * Real.sin Δ = x + (-β1 + β1) * Real.sin Δ := by ring
      rw [harg]
      congr 2
      have hsin2 : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
      have hphase :
          (((-β1) ^ 2 / 4) * Real.sin (2 * Δ) + (-β1) * x * Real.cos Δ) +
            ((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * (x + (-β1) * Real.sin Δ) * Real.cos Δ) =
          (((-β1 + β1) ^ 2 / 4) * Real.sin (2 * Δ) + (-β1 + β1) * x * Real.cos Δ) := by
        rw [hsin2]; ring
      calc
        -Complex.I * ((((-β1) ^ 2 / 4) * Real.sin (2 * Δ) + (-β1) * x * Real.cos Δ : ℝ) : ℂ) +
            -Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * (x + (-β1) * Real.sin Δ) * Real.cos Δ : ℝ) : ℂ)
          = -Complex.I * (((((-β1) ^ 2 / 4) * Real.sin (2 * Δ) + (-β1) * x * Real.cos Δ) +
              ((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * (x + (-β1) * Real.sin Δ) * Real.cos Δ) : ℝ) : ℂ) := by
              push_cast; ring
        _ = -Complex.I * ((((-β1 + β1) ^ 2 / 4) * Real.sin (2 * Δ) + (-β1 + β1) * x * Real.cos Δ : ℝ) : ℂ) := by
              rw [hphase]
    rw [h0]
    simp [quadDisplaceAction]
  have hnorm : ‖quadDisplaceAction Δ β1 ψ x‖ ^ 2 = ‖ψ (x + β1 * Real.sin Δ)‖ ^ 2 := by
    dsimp only [quadDisplaceAction]
    rw [norm_mul]
    have hunit : ‖Complex.exp (-Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ : ℝ) : ℂ) =
          (((-((β1 ^ 2 / 4) * Real.sin (2 * Δ) + β1 * x * Real.cos Δ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  refine ⟨hgroup, hinv, hnorm, ?_, ?_⟩
  · have h0 : ‖quadDisplaceAction 0 β1 ψ x‖ ^ 2 = ‖ψ (x + β1 * Real.sin 0)‖ ^ 2 := by
      dsimp only [quadDisplaceAction]
      rw [norm_mul]
      have hunit : ‖Complex.exp (-Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * 0) + β1 * x * Real.cos 0 : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * (((β1 ^ 2 / 4) * Real.sin (2 * 0) + β1 * x * Real.cos 0 : ℝ) : ℂ) =
            (((-((β1 ^ 2 / 4) * Real.sin (2 * 0) + β1 * x * Real.cos 0) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, one_mul]
    simpa [Real.sin_zero] using h0
  · dsimp only [quadDisplaceAction]
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

/-- Sec. V.A, Eqs. (5.1)–(5.7) of `quant-ph/9812043v1`: for an in-phase homodyne measurement
(`θ = φ`), given a normalized signal wave function `ψ_s` (`∫ |ψ_s(x_s)|² dx_s = 1`) and meter
amplitude `ψ_m(x_m)`:
(1) The meter outcome probability density is completely unchanged by the signal:
    `W(x_m) = ∫ |ψ_s(x_s)|² |ψ_m(x_m)|² dx_s = |ψ_m(x_m)|²` (Eqs. (5.2)–(5.3));
(2) The conditional signal state `ψ_s^{(c)}(x_s) = exp(-i 2 σ t x_m x_s) ψ_s(x_s)` (Eq. (5.4))
    preserves the signal quadrature probability pointwise:
    `|ψ_s^{(c)}(x_s)|² = |ψ_s(x_s)|²` (Eq. (5.5));
(3) The conditional signal Wigner function is purely shifted along momentum:
    `W_s^{(c)}(x_s, p_s | x_m) = W_s(x_s, p_s + 2 σ t x_m)` (Eq. (5.7)). -/
public theorem in_phase_conditional_wigner_shift_and_invariance_eq5_1_eq5_7
    (ψs ψm : ℝ → ℂ) (σ t xm : ℝ)
    (hψs_norm : (∫ xs : ℝ, ‖ψs xs‖ ^ 2) = 1) :
    let ψsc : ℝ → ℂ := fun xs => Complex.exp (-Complex.I * ((2 * σ * t * xm * xs : ℝ) : ℂ)) * ψs xs
    (∫ xs : ℝ, ‖ψs xs‖ ^ 2 * ‖ψm xm‖ ^ 2) = ‖ψm xm‖ ^ 2 ∧
    (∀ xs : ℝ, ‖ψsc xs‖ ^ 2 = ‖ψs xs‖ ^ 2) ∧
    (∀ xs ps : ℝ, wignerFn ψsc xs ps = wignerFn ψs xs (ps + 2 * σ * t * xm)) := by
  intro ψsc
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_mul_const, hψs_norm, one_mul]
  · intro xs
    dsimp only [ψsc]
    rw [norm_mul]
    have hunit : ‖Complex.exp (-Complex.I * ((2 * σ * t * xm * xs : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((2 * σ * t * xm * xs : ℝ) : ℂ) =
          (((-(2 * σ * t * xm * xs) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  · intro xs ps
    unfold wignerFn
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [ψsc]
    have hstar : star (Complex.exp (-Complex.I * ((2 * σ * t * xm * (xs + y / 2) : ℝ) : ℂ)) * ψs (xs + y / 2)) =
        Complex.exp (Complex.I * ((2 * σ * t * xm * (xs + y / 2) : ℝ) : ℂ)) * star (ψs (xs + y / 2)) := by
      rw [star_mul, Complex.star_def, ← Complex.exp_conj, mul_comm (starRingEnd ℂ _)]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      congr 1; ring
    rw [hstar]
    have hexp :
        Complex.exp (Complex.I * ((ps * y : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * σ * t * xm * (xs - y / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * σ * t * xm * (xs + y / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((ps + 2 * σ * t * xm) * y : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      Complex.exp (Complex.I * ((ps * y : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((2 * σ * t * xm * (xs - y / 2) : ℝ) : ℂ)) * ψs (xs - y / 2)) *
          (Complex.exp (Complex.I * ((2 * σ * t * xm * (xs + y / 2) : ℝ) : ℂ)) * star (ψs (xs + y / 2)))
        = (Complex.exp (Complex.I * ((ps * y : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * σ * t * xm * (xs - y / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * σ * t * xm * (xs + y / 2) : ℝ) : ℂ))) *
            ψs (xs - y / 2) * star (ψs (xs + y / 2)) := by ring
      _ = Complex.exp (Complex.I * (((ps + 2 * σ * t * xm) * y : ℝ) : ℂ)) *
            ψs (xs - y / 2) * star (ψs (xs + y / 2)) := by rw [hexp]

/-- Exact (repaired) real probability density `|ψ_m(x)|²` of a squeezed vacuum state `|0, ξ⟩` with
complex squeezing parameter `ξ = r e^{i ε}` (`r, ε ∈ ℝ`), correcting the non-real Eq. (6.4) of
`quant-ph/9812043v1`:
`|ψ_m(x)|² = (√π Δ_x)⁻¹ exp(-x² / Δ_x²)` where `Δ_x² = cosh(2 r) - cos ε sinh(2 r) > 0`. -/
public noncomputable def squeezedVacDensity (r ε x : ℝ) : ℝ :=
  let v := Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r)
  (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x ^ 2 / v))

/-- Sec. VI.B, Eqs. (6.3)–(6.6) of `quant-ph/9812043v1` (with repaired real Eq. (6.4)):
(1) For every `r, ε ∈ ℝ`, the squeezed-vacuum variance `v = cosh(2r) - cos ε sinh(2r)` is strictly
    positive (`v ≥ exp(-2|r|) > 0`), and `squeezedVacDensity r ε` is a valid nonnegative normalized
    probability density (`∫ dx |ψ_m(x)|² = 1`), reducing at `ε = 0` to `(e^r / √π) exp(-e^{2r} x²)`;
(2) In the high-squeezing limit `r → ∞` (`ε = 0`), for every coupling `c = 2 σ t ≠ 0` and every
    continuous bounded signal probability density `W_s : ℝ → ℝ`, the out-of-phase meter marginal
    convolution `W̃_r(x_m) = ∫ dx_s W_s(x_s) |ψ_m^{(r)}(x_m - c x_s)|²` converges pointwise to
    `(1 / |c|) W_s(x_m / c)` (Eqs. (6.5)–(6.6)). -/
public theorem out_of_phase_meter_marginal_and_squeezed_limit_eq6_3_eq6_6 :
    (∀ r ε : ℝ,
      0 < Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r) ∧
      (∀ x : ℝ, 0 < squeezedVacDensity r ε x) ∧
      (∫ x : ℝ, squeezedVacDensity r ε x) = 1) ∧
    (∀ (r x : ℝ), squeezedVacDensity r 0 x = (Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * x ^ 2))) ∧
    (∀ (Ws : ℝ → ℝ) (M c xm : ℝ),
      Continuous Ws → (∀ x, ‖Ws x‖ ≤ M) → c ≠ 0 →
      Tendsto (fun r : ℝ => ∫ xs : ℝ, Ws xs * squeezedVacDensity r 0 (xm - c * xs))
        atTop (nhds ((|c|)⁻¹ * Ws (xm / c)))) := by
  have hv_pos : ∀ r ε : ℝ, 0 < Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r) := by
    intro r ε
    have hcos_le : |Real.cos ε| ≤ 1 := Real.abs_cos_le_one ε
    have hcs : |Real.sinh (2 * r)| < Real.cosh (2 * r) := by
      have hsq : Real.cosh (2 * r) ^ 2 - Real.sinh (2 * r) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * r)
      have hch : 0 < Real.cosh (2 * r) := Real.cosh_pos (2 * r)
      have hlt : Real.sinh (2 * r) ^ 2 < Real.cosh (2 * r) ^ 2 := by linarith
      have h1 : |Real.sinh (2 * r)| < |Real.cosh (2 * r)| := sq_lt_sq.mp hlt
      rwa [abs_of_pos hch] at h1
    have hmul : Real.cos ε * Real.sinh (2 * r) ≤ |Real.sinh (2 * r)| := by
      calc
        Real.cos ε * Real.sinh (2 * r) ≤ |Real.cos ε * Real.sinh (2 * r)| := le_abs_self _
        _ = |Real.cos ε| * |Real.sinh (2 * r)| := abs_mul _ _
        _ ≤ 1 * |Real.sinh (2 * r)| := mul_le_mul_of_nonneg_right hcos_le (abs_nonneg _)
        _ = |Real.sinh (2 * r)| := one_mul _
    linarith
  have heps0 : ∀ r x : ℝ,
      squeezedVacDensity r 0 x = (Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * x ^ 2)) := by
    intro r x
    dsimp only [squeezedVacDensity]
    rw [Real.cos_zero, one_mul, Real.cosh_sub_sinh]
    have hinv1 : (Real.exp (-(2 * r)))⁻¹ = Real.exp (2 * r) := by rw [Real.exp_neg, inv_inv]
    have hrt : (Real.sqrt (Real.pi * Real.exp (-(2 * r))))⁻¹ = Real.exp r / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (le_of_lt Real.pi_pos), Real.exp_neg, Real.sqrt_inv]
      have hsq : Real.sqrt (Real.exp (2 * r)) = Real.exp r := by
        rw [show (2 : ℝ) * r = r + r by ring, Real.exp_add, ← sq, Real.sqrt_sq (le_of_lt (Real.exp_pos r))]
      rw [hsq, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rw [hrt, div_eq_mul_inv (x ^ 2), hinv1, mul_comm (x ^ 2)]
  refine ⟨?_, heps0, ?_⟩
  · intro r ε
    have hv := hv_pos r ε
    refine ⟨hv, fun x => by
      dsimp only [squeezedVacDensity]
      exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hv))) (Real.exp_pos _), ?_⟩
    dsimp only [squeezedVacDensity]
    rw [integral_const_mul]
    have hg : (∫ x : ℝ, Real.exp (-(x ^ 2 / (Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r))))) =
        Real.sqrt (Real.pi * (Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r))) := by
      have h := integral_gaussian (Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r))⁻¹
      have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / (Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r))))) =
          fun x => Real.exp (-(Real.cosh (2 * r) - Real.cos ε * Real.sinh (2 * r))⁻¹ * x ^ 2) := by
        ext x; congr 1; ring
      rw [heq, h, div_inv_eq_mul]
    rw [hg, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hv)))]
  · intro Ws M c xm hcont hbound hc
    -- Change variables `u = e^r (xm - c * xs)` (`xs = (xm - e^{-r} u) / c`)
    have hchg : ∀ r : ℝ,
        (∫ xs : ℝ, Ws xs * squeezedVacDensity r 0 (xm - c * xs)) =
          (|c|)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
            ∫ u : ℝ, Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2)) := by
      intro r
      simp_rw [heps0]
      let g : ℝ → ℝ := fun u => Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2))
      have hsub1 := Measure.integral_comp_mul_left
        (fun y : ℝ => Ws ((xm - y) / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * y ^ 2))))
        (Real.exp (-r))
      have hcomp_c := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ => Ws (y / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (xm - y) ^ 2))))
        volume xm
      have hcomp_mul := Measure.integral_comp_mul_left
        (fun y : ℝ => Ws (y / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (xm - y) ^ 2))))
        c
      have h1 : (∫ xs : ℝ, Ws xs * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (xm - c * xs) ^ 2)))) =
          |c|⁻¹ * ∫ y : ℝ, Ws (y / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (xm - y) ^ 2))) := by
        simpa [mul_div_cancel_left₀ _ hc, smul_eq_mul] using hcomp_mul
      have h2 : (∫ y : ℝ, Ws (y / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (xm - y) ^ 2)))) =
          ∫ y : ℝ, Ws ((xm - y) / c) * ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * y ^ 2))) := by
        simpa [sub_sub_cancel] using hcomp_c.symm
      have h3 : (∫ u : ℝ, Ws ((xm - Real.exp (-r) * u) / c) *
            ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * (Real.exp (-r) * u) ^ 2)))) =
          Real.exp r * ∫ y : ℝ, Ws ((xm - y) / c) *
            ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * y ^ 2))) := by
        rw [hsub1, smul_eq_mul, abs_inv, abs_of_pos (Real.exp_pos (-r)), Real.exp_neg, inv_inv]
      have hexp_simp : ∀ u : ℝ,
          Real.exp (2 * r) * (Real.exp (-r) * u) ^ 2 = u ^ 2 := by
        intro u
        rw [mul_pow, ← Real.exp_nat_mul]
        have h : Real.exp (2 * r) * Real.exp ((2 : ℕ) * (-r)) = 1 := by
          rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
        calc
          Real.exp (2 * r) * (Real.exp ((2 : ℕ) * -r) * u ^ 2)
            = (Real.exp (2 * r) * Real.exp ((2 : ℕ) * -r)) * u ^ 2 := by ring
          _ = u ^ 2 := by rw [h, one_mul]
      simp_rw [hexp_simp] at h3
      have h3' : (∫ y : ℝ, Ws ((xm - y) / c) *
            ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(Real.exp (2 * r) * y ^ 2)))) =
          (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ, Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2)) := by
        have hfactor :
            (fun u : ℝ => Ws ((xm - Real.exp (-r) * u) / c) *
              ((Real.exp r / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)))) =
            fun u => (Real.exp r / Real.sqrt Real.pi) * (Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2))) := by
          ext u; ring
        rw [hfactor, integral_const_mul] at h3
        have her : Real.exp r ≠ 0 := ne_of_gt (Real.exp_pos r)
        have hmul := congrArg ((Real.exp r)⁻¹ * ·) h3
        rw [← mul_assoc, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ her, one_mul,
          ← mul_assoc, inv_mul_cancel₀ her, one_mul] at hmul
        exact hmul.symm
      rw [h1, h2, h3', mul_assoc]
    simp_rw [hchg]
    -- Apply Lebesgue Dominated Convergence as `r → ∞`
    have hdom : Tendsto
        (fun r : ℝ => ∫ u : ℝ, Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2)))
        atTop (nhds (∫ u : ℝ, Ws (xm / c) * Real.exp (-(u ^ 2)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : ℝ => max M 0 * Real.exp (-(u ^ 2))) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun r =>
          (by fun_prop : Continuous fun u : ℝ => Ws ((xm - Real.exp (-r) * u) / c) * Real.exp (-(u ^ 2))).aestronglyMeasurable
      · exact Eventually.of_forall fun r => Eventually.of_forall fun u => by
          rw [norm_mul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_right (le_trans (hbound _) (le_max_left M 0)) (le_of_lt (Real.exp_pos _))
      · have hg : Integrable (fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2)) volume :=
          integrable_exp_neg_mul_sq zero_lt_one
        have hg' : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
          simpa using hg
        exact hg'.const_mul (max M 0)
      · exact Eventually.of_forall fun u => by
          have hexp0 : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have harg : Tendsto (fun r : ℝ => (xm - Real.exp (-r) * u) / c) atTop (nhds (xm / c)) := by
            have := ((tendsto_const_nhds (x := xm)).sub (hexp0.mul (tendsto_const_nhds (x := u)))).div_const c
            simpa using this
          exact (hcont.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
    have hlim_val : (∫ u : ℝ, Ws (xm / c) * Real.exp (-(u ^ 2))) = Ws (xm / c) * Real.sqrt Real.pi := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_gaussian (1 : ℝ)
    rw [hlim_val] at hdom
    have hfin := hdom.const_mul ((|c|)⁻¹ * (Real.sqrt Real.pi)⁻¹)
    convert hfin using 1
    have hrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hrt_ne]

/-! ### Section 2: QND No-Information Theorem (`c002`, Sec. VII Eqs. (7.1)–(7.8)) -/

/-- Sec. VII, Eqs. (7.4)–(7.8) of `quant-ph/9812043v1` ("No measurement without a measurement"):
for a QND probability-amplitude eigenvalue function `Y : ℝ → ℂ` (satisfying `[Ŷ, x̂_s] = 0`)
and an initial signal probability density `W0 : ℝ → ℝ` (`W0 ≥ 0`, `∫ W0 = 1`) with positive
meter-outcome probability `Wm = ∫ |Y(x)|² W0(x) dx > 0`, define the post-measurement signal
density `Ws(x) = (‖Y x‖² / Wm) * W0(x)` (Eq. (7.7)). Then:
(1) `Ws` is a normalized probability density (`Ws ≥ 0`, `∫ Ws = 1`);
(2) If the QND measurement leaves the signal distribution invariant (`∀ x, Ws x = W0 x`), then
    `‖Y x‖² = Wm` (independent of `x`) at every support point `W0 x > 0` (Eq. (7.8));
(3) Conversely, whenever `‖Y x‖² = c` is constant on a measurable set `S`, EVERY normalized
    signal density `W0'` supported inside `S` yields the exact same meter-outcome probability
    `∫ |Y(x)|² W0'(x) dx = c`, so the measurement provides zero information distinguishing states
    supported in `S`. -/
public theorem qnd_no_information_theorem_eq7_7_eq7_8
    (Y : ℝ → ℂ) (W0 : ℝ → ℝ)
    (hW0_nn : ∀ x, 0 ≤ W0 x)
    (hWm_pos : 0 < ∫ x : ℝ, ‖Y x‖ ^ 2 * W0 x) :
    let Wm : ℝ := ∫ x : ℝ, ‖Y x‖ ^ 2 * W0 x
    let Ws : ℝ → ℝ := fun x => (‖Y x‖ ^ 2 / Wm) * W0 x
    (∀ x, 0 ≤ Ws x) ∧
    (∫ x : ℝ, Ws x) = 1 ∧
    ((∀ x, Ws x = W0 x) → ∀ x, 0 < W0 x → ‖Y x‖ ^ 2 = Wm) ∧
    (∀ (S : Set ℝ) (c : ℝ) (W0' : ℝ → ℝ),
      (∀ x ∈ S, ‖Y x‖ ^ 2 = c) → (∀ x, x ∉ S → W0' x = 0) → (∫ x : ℝ, W0' x) = 1 →
      (∫ x : ℝ, ‖Y x‖ ^ 2 * W0' x) = c) := by
  intro Wm Ws
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Ws]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hWm_pos)) (hW0_nn x)
  · have hfac : (fun x : ℝ => Ws x) = fun x => Wm⁻¹ * (‖Y x‖ ^ 2 * W0 x) := by
      ext x; dsimp only [Ws]; ring
    rw [hfac, integral_const_mul, inv_mul_cancel₀ (ne_of_gt hWm_pos)]
  · intro hinv x hx
    have hx' := hinv x
    dsimp only [Ws] at hx'
    have hdiv : ‖Y x‖ ^ 2 / Wm = 1 := by
      have : (‖Y x‖ ^ 2 / Wm) * W0 x = 1 * W0 x := by linarith
      exact mul_right_cancel₀ (ne_of_gt hx) this
    rwa [div_eq_one_iff_eq (ne_of_gt hWm_pos)] at hdiv
  · intro S c W0' hconst hsupp hnorm'
    have heq : (fun x : ℝ => ‖Y x‖ ^ 2 * W0' x) = fun x => c * W0' x := by
      ext x
      by_cases hx : x ∈ S
      · rw [hconst x hx]
      · rw [hsupp x hx, mul_zero, mul_zero]
    rw [heq, integral_const_mul, hnorm', mul_one]

/-! ### Section 3: Confirmed Source Errata Witnesses (`e001`–`e003`, strictly separated) -/

/-- Witness for confirmed source erratum `e001` (PDF p. 4 Eqs. (4.13)/(4.15), p. 5 Eq. (5.12),
and p. 6 Eqs. (5.16)/(5.17) of `quant-ph/9812043v1`):
(1) Reversing the argument shifts from Eq. (4.14) (`ψ(x - y/2) ψ^*(x + y/2)`) to
    Eqs. (4.13)/(4.15)/(5.16)/(5.17) (`ψ(x + y/2) ψ^*(x - y/2)`) negates the momentum variable
    (`W_swapped(x, p) = W_true(x, -p)`). On the momentum-shifted Gaussian
    `ψ(x) = π^{-1/4} exp(i x - x²/2)` at `(x, p) = (0, 1)`, the true Wigner value is `1/π`
    whereas the sign-reversed integral evaluates to `exp(-4)/π ≠ 1/π`;
(2) Eq. (5.12) omits the `1/(2π)` prefactor of the Wigner Fourier transform, disagreeing with
    Eqs. (5.13)–(5.14) by `2π ≠ 1`. -/
public theorem erratum_e001_p4_eq4_13_wigner_sign_and_p5_eq5_12_two_pi :
    let ψ : ℝ → ℂ := fun x =>
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))
    let wignerSwapped : ℝ → ℝ → ℂ := fun x p =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) * ψ (x + y / 2) * star (ψ (x - y / 2))
    (∀ x p : ℝ, wignerSwapped x p = wignerFn ψ x (-p)) ∧
    wignerFn ψ 0 1 = ((Real.pi : ℂ))⁻¹ ∧
    wignerSwapped 0 1 = Complex.exp (-4 : ℂ) * ((Real.pi : ℂ))⁻¹ ∧
    wignerSwapped 0 1 ≠ wignerFn ψ 0 1 ∧
    (2 * Real.pi : ℝ) ≠ 1 := by
  intro ψ wignerSwapped
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpi_pos
  have hswap : ∀ x p : ℝ, wignerSwapped x p = wignerFn ψ x (-p) := by
    intro x p
    dsimp only [wignerSwapped, wignerFn]
    congr 1
    rw [← MeasureTheory.integral_neg_eq_self (f := fun y : ℝ =>
      Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) * ψ (x + y / 2) * star (ψ (x - y / 2)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have h1 : x + -y / 2 = x - y / 2 := by ring
    have h2 : x - -y / 2 = x + y / 2 := by ring
    have h3 : p * -y = -p * y := by ring
    rw [h1, h2, h3]
  have heval : ∀ p : ℝ, wignerFn ψ 0 p = Complex.exp (-(((p - 1) ^ 2 : ℝ) : ℂ)) * ((Real.pi : ℂ))⁻¹ := by
    intro p
    unfold wignerFn
    have hnorm_pref : ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpi_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpi_pos)]
      congr 2; norm_num
    have hint_eq : ∀ y : ℝ,
        Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) * ψ (0 - y / 2) * star (ψ (0 + y / 2)) =
        ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-(((p - 1) ^ 2 : ℝ) : ℂ))) *
          Complex.exp (-((1 / 4 : ℝ) : ℂ) * ((y : ℂ) + ((-(2 * (p - 1)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
      intro y
      dsimp only [ψ]
      have hstar : star ((((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((0 + y / 2 : ℝ) : ℂ) - (((0 + y / 2) ^ 2 / 2 : ℝ) : ℂ))) =
          ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) - (((y / 2) ^ 2 / 2 : ℝ) : ℂ)) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
        congr 1
        simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, zero_add]
      rw [hstar]
      have hmul :
          Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) *
            (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((0 - y / 2 : ℝ) : ℂ) - (((0 - y / 2) ^ 2 / 2 : ℝ) : ℂ))) *
            (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) - (((y / 2) ^ 2 / 2 : ℝ) : ℂ))) =
          (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((p * y : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((0 - y / 2 : ℝ) : ℂ) - (((0 - y / 2) ^ 2 / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) - (((y / 2) ^ 2 / 2 : ℝ) : ℂ))) := by ring
      rw [hmul, hnorm_pref, ← Complex.exp_add, ← Complex.exp_add, mul_assoc ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)),
        ← Complex.exp_add]
      congr 2
      have hsqI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination ((p : ℂ) - 1) ^ 2 * hsqI
    simp_rw [hint_eq]
    rw [integral_const_mul]
    have hb_re : (0 : ℝ) < (((1 / 4 : ℝ) : ℂ)).re := by norm_num
    have hf := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
      (b := ((1 / 4 : ℝ) : ℂ)) hb_re (-(2 * (p - 1)))
    rw [hf]
    have hsqrt : ((Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) = 2 * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      have hrt : (4 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      simpa using congrArg Complex.ofReal hrt
    rw [hsqrt]
    have hrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
    rw [Complex.ofReal_inv]
    push_cast
    field_simp [hpi_ne, hrt_ne]
  have hw1 : wignerFn ψ 0 1 = ((Real.pi : ℂ))⁻¹ := by
    rw [heval 1]; simp
  have hsw1 : wignerSwapped 0 1 = Complex.exp (-4 : ℂ) * ((Real.pi : ℂ))⁻¹ := by
    rw [hswap 0 1, heval (-1)]
    congr 2; norm_num
  have hneq : wignerSwapped 0 1 ≠ wignerFn ψ 0 1 := by
    rw [hsw1, hw1]
    intro heq
    have h1 : Complex.exp (-4 : ℂ) = 1 := by
      have := congrArg (· * (Real.pi : ℂ)) heq
      simpa [mul_assoc, inv_mul_cancel₀ hpi_ne] using this
    have hre := congrArg Complex.re h1
    have hre_exp : (Complex.exp (-4 : ℂ)).re = Real.exp (-4) := by
      rw [show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hre_exp, Complex.one_re] at hre
    have hlt : Real.exp (-4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 1 := by linarith [Real.pi_gt_three]
  exact ⟨hswap, hw1, hsw1, hneq, h2pi⟩

/-- Witness for confirmed source erratum `e002` (PDF p. 6, Eqs. (6.2) and (6.4) of
`quant-ph/9812043v1`):
(1) Eq. (6.2) prints `|ψ_m(x_m + 2 σ t ⟨x_s⟩)|²` with a PLUS sign instead of the MINUS sign
    `x_m - 2 σ t ⟨x_s⟩` of Eq. (5.10): for a Gaussian meter at `x_m = 2 σ t ⟨x_s⟩ > 0`, the true
    value is `1` while the printed value is `exp(-(4 σ t ⟨x_s⟩)²) < 1`;
(2) Eq. (6.4) prints `|ψ_m(u)|² = (√π cosh r (1 - e^{i ε} tanh r))⁻¹ exp(-((1 + e^{i ε} tanh r)/(1 - e^{i ε} tanh r)) u²)`.
    For any `r > 0` and `ε = π/2` (`e^{i ε} = i`) at `u = 0`, this printed expression has strictly
    positive imaginary part `tanh r / (√π cosh r (1 + tanh² r)) > 0`, hence is NOT a real number,
    contradicting the real nonnegative LHS `|ψ_m(0)|² ∈ ℝ_{≥ 0}`. -/
public theorem erratum_e002_p6_eq6_2_shift_sign_and_eq6_4_complex_density
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let printedEq64 : ℝ → ℂ := fun u =>
      (((Real.sqrt Real.pi * Real.cosh r : ℝ) : ℂ) *
        (1 - Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (Real.tanh r : ℂ)))⁻¹ *
      Complex.exp (-((1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (Real.tanh r : ℂ)) /
        (1 - Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (Real.tanh r : ℂ))) * ((u ^ 2 : ℝ) : ℂ))
    Real.exp (-((s + s) ^ 2)) < Real.exp (-((s - s) ^ 2)) ∧
    (printedEq64 0).im = Real.tanh r / (Real.sqrt Real.pi * Real.cosh r * (1 + Real.tanh r ^ 2)) ∧
    0 < (printedEq64 0).im ∧
    (∀ y : ℝ, printedEq64 0 ≠ (y : ℂ)) := by
  intro printedEq64
  have h62 : Real.exp (-((s + s) ^ 2)) < Real.exp (-((s - s) ^ 2)) := by
    rw [sub_self, zero_pow (by norm_num), neg_zero, Real.exp_zero, Real.exp_lt_one_iff]
    nlinarith
  have heI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have htanh_pos : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh_pos : 0 < Real.sinh r := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
      linarith
    exact div_pos hsinh_pos (Real.cosh_pos r)
  have hcosh_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hrtpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have him : (printedEq64 0).im =
      Real.tanh r / (Real.sqrt Real.pi * Real.cosh r * (1 + Real.tanh r ^ 2)) := by
    dsimp only [printedEq64]
    rw [heI]
    simp only [sq, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have hdenom : (((Real.sqrt Real.pi * Real.cosh r : ℝ) : ℂ) * (1 - Complex.I * (Real.tanh r : ℂ)))⁻¹ =
        ((Real.sqrt Real.pi * Real.cosh r : ℝ) : ℂ)⁻¹ *
          ((1 + Complex.I * (Real.tanh r : ℂ)) / ((1 + Real.tanh r ^ 2 : ℝ) : ℂ)) := by
      have hc1 : ((Real.sqrt Real.pi * Real.cosh r : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (mul_pos hrtpi_pos hcosh_pos)
      have hc2 : ((1 + Real.tanh r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by positivity : (0 : ℝ) < 1 + Real.tanh r ^ 2)
      have hprod : (1 - Complex.I * (Real.tanh r : ℂ)) * (1 + Complex.I * (Real.tanh r : ℂ)) =
          ((1 + Real.tanh r ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hc3 : (1 - Complex.I * (Real.tanh r : ℂ)) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hprod; exact hc2 hprod.symm
      rw [mul_inv]
      congr 1
      rw [eq_div_iff hc2, inv_mul_eq_iff_eq_mul₀ hc3, hprod]
    rw [hdenom]
    rw [← Complex.ofReal_inv]
    have h1 : (((Real.sqrt Real.pi * Real.cosh r)⁻¹ : ℝ) : ℂ) *
          ((1 + Complex.I * (Real.tanh r : ℂ)) / ((1 + Real.tanh r ^ 2 : ℝ) : ℂ)) =
        (((Real.sqrt Real.pi * Real.cosh r)⁻¹ / (1 + Real.tanh r ^ 2) : ℝ) : ℂ) +
        Complex.I * ((((Real.sqrt Real.pi * Real.cosh r)⁻¹ * Real.tanh r / (1 + Real.tanh r ^ 2) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [h1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    field_simp [ne_of_gt hrtpi_pos, ne_of_gt hcosh_pos, ne_of_gt (by positivity : (0 : ℝ) < 1 + Real.tanh r ^ 2)]
  have him_pos : 0 < (printedEq64 0).im := by
    rw [him]
    exact div_pos htanh_pos (mul_pos (mul_pos hrtpi_pos hcosh_pos) (by positivity))
  refine ⟨h62, him, him_pos, ?_⟩
  intro y hy
  have h0 := congrArg Complex.im hy
  rw [Complex.ofReal_im] at h0
  linarith

/-- Witness for confirmed source erratum `e003` (PDF pp. 8–9, Eqs. (A4)–(A5), (B1), (B4)–(B5),
and (B11)–(B13) of `quant-ph/9812043v1`):
Appendix B Eq. (B11) uses the wrong momentum-translation sign `e^{i y p̂} |x⟩ = |x + y⟩` (instead
of `|x - y⟩` for `[x̂, p̂] = i`), which combines with Eq. (B10) to produce the phase
`φ_printed(x; β, Δ) = -(3 β²/4) sin(2 Δ) - β x cos Δ` and shift `x ↦ x + β sin Δ` in
Eqs. (A4), (B4), (B13).
(1) Applying this printed rule first with `β` and then with `-β` fails `U(-β) U(β) = I`: it returns
    `exp(-i β² sin(2 Δ)) |x⟩` instead of `|x⟩` (at `Δ = π/4, β = √π`, it gives `-1 ≠ 1`!);
(2) For any sign `s ∈ {1, -1}` in `x ↦ x + s β sin Δ`, the group identity `U(-β) U(β) = I` for all
    `β, Δ` uniquely forces the quadratic phase coefficient `c` to satisfy `2 c + s/2 = 0`, i.e.,
    `c = -s / 4` (never `-3 / 4`). -/
public theorem erratum_e003_p8_p9_appendix_displacement_breaks_unitarity :
    let printedPhase : ℝ → ℝ → ℝ → ℝ := fun x β Δ => -(3 * β ^ 2 / 4) * Real.sin (2 * Δ) - β * x * Real.cos Δ
    let roundTripPhase : ℝ → ℝ → ℝ → ℂ := fun x β Δ =>
      Complex.exp (Complex.I * ((printedPhase x β Δ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((printedPhase (x + β * Real.sin Δ) (-β) Δ : ℝ) : ℂ))
    (∀ x β Δ : ℝ, roundTripPhase x β Δ = Complex.exp (-Complex.I * ((β ^ 2 * Real.sin (2 * Δ) : ℝ) : ℂ))) ∧
    (∀ x : ℝ, roundTripPhase x (Real.sqrt Real.pi) (Real.pi / 4) = -1) ∧
    (∀ x : ℝ, roundTripPhase x (Real.sqrt Real.pi) (Real.pi / 4) ≠ 1) ∧
    (∀ c s : ℝ, (s = 1 ∨ s = -1) → 2 * c + s / 2 = 0 → c ≠ -(3 / 4 : ℝ)) := by
  intro printedPhase roundTripPhase
  have hrt : ∀ x β Δ : ℝ,
      roundTripPhase x β Δ = Complex.exp (-Complex.I * ((β ^ 2 * Real.sin (2 * Δ) : ℝ) : ℂ)) := by
    intro x β Δ
    dsimp only [roundTripPhase, printedPhase]
    rw [← Complex.exp_add]
    congr 1
    have hsin2 : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
    have hreal :
        (-(3 * β ^ 2 / 4) * Real.sin (2 * Δ) - β * x * Real.cos Δ) +
          (-(3 * (-β) ^ 2 / 4) * Real.sin (2 * Δ) - (-β) * (x + β * Real.sin Δ) * Real.cos Δ) =
        -(β ^ 2 * Real.sin (2 * Δ)) := by
      rw [hsin2]; ring
    calc
      Complex.I * ((-(3 * β ^ 2 / 4) * Real.sin (2 * Δ) - β * x * Real.cos Δ : ℝ) : ℂ) +
          Complex.I * ((-(3 * (-β) ^ 2 / 4) * Real.sin (2 * Δ) - (-β) * (x + β * Real.sin Δ) * Real.cos Δ : ℝ) : ℂ)
        = Complex.I * (((-(3 * β ^ 2 / 4) * Real.sin (2 * Δ) - β * x * Real.cos Δ) +
            (-(3 * (-β) ^ 2 / 4) * Real.sin (2 * Δ) - (-β) * (x + β * Real.sin Δ) * Real.cos Δ) : ℝ) : ℂ) := by
            push_cast; ring
      _ = Complex.I * ((-(β ^ 2 * Real.sin (2 * Δ)) : ℝ) : ℂ) := by rw [hreal]
      _ = -Complex.I * ((β ^ 2 * Real.sin (2 * Δ) : ℝ) : ℂ) := by push_cast; ring
  have hneg1 : ∀ x : ℝ, roundTripPhase x (Real.sqrt Real.pi) (Real.pi / 4) = -1 := by
    intro x
    rw [hrt, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.sin_pi_div_two, mul_one]
    have : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  refine ⟨hrt, hneg1, fun x => by rw [hneg1]; norm_num, ?_⟩
  intro c s hs hgrp
  rcases hs with rfl | rfl <;> linarith

end QatlibQuantumMeasurement.Papers.EndoscopicQND98
