module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sampling Functions for Multimode Homodyne Tomography with a Single Local Oscillator

Formalizes the core analytical theory of J. Fiurášek,
*Sampling functions for multimode homodyne tomography with a single local oscillator*
(`quant-ph/0006023v1`), covering:

* **Section 1 (`c001`, Eqs. (4)–(6), (15)–(21), (26)–(30))**:
  - Hyperspherical mode weights `u_j(θ)` satisfying `∑_{j=1}^N u_j(θ)² = 1` (preserving the
    canonical commutation relation `[A, A†] = 1` of the single local oscillator mode);
  - Exact beam-splitter vacuum-noise characteristic-function identity Eq. (18), exact
    loss-compensated ordering shift `s → s + (1 - η)/η` and quadrature rescaling `X → X/√η`
    (Eqs. (19)–(20)), exact sampling threshold `s < -(1 - η)/η = s_η` (Eq. (21)), and the
    `η > 1/2` threshold for the Husimi `Q`-function (`s = -1`);
  - Exact `N = 1` radial sampling integral convergence for `s < 0` (`S_1(0; s) = 1 / (π² |s|)`)
    and divergence for `s ≥ 0`.
* **Section 2 (`c002`, Eqs. (35)–(58), (A1)–(A6))**:
  - General physicists' Hermite summation rule Eq. (41) for arbitrary degree `l`;
  - Exact normal-ordering (`s = 1`) loss rescaling `D_{mn}(X, θ, ψ; 1, η) = η^{-M/2} D_{mn}(X, θ, ψ; 1)`
    (Eqs. (50)–(51));
  - **Repaired** general continuous (`[0, π]`) and equidistant discrete (`l < N_θ`) biorthogonality
    between `G_k^l(θ)` and `F_m^{l,rep}(θ) = ∑_{n=0}^l e^{-i(l-2n)θ} E_{mn}^l` with quadrature
    weight `π / N_θ` (repaired Eqs. (45), (48)–(49), (55), (A1)–(A6));
  - Phase-aliasing discrete orthogonality for `m, n < N_ψ` (Eqs. (52)–(54)) and sampling-point
    resource savings `P(M, N) = C(M + 2N - 1, M) < (M + 1)^{2N - 1} = R(M, N)` (Eqs. (57)–(58)).
* **Section 3 (Confirmed source errata witnesses `e001`–`e003`, strictly separated)**:
  - `e001` (PDF p. 5, Eq. (29)): lower limit `k_N = 1` instead of `0` collapses the sum to `0`
    whenever `ν_N = 0` (e.g. vacuum matrix elements), contradicting `S_1(0; -1) = 1/π² > 0`;
  - `e002` (PDF p. 8 Eq. (48) & p. 12 Eq. (A5)): wrong exponent sign `e^{+i(l-2k)θ}` instead of
    `e^{-i(l-2k)θ}` yields `∫_0^π G_m^l(θ) F_m^{l,printed}(θ) dθ = -1 ≠ +1` whenever `l - m` is odd
    (including `(l, m) = (1, 0)` and `(2, 1)`, opposite in sign to Fig. 4);
  - `e003` (PDF p. 8, Eq. (55)): missing trapezoidal quadrature weight `π / N_θ` makes the
    unweighted discrete sum equal `N_θ / π ≠ 1` for every `N_θ : ℕ` even at `l = m = k = 0`.
-/

namespace QatlibQuantumMeasurement.Papers.MultimodeLO00

open MeasureTheory Polynomial

/-! ### Section 1: Hyperspherical Modes, Loss Shift & Threshold (`c001`, Eqs. (4)–(6), (15)–(21)) -/

/-- Hyperspherical amplitude weights `u_j(θ)` of Eqs. (5)–(6) in `quant-ph/0006023v1`:
for `N ≥ 1` modes and angles `θ : Fin (N - 1) → ℝ`,
`u_j(θ) = (∏_{l < j} sin θ_l) * cos θ_j` for `j < N - 1` and
`u_{N-1}(θ) = ∏_{l < N - 1} sin θ_l`. -/
public noncomputable def hypersphericalWeight : (N : ℕ) → (Fin (N - 1) → ℝ) → Fin N → ℝ
  | 0, _, j => Fin.elim0 j
  | 1, _, _ => 1
  | N + 2, θ, j =>
      if h : j.val = 0 then Real.cos (θ ⟨0, by omega⟩)
      else Real.sin (θ ⟨0, by omega⟩) *
        hypersphericalWeight (N + 1) (fun l => θ ⟨l.val + 1, by omega⟩) ⟨j.val - 1, by omega⟩

/-- Eqs. (4)–(6) of `quant-ph/0006023v1`: for every mode count `N ≥ 1`, every hyperspherical angle
vector `θ : Fin (N - 1) → ℝ`, and every phase vector `ψ : Fin N → ℝ`, the real weights satisfy
`∑_{j} u_j(θ)² = 1` and the complex mode amplitudes `z_j = u_j(θ) e^{-i ψ_j}` lie on the unit
sphere `∑_j ‖z_j‖² = 1` (preserving the canonical boson commutator `[A, A†] = 1`). -/
public theorem hyperspherical_unit_sphere_eq4_eq6 {N : ℕ} (hN : 1 ≤ N)
    (θ : Fin (N - 1) → ℝ) (ψ : Fin N → ℝ) :
    (∑ j : Fin N, hypersphericalWeight N θ j ^ 2 = 1) ∧
    (∑ j : Fin N, ‖(hypersphericalWeight N θ j : ℂ) * Complex.exp (-Complex.I * (ψ j : ℂ))‖ ^ 2 = 1) := by
  have hreal : ∀ (n : ℕ) (φ : Fin n → ℝ),
      ∑ j : Fin (n + 1), hypersphericalWeight (n + 1) φ j ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
      intro φ
      simp [hypersphericalWeight]
    | succ m ih =>
      intro φ
      rw [Fin.sum_univ_succ]
      let φ' : Fin m → ℝ := fun l => φ ⟨l.val + 1, by omega⟩
      have h0 : hypersphericalWeight (m + 2) φ 0 = Real.cos (φ ⟨0, by omega⟩) := rfl
      have hsucc : ∀ k : Fin (m + 1),
          hypersphericalWeight (m + 2) φ k.succ =
            Real.sin (φ ⟨0, by omega⟩) *
              hypersphericalWeight (m + 1) φ' k := by
        intro k
        rw [hypersphericalWeight]
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        rfl
      rw [h0]
      simp_rw [hsucc, mul_pow, ← Finset.mul_sum]
      rw [ih φ', mul_one]
      exact Real.cos_sq_add_sin_sq _
  rcases Nat.exists_eq_add_of_le' hN with ⟨n, rfl⟩
  have h1 : ∑ j : Fin (n + 1), hypersphericalWeight (n + 1) θ j ^ 2 = 1 := hreal n θ
  refine ⟨h1, ?_⟩
  have hnorm : ∀ j : Fin (n + 1),
      ‖(hypersphericalWeight (n + 1) θ j : ℂ) * Complex.exp (-Complex.I * (ψ j : ℂ))‖ ^ 2 =
        hypersphericalWeight (n + 1) θ j ^ 2 := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-Complex.I * (ψ j : ℂ))‖ = 1 := by
      have : -Complex.I * (ψ j : ℂ) = (((-(ψ j) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, sq_abs]
  simp_rw [hnorm]
  exact h1

/-- Eqs. (17)–(21) of `quant-ph/0006023v1`: under beam-splitter vacuum-noise loss
`X' = √η X + √(1 - η) X_vac` with efficiency `η ∈ (0, 1)` and vacuum quadrature density
`w_vac(x) = π^{-1/2} exp(-x²)`:
(1) the vacuum characteristic function at frequency `k` is `exp(-k² / 4)`;
(2) multiplying the signal characteristic function `⟨e^{i √2 r X}⟩` by the vacuum factor at
    `k = √(2(1-η)/η) r` yields Eq. (18) `⟨e^{i √2 r X}⟩ = exp(((1 - η)/(2 η)) r²) ⟨e^{i √(2/η) r X'}⟩`;
(3) the Gaussian weight in Eq. (15) shifts `s ↦ s + (1 - η)/η` (Eqs. (19)–(20)), converging iff
    `s < -(1 - η)/η = s_η` (Eq. (21));
(4) for the Husimi `Q`-function (`s = -1`), direct sampling is possible iff `η > 1/2`. -/
public theorem sampling_kernel_loss_shift_and_threshold_eq18_eq21
    {η r s : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let wVac : ℝ → ℝ := fun x => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2))
    let kVac : ℝ := Real.sqrt (2 * (1 - η) / η) * r
    let sEta : ℝ := -((1 - η) / η)
    (∫ x : ℝ, Complex.exp (Complex.I * ((kVac * x : ℝ) : ℂ)) * (wVac x : ℂ)) =
      Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ)) ∧
    (Complex.exp ((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ) *
      Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ)) = 1) ∧
    (Real.exp (s * r ^ 2 / 2) * Real.exp (((1 - η) / (2 * η)) * r ^ 2) =
      Real.exp ((s + (1 - η) / η) * r ^ 2 / 2)) ∧
    (s + (1 - η) / η < 0 ↔ s < sEta) ∧
    ((-1 : ℝ) + (1 - η) / η < 0 ↔ (1 / 2 : ℝ) < η) := by
  intro wVac kVac sEta
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrtpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
  have hk_sq : kVac ^ 2 / 4 = ((1 - η) / (2 * η)) * r ^ 2 := by
    dsimp only [kVac]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hη0]
    ring
  have hvac_cf : (∫ x : ℝ, Complex.exp (Complex.I * ((kVac * x : ℝ) : ℂ)) * (wVac x : ℂ)) =
      Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ)) := by
    have hb_re : (0 : ℝ) < (1 : ℂ).re := by norm_num
    let c : ℝ := -(kVac / 2)
    have hf := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 : ℂ)) hb_re c
    have hexp_split : ∀ x : ℝ,
        Complex.exp (Complex.I * ((kVac * x : ℝ) : ℂ)) * (wVac x : ℂ) =
          ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-((kVac ^ 2 / 4 : ℝ) : ℂ))) *
            Complex.exp (-(1 : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
      intro x
      dsimp only [wVac, c]
      rw [Complex.ofReal_mul (Real.sqrt Real.pi)⁻¹, Complex.ofReal_exp, Complex.ofReal_neg]
      have hrearr :
          Complex.exp (Complex.I * ((kVac * x : ℝ) : ℂ)) *
            ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-((x ^ 2 : ℝ) : ℂ))) =
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((kVac * x : ℝ) : ℂ)) * Complex.exp (-((x ^ 2 : ℝ) : ℂ))) := by
        ring
      rw [hrearr, ← Complex.exp_add, mul_assoc ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)), ← Complex.exp_add]
      congr 2
      have hsqI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination ((kVac : ℂ) ^ 2 / 4) * hsqI
    simp_rw [hexp_split]
    rw [integral_const_mul, hf]
    have hsqrt : ((Real.pi : ℂ) / 1) ^ ((1 : ℂ) / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt hpi_pos)]
      norm_num
    rw [hsqrt, hk_sq]
    have hcancel : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hrtpi_ne]
    calc
      ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ))) *
          ((Real.sqrt Real.pi : ℝ) : ℂ)
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
            Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ)) := by ring
      _ = Complex.exp (-((((1 - η) / (2 * η)) * r ^ 2 : ℝ) : ℂ)) := by rw [hcancel, one_mul]
  refine ⟨hvac_cf, ?_, ?_, ?_, ?_⟩
  · rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt hη0]
  · dsimp only [sEta]; constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have h1 : (1 - η) / η < 1 := by linarith
      rw [div_lt_one hη0] at h1
      linarith
    · intro h
      have h1 : 1 - η < η := by linarith
      have h2 : (1 - η) / η < 1 := (div_lt_one hη0).mpr h1
      linarith

/-- Eqs. (15)–(16) of `quant-ph/0006023v1`: for `s < 0`, the single-mode radial sampling integral
at `ξ = 0`, `S_1(0; s) = π^{-2} ∫_0^∞ r exp(s r² / 2) dr`, converges and equals `1 / (π² |s|)`
(matching Eq. (16) with `Φ(1, 1/2; 0) = 1`), whereas for `s ≥ 0` the radial integrand
`r^{2N-1} exp(s r² / 2)` is bounded below by `1` on `[1, ∞)` so the improper integral diverges. -/
public theorem sampling_kernel_radial_convergence_eq15_eq16 :
    (∀ s : ℝ, s < 0 →
      Filter.Tendsto (fun R : ℝ => (Real.pi ^ 2)⁻¹ * ∫ r in (0 : ℝ)..R, r * Real.exp (s * r ^ 2 / 2))
        Filter.atTop (nhds ((Real.pi ^ 2 * |s|)⁻¹))) ∧
    (∀ (N : ℕ) (s r : ℝ), 1 ≤ N → 0 ≤ s → 1 ≤ r →
      (1 : ℝ) ≤ r ^ (2 * N - 1) * Real.exp (s * r ^ 2 / 2)) := by
  constructor
  · intro s hs
    have hs_ne : s ≠ 0 := ne_of_lt hs
    have habs : |s| = -s := abs_of_neg hs
    have heval : ∀ R : ℝ,
        (∫ r in (0 : ℝ)..R, r * Real.exp (s * r ^ 2 / 2)) =
          (Real.exp (s * R ^ 2 / 2) - 1) / s := by
      intro R
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ => Real.exp (s * t ^ 2 / 2) / s) (x * Real.exp (s * x ^ 2 / 2)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => s * t ^ 2 / 2) (s * x) x := by
          have hp := ((hasDerivAt_pow 2 x).const_mul s).div_const 2
          convert hp using 1; ring
        have h2 := h1.exp.div_const s
        convert h2 using 1
        field_simp [hs_ne]
      have hint : IntervalIntegrable (fun x : ℝ => x * Real.exp (s * x ^ 2 / 2)) volume 0 R :=
        (by fun_prop : Continuous fun x : ℝ => x * Real.exp (s * x ^ 2 / 2)).intervalIntegrable 0 R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [sq, mul_zero, zero_div, Real.exp_zero]
      ring
    simp_rw [heval]
    have hexp_zero : Filter.Tendsto (fun R : ℝ => Real.exp (s * R ^ 2 / 2)) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun R : ℝ => s * R ^ 2 / 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        have hsc : Filter.Tendsto (fun R : ℝ => (s / 2) * R ^ 2) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
        exact hsc.congr fun R => by ring
      exact Real.tendsto_exp_atBot.comp hneg
    have hlim : Filter.Tendsto (fun R : ℝ => (Real.pi ^ 2)⁻¹ * ((Real.exp (s * R ^ 2 / 2) - 1) / s))
        Filter.atTop (nhds ((Real.pi ^ 2)⁻¹ * ((0 - 1) / s))) :=
      ((hexp_zero.sub tendsto_const_nhds).div_const s).const_mul (Real.pi ^ 2)⁻¹
    convert hlim using 2
    rw [habs]
    field_simp [ne_of_gt Real.pi_pos, hs_ne]
    ring
  · intro N s r hN hs hr
    have hpow : (1 : ℝ) ≤ r ^ (2 * N - 1) := one_le_pow₀ hr
    have hexp : (1 : ℝ) ≤ Real.exp (s * r ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith

/-! ### Section 2: Hermite Summation, Normal Ordering, Repaired Biorthogonality & Counts (`c002`) -/

/-- Physicists' Hermite polynomials `H_n(x)` defined recursively by
`H_0(x) = 1`, `H_1(x) = 2 x`, `H_{n+2}(x) = 2 x H_{n+1}(x) - 2 (n + 1) H_n(x)`. -/
public def physHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * physHermite (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n x

/-- Trigonometric basis functions `G_k^l(θ) = C(l, k) (cos θ)^k (sin θ)^{l-k}` of Eq. (42) in
`quant-ph/0006023v1` (real-valued version). -/
public noncomputable def trigG (l k : ℕ) (θ : ℝ) : ℝ :=
  (l.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (l - k)

/-- Complex-valued trigonometric basis functions `G_k^l(θ)` of Eq. (42) in `quant-ph/0006023v1`. -/
public noncomputable def trigGC (l k : ℕ) (θ : ℝ) : ℂ :=
  (l.choose k : ℂ) * (Real.cos θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (l - k)

/-- Exact Krawtchouk binomial sum `a_{m, n}^l = ∑_{j=0}^m C(m, j) C(l - m, n - j) (-1)^{n - j}`
appearing in Eq. (49) and Eq. (A6) of `quant-ph/0006023v1`. -/
public def krawtchoukCoeff (l m n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    if j ≤ n then (m.choose j : ℂ) * ((l - m).choose (n - j) : ℂ) * (-1 : ℂ) ^ (n - j) else 0

/-- Exact Fourier coefficients `E_{mn}^l` of Eq. (49) and Eq. (A6) in `quant-ph/0006023v1`. -/
public noncomputable def coeffE (l m n : ℕ) : ℂ :=
  (Complex.I ^ (l - m) / (Real.pi : ℂ)) * (l.choose n : ℂ)⁻¹ * krawtchoukCoeff l m n

/-- Repaired biorthogonal function `F_m^{l,rep}(θ) = ∑_{n=0}^l e^{-i (l - 2 n) θ} E_{mn}^l`
correcting the missing minus sign in the exponent of Eq. (48) and Eq. (A5) in `quant-ph/0006023v1`. -/
public noncomputable def trigFRepaired (l m : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (l + 1),
    Complex.exp (-Complex.I * (((l : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * coeffE l m n

/-- Printed biorthogonal function `F_m^{l,printed}(θ) = ∑_{n=0}^l e^{+i (l - 2 n) θ} E_{mn}^l`
verbatim from Eq. (48) and Eq. (A5) of `quant-ph/0006023v1`. -/
public noncomputable def trigFPrinted (l m : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (l + 1),
    Complex.exp (Complex.I * (((l : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * coeffE l m n

/-- Exact identity `(k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k`. -/
private theorem mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      calc
        (k + 1 + 1) * (n + 1 + 1).choose (k + 1 + 1)
          = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by
              rw [Nat.choose_succ_succ (n + 1) (k + 1)]
        _ = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
              (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by
              rw [← Nat.choose_succ_succ n k]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

/-- Eqs. (41)–(42) of `quant-ph/0006023v1`: exact Hermite summation identity
`H_l(x_1 cos θ + x_2 sin θ) = ∑_{k=0}^l G_k^l(θ) H_k(x_1) H_{l-k}(x_2)` for all degrees `l : ℕ`
and all `x_1, x_2, θ : ℝ`. -/
public theorem hermite_summation_rule_eq41_eq42 (l : ℕ) (x1 x2 θ : ℝ) :
    physHermite l (x1 * Real.cos θ + x2 * Real.sin θ) =
      ∑ k ∈ Finset.range (l + 1), trigG l k θ * physHermite k x1 * physHermite (l - k) x2 := by
  have hrec : ∀ n : ℕ, ∀ x : ℝ,
      2 * x * physHermite n x =
        physHermite (n + 1) x + 2 * (n : ℝ) * (if n = 0 then 0 else physHermite (n - 1) x) := by
    intro n x
    cases n with
    | zero => simp [physHermite]
    | succ m => simp [physHermite]
  induction l using Nat.strong_induction_on with
  | h l ih =>
    match l with
    | 0 => simp [physHermite, trigG]
    | 1 =>
      simp only [physHermite, trigG, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
        Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
      ring
    | n + 2 =>
      rw [physHermite]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      -- Expand `2 (x1 cos θ + x2 sin θ) ∑_{k=0}^{n+1} G_k^{n+1} H_k(x1) H_{n+1-k}(x2)`
      -- using `2 x1 H_k(x1) = H_{k+1}(x1) + 2 k H_{k-1}(x1)` and `2 x2 H_{n+1-k}(x2) = ...`
      let c := Real.cos θ
      let s := Real.sin θ
      have hterm1 :
          2 * (x1 * c) *
            (∑ k ∈ Finset.range (n + 2), trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) =
          (∑ k ∈ Finset.range (n + 2),
            (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
              physHermite (k + 1) x1 * physHermite (n + 1 - k) x2) +
          (∑ k ∈ Finset.range (n + 1),
            2 * ((n + 1 : ℕ) : ℝ) * (((n).choose k : ℝ) * c ^ (k + 2) * s ^ (n - k)) *
              physHermite k x1 * physHermite (n - k) x2) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k ∈ Finset.range (n + 2),
            2 * (x1 * c) * (trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) =
            (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
              physHermite (k + 1) x1 * physHermite (n + 1 - k) x2 +
            (if k = 0 then 0 else
              2 * (k : ℝ) * (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
                physHermite (k - 1) x1 * physHermite (n + 1 - k) x2) := by
          intro k _
          have hr := hrec k x1
          dsimp only [trigG, c, s]
          by_cases hk : k = 0
          · subst hk
            simp only [↓reduceIte, add_zero, physHermite] at hr ⊢
            ring
          · simp only [hk, ↓reduceIte] at hr ⊢
            have hmul : 2 * (x1 * Real.cos θ) *
                (((n + 1).choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n + 1 - k) *
                  physHermite k x1 * physHermite (n + 1 - k) x2) =
                (((n + 1).choose k : ℝ) * Real.cos θ ^ (k + 1) * Real.sin θ ^ (n + 1 - k)) *
                  (2 * x1 * physHermite k x1) * physHermite (n + 1 - k) x2 := by
              rw [pow_succ]; ring
            rw [hmul, hr]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceSubDiff]
        have hch : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
          exact_mod_cast mul_choose_succ n k
        calc
          2 * ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℝ) * c ^ (k + 1 + 1) * s ^ (n - k)) *
              physHermite k x1 * physHermite (n - k) x2
            = 2 * (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) * c ^ (k + 2) * s ^ (n - k) *
                physHermite k x1 * physHermite (n - k) x2 := by ring
          _ = 2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * c ^ (k + 2) * s ^ (n - k)) *
                physHermite k x1 * physHermite (n - k) x2 := by rw [hch]; ring
      have hterm2 :
          2 * (x2 * s) *
            (∑ k ∈ Finset.range (n + 2), trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) =
          (∑ k ∈ Finset.range (n + 2),
            (((n + 1).choose k : ℝ) * c ^ k * s ^ (n + 2 - k)) *
              physHermite k x1 * physHermite (n + 2 - k) x2) +
          (∑ k ∈ Finset.range (n + 1),
            2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * c ^ k * s ^ (n - k + 2)) *
              physHermite k x1 * physHermite (n - k) x2) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k ∈ Finset.range (n + 2),
            2 * (x2 * s) * (trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) =
            (((n + 1).choose k : ℝ) * c ^ k * s ^ (n + 2 - k)) *
              physHermite k x1 * physHermite (n + 2 - k) x2 +
            (if k = n + 1 then 0 else
              2 * ((n + 1 - k : ℕ) : ℝ) * (((n + 1).choose k : ℝ) * c ^ k * s ^ (n + 2 - k)) *
                physHermite k x1 * physHermite (n - k) x2) := by
          intro k hk
          have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hr := hrec (n + 1 - k) x2
          dsimp only [trigG, c, s]
          have hsub1 : n + 1 - k + 1 = n + 2 - k := by omega
          by_cases hkeq : k = n + 1
          · subst hkeq
            simp only [Nat.sub_self, ↓reduceIte, add_zero, physHermite] at hr ⊢
            have h2 : n + 2 - (n + 1) = 1 := by omega
            rw [h2, pow_zero, pow_one, physHermite]
            ring
          · have hne0 : n + 1 - k ≠ 0 := by omega
            have hsub2 : n + 1 - k - 1 = n - k := by omega
            simp only [hne0, hkeq, ↓reduceIte, hsub1, hsub2] at hr ⊢
            have hmul : 2 * (x2 * Real.sin θ) *
                (((n + 1).choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n + 1 - k) *
                  physHermite k x1 * physHermite (n + 1 - k) x2) =
                (((n + 1).choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n + 2 - k)) *
                  physHermite k x1 * (2 * x2 * physHermite (n + 1 - k) x2) := by
              rw [← hsub1, pow_succ]; ring
            rw [hmul, hr]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : k ≠ n + 1 := by omega
        simp only [hne, ↓reduceIte]
        have hch : ((n + 1 - k : ℕ) : ℝ) * ((n + 1).choose k : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
          have h1 := mul_choose_succ n (n - k)
          have h2 : n + 1 - k = (n - k) + 1 := by omega
          have h3 : (n + 1).choose ((n - k) + 1) = (n + 1).choose k := by
            rw [← h2, Nat.choose_symm (by omega : k ≤ n + 1)]
          have h4 : n.choose (n - k) = n.choose k := Nat.choose_symm hk_le
          rw [h3, h4, ← h2] at h1
          exact_mod_cast h1
        have hpow : n + 2 - k = n - k + 2 := by omega
        rw [hpow]
        calc
          2 * ((n + 1 - k : ℕ) : ℝ) * (((n + 1).choose k : ℝ) * c ^ k * s ^ (n - k + 2)) *
              physHermite k x1 * physHermite (n - k) x2
            = 2 * (((n + 1 - k : ℕ) : ℝ) * ((n + 1).choose k : ℝ)) * c ^ k * s ^ (n - k + 2) *
                physHermite k x1 * physHermite (n - k) x2 := by ring
          _ = 2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * c ^ k * s ^ (n - k + 2)) *
                physHermite k x1 * physHermite (n - k) x2 := by rw [hch]; ring
      -- Combine the two degree-n sums via `c^2 + s^2 = 1`: they cancel `- 2 (n + 1) H_n`!
      have hcancel :
          (∑ k ∈ Finset.range (n + 1),
            2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * c ^ (k + 2) * s ^ (n - k)) *
              physHermite k x1 * physHermite (n - k) x2) +
          (∑ k ∈ Finset.range (n + 1),
            2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * c ^ k * s ^ (n - k + 2)) *
              physHermite k x1 * physHermite (n - k) x2) =
          2 * ((n + 1 : ℕ) : ℝ) *
            (∑ k ∈ Finset.range (n + 1), trigG n k θ * physHermite k x1 * physHermite (n - k) x2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [trigG, c, s]
        calc
          2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * Real.cos θ ^ (k + 2) * Real.sin θ ^ (n - k)) *
              physHermite k x1 * physHermite (n - k) x2 +
            2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n - k + 2)) *
              physHermite k x1 * physHermite (n - k) x2
            = 2 * ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n - k) *
                physHermite k x1 * physHermite (n - k) x2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
                rw [pow_add, pow_add]; ring
          _ = 2 * ((n + 1 : ℕ) : ℝ) *
                ((n.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (n - k) *
                  physHermite k x1 * physHermite (n - k) x2) := by rw [hc, mul_one]
      -- Combine the two degree-(n+2) sums via Pascal's identity!
      have hpascal :
          (∑ k ∈ Finset.range (n + 2),
            (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
              physHermite (k + 1) x1 * physHermite (n + 1 - k) x2) +
          (∑ k ∈ Finset.range (n + 2),
            (((n + 1).choose k : ℝ) * c ^ k * s ^ (n + 2 - k)) *
              physHermite k x1 * physHermite (n + 2 - k) x2) =
          ∑ k ∈ Finset.range (n + 3), trigG (n + 2) k θ * physHermite k x1 * physHermite (n + 2 - k) x2 := by
        rw [Finset.sum_range_succ' (f := fun k => trigG (n + 2) k θ * physHermite k x1 * physHermite (n + 2 - k) x2)]
        rw [Finset.sum_range_succ' (f := fun k => (((n + 1).choose k : ℝ) * c ^ k * s ^ (n + 2 - k)) *
          physHermite k x1 * physHermite (n + 2 - k) x2)]
        rw [Finset.sum_range_succ (f := fun k => (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
          physHermite (k + 1) x1 * physHermite (n + 1 - k) x2)]
        rw [Finset.sum_range_succ (f := fun k => trigG (n + 2) (k + 1) θ * physHermite (k + 1) x1 *
          physHermite (n + 2 - (k + 1)) x2)]
        have hmid :
            (∑ k ∈ Finset.range (n + 1),
              (((n + 1).choose k : ℝ) * c ^ (k + 1) * s ^ (n + 1 - k)) *
                physHermite (k + 1) x1 * physHermite (n + 1 - k) x2) +
            (∑ k ∈ Finset.range (n + 1),
              (((n + 1).choose (k + 1) : ℝ) * c ^ (k + 1) * s ^ (n + 2 - (k + 1))) *
                physHermite (k + 1) x1 * physHermite (n + 2 - (k + 1)) x2) =
            ∑ k ∈ Finset.range (n + 1),
              trigG (n + 2) (k + 1) θ * physHermite (k + 1) x1 * physHermite (n + 2 - (k + 1)) x2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [trigG, c, s]
          have hsub : n + 2 - (k + 1) = n + 1 - k := by omega
          rw [hsub, Nat.choose_succ_succ (n + 1) k, Nat.cast_add]
          ring
        have hleft0 :
            (((n + 1).choose 0 : ℝ) * c ^ 0 * s ^ (n + 2 - 0)) * physHermite 0 x1 * physHermite (n + 2 - 0) x2 =
            trigG (n + 2) 0 θ * physHermite 0 x1 * physHermite (n + 2 - 0) x2 := by
          simp [trigG, c, s]
        have hrightEnd :
            (((n + 1).choose (n + 1) : ℝ) * c ^ (n + 1 + 1) * s ^ (n + 1 - (n + 1))) *
              physHermite (n + 1 + 1) x1 * physHermite (n + 1 - (n + 1)) x2 =
            trigG (n + 2) (n + 1 + 1) θ * physHermite (n + 1 + 1) x1 * physHermite (n + 2 - (n + 1 + 1)) x2 := by
          have h0a : n + 2 - (n + 1 + 1) = 0 := by omega
          have h0b : n + 1 - (n + 1) = 0 := by omega
          rw [h0a, h0b]
          simp [trigG, c, s]
        linarith
      have hsplit :
          2 * (x1 * Real.cos θ + x2 * Real.sin θ) *
            (∑ k ∈ Finset.range (n + 2), trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) =
          2 * (x1 * c) *
            (∑ k ∈ Finset.range (n + 2), trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) +
          2 * (x2 * s) *
            (∑ k ∈ Finset.range (n + 2), trigG (n + 1) k θ * physHermite k x1 * physHermite (n + 1 - k) x2) := by
        dsimp only [c, s]; ring
      rw [hsplit, hterm1, hterm2]
      linarith

/-- Eqs. (50)–(51) of `quant-ph/0006023v1`: for normally ordered moments (`s = 1`), the loss
replacement `s ↦ s + (1 - η)/η = 1/η` and `X ↦ X / √η` leaves the Hermite argument invariant
(`(X / √η) / √(1 / η) = X`) and scales the prefactor `((1/η)/2)^{M/2}` by `η^{-M/2}`. -/
public theorem normal_ordering_loss_rescaling_eq50_eq51 {η X : ℝ} (hη : 0 < η) (M : ℕ) :
    let s' := (1 : ℝ) + (1 - η) / η
    s' = η⁻¹ ∧
    (X / Real.sqrt η) / Real.sqrt s' = X ∧
    (Real.sqrt (s' / 2)) ^ M = (Real.sqrt η)⁻¹ ^ M * (Real.sqrt (1 / 2)) ^ M := by
  intro s'
  have hs' : s' = η⁻¹ := by dsimp only [s']; field_simp [ne_of_gt hη]; ring
  refine ⟨hs', ?_, ?_⟩
  · rw [hs', Real.sqrt_inv, div_div, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hη)), div_one]
  · rw [hs', ← mul_pow]
    congr 1
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hη))]
    congr 1; ring

private theorem krawtchouk_generating {R : Type*} [CommRing R] {l m : ℕ} (hm : m ≤ l) (A B : R) :
    (A + B) ^ m * (A - B) ^ (l - m) =
      ∑ p ∈ Finset.range (l + 1),
        (∑ j ∈ Finset.range (m + 1),
          if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
        A ^ (l - p) * B ^ p := by
  have h1 : (A + B) ^ m = ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * A ^ (m - j) * B ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (A - B) ^ (l - m) =
      ∑ r ∈ Finset.range (l - m + 1),
        ((l - m).choose r : R) * (-1 : R) ^ r * A ^ (l - m - r) * B ^ r := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => by rw [neg_eq_neg_one_mul, mul_pow]; ring
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (l - m + 1),
        (m.choose j : R) * A ^ (m - j) * B ^ j *
          (((l - m).choose r : R) * (-1 : R) ^ r * A ^ (l - m - r) * B ^ r)
      = ∑ j ∈ Finset.range (m + 1), ∑ p ∈ Finset.range (l + 1),
          (if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
          A ^ (l - p) * B ^ p := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          symm
          have hfilt : (Finset.range (l + 1)).filter (fun p => j ≤ p ∧ p - j ≤ l - m) =
              (Finset.range (l - m + 1)).image (fun r => j + r) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨_, hjp, hdiff⟩
              exact ⟨p - j, by omega, by omega⟩
            · rintro ⟨r, hr, rfl⟩
              exact ⟨by omega, by omega, by omega⟩
          have hsplit_zero :
              (∑ p ∈ (Finset.range (l + 1)).filter (fun p => j ≤ p),
                (if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
                  A ^ (l - p) * B ^ p) =
              ∑ p ∈ (Finset.range (l + 1)).filter (fun p => j ≤ p ∧ p - j ≤ l - m),
                (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) *
                  A ^ (l - p) * B ^ p := by
            have hstrip :
                (∑ p ∈ (Finset.range (l + 1)).filter (fun p => j ≤ p),
                  (if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
                    A ^ (l - p) * B ^ p) =
                ∑ p ∈ (Finset.range (l + 1)).filter (fun p => j ≤ p),
                  (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) *
                    A ^ (l - p) * B ^ p :=
              Finset.sum_congr rfl fun p hp => by simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]
            rw [hstrip]
            symm
            refine Finset.sum_subset (fun p hp => by
              simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩) ?_
            intro p hp hnot
            simp only [Finset.mem_filter] at hp hnot
            have hle_not : ¬ (p - j ≤ l - m) := fun h => hnot ⟨hp.1, hp.2, h⟩
            have hgt : l - m < p - j := by omega
            simp only [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
          -- Wait: rewrite the filtered sum cleanly
          have hzero_out :
              (∑ p ∈ Finset.range (l + 1),
                (if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
                  A ^ (l - p) * B ^ p) =
              ∑ p ∈ (Finset.range (l + 1)).filter (fun p => j ≤ p),
                (if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
                  A ^ (l - p) * B ^ p := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro p hp hnot
            have hnj : ¬ j ≤ p := by
              intro h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
            simp [hnj]
          rw [hzero_out, hsplit_zero, hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_le : r ≤ l - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub1 : j + r - j = r := by omega
          have hsub2 : l - (j + r) = (m - j) + (l - m - r) := by omega
          rw [hsub1, hsub2, pow_add, pow_add]
          ring
    _ = ∑ p ∈ Finset.range (l + 1),
          (∑ j ∈ Finset.range (m + 1),
            if j ≤ p then (m.choose j : R) * ((l - m).choose (p - j) : R) * (-1 : R) ^ (p - j) else 0) *
          A ^ (l - p) * B ^ p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by simp only [Finset.sum_mul]

private theorem krawtchouk_orthogonality {l m k : ℕ} (hm : m ≤ l) (hk : k ≤ l) :
    (∑ p ∈ Finset.range (l + 1),
      ((l.choose k : ℂ) * (l.choose p : ℂ)⁻¹) * krawtchoukCoeff l k p * krawtchoukCoeff l m p) =
      if m = k then (2 : ℂ) ^ l else 0 := by
  -- Step 1: symmetry relation `C(l, k) * a_{k, p}^l = C(l, p) * ((1 + T)^{l-p} (T - 1)^p).coeff k`
  have hsymm : ∀ p : ℕ, p ≤ l →
      (l.choose k : ℂ) * krawtchoukCoeff l k p =
        (l.choose p : ℂ) * ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) *
          ((Polynomial.X : Polynomial ℂ) - 1) ^ p).coeff k := by
    intro p hp
    -- Polynomial identity in `Y : Polynomial (Polynomial ℂ)`:
    -- `∑_{k=0}^l C(l, k) T^k (1 + Y)^k (1 - Y)^{l-k} = ((1 + T) + (T - 1) Y)^l`
    let T : Polynomial ℂ := Polynomial.X
    let Y : Polynomial (Polynomial ℂ) := Polynomial.X
    have hpoly :
        (∑ r ∈ Finset.range (l + 1),
          Polynomial.C ((l.choose r : ℂ) • T ^ r) * (1 + Y) ^ r * (1 - Y) ^ (l - r)) =
        (Polynomial.C (1 + T) + Polynomial.C (T - 1) * Y) ^ l := by
      have harg : Polynomial.C (1 + T) + Polynomial.C (T - 1) * Y =
          Polynomial.C T * (1 + Y) + (1 - Y) := by
        rw [map_add, map_sub, map_one]; ring
      rw [harg, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← map_pow]
      have : (l.choose r : ℂ) • T ^ r = T ^ r * (l.choose r : Polynomial ℂ) := by
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_comm]
        simp
      rw [this, map_mul, map_natCast]
      ring
    -- Take `.coeff p` wrt `Y` of both sides!
    have hcoeff_p := congrArg (fun P : Polynomial (Polynomial ℂ) => P.coeff p) hpoly
    -- Compute RHS `.coeff p`:
    have hrhs_p : ((Polynomial.C (1 + T) + Polynomial.C (T - 1) * Y) ^ l).coeff p =
        (l.choose p : ℂ) • ((1 + T) ^ (l - p) * (T - 1) ^ p) := by
      rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single p]
      · rw [mul_pow, ← map_pow, ← map_pow]
        have hmul : Polynomial.C ((T - 1) ^ p) * Y ^ p * Polynomial.C ((1 + T) ^ (l - p)) *
            (l.choose p : Polynomial (Polynomial ℂ)) =
            Polynomial.C ((l.choose p : ℂ) • ((1 + T) ^ (l - p) * (T - 1) ^ p)) * Y ^ p := by
          rw [Algebra.smul_def, Polynomial.algebraMap_eq]
          simp only [map_mul, map_natCast]
          ring
        rw [hmul, Polynomial.coeff_C_mul_X_pow]
        simp
      · intro r _ hrp
        rw [mul_pow, ← map_pow, ← map_pow]
        have hmul : Polynomial.C ((T - 1) ^ r) * Y ^ r * Polynomial.C ((1 + T) ^ (l - r)) *
            (l.choose r : Polynomial (Polynomial ℂ)) =
            Polynomial.C ((l.choose r : ℂ) • ((1 + T) ^ (l - r) * (T - 1) ^ r)) * Y ^ r := by
          rw [Algebra.smul_def, Polynomial.algebraMap_eq]
          simp only [map_mul, map_natCast]
          ring
        rw [hmul, Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hrp]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) h
    -- Compute LHS `.coeff p`:
    have hlhs_p :
        (∑ r ∈ Finset.range (l + 1),
          Polynomial.C ((l.choose r : ℂ) • T ^ r) * (1 + Y) ^ r * (1 - Y) ^ (l - r)).coeff p =
        ∑ r ∈ Finset.range (l + 1),
          ((l.choose r : ℂ) * krawtchoukCoeff l r p) • T ^ r := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_assoc, Polynomial.coeff_C_mul]
      have hgen := krawtchouk_generating hr_le (1 : Polynomial (Polynomial ℂ)) Y
      rw [hgen, Polynomial.finsetSum_coeff, Finset.sum_eq_single p]
      · simp only [one_pow, mul_one]
        have hcast :
            (∑ j ∈ Finset.range (r + 1),
              if j ≤ p then
                (r.choose j : Polynomial (Polynomial ℂ)) * ((l - r).choose (p - j) : Polynomial (Polynomial ℂ)) *
                  (-1 : Polynomial (Polynomial ℂ)) ^ (p - j)
              else 0) = Polynomial.C (Polynomial.C (krawtchoukCoeff l r p)) := by
          unfold krawtchoukCoeff
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [hcast, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq]
        simp only [map_mul, mul_assoc, mul_comm (Polynomial.C (krawtchoukCoeff l r p))]
      · intro q _ hqp
        simp only [one_pow, mul_one]
        have hcast :
            (∑ j ∈ Finset.range (r + 1),
              if j ≤ q then
                (r.choose j : Polynomial (Polynomial ℂ)) * ((l - r).choose (q - j) : Polynomial (Polynomial ℂ)) *
                  (-1 : Polynomial (Polynomial ℂ)) ^ (q - j)
              else 0) = Polynomial.C (Polynomial.C (krawtchoukCoeff l r q)) := by
          unfold krawtchoukCoeff
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [hcast, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd h.symm hqp)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) h
    rw [hlhs_p, hrhs_p] at hcoeff_p
    have hcoeff_k := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hcoeff_p
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at hcoeff_k
    · simpa [T, Polynomial.coeff_smul, Polynomial.coeff_X_pow] using hcoeff_k
    · intro r _ hrk
      simp [T, Polynomial.coeff_smul, Polynomial.coeff_X_pow, Ne.symm hrk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  -- Step 2: substitute `hsymm` so `C(l, p)` cancels, and apply `krawtchouk_generating` to `(1 + T, T - 1)`!
  have hsum_eq :
      (∑ p ∈ Finset.range (l + 1),
        ((l.choose k : ℂ) * (l.choose p : ℂ)⁻¹) * krawtchoukCoeff l k p * krawtchoukCoeff l m p) =
      (∑ p ∈ Finset.range (l + 1),
        krawtchoukCoeff l m p •
          ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p)).coeff k := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_le : p ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hch_ne : (l.choose p : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp_le).ne'
    have hmul : ((l.choose k : ℂ) * (l.choose p : ℂ)⁻¹) * krawtchoukCoeff l k p =
        ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p).coeff k := by
      have hs := hsymm p hp_le
      calc
        ((l.choose k : ℂ) * (l.choose p : ℂ)⁻¹) * krawtchoukCoeff l k p
          = (l.choose p : ℂ)⁻¹ * ((l.choose k : ℂ) * krawtchoukCoeff l k p) := by ring
        _ = (l.choose p : ℂ)⁻¹ * ((l.choose p : ℂ) *
              ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p).coeff k) := by
              rw [hs]
        _ = ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p).coeff k := by
              rw [← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul]
    rw [hmul, Polynomial.coeff_smul, smul_eq_mul, mul_comm]
  rw [hsum_eq]
  have hgen2 := krawtchouk_generating hm (1 + (Polynomial.X : Polynomial ℂ)) ((Polynomial.X : Polynomial ℂ) - 1)
  have hleft2 : ((1 + (Polynomial.X : Polynomial ℂ)) + ((Polynomial.X : Polynomial ℂ) - 1)) ^ m *
      ((1 + (Polynomial.X : Polynomial ℂ)) - ((Polynomial.X : Polynomial ℂ) - 1)) ^ (l - m) =
      ((2 : ℂ) ^ l) • (Polynomial.X : Polynomial ℂ) ^ m := by
    have hadd : (1 + (Polynomial.X : Polynomial ℂ)) + ((Polynomial.X : Polynomial ℂ) - 1) =
        Polynomial.C (2 : ℂ) * Polynomial.X := by rw [map_ofNat]; ring
    have hsub : (1 + (Polynomial.X : Polynomial ℂ)) - ((Polynomial.X : Polynomial ℂ) - 1) =
        Polynomial.C (2 : ℂ) := by rw [map_ofNat]; ring
    rw [hadd, hsub, mul_pow, ← map_pow, ← map_pow]
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    have hpow : (2 : ℂ) ^ m * (2 : ℂ) ^ (l - m) = (2 : ℂ) ^ l := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    calc
      Polynomial.C ((2 : ℂ) ^ m) * Polynomial.X ^ m * Polynomial.C ((2 : ℂ) ^ (l - m))
        = Polynomial.C ((2 : ℂ) ^ m * (2 : ℂ) ^ (l - m)) * Polynomial.X ^ m := by rw [map_mul]; ring
      _ = Polynomial.C ((2 : ℂ) ^ l) * Polynomial.X ^ m := by rw [hpow]
  have hright2 :
      (∑ p ∈ Finset.range (l + 1),
        (∑ j ∈ Finset.range (m + 1),
          if j ≤ p then
            (m.choose j : Polynomial ℂ) * ((l - m).choose (p - j) : Polynomial ℂ) * (-1 : Polynomial ℂ) ^ (p - j)
          else 0) *
        (1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p) =
      ∑ p ∈ Finset.range (l + 1),
        krawtchoukCoeff l m p •
          ((1 + (Polynomial.X : Polynomial ℂ)) ^ (l - p) * ((Polynomial.X : Polynomial ℂ) - 1) ^ p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcast :
        (∑ j ∈ Finset.range (m + 1),
          if j ≤ p then
            (m.choose j : Polynomial ℂ) * ((l - m).choose (p - j) : Polynomial ℂ) * (-1 : Polynomial ℂ) ^ (p - j)
          else 0) = Polynomial.C (krawtchoukCoeff l m p) := by
      unfold krawtchoukCoeff
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hcast, Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc]
  rw [hleft2, hright2] at hgen2
  rw [← hgen2, Polynomial.coeff_smul, Polynomial.coeff_X_pow]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk, Ne.symm hmk]

private theorem trigGC_fourier_expansion {l k : ℕ} (hk : k ≤ l) (θ : ℝ) :
    trigGC l k θ =
      ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
        ∑ p ∈ Finset.range (l + 1),
          krawtchoukCoeff l k p * Complex.exp (Complex.I * (((l : ℤ) - 2 * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
  have hcos : (Real.cos θ : ℂ) = (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; congr 1 <;> congr 1 <;> ring
  have hsin : (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    have h3 : (Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) * Complex.I / 2 =
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) / (2 * Complex.I) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1, h2, h3]
  unfold trigGC
  rw [hcos, hsin, div_pow, div_pow, mul_pow]
  have h2pow : (2 : ℂ) ^ k * (2 : ℂ) ^ (l - k) = (2 : ℂ) ^ l := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hgen := krawtchouk_generating hk (Complex.exp (Complex.I * (θ : ℂ))) (Complex.exp (-Complex.I * (θ : ℂ)))
  have hfact :
      (l.choose k : ℂ) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) ^ k / (2 : ℂ) ^ k) *
        ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) ^ (l - k) /
          ((2 : ℂ) ^ (l - k) * Complex.I ^ (l - k))) =
      ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
        ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) ^ k *
          (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) ^ (l - k)) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have hIne : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [← h2pow]
    field_simp [pow_ne_zero _ h2ne, pow_ne_zero _ hIne]
  rw [hfact, hgen]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_le : p ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  dsimp only [krawtchoukCoeff]
  rw [mul_assoc]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hsub : ((l - p : ℕ) : ℂ) = (l : ℂ) - (p : ℂ) := Nat.cast_sub hp_le
  push_cast
  rw [hsub]
  ring

private theorem exp_two_int_integral (d : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Complex.exp (2 * Complex.I * (d : ℂ) * (θ : ℂ))) =
      if d = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · simp only [hd, ↓reduceIte]
    let c : ℂ := 2 * Complex.I * (d : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hd)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      convert h2 using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 Real.pi :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * (t : ℂ))).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
      have : c * (Real.pi : ℂ) = (d : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hpi]

private theorem exp_two_int_discrete_sum {N : ℕ} (hN : 0 < N) {d : ℤ} (hd_lt : |d| < (N : ℤ)) :
    (∑ r : Fin N, Complex.exp (2 * Complex.I * (d : ℂ) * ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ))) =
      if d = 0 then (N : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · simp only [hd, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (N : ℂ)))
    have hζ_pow : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN
      have : (N : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / (N : ℂ))) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN_ne]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt Real.pi_pos)) Complex.I_ne_zero
      have hdiv : (d : ℂ) / (N : ℂ) = (k : ℂ) := by
        have : (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ)) = (2 * Real.pi * Complex.I) * (k : ℂ) := by
          rw [hk]; ring
        exact mul_left_cancel₀ h2piI this
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN
      have hdk : (d : ℂ) = (k : ℂ) * (N : ℂ) := by
        rw [div_eq_iff hN_ne] at hdiv; exact hdiv
      have hdk_int : d = k * (N : ℤ) := by exact_mod_cast hdk
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hdk_int; exact hd hdk_int
      have habs_k : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have habs_d : |d| = |k| * (N : ℤ) := by
        rw [hdk_int, abs_mul, abs_of_pos (Int.natCast_pos.mpr hN)]
      nlinarith
    have hterm : ∀ r : Fin N,
        Complex.exp (2 * Complex.I * (d : ℂ) * ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ)) =
          ζ * ζ ^ r.val := by
      intro r
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN
      push_cast
      field_simp [hN_ne]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

/-- Repaired Eqs. (45), (48)–(49), (55), and (A1)–(A6) of `quant-ph/0006023v1`:
for EVERY degree `l : ℕ` and indices `m, k ≤ l`, using the sign-corrected biorthogonal function
`F_m^{l,rep}(θ) = ∑_{n=0}^l e^{-i(l - 2n)θ} E_{mn}^l`:
(1) Continuous biorthogonality holds exactly: `∫_0^π G_k^l(θ) F_m^{l,rep}(θ) dθ = δ_{m, k}`;
(2) Discretized biorthogonality with the trapezoidal quadrature weight `π / N_θ` holds exactly
    at equidistant angles `θ^{(r)} = (r + 1) π / N_θ` whenever `l < N_θ`:
    `(π / N_θ) ∑_{r=0}^{N_θ-1} G_k^l(θ^{(r)}) F_m^{l,rep}(θ^{(r)}) = δ_{m, k}`. -/
public theorem repaired_biorthogonality_continuous_and_discrete_eq45_eq48_eq49_eq55
    {l m k : ℕ} (hm : m ≤ l) (hk : k ≤ l) :
    (∫ θ in (0 : ℝ)..Real.pi, trigGC l k θ * trigFRepaired l m θ) = (if m = k then 1 else 0) ∧
    (∀ Nθ : ℕ, l < Nθ →
      (((Real.pi / (Nθ : ℝ)) : ℝ) : ℂ) *
        (∑ r : Fin Nθ,
          trigGC l k (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ)) *
          trigFRepaired l m (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ))) =
        if m = k then 1 else 0) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
  have h2l_ne : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
  have hIlk_ne : Complex.I ^ (l - k) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  -- Common algebraic reduction of the diagonal Fourier pairing to `krawtchouk_orthogonality`
  have halg :
      ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
        (∑ p ∈ Finset.range (l + 1), krawtchoukCoeff l k p * coeffE l m p * (Real.pi : ℂ)) =
      if m = k then 1 else 0 := by
    have hsimp :
        ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
          (∑ p ∈ Finset.range (l + 1), krawtchoukCoeff l k p * coeffE l m p * (Real.pi : ℂ)) =
        (Complex.I ^ (l - m) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
          (∑ p ∈ Finset.range (l + 1),
            ((l.choose k : ℂ) * (l.choose p : ℂ)⁻¹) * krawtchoukCoeff l k p * krawtchoukCoeff l m p) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [coeffE]
      field_simp [hpi_ne, h2l_ne, hIlk_ne]
    rw [hsimp, krawtchouk_orthogonality hm hk]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      field_simp [h2l_ne, hIlk_ne]
    · simp [hmk]
  have hprod : ∀ θ : ℝ,
      trigGC l k θ * trigFRepaired l m θ =
        ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
          ∑ p ∈ Finset.range (l + 1), ∑ n ∈ Finset.range (l + 1),
            (krawtchoukCoeff l k p * coeffE l m n) *
              Complex.exp (2 * Complex.I * (((n : ℤ) - (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [trigGC_fourier_expansion hk θ]
    dsimp only [trigFRepaired]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp :
        Complex.exp (Complex.I * (((l : ℤ) - 2 * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (((l : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (2 * Complex.I * (((n : ℤ) - (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      krawtchoukCoeff l k p * Complex.exp (Complex.I * (((l : ℤ) - 2 * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (Complex.exp (-Complex.I * (((l : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * coeffE l m n)
        = (krawtchoukCoeff l k p * coeffE l m n) *
            (Complex.exp (Complex.I * (((l : ℤ) - 2 * (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (((l : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by ring
      _ = (krawtchoukCoeff l k p * coeffE l m n) *
            Complex.exp (2 * Complex.I * (((n : ℤ) - (p : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by rw [hexp]
  constructor
  · -- Continuous integral
    simp_rw [hprod]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum (fun p _ => by
      refine Continuous.intervalIntegrable ?_ 0 Real.pi
      fun_prop)]
    have hinner : ∀ p ∈ Finset.range (l + 1),
        (∫ θ in (0 : ℝ)..Real.pi, ∑ n ∈ Finset.range (l + 1),
          (krawtchoukCoeff l k p * coeffE l m n) *
            Complex.exp (2 * Complex.I * (((n : ℤ) - (p : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
        krawtchoukCoeff l k p * coeffE l m p * (Real.pi : ℂ) := by
      intro p hp
      rw [intervalIntegral.integral_finsetSum (fun n _ => by
        refine Continuous.intervalIntegrable ?_ 0 Real.pi
        fun_prop)]
      rw [Finset.sum_eq_single p]
      · rw [intervalIntegral.integral_const_mul, sub_self, exp_two_int_integral 0]
        simp
      · intro n _ hnp
        rw [intervalIntegral.integral_const_mul, exp_two_int_integral ((n : ℤ) - (p : ℤ))]
        have hne : (n : ℤ) - (p : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro h; exact absurd hp h
    rw [Finset.sum_congr rfl hinner]
    exact halg
  · -- Discrete equidistant sum for `l < Nθ`
    intro Nθ hNθ
    have hN_pos : 0 < Nθ := by omega
    have hN_ne : (Nθ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
    simp_rw [hprod, ← Finset.mul_sum]
    have hswap :
        (∑ r : Fin Nθ, ∑ p ∈ Finset.range (l + 1), ∑ n ∈ Finset.range (l + 1),
          (krawtchoukCoeff l k p * coeffE l m n) *
            Complex.exp (2 * Complex.I * (((n : ℤ) - (p : ℤ) : ℤ) : ℂ) *
              ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ) : ℝ) : ℂ))) =
        ∑ p ∈ Finset.range (l + 1), krawtchoukCoeff l k p * coeffE l m p * (Nθ : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single p]
      · rw [← Finset.mul_sum, sub_self, exp_two_int_discrete_sum hN_pos (by simp; omega)]
        simp
      · intro n hn hnp
        have hp_le : p ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hn_le : n ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have habs : |(n : ℤ) - (p : ℤ)| < (Nθ : ℤ) := by
          rw [abs_lt]; omega
        rw [← Finset.mul_sum, exp_two_int_discrete_sum hN_pos habs]
        have hne : (n : ℤ) - (p : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro h; exact absurd hp h
    rw [hswap]
    have hfac :
        (((Real.pi / (Nθ : ℝ)) : ℝ) : ℂ) *
          (((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
            ∑ p ∈ Finset.range (l + 1), krawtchoukCoeff l k p * coeffE l m p * (Nθ : ℂ)) =
        ((l.choose k : ℂ) / ((2 : ℂ) ^ l * Complex.I ^ (l - k))) *
          ∑ p ∈ Finset.range (l + 1), krawtchoukCoeff l k p * coeffE l m p * (Real.pi : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      rw [← mul_assoc, mul_comm ((Real.pi : ℂ) / (Nθ : ℂ)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp [hN_ne]
    rw [hfac]
    exact halg

/-- Eqs. (52)–(54) and (57)–(58) of `quant-ph/0006023v1`:
(1) Phase-aliasing bound (Eqs. (52)–(54)): at `N_ψ` equidistant phases `ψ^{(r)} = (r + 1) π / N_ψ`,
    for all `m, n < N_ψ` and `k ≤ m + n`, the discrete Fourier sum
    `(1/N_ψ) ∑_{r=0}^{N_ψ-1} exp(i (n - m) ψ^{(r)}) exp(i (m + n - 2 k) ψ^{(r)})`
    selects `k = n` cleanly without aliasing (`|n - k| < N_ψ`);
(2) Sampling-point resource comparison (Eqs. (57)–(58)): for every moment order `M ≥ 1` and mode
    count `N ≥ 2`, the minimal parameterization count `P(M, N) = C(M + 2N - 1, M)` is strictly
    smaller than the direct-sampling grid size `R(M, N) = (M + 1)^{2N - 1}`. -/
public theorem phase_aliasing_and_sampling_count_eq52_eq58 :
    (∀ (Nψ m n k : ℕ), m < Nψ → n < Nψ → k ≤ m + n →
      ((Nψ : ℂ)⁻¹ *
        ∑ r : Fin Nψ,
          Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nψ : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((m : ℤ) + (n : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) *
            ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nψ : ℝ) : ℝ) : ℂ))) =
        if k = n then 1 else 0) ∧
    (∀ (M N : ℕ), 1 ≤ M → 2 ≤ N → (M + 2 * N - 1).choose M < (M + 1) ^ (2 * N - 1)) := by
  constructor
  · intro Nψ m n k hm hn hk
    have hN_pos : 0 < Nψ := by omega
    have hN_ne : (Nψ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
    have hexp : ∀ r : Fin Nψ,
        Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nψ : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((m : ℤ) + (n : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) *
          ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nψ : ℝ) : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) *
          ((((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nψ : ℝ) : ℝ) : ℂ)) := by
      intro r
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hexp]
    have habs : |(n : ℤ) - (k : ℤ)| < (Nψ : ℤ) := by rw [abs_lt]; omega
    rw [exp_two_int_discrete_sum hN_pos habs]
    by_cases hkn : k = n
    · subst hkn; simp [inv_mul_cancel₀ hN_ne]
    · have hne : (n : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hkn, hne]
  · intro M N hM hN
    -- Prove by induction on `K = 2N - 1 ≥ 3`: `(M + K).choose M < (M + 1)^K` for `M ≥ 1, K ≥ 2`
    have hgen : ∀ K : ℕ, 2 ≤ K → (M + K).choose M < (M + 1) ^ K := by
      intro K hK
      induction K with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 1
        · subst hj
          have hchoose : (M + 2).choose M = (M + 2) * (M + 1) / 2 := by
            rw [Nat.choose_symm_add, Nat.choose_two_right]
            have : M + 2 - 1 = M + 1 := by omega
            rw [this]
          have hlt : (M + 2) * (M + 1) / 2 < (M + 1) ^ 2 := by
            rw [sq]
            have h1 : (M + 2) * (M + 1) < 2 * ((M + 1) * (M + 1)) := by nlinarith
            omega
          rw [hchoose]
          exact hlt
        · have hj2 : 2 ≤ j := by omega
          have ihj := ih hj2
          -- `(M + j + 1).choose M = ∑_{r=0}^M (r + j).choose r` by hockey-stick identity
          have hle_step : (M + (j + 1)).choose M ≤ (M + 1) * (M + j).choose M := by
            have hhs : ∀ a : ℕ, (a + j + 1).choose a = ∑ r ∈ Finset.range (a + 1), (r + j).choose r := by
              intro a
              induction a with
              | zero => simp
              | succ a iha =>
                rw [Finset.sum_range_succ, ← iha]
                have h1 : a + 1 + j + 1 = (a + j + 1) + 1 := by omega
                have h2 : a + j + 1 = a + 1 + j := by omega
                rw [h1, Nat.choose_succ_succ, h2, add_comm]
            have hmono : ∀ r ∈ Finset.range (M + 1), (r + j).choose r ≤ (M + j).choose M := by
              intro r hr
              have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hstep_m : ∀ a b : ℕ, a ≤ b → (a + j).choose a ≤ (b + j).choose b := by
                intro a b hab
                induction hab with
                | refl => exact le_rfl
                | @step b' _ ihb =>
                  calc
                    (a + j).choose a ≤ (b' + j).choose b' := ihb
                    _ ≤ (b' + j).choose b' + (b' + j).choose (b' + 1) := Nat.le_add_right _ _
                    _ = (b' + 1 + j).choose (b' + 1) := by
                          have : b' + 1 + j = (b' + j) + 1 := by omega
                          rw [this, Nat.choose_succ_succ]
              exact hstep_m r M hrM
            calc
              (M + (j + 1)).choose M = (M + j + 1).choose M := by congr 1
              _ = ∑ r ∈ Finset.range (M + 1), (r + j).choose r := hhs M
              _ ≤ ∑ _ ∈ Finset.range (M + 1), (M + j).choose M := Finset.sum_le_sum hmono
              _ = (M + 1) * (M + j).choose M := by simp
          calc
            (M + (j + 1)).choose M ≤ (M + 1) * (M + j).choose M := hle_step
            _ < (M + 1) * (M + 1) ^ j := Nat.mul_lt_mul_of_pos_left ihj (by omega)
            _ = (M + 1) ^ (j + 1) := by rw [pow_succ']
    have hK : 2 ≤ 2 * N - 1 := by omega
    have hadd : M + 2 * N - 1 = M + (2 * N - 1) := by omega
    rw [hadd]
    exact hgen (2 * N - 1) hK

/-! ### Section 3: Confirmed Source Errata Witnesses (`e001`–`e003`, strictly separated) -/

/-- Witness for confirmed source erratum `e001` (PDF p. 5, Eq. (29) of `quant-ph/0006023v1`):
Eq. (29) prints the multimode Fock pattern-function expansion with lower limit `k_N = 1`
(`∑_{k_1=0}^{ν_1} ⋯ ∑_{k_N=1}^{ν_N}`) instead of `k_N = 0`. Whenever the last mode has
`ν_N = min(m_N, n_N) = 0` (including the vacuum element `ρ_{0,0}`), the printed sum over
`k_N ∈ Finset.Icc 1 0` is empty and evaluates identically to `0`, contradicting the nonvanishing
vacuum sampling kernel `S_1(0; -1) = 1 / π² > 0`. -/
public theorem erratum_e001_p5_eq29_empty_sum_for_vacuum (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 0, f k) = 0 ∧
    (0 : ℝ) < (Real.pi ^ 2 * |(-1 : ℝ)|)⁻¹ ∧
    (∑ k ∈ Finset.Icc 1 0, f k) ≠ (Real.pi ^ 2 * |(-1 : ℝ)|)⁻¹ := by
  have h0 : (∑ k ∈ Finset.Icc 1 0, f k) = 0 := by simp
  have hpos : (0 : ℝ) < (Real.pi ^ 2 * |(-1 : ℝ)|)⁻¹ := by
    rw [abs_neg, abs_one, mul_one]
    exact inv_pos.mpr (sq_pos_of_pos Real.pi_pos)
  exact ⟨h0, hpos, by linarith⟩

/-- Witness for confirmed source erratum `e002` (PDF p. 8 Eq. (48) & p. 12 Eq. (A5) of
`quant-ph/0006023v1`):
Eq. (48) and Eq. (A5) print `F_m^l(θ) = ∑_{k=0}^l e^{+i (l - 2 k) θ} E_{mk}^l` with a PLUS sign
instead of `e^{-i (l - 2 k) θ}`. Whenever `l - m` is odd, `E_{m, l-k}^l = -E_{m, k}^l`, so the
printed function has the opposite sign:
(1) At `(l, m) = (1, 0)`, `∫_0^π G_0^1(θ) F_0^{1,printed}(θ) dθ = -1 ≠ +1`, violating Eq. (45);
(2) At `(l, m) = (2, 1)`, `∫_0^π G_1^2(θ) F_1^{2,printed}(θ) dθ = -1 ≠ +1`, and
    `F_1^{2,printed}(π/4) = -2/π` (negative, opposite to Fig. 4 where `F_1^2(π/4) = +2/π > 0`). -/
public theorem erratum_e002_p8_eq48_p12_eqA5_sign_error :
    (∫ θ in (0 : ℝ)..Real.pi, trigGC 1 0 θ * trigFPrinted 1 0 θ) = -1 ∧
    (∫ θ in (0 : ℝ)..Real.pi, trigGC 1 0 θ * trigFPrinted 1 0 θ) ≠ 1 ∧
    (∫ θ in (0 : ℝ)..Real.pi, trigGC 2 1 θ * trigFPrinted 2 1 θ) = -1 ∧
    (∫ θ in (0 : ℝ)..Real.pi, trigGC 2 1 θ * trigFPrinted 2 1 θ) ≠ 1 ∧
    trigFPrinted 2 1 (Real.pi / 4) = -((2 / Real.pi : ℝ) : ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
  have hF10 : ∀ θ : ℝ, trigFPrinted 1 0 θ = -trigFRepaired 1 0 θ := by
    intro θ
    simp only [trigFPrinted, trigFRepaired, coeffE, krawtchoukCoeff, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hF21 : ∀ θ : ℝ, trigFPrinted 2 1 θ = -trigFRepaired 2 1 θ := by
    intro θ
    simp only [trigFPrinted, trigFRepaired, coeffE, krawtchoukCoeff, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hint10 : (∫ θ in (0 : ℝ)..Real.pi, trigGC 1 0 θ * trigFPrinted 1 0 θ) = -1 := by
    simp_rw [hF10, mul_neg, intervalIntegral.integral_neg]
    have hrep := (repaired_biorthogonality_continuous_and_discrete_eq45_eq48_eq49_eq55
      (l := 1) (m := 0) (k := 0) (by omega) (by omega)).1
    simp only [↓reduceIte] at hrep
    rw [hrep]
  have hint21 : (∫ θ in (0 : ℝ)..Real.pi, trigGC 2 1 θ * trigFPrinted 2 1 θ) = -1 := by
    simp_rw [hF21, mul_neg, intervalIntegral.integral_neg]
    have hrep := (repaired_biorthogonality_continuous_and_discrete_eq45_eq48_eq49_eq55
      (l := 2) (m := 1) (k := 1) (by omega) (by omega)).1
    simp only [↓reduceIte] at hrep
    rw [hrep]
  have hval21 : trigFPrinted 2 1 (Real.pi / 4) = -((2 / Real.pi : ℝ) : ℂ) := by
    simp only [trigFPrinted, coeffE, krawtchoukCoeff, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
    have he1 : Complex.exp (Complex.I * 2 * ((Real.pi : ℂ) / 4)) = Complex.I := by
      have : Complex.I * 2 * ((Real.pi : ℂ) / 4) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have he2 : Complex.exp (-(Complex.I * 2 * ((Real.pi : ℂ) / 4))) = -Complex.I := by
      rw [Complex.exp_neg, he1, Complex.inv_I]
    have hsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    rw [he1, he2]
    field_simp [hpi_ne]
    linear_combination 2 * hsq
  refine ⟨hint10, by rw [hint10]; norm_num, hint21, by rw [hint21]; norm_num, hval21⟩

/-- Witness for confirmed source erratum `e003` (PDF p. 8, Eq. (55) of `quant-ph/0006023v1`):
Eq. (55) prints the discretized biorthogonality relation as
`∑_{n=1}^{N_θ} F_m^l(θ^{(n)}) G_k^l(θ^{(n)}) = δ_{mk}`, omitting the quadrature weight `π / N_θ`.
Even at `l = m = k = 0` (`G_0^0 ≡ 1`, `F_0^0 ≡ 1/π`), the printed unweighted sum equals `N_θ / π`,
which is NEVER equal to `1` for any natural number `N_θ` (since `3 < π < 4`). -/
public theorem erratum_e003_p8_eq55_missing_quadrature_weight (Nθ : ℕ) :
    (∑ r : Fin Nθ,
      trigFRepaired 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ)) *
      trigGC 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ))) = (Nθ : ℂ) / (Real.pi : ℂ) ∧
    (∑ r : Fin Nθ,
      trigFRepaired 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ)) *
      trigGC 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ))) ≠ 1 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
  have heval :
      (∑ r : Fin Nθ,
        trigFRepaired 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ)) *
        trigGC 0 0 (((r.val + 1 : ℕ) : ℝ) * Real.pi / (Nθ : ℝ))) = (Nθ : ℂ) / (Real.pi : ℂ) := by
    simp [trigFRepaired, coeffE, krawtchoukCoeff, trigGC, div_eq_mul_inv]
  refine ⟨heval, ?_⟩
  rw [heval]
  intro h1
  have hpi_eq : (Nθ : ℂ) = (Real.pi : ℂ) := by
    rw [div_eq_iff hpi_ne, one_mul] at h1; exact h1
  have hpi_real : (Nθ : ℝ) = Real.pi := by exact_mod_cast hpi_eq
  have hgt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hgt3_n : 3 < Nθ := by exact_mod_cast (by linarith : (3 : ℝ) < (Nθ : ℝ))
  have hlt4_n : Nθ < 4 := by exact_mod_cast (by linarith : (Nθ : ℝ) < (4 : ℝ))
  omega

end QatlibQuantumMeasurement.Papers.MultimodeLO00
