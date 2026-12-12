module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcycle Electro-Optic Squeezing Transformations and Characteristic-Function Reduction

Formalization of the Bogoliubov mode-transformation algebra, symplectic phase-space Jacobian,
Appendix A integral reduction, and Eq. (37) characteristic-function Fourier representation in

  E. Hubenschmid, T. L. M. Guedes, and G. Burkard,
  *Optical time-domain quantum state tomography on a subcycle scale*,
  arXiv:2307.13090v1, PDF pp. 7–9 (§II.E, §III, Eqs. (24)–(26), (35)–(37)) and
  pp. 13–15 (Appendix A, Eqs. (A5)–(A11)).

We prove:
* Generator-level single-mode and two-mode Bogoliubov conjugations (`S`, `T`) on any complex
  `*`-algebra, explicitly tracking `β` and `β*` signs across both `S · S†` and `S† · S`;
* Real Jacobian determinant `det(D β̃_SA) = μ_S² - |ν_S|² = 1` and Lebesgue measure preservation
  of the single-mode squeezing argument map on `ℂ ≃ₗ[ℝ] ℝ²`;
* The exact Appendix A integral change-of-variables reduction (Eqs. (A6)–(A11)) yielding
  `χ_SA(β) = χ_TM(μ_T(μ_S β - ν_S β*), -ν_T β*)`;
* The ordering parameter `s̃ = 1 - 2 coth²(|θ|) < -1` for `θ ≠ 0`, the exact Eq. (37) Fourier
  representation, and absolute Lebesgue integrability of the Eq. (37) integrand for every `s < 0`
  and bounded measurable `χ_TM`;
* Degeneration to `χ_TM(β, 0)` at zero squeezing and explicit vacuum thermal/squeezing terms at
  nonzero squeezing.

Scope note: the strong-probe / narrow-band approximation in Eq. (35), the balanced-splitting
assumption `|α̃_X|² = |α̃_Y|² = 1/2`, discrete count-binning error, and detector imperfections
remain external modeling assumptions, not derived from continuum field dynamics.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Subcycle23

open MeasureTheory Complex
open scoped ComplexConjugate

/-! ## Squeezing parameters and hyperbolic parametrization (Eqs. (24)–(26)) -/

/-- Single-mode squeezing Bogoliubov parameters `(μ_S, ν_S)` with `μ_S ∈ ℝ`, `ν_S ∈ ℂ`,
and symplectic determinant `μ_S² - ‖ν_S‖² = 1`. -/
structure SingleSqueezeParams where
  /-- Hyperbolic cosine amplitude `μ_S = cosh(|ζ_S|)`. -/
  μS : ℝ
  /-- Complex hyperbolic sine amplitude `ν_S = exp(i arg ζ_S) sinh(|ζ_S|)`. -/
  νS : ℂ
  /-- Symplectic preservation identity `μ_S² - ‖ν_S‖² = 1`. -/
  det_eq_one : μS ^ 2 - ‖νS‖ ^ 2 = 1

/-- Two-mode squeezing Bogoliubov parameters `(μ_T, ν_T)` with real `μ_T, ν_T`
and `μ_T² - ν_T² = 1` (Eq. (26)). -/
structure TwoModeSqueezeParams where
  /-- Hyperbolic cosine amplitude `μ_T = cosh(ζ_T)`. -/
  μT : ℝ
  /-- Hyperbolic sine amplitude `ν_T = sinh(ζ_T)`. -/
  νT : ℝ
  /-- Symplectic preservation identity `μ_T² - ν_T² = 1`. -/
  det_eq_one : μT ^ 2 - νT ^ 2 = 1

/-- Trivial (zero-squeezing) single-mode parameters `μ_S = 1, ν_S = 0`. -/
def zeroSingleSqueeze : SingleSqueezeParams where
  μS := 1
  νS := 0
  det_eq_one := by norm_num

/-- Trivial (zero-squeezing) two-mode parameters `μ_T = 1, ν_T = 0`. -/
def zeroTwoModeSqueeze : TwoModeSqueezeParams where
  μT := 1
  νT := 0
  det_eq_one := by norm_num

/-- Hyperbolic construction of `SingleSqueezeParams` from amplitude `r` and phase `φ`:
`μ_S = cosh r`, `ν_S = e^{iφ} sinh r` (p. 7). -/
noncomputable def singleSqueezeOfHyperbolic (r φ : ℝ) : SingleSqueezeParams where
  μS := Real.cosh r
  νS := Complex.exp (Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ)
  det_eq_one := by
    have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ)‖ = |Real.sinh r| := by
      rw [norm_mul, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, sq_abs]
    exact Real.cosh_sq_sub_sinh_sq r

/-- Hyperbolic construction of `TwoModeSqueezeParams` from real squeezing strength `r`:
`μ_T = cosh r`, `ν_T = sinh r` (p. 7, Eq. (26)). -/
noncomputable def twoModeSqueezeOfHyperbolic (r : ℝ) : TwoModeSqueezeParams where
  μT := Real.cosh r
  νT := Real.sinh r
  det_eq_one := Real.cosh_sq_sub_sinh_sq r

/-- The paper's explicit single-mode and two-mode squeezing amplitudes from `(θ, θ_⊥, Φ_⊥)` in
Eqs. (25)–(26): `μ_T μ_S = cosh θ`, `μ_T² - ν_T² = 1`, and `μ_S² - ‖ν_S‖² = 1`. -/
theorem eq25_26_identities (θ θperp Φperp : ℝ) :
    let u : ℝ := Real.cosh θ ^ 2 - Real.sinh θ ^ 2 * Real.sin θperp ^ 2
    let μT : ℝ := Real.sqrt u
    let νT : ℝ := Real.sinh θ * Real.cos θperp
    let μS : ℝ := Real.cosh θ / μT
    let νS : ℂ := Complex.exp (Complex.I * (Φperp : ℂ)) * ((Real.sinh θ * Real.sin θperp / μT : ℝ) : ℂ)
    0 < u ∧ μT * μS = Real.cosh θ ∧ μT ^ 2 - νT ^ 2 = 1 ∧ μS ^ 2 - ‖νS‖ ^ 2 = 1 := by
  intro u μT νT μS νS
  have hcs : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hsc : Real.sin θperp ^ 2 + Real.cos θperp ^ 2 = 1 := Real.sin_sq_add_cos_sq θperp
  have hu_eq : u = 1 + Real.sinh θ ^ 2 * Real.cos θperp ^ 2 := by
    dsimp only [u]
    linear_combination hcs - Real.sinh θ ^ 2 * hsc
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hμT_pos : 0 < μT := Real.sqrt_pos.mpr hu_pos
  have hμT_sq : μT ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hnorm_νS : ‖νS‖ = |Real.sinh θ * Real.sin θperp / μT| := by
    dsimp only [νS]
    rw [norm_mul, show Complex.I * (Φperp : ℂ) = (Φperp : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hu_pos, ?_, ?_, ?_⟩
  · dsimp only [μS]
    exact mul_div_cancel₀ _ hμT_pos.ne'
  · rw [hμT_sq, hu_eq]
    dsimp only [νT]
    ring
  · rw [hnorm_νS, sq_abs]
    dsimp only [μS]
    have hne : μT ^ 2 ≠ 0 := pow_ne_zero 2 hμT_pos.ne'
    rw [div_pow, div_pow, ← sub_div, div_eq_one_iff_eq hne, hμT_sq]
    dsimp only [u]
    ring

/-! ## Phase-space argument maps (Eqs. (A5)–(A11), (37)) -/

/-- Forward single-mode squeezing phase-space map `β ↦ μ_S β - ν_S β*` appearing in
Eqs. (37), (A6), and (A11). -/
def squeezeArg (pS : SingleSqueezeParams) (β : ℂ) : ℂ :=
  (pS.μS : ℂ) * β - pS.νS * star β

/-- Inverse single-mode squeezing phase-space map `β ↦ μ_S β + ν_S β*` corresponding to
`S† D(β) S`. -/
def squeezeArgInv (pS : SingleSqueezeParams) (β : ℂ) : ℂ :=
  (pS.μS : ℂ) * β + pS.νS * star β

/-- Combined two-mode argument map `β ↦ (μ_T (μ_S β - ν_S β*), -ν_T β*)` appearing in
Eq. (37) and Eq. (A11). -/
def reducedArg (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams) (β : ℂ) : ℂ × ℂ :=
  ((pT.μT : ℂ) * squeezeArg pS β, -(pT.νT : ℂ) * star β)

/-- `squeezeArgInv` is the left inverse of `squeezeArg` via `μ_S² - ‖ν_S‖² = 1`. -/
theorem squeezeArgInv_squeezeArg (pS : SingleSqueezeParams) (β : ℂ) :
    squeezeArgInv pS (squeezeArg pS β) = β := by
  unfold squeezeArgInv squeezeArg
  simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  have hnorm : pS.νS * (starRingEnd ℂ) pS.νS = ((‖pS.νS‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdet : ((pS.μS : ℂ) ^ 2 - pS.νS * (starRingEnd ℂ) pS.νS) = 1 := by
    rw [hnorm]
    exact_mod_cast pS.det_eq_one
  linear_combination β * hdet

/-- `squeezeArg` is the left inverse of `squeezeArgInv` via `μ_S² - ‖ν_S‖² = 1`. -/
theorem squeezeArg_squeezeArgInv (pS : SingleSqueezeParams) (β : ℂ) :
    squeezeArg pS (squeezeArgInv pS β) = β := by
  unfold squeezeArgInv squeezeArg
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  have hnorm : pS.νS * (starRingEnd ℂ) pS.νS = ((‖pS.νS‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdet : ((pS.μS : ℂ) ^ 2 - pS.νS * (starRingEnd ℂ) pS.νS) = 1 := by
    rw [hnorm]
    exact_mod_cast pS.det_eq_one
  linear_combination β * hdet

/-- Algebraic cancellation in Eq. (A10): substituting `β_TH = -(ν_T / μ_T) β̃_SA*` combines
the two SA displacement arguments `(-μ_T β̃_SA)` and `(-ν_T β_TH*)` into `-(1 / μ_T) β̃_SA`. -/
theorem appendixA_arg_cancel (pT : TwoModeSqueezeParams) (hμ : pT.μT ≠ 0) (βtilde : ℂ) :
    let βTH : ℂ := -((pT.νT / pT.μT : ℝ) : ℂ) * star βtilde
    (-(pT.μT : ℂ) * βtilde) + (-(pT.νT : ℂ) * star βTH) = -((pT.μT : ℂ)⁻¹ * βtilde) := by
  intro βTH
  dsimp only [βTH]
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  have hμc : (pT.μT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hdet : (pT.μT : ℂ) ^ 2 - (pT.νT : ℂ) ^ 2 = 1 := by exact_mod_cast pT.det_eq_one
  push_cast
  field_simp [hμc]
  linear_combination -βtilde * hdet

/-- At zero squeezing (`ζ_S = 0, ζ_T = 0`), `reducedArg` degenerates to `(β, 0)`. -/
theorem reducedArg_zero (β : ℂ) :
    reducedArg zeroSingleSqueeze zeroTwoModeSqueeze β = (β, 0) := by
  simp [reducedArg, squeezeArg, zeroSingleSqueeze, zeroTwoModeSqueeze]

/-! ## Generator-level Bogoliubov conjugations (Eqs. (21), (24), (A5), (A7), (A8)) -/

section OperatorAlgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Anti-Hermitian displacement generator `X(a, β) = β a† - β* a` of `D(β) = exp(β a† - β* a)`. -/
def dispGen (a : A) (β : ℂ) : A :=
  β • star a - star β • a

/-- Unitary single-mode squeezing action `S a_SA S† = μ_S a_SA + ν_S a_SA†` (p. 7)
and its inverse conjugation `S† a_SA S = μ_S a_SA - ν_S a_SA†`. -/
theorem inv_conj_single_mode (pS : SingleSqueezeParams) {S aSA : A}
    (hS1 : S * star S = 1) (hS2 : star S * S = 1)
    (hact : S * aSA * star S = (pS.μS : ℂ) • aSA + pS.νS • star aSA) :
    star S * aSA * S = (pS.μS : ℂ) • aSA - pS.νS • star aSA := by
  have hact_star : S * star aSA * star S = (pS.μS : ℂ) • star aSA + star pS.νS • aSA := by
    have h := congrArg star hact
    simp only [star_mul, star_star, star_add, star_smul] at h
    rw [show star (pS.μS : ℂ) = (pS.μS : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]] at h
    simpa only [mul_assoc] using h
  have h1 : (pS.μS : ℂ) • (star S * aSA * S) + pS.νS • (star S * star aSA * S) = aSA := by
    calc
      (pS.μS : ℂ) • (star S * aSA * S) + pS.νS • (star S * star aSA * S)
          = star S * ((pS.μS : ℂ) • aSA + pS.νS • star aSA) * S := by
            simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = star S * (S * aSA * star S) * S := by rw [hact]
      _ = (star S * S) * aSA * (star S * S) := by simp [mul_assoc]
      _ = aSA := by rw [hS2, one_mul, mul_one]
  have h2 : (pS.μS : ℂ) • (star S * star aSA * S) + star pS.νS • (star S * aSA * S) = star aSA := by
    calc
      (pS.μS : ℂ) • (star S * star aSA * S) + star pS.νS • (star S * aSA * S)
          = star S * ((pS.μS : ℂ) • star aSA + star pS.νS • aSA) * S := by
            simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = star S * (S * star aSA * star S) * S := by rw [hact_star]
      _ = (star S * S) * star aSA * (star S * S) := by simp [mul_assoc]
      _ = star aSA := by rw [hS2, one_mul, mul_one]
  have hnorm : pS.νS * star pS.νS = ((‖pS.νS‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdet : (pS.μS : ℂ) * (pS.μS : ℂ) - pS.νS * star pS.νS = 1 := by
    rw [← sq, hnorm]
    exact_mod_cast pS.det_eq_one
  have _ := hS1
  calc
    star S * aSA * S = ((1 : ℂ) • (star S * aSA * S)) := (one_smul ℂ _).symm
    _ = ((pS.μS : ℂ) * (pS.μS : ℂ) - pS.νS * star pS.νS) • (star S * aSA * S) := by rw [hdet]
    _ = (pS.μS : ℂ) • ((pS.μS : ℂ) • (star S * aSA * S) + pS.νS • (star S * star aSA * S)) -
          pS.νS • ((pS.μS : ℂ) • (star S * star aSA * S) + star pS.νS • (star S * aSA * S)) := by
        simp only [smul_add, smul_smul, sub_smul]
        rw [show (pS.μS : ℂ) * pS.νS = pS.νS * (pS.μS : ℂ) by ring]
        abel
    _ = (pS.μS : ℂ) • aSA - pS.νS • star aSA := by rw [h1, h2]

/-- Unitary two-mode squeezing inverse action: from `T a_SA T† = μ_T a_SA + ν_T a_TH†` and
`T a_TH T† = μ_T a_TH + ν_T a_SA†`, deduce `T† a_SA T = μ_T a_SA - ν_T a_TH†`. -/
theorem inv_conj_two_mode_SA (pT : TwoModeSqueezeParams) {T aSA aTH : A}
    (hT2 : star T * T = 1)
    (hSA : T * aSA * star T = (pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH)
    (hTH : T * aTH * star T = (pT.μT : ℂ) • aTH + (pT.νT : ℂ) • star aSA) :
    star T * aSA * T = (pT.μT : ℂ) • aSA - (pT.νT : ℂ) • star aTH := by
  have hTH_star : T * star aTH * star T = (pT.μT : ℂ) • star aTH + (pT.νT : ℂ) • aSA := by
    have h := congrArg star hTH
    simp only [star_mul, star_star, star_add, star_smul, Complex.star_def,
      Complex.conj_ofReal] at h
    simpa only [mul_assoc] using h
  have h1 : (pT.μT : ℂ) • (star T * aSA * T) + (pT.νT : ℂ) • (star T * star aTH * T) = aSA := by
    calc
      (pT.μT : ℂ) • (star T * aSA * T) + (pT.νT : ℂ) • (star T * star aTH * T)
          = star T * ((pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH) * T := by
            simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = star T * (T * aSA * star T) * T := by rw [hSA]
      _ = (star T * T) * aSA * (star T * T) := by simp [mul_assoc]
      _ = aSA := by rw [hT2, one_mul, mul_one]
  have h2 : (pT.μT : ℂ) • (star T * star aTH * T) + (pT.νT : ℂ) • (star T * aSA * T) = star aTH := by
    calc
      (pT.μT : ℂ) • (star T * star aTH * T) + (pT.νT : ℂ) • (star T * aSA * T)
          = star T * ((pT.μT : ℂ) • star aTH + (pT.νT : ℂ) • aSA) * T := by
            simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = star T * (T * star aTH * star T) * T := by rw [hTH_star]
      _ = (star T * T) * star aTH * (star T * T) := by simp [mul_assoc]
      _ = star aTH := by rw [hT2, one_mul, mul_one]
  have hdet : (pT.μT : ℂ) * (pT.μT : ℂ) - (pT.νT : ℂ) * (pT.νT : ℂ) = 1 := by
    rw [← sq, ← sq]
    exact_mod_cast pT.det_eq_one
  calc
    star T * aSA * T = (1 : ℂ) • (star T * aSA * T) := (one_smul ℂ _).symm
    _ = ((pT.μT : ℂ) * (pT.μT : ℂ) - (pT.νT : ℂ) * (pT.νT : ℂ)) • (star T * aSA * T) := by rw [hdet]
    _ = (pT.μT : ℂ) • ((pT.μT : ℂ) • (star T * aSA * T) + (pT.νT : ℂ) • (star T * star aTH * T)) -
          (pT.νT : ℂ) • ((pT.μT : ℂ) • (star T * star aTH * T) + (pT.νT : ℂ) • (star T * aSA * T)) := by
        simp only [smul_add, smul_smul, sub_smul]
        rw [show (pT.μT : ℂ) * (pT.νT : ℂ) = (pT.νT : ℂ) * (pT.μT : ℂ) by ring]
        abel
    _ = (pT.μT : ℂ) • aSA - (pT.νT : ℂ) • star aTH := by rw [h1, h2]

/-- Single-mode squeezing conjugation of the displacement generator in the forward direction:
`S X_SA(β) S† = X_SA(μ_S β - ν_S β*)`. -/
theorem conj_S_dispGen_SA (pS : SingleSqueezeParams) {S aSA : A}
    (hact : S * aSA * star S = (pS.μS : ℂ) • aSA + pS.νS • star aSA) (β : ℂ) :
    S * dispGen aSA β * star S = dispGen aSA (squeezeArg pS β) := by
  have hact_star : S * star aSA * star S = (pS.μS : ℂ) • star aSA + star pS.νS • aSA := by
    have h := congrArg star hact
    simp only [star_mul, star_star, star_add, star_smul] at h
    rw [show star (pS.μS : ℂ) = (pS.μS : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]] at h
    simpa only [mul_assoc] using h
  unfold dispGen squeezeArg
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    hact, hact_star, smul_add, smul_smul, star_sub, star_mul', Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply, sub_smul]
  rw [show β * (pS.μS : ℂ) = (pS.μS : ℂ) * β by ring,
      show β * (starRingEnd ℂ) pS.νS = (starRingEnd ℂ) pS.νS * β by ring,
      show (starRingEnd ℂ) β * (pS.μS : ℂ) = (pS.μS : ℂ) * (starRingEnd ℂ) β by ring,
      show (starRingEnd ℂ) β * pS.νS = pS.νS * (starRingEnd ℂ) β by ring]
  abel

/-- Single-mode inverse squeezing conjugation of the displacement generator:
`S† X_SA(β) S = X_SA(μ_S β + ν_S β*)` (note the sign relative to printed Eq. (A5), which
matches the inverse substitution `β_SA = μ_S β̃_SA - ν_S β̃_SA*` in Eq. (A6)). -/
theorem conj_S_inv_dispGen_SA (pS : SingleSqueezeParams) {S aSA : A}
    (hS1 : S * star S = 1) (hS2 : star S * S = 1)
    (hact : S * aSA * star S = (pS.μS : ℂ) • aSA + pS.νS • star aSA) (β : ℂ) :
    star S * dispGen aSA β * S = dispGen aSA (squeezeArgInv pS β) := by
  have hinv := inv_conj_single_mode pS hS1 hS2 hact
  have hinv_star : star S * star aSA * S = (pS.μS : ℂ) • star aSA - star pS.νS • aSA := by
    have h := congrArg star hinv
    simp only [star_mul, star_star, star_sub, star_smul] at h
    rw [show star (pS.μS : ℂ) = (pS.μS : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]] at h
    simpa only [mul_assoc] using h
  unfold dispGen squeezeArgInv
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    hinv, hinv_star, smul_sub, smul_smul, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply, add_smul]
  rw [show β * (pS.μS : ℂ) = (pS.μS : ℂ) * β by ring,
      show β * (starRingEnd ℂ) pS.νS = (starRingEnd ℂ) pS.νS * β by ring,
      show (starRingEnd ℂ) β * (pS.μS : ℂ) = (pS.μS : ℂ) * (starRingEnd ℂ) β by ring,
      show (starRingEnd ℂ) β * pS.νS = pS.νS * (starRingEnd ℂ) β by ring]
  abel

/-- Two-mode inverse squeezing conjugation of the SA displacement generator (Eq. (A8)):
`T† X_SA(β) T = X_SA(μ_T β) + X_TH(ν_T β*)`. -/
theorem conj_T_inv_dispGen_SA (pT : TwoModeSqueezeParams) {T aSA aTH : A}
    (hT2 : star T * T = 1)
    (hSA : T * aSA * star T = (pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH)
    (hTH : T * aTH * star T = (pT.μT : ℂ) • aTH + (pT.νT : ℂ) • star aSA) (β : ℂ) :
    star T * dispGen aSA β * T =
      dispGen aSA ((pT.μT : ℂ) * β) + dispGen aTH ((pT.νT : ℂ) * star β) := by
  have hinv := inv_conj_two_mode_SA pT hT2 hSA hTH
  have hinv_star : star T * star aSA * T = (pT.μT : ℂ) • star aSA - (pT.νT : ℂ) • aTH := by
    have h := congrArg star hinv
    simp only [star_mul, star_star, star_sub, star_smul, Complex.star_def,
      Complex.conj_ofReal] at h
    simpa only [mul_assoc] using h
  unfold dispGen
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    hinv, hinv_star, smul_sub, smul_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply]
  rw [show β * (pT.μT : ℂ) = (pT.μT : ℂ) * β by ring,
      show β * (pT.νT : ℂ) = (pT.νT : ℂ) * β by ring,
      show (starRingEnd ℂ) β * (pT.μT : ℂ) = (pT.μT : ℂ) * (starRingEnd ℂ) β by ring,
      show (starRingEnd ℂ) β * (pT.νT : ℂ) = (pT.νT : ℂ) * (starRingEnd ℂ) β by ring]
  abel

/-- Two-mode inverse squeezing conjugation of the TH displacement generator (Eq. (A7)):
`T† X_TH(γ) T = X_TH(μ_T γ) + X_SA(ν_T γ*)`. -/
theorem conj_T_inv_dispGen_TH (pT : TwoModeSqueezeParams) {T aSA aTH : A}
    (hT2 : star T * T = 1)
    (hSA : T * aSA * star T = (pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH)
    (hTH : T * aTH * star T = (pT.μT : ℂ) • aTH + (pT.νT : ℂ) • star aSA) (γ : ℂ) :
    star T * dispGen aTH γ * T =
      dispGen aTH ((pT.μT : ℂ) * γ) + dispGen aSA ((pT.νT : ℂ) * star γ) :=
  conj_T_inv_dispGen_SA pT hT2 hTH hSA γ

omit [StarModule ℂ A] in
/-- Combined Heisenberg-picture Bogoliubov action of `S T` on `a_SA` (Eqs. (21), (24)):
`S T a_SA T† S† = (μ_T μ_S) a_SA + (μ_T ν_S) a_SA† + ν_T a_TH†`. -/
theorem conj_ST_aSA (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams) {S T aSA aTH : A}
    (hS_SA : S * aSA * star S = (pS.μS : ℂ) • aSA + pS.νS • star aSA)
    (hS_TH : S * aTH * star S = aTH)
    (hT_SA : T * aSA * star T = (pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH) :
    S * T * aSA * star T * star S =
      ((pT.μT * pS.μS : ℝ) : ℂ) • aSA +
      ((pT.μT : ℂ) * pS.νS) • star aSA +
      (pT.νT : ℂ) • star aTH := by
  have hS_TH_star : S * star aTH * star S = star aTH := by
    have h := congrArg star hS_TH
    simp only [star_mul, star_star] at h
    simpa only [mul_assoc] using h
  calc
    S * T * aSA * star T * star S = S * (T * aSA * star T) * star S := by simp only [mul_assoc]
    _ = S * ((pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH) * star S := by rw [hT_SA]
    _ = (pT.μT : ℂ) • (S * aSA * star S) + (pT.νT : ℂ) • (S * star aTH * star S) := by
        simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    _ = (pT.μT : ℂ) • ((pS.μS : ℂ) • aSA + pS.νS • star aSA) + (pT.νT : ℂ) • star aTH := by
        rw [hS_SA, hS_TH_star]
    _ = ((pT.μT * pS.μS : ℝ) : ℂ) • aSA + ((pT.μT : ℂ) * pS.νS) • star aSA +
        (pT.νT : ℂ) • star aTH := by
        rw [smul_add, smul_smul, smul_smul, Complex.ofReal_mul]

/-- Combined Heisenberg-picture Bogoliubov conjugation of the SA displacement generator
(underlying Eq. (37) and Eq. (A11)):
`S T X_SA(β) T† S† = X_SA(μ_T(μ_S β - ν_S β*)) + X_TH(-ν_T β*)`. -/
theorem conj_ST_dispGen_SA (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams) {S T aSA aTH : A}
    (hS_SA : S * aSA * star S = (pS.μS : ℂ) • aSA + pS.νS • star aSA)
    (hS_TH : S * aTH * star S = aTH)
    (hT_SA : T * aSA * star T = (pT.μT : ℂ) • aSA + (pT.νT : ℂ) • star aTH) (β : ℂ) :
    S * T * dispGen aSA β * star T * star S =
      dispGen aSA (reducedArg pS pT β).1 + dispGen aTH (reducedArg pS pT β).2 := by
  have hS_TH_star : S * star aTH * star S = star aTH := by
    have h := congrArg star hS_TH
    simp only [star_mul, star_star] at h
    simpa only [mul_assoc] using h
  have hT_SA_star : T * star aSA * star T = (pT.μT : ℂ) • star aSA + (pT.νT : ℂ) • aTH := by
    have h := congrArg star hT_SA
    simp only [star_mul, star_star, star_add, star_smul, Complex.star_def,
      Complex.conj_ofReal] at h
    simpa only [mul_assoc] using h
  have hstep1 : T * dispGen aSA β * star T =
      dispGen aSA ((pT.μT : ℂ) * β) + dispGen aTH (-(pT.νT : ℂ) * star β) := by
    unfold dispGen
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      hT_SA, hT_SA_star, smul_add, smul_smul, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]
    rw [show β * (pT.μT : ℂ) = (pT.μT : ℂ) * β by ring,
        show β * (pT.νT : ℂ) = (pT.νT : ℂ) * β by ring,
        show (starRingEnd ℂ) β * (pT.μT : ℂ) = (pT.μT : ℂ) * (starRingEnd ℂ) β by ring,
        show (starRingEnd ℂ) β * (pT.νT : ℂ) = (pT.νT : ℂ) * (starRingEnd ℂ) β by ring,
        neg_mul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add]
    abel
  have hS_dispTH : ∀ γ : ℂ, S * dispGen aTH γ * star S = dispGen aTH γ := by
    intro γ
    unfold dispGen
    simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hS_TH, hS_TH_star]
  calc
    S * T * dispGen aSA β * star T * star S
        = S * (T * dispGen aSA β * star T) * star S := by simp only [mul_assoc]
    _ = S * (dispGen aSA ((pT.μT : ℂ) * β) + dispGen aTH (-(pT.νT : ℂ) * star β)) * star S := by
        rw [hstep1]
    _ = S * dispGen aSA ((pT.μT : ℂ) * β) * star S +
        S * dispGen aTH (-(pT.νT : ℂ) * star β) * star S := by
        simp [mul_add, add_mul]
    _ = dispGen aSA (squeezeArg pS ((pT.μT : ℂ) * β)) +
        dispGen aTH (-(pT.νT : ℂ) * star β) := by
        rw [conj_S_dispGen_SA pS hS_SA, hS_dispTH]
    _ = dispGen aSA (reducedArg pS pT β).1 + dispGen aTH (reducedArg pS pT β).2 := by
        congr 2
        unfold reducedArg squeezeArg
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring

end OperatorAlgebra

/-! ## Real Jacobian determinant, measure preservation, and Appendix A integral (Eqs. (A5)–(A11)) -/

/-- `squeezeArg` packaged as an `ℝ`-linear map on `ℂ`. -/
def squeezeLinearMap (pS : SingleSqueezeParams) : ℂ →ₗ[ℝ] ℂ where
  toFun := squeezeArg pS
  map_add' x y := by
    unfold squeezeArg
    simp only [star_add]
    ring
  map_smul' r x := by
    unfold squeezeArg
    simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      RingHom.id_apply]
    ring

/-- `squeezeArg` has real Jacobian determinant `det[D β̃_SA] = μ_S² - ‖ν_S‖² = 1` (Eqs. (A5)–(A6)). -/
theorem det_squeezeLinearMap (pS : SingleSqueezeParams) :
    LinearMap.det (squeezeLinearMap pS) = 1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (squeezeLinearMap pS) 0 0 =
      pS.μS - pS.νS.re := by
    simp [LinearMap.toMatrix_apply, squeezeLinearMap, squeezeArg]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (squeezeLinearMap pS) 1 0 =
      -pS.νS.im := by
    simp [LinearMap.toMatrix_apply, squeezeLinearMap, squeezeArg]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (squeezeLinearMap pS) 0 1 =
      -pS.νS.im := by
    simp [LinearMap.toMatrix_apply, squeezeLinearMap, squeezeArg]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (squeezeLinearMap pS) 1 1 =
      pS.μS + pS.νS.re := by
    simp [LinearMap.toMatrix_apply, squeezeLinearMap, squeezeArg]
  rw [h00, h10, h01, h11]
  have hnorm : ‖pS.νS‖ ^ 2 = pS.νS.re ^ 2 + pS.νS.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  linear_combination pS.det_eq_one + hnorm

/-- The single-mode squeezing phase-space transformation preserves Lebesgue measure on `ℂ`
(Eqs. (A5)–(A6)). -/
theorem measurePreserving_squeezeArg (pS : SingleSqueezeParams) :
    MeasurePreserving (squeezeArg pS) volume volume := by
  have hf : LinearMap.det (squeezeLinearMap pS) ≠ 0 := by
    rw [det_squeezeLinearMap]; norm_num
  have hcont : Continuous (squeezeLinearMap pS) :=
    LinearMap.continuous_of_finiteDimensional (squeezeLinearMap pS)
  refine ⟨hcont.measurable, ?_⟩
  change Measure.map (squeezeLinearMap pS) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf, det_squeezeLinearMap]
  simp

/-- Change of variables in Eq. (A6): integrating against `squeezeArg` leaves any Lebesgue integral
over `ℂ` unchanged. -/
theorem integral_comp_squeezeArg (pS : SingleSqueezeParams) (F : ℂ → ℂ) :
    ∫ β : ℂ, F (squeezeArg pS β) = ∫ β : ℂ, F β := by
  have hf : LinearMap.det (squeezeLinearMap pS) ≠ 0 := by
    rw [det_squeezeLinearMap]; norm_num
  let e : ℂ ≃ᵐ ℂ :=
    ((squeezeLinearMap pS).equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_squeezeArg pS
  exact hmp.integral_comp' F

/-- Real scaling `β ↦ (μ : ℂ) * β` has real Jacobian determinant `μ²` on `ℂ`. -/
private theorem det_realScale (μ : ℝ) :
    LinearMap.det ((μ • LinearMap.id) : ℂ →ₗ[ℝ] ℂ) = μ ^ 2 := by
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_eq_card_basis Complex.basisOneI]
  simp

/-- Appendix A, Eq. (A10) rescaling step: the factor `μ_T^{-2}` from the delta-function trace
Eq. (A9) cancels the Jacobian `μ_T²` of `β̃_SA = μ_T β`, yielding Eq. (A11). -/
theorem appendixA_integral_reduction (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams)
    (hμ : 0 < pT.μT) (χTM : ℂ × ℂ → ℂ) (F : ℂ → ℂ) :
    ((Real.pi : ℂ) * (pT.μT : ℂ) ^ 2)⁻¹ *
      ∫ βtilde : ℂ,
        χTM (squeezeArg pS βtilde, -((pT.νT / pT.μT : ℝ) : ℂ) * star βtilde) *
          F (-((pT.μT : ℂ)⁻¹ * βtilde)) =
    (Real.pi : ℂ)⁻¹ *
      ∫ β : ℂ, χTM (reducedArg pS pT β) * F (-β) := by
  let g : ℂ → ℂ := fun βtilde =>
    χTM (squeezeArg pS βtilde, -((pT.νT / pT.μT : ℝ) : ℂ) * star βtilde) *
      F (-((pT.μT : ℂ)⁻¹ * βtilde))
  let L : ℂ →ₗ[ℝ] ℂ := pT.μT • LinearMap.id
  have hdet : LinearMap.det L = pT.μT ^ 2 := det_realScale pT.μT
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
  let e : ℂ ≃ᵐ ℂ :=
    (L.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_eq : (e : ℂ → ℂ) = (L : ℂ → ℂ) := rfl
  have hmap : Measure.map e volume = ENNReal.ofReal |(pT.μT ^ 2)⁻¹| • volume := by
    rw [he_eq]
    simpa [hdet] using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ℂ)) hdet_ne
  have heq_int : ∫ β : ℂ, g (e β) = ((pT.μT ^ 2)⁻¹ : ℝ) • ∫ βtilde : ℂ, g βtilde := by
    rw [← integral_map_equiv e g, hmap, integral_smul_measure]
    have hnn : 0 ≤ |(pT.μT ^ 2)⁻¹| := abs_nonneg _
    rw [ENNReal.toReal_ofReal hnn, abs_of_pos (by positivity : 0 < (pT.μT ^ 2)⁻¹)]
  have hpoint : ∀ β : ℂ, g (e β) = χTM (reducedArg pS pT β) * F (-β) := by
    intro β
    have heβ : e β = (pT.μT : ℂ) * β := by
      change pT.μT • β = (pT.μT : ℂ) * β
      exact Complex.real_smul
    dsimp only [g]
    rw [heβ]
    have hμc : (pT.μT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have h1 : squeezeArg pS ((pT.μT : ℂ) * β) = (reducedArg pS pT β).1 := by
      dsimp only [reducedArg]
      unfold squeezeArg
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have h2 : -((pT.νT / pT.μT : ℝ) : ℂ) * star ((pT.μT : ℂ) * β) = (reducedArg pS pT β).2 := by
      unfold reducedArg
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      field_simp [hμc]
    have h3 : -((pT.μT : ℂ)⁻¹ * ((pT.μT : ℂ) * β)) = -β := by
      rw [← mul_assoc, inv_mul_cancel₀ hμc, one_mul]
    rw [h1, h2, h3]
  have hRHS : ∫ β : ℂ, χTM (reducedArg pS pT β) * F (-β) =
      ((pT.μT : ℂ) ^ 2)⁻¹ * ∫ βtilde : ℂ, g βtilde := by
    calc
      ∫ β : ℂ, χTM (reducedArg pS pT β) * F (-β) = ∫ β : ℂ, g (e β) := by
        refine integral_congr_ae (ae_of_all _ fun β => (hpoint β).symm)
      _ = ((pT.μT ^ 2)⁻¹ : ℝ) • ∫ βtilde : ℂ, g βtilde := heq_int
      _ = ((pT.μT : ℂ) ^ 2)⁻¹ * ∫ βtilde : ℂ, g βtilde := by
        rw [Complex.real_smul]; push_cast; rfl
  rw [hRHS, mul_inv]
  ring

/-! ## Characteristic-function relation, ordering parameter, and Eq. (37) -/

/-- Transformed single-mode symmetrically ordered characteristic function (Eqs. (37), (A11)):
`χ_SA(β) = χ_TM(μ_T(μ_S β - ν_S β*), -ν_T β*)`. -/
def chiSA (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams)
    (χTM : ℂ × ℂ → ℂ) (β : ℂ) : ℂ :=
  χTM (reducedArg pS pT β)

/-- `s`-ordered characteristic function `χ(β; s) = exp(s |β|² / 2) χ(β)` (PDF p. 8). -/
noncomputable def sCharacteristic (s : ℝ) (χ : ℂ → ℂ) (β : ℂ) : ℂ :=
  Complex.exp ((s : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) * χ β

/-- `s`-quasiprobability distribution `ρ(z; s) = π⁻¹ ∫ χ(β; s) exp(-2i Im(β z*)) d²β`
(PDF p. 8, Eq. (37)). -/
noncomputable def quasiprob (s : ℝ) (χ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ β : ℂ, sCharacteristic s χ β * Complex.exp (-2 * Complex.I * ((β * star z).im : ℂ))

/-- Nonlinear-interaction ordering parameter `s̃ = 1 - 2 coth²(|θ|)` (PDF pp. 3, 8, Eq. (35)). -/
noncomputable def orderingParam (θ : ℝ) : ℝ :=
  1 - 2 * (Real.cosh |θ| / Real.sinh |θ|) ^ 2

/-- Renormalization factor `N = csch²(|θ|) / 2` in Eq. (35). -/
noncomputable def renormFactor (θ : ℝ) : ℝ :=
  (Real.sinh |θ|)⁻¹ ^ 2 / 2

/-- Phase-space sampling coordinate `z(Δn_X, Δn_Y) = (1/√2) csch(|ζ|) (Δn_X/β_X + i Δn_Y/β_Y)`
in Eq. (36). -/
noncomputable def countArg (ζ βX βY : ℝ) (dnX dnY : ℤ) : ℂ :=
  (((Real.sqrt 2)⁻¹ * (Real.sinh |ζ|)⁻¹ : ℝ) : ℂ) *
    (((dnX : ℝ) / βX : ℂ) + Complex.I * ((dnY : ℝ) / βY : ℂ))

private theorem sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Exact hyperbolic identity `s̃(θ) = -1 - 2 csch²(|θ|)` for `θ ≠ 0`. -/
theorem orderingParam_eq_neg_one_sub {θ : ℝ} (hθ : θ ≠ 0) :
    orderingParam θ = -1 - 2 / Real.sinh |θ| ^ 2 := by
  have habs : 0 < |θ| := abs_pos.mpr hθ
  have hsh : Real.sinh |θ| ≠ 0 := (sinh_pos_of_pos habs).ne'
  have hch : Real.cosh |θ| ^ 2 = 1 + Real.sinh |θ| ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq |θ|]
  unfold orderingParam
  rw [div_pow, hch]
  field_simp [hsh]
  ring

/-- The electro-optic ordering parameter satisfies `s̃ < -1` for every nonzero nonlinear squeezing
strength `θ ≠ 0` (PDF p. 3 & p. 8), guaranteeing strict Gaussian damping in Eq. (37). -/
theorem orderingParam_lt_neg_one {θ : ℝ} (hθ : θ ≠ 0) : orderingParam θ < -1 := by
  rw [orderingParam_eq_neg_one_sub hθ]
  have habs : 0 < |θ| := abs_pos.mpr hθ
  have hsh : 0 < Real.sinh |θ| ^ 2 := sq_pos_of_pos (sinh_pos_of_pos habs)
  linarith [div_pos (by norm_num : (0 : ℝ) < 2) hsh]

/-- Zero-squeezing degeneration of Eq. (A11): when `ζ_S = 0` and `ζ_T = 0`, `χ_SA(β) = χ_TM(β, 0)`. -/
theorem chiSA_zero_squeezing (χTM : ℂ × ℂ → ℂ) (β : ℂ) :
    chiSA zeroSingleSqueeze zeroTwoModeSqueeze χTM β = χTM (β, 0) := by
  simp [chiSA, reducedArg_zero]

/-- Eq. (37) of arXiv:2307.13090v1: the transformed single-mode `s`-quasiprobability distribution
equals the single-mode Fourier integral of `χ_TM(μ_T(μ_S β - ν_S β*), -ν_T β*)` weighted by
`exp(-2i Im(β z*) + s |β|² / 2)`. -/
theorem quasiprob_eq_twoMode_integral (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams)
    (s : ℝ) (χTM : ℂ × ℂ → ℂ) (z : ℂ) :
    quasiprob s (chiSA pS pT χTM) z =
      (Real.pi : ℂ)⁻¹ *
        ∫ β : ℂ,
          χTM (reducedArg pS pT β) *
            Complex.exp (-2 * Complex.I * ((β * star z).im : ℂ) +
              (s : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) := by
  unfold quasiprob sCharacteristic chiSA
  congr 1
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  dsimp only
  rw [Complex.exp_add]
  ring

/-- Existence / convergence condition for the Fourier integral in Eq. (37): whenever `s < 0`
(in particular `s = orderingParam θ` for any `θ ≠ 0`) and `χ_TM` is bounded and measurable,
the transformed integrand is Lebesgue integrable on `ℂ`. -/
theorem integrable_quasiprob_integrand (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams)
    {s : ℝ} (hs : s < 0) {χTM : ℂ × ℂ → ℂ} (hmeas : AEStronglyMeasurable (chiSA pS pT χTM) volume)
    {C : ℝ} (hbound : ∀ p : ℂ × ℂ, ‖χTM p‖ ≤ C) (z : ℂ) :
    Integrable
      (fun β : ℂ =>
        χTM (reducedArg pS pT β) *
          Complex.exp (-2 * Complex.I * ((β * star z).im : ℂ) +
            (s : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2))
      volume := by
  have hb : 0 < (-s) / 2 := by linarith
  have hgauss_real : Integrable (fun p : ℝ × ℝ => Real.exp (-((-s) / 2) * p.1 ^ 2) *
      Real.exp (-((-s) / 2) * p.2 ^ 2)) (volume.prod volume) :=
    (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
  have hgauss_C : Integrable (fun β : ℂ => Real.exp ((s / 2) * ‖β‖ ^ 2)) volume := by
    have hcomp : Integrable
        ((fun p : ℝ × ℝ => Real.exp (-((-s) / 2) * p.1 ^ 2) * Real.exp (-((-s) / 2) * p.2 ^ 2)) ∘
          Complex.measurableEquivRealProd) volume :=
      (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding).mpr hgauss_real
    refine hcomp.congr (ae_of_all _ fun β => ?_)
    have hnsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply, ← Real.exp_add, hnsq]
    congr 1
    ring
  have hdom : Integrable (fun β : ℂ => max C 0 * Real.exp ((s / 2) * ‖β‖ ^ 2)) volume :=
    hgauss_C.const_mul (max C 0)
  have hmeas_exp : AEStronglyMeasurable
      (fun β : ℂ => Complex.exp (-2 * Complex.I * ((β * star z).im : ℂ) +
        (s : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  refine hdom.mono' (hmeas.mul hmeas_exp) (ae_of_all _ fun β => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-2 * Complex.I * ((β * star z).im : ℂ) +
      (s : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2).re = (s / 2) * ‖β‖ ^ 2 := by
    rw [← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right ((hbound _).trans (le_max_left C 0)) (Real.exp_pos _).le

/-- Two-mode vacuum symmetrically ordered characteristic function
`χ_vac(α, γ) = exp(-(|α|² + |γ|²) / 2)`. -/
noncomputable def vacuumChiTM (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / 2))

/-- Exact exponent of the transformed two-mode vacuum characteristic function, separating the
isotropic thermal broadening `μ_T² (μ_S² + |ν_S|²) + ν_T²` from the phase-sensitive squeezing
cross term `-2 μ_T² μ_S Re(ν_S (β*)²)`. -/
theorem vacuum_transformed_norm_sq (pS : SingleSqueezeParams) (pT : TwoModeSqueezeParams) (β : ℂ) :
    ‖(reducedArg pS pT β).1‖ ^ 2 + ‖(reducedArg pS pT β).2‖ ^ 2 =
      (pT.μT ^ 2 * (pS.μS ^ 2 + ‖pS.νS‖ ^ 2) + pT.νT ^ 2) * ‖β‖ ^ 2 -
        2 * pT.μT ^ 2 * pS.μS * (pS.νS * (star β) ^ 2).re := by
  unfold reducedArg squeezeArg
  have h1 : ‖(pT.μT : ℂ) * ((pS.μS : ℂ) * β - pS.νS * star β)‖ ^ 2 =
      pT.μT ^ 2 * ‖(pS.μS : ℂ) * β - pS.νS * star β‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖-(pT.νT : ℂ) * star β‖ ^ 2 = pT.νT ^ 2 * ‖β‖ ^ 2 := by
    rw [norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star]
  have h3 : ‖(pS.μS : ℂ) * β - pS.νS * star β‖ ^ 2 =
      (pS.μS ^ 2 + ‖pS.νS‖ ^ 2) * ‖β‖ ^ 2 - 2 * pS.μS * (pS.νS * (star β) ^ 2).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [sq]
    ring
  rw [h1, h2, h3]
  ring

end QatlibQuantumMeasurement.Papers.Subcycle23
