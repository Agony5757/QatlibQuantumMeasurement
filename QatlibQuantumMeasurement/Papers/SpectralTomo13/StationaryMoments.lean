module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stationary two-sideband spectral measurements

Equations (19), (21)–(22) and (31) of arXiv:1310.2427v1.
-/

namespace QatlibQuantumMeasurement.Papers.SpectralTomo13

open Matrix
open scoped Matrix

/-- The stationary symmetric/antisymmetric covariance of Eq. (19). -/
public def covariance (α β γ δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![α, γ, δ, 0; γ, β, 0, δ; δ, 0, β, -γ; 0, δ, -γ, α]

/-- The mean of the two locked quadrature powers measured in Eq. (21). -/
public noncomputable def homodyne (V : Matrix (Fin 4) (Fin 4) ℝ) (φ : ℝ) : ℝ :=
  let s : Fin 4 → ℝ := ![Real.cos φ, Real.sin φ, 0, 0]
  let a : Fin 4 → ℝ := ![0, 0, -Real.sin φ, Real.cos φ]
  (s ⬝ᵥ (V *ᵥ s) + a ⬝ᵥ (V *ᵥ a)) / 2

/-- The hidden covariance drops out of the actual locked-quadrature
expression, giving the stationary noise power of Eq. (22). -/
public theorem homodyne_eq (α β γ δ φ : ℝ) :
    homodyne (covariance α β γ δ) φ =
      Real.cos φ ^ 2 * α + Real.sin φ ^ 2 * β + Real.sin (2 * φ) * γ := by
  rw [Real.sin_two_mul]
  simp [homodyne, covariance, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

/-- Changing only the sideband imbalance gives the same homodyne power
at every local-oscillator phase. -/
public theorem homodyne_blind (α β γ δ₁ δ₂ : ℝ) :
    (homodyne (covariance α β γ δ₁)) = homodyne (covariance α β γ δ₂) := by
  funext φ
  rw [homodyne_eq, homodyne_eq]

/-- Three actual homodyne phases yield the three visible stationary moments. -/
public theorem homodyne_visible (α β γ δ : ℝ) :
    let S := homodyne (covariance α β γ δ)
    S 0 = α ∧ S (Real.pi / 2) = β ∧
      S (Real.pi / 4) - (S 0 + S (Real.pi / 2)) / 2 = γ := by
  have hπ : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hπ₂ : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  simp only [homodyne_eq, hπ, hπ₂, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.sin_pi, mul_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  constructor
  · ring
  constructor
  · ring
  · linear_combination ((α + β) / 4) * hs

/-- Equation (31), using the complex gains at the calibrated detuning. -/
public noncomputable def resonator (gPlus gMinus : ℂ) (α β γ δ : ℝ) : ℝ :=
  let cα := Complex.normSq gPlus
  let cβ := Complex.normSq gMinus
  let cross : ℂ := 2 * star gPlus * gMinus
  cα * α + cβ * β + cross.re * γ + cross.im * δ + (1 - cα - cβ)

/-- A calibrated resonator setting with nonzero hidden-moment coefficient
recovers that moment after the three homodyne moments are determined. -/
public theorem resonator_hidden (gPlus gMinus : ℂ) (α β γ δ : ℝ)
    (hc : (2 * star gPlus * gMinus).im ≠ 0) :
    (resonator gPlus gMinus α β γ δ - resonator gPlus gMinus α β γ 0) /
      (2 * star gPlus * gMinus).im = δ := by
  rw [div_eq_iff hc]
  unfold resonator
  ring

/-- The stationary covariance family is faithful to the hidden entry. -/
public theorem covariance_ne_of_hidden_ne (α β γ δ₁ δ₂ : ℝ) (hδ : δ₁ ≠ δ₂) :
    covariance α β γ δ₁ ≠ covariance α β γ δ₂ := by
  intro h
  apply hδ
  simpa [covariance] using congrFun (congrFun h 0) 2

/-- A continuum of indistinguishable thermal covariances lies at or above the
vacuum quadratic form. The free imbalance can be varied within `[-1,1]`. -/
public theorem thermal_above_vacuum {δ : ℝ} (hl : -1 ≤ δ) (hr : δ ≤ 1)
    (v : Fin 4 → ℝ) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (covariance 2 2 0 δ *ᵥ v) := by
  suffices h :
      v ⬝ᵥ (covariance 2 2 0 δ *ᵥ v) - v ⬝ᵥ v =
        ((1 + δ) / 2) * ((v 0 + v 2) ^ 2 + (v 1 + v 3) ^ 2) +
        ((1 - δ) / 2) * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) by
    rw [← sub_nonneg, h]
    exact add_nonneg
      (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) (by positivity))
  simp [covariance, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

end QatlibQuantumMeasurement.Papers.SpectralTomo13
