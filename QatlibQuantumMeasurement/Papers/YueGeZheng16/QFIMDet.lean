module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.YueGeZheng16

open Matrix

/-! ## Algebraic core: a weighted sum of two rank-one matrices -/

/-- `a • (x xᵀ) + b • (y yᵀ)` for `x = (x₀, x₁)` and `y = (y₀, y₁)` in `ℝ²`, written out
entrywise. This is the shape of Eq. (15): a real symmetric 2×2 matrix assembled from two
rank-one gradient matrices, with scalar weights `a` and `b`. -/
noncomputable def gradientSum (a b x₀ x₁ y₀ y₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * x₀ * x₀ + b * y₀ * y₀, a * x₀ * x₁ + b * y₀ * y₁;
     a * x₁ * x₀ + b * y₁ * y₀, a * x₁ * x₁ + b * y₁ * y₁]

/-- Determinant of a real 2×2 weighted sum of two rank-one matrices. -/
theorem det_gradientSum (a b x₀ x₁ y₀ y₁ : ℝ) :
    (gradientSum a b x₀ x₁ y₀ y₁).det = a * b * (x₀ * y₁ - x₁ * y₀) ^ 2 := by
  unfold gradientSum
  rw [Matrix.det_fin_two]
  simp
  ring

/-- With both weights nonzero the determinant vanishes exactly when the two gradient
vectors are parallel, i.e. when their cross product `x₀ y₁ - x₁ y₀` vanishes. -/
theorem det_gradientSum_ne_zero_iff (a b x₀ x₁ y₀ y₁ : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (gradientSum a b x₀ x₁ y₀ y₁).det ≠ 0 ↔ x₀ * y₁ - x₁ * y₀ ≠ 0 := by
  rw [det_gradientSum]
  constructor
  · intro h hc
    exact h (by simp [hc])
  · intro hc h
    rcases mul_eq_zero.mp h with h' | h'
    · exact mul_ne_zero ha hb h'
    · rw [pow_two] at h'
      exact hc (mul_self_eq_zero.mp h')

/-! ## The QFIM of the two-parameter qubit, Eqs. (15)–(16) -/

/-- The QFIM `F_xy` of Eq. (15), expressed through the four partial derivatives
`∂xλ, ∂yλ, ∂xh, ∂yh` as independent reals. The weights are `1/(λ - λ²)` for the classical
`λ` block and `L = Λ(x,y,θ₀)` for the quantum `h` block; the rank-one factors are the
gradient vectors `(∂xλ, ∂yλ)` and `(∂xh, ∂yh)`. -/
noncomputable def qfim (lam L dlamx dlamy dhx dhy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  gradientSum (1 / (lam - lam ^ 2)) L dlamx dlamy dhx dhy

/-- Eq. (16): `det F_xy = Λ/(λ - λ²) * (∂xλ ∂yh - ∂yλ ∂xh)²`, for `λ - λ² ≠ 0`. -/
theorem det_qfim (lam L dlamx dlamy dhx dhy : ℝ) :
    (qfim lam L dlamx dlamy dhx dhy).det
      = L / (lam - lam ^ 2) * (dlamx * dhy - dlamy * dhx) ^ 2 := by
  unfold qfim
  rw [det_gradientSum]
  ring

/-- Both weights of Eq. (15) are positive on the nondegenerate branch `0 < λ < 1`,
`0 < Λ` used in the source. -/
theorem qfim_weights_pos (lam L : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (hL : 0 < L) :
    0 < 1 / (lam - lam ^ 2) ∧ 0 < L := by
  have hden : 0 < lam - lam ^ 2 := by
    have hfac : lam - lam ^ 2 = lam * (1 - lam) := by ring
    rw [hfac]
    exact mul_pos h0 (by linarith)
  exact ⟨div_pos one_pos hden, hL⟩

/-- Invertibility criterion: on the nondegenerate branch, `F_xy` is invertible exactly when
the cross product of the two gradient vectors is nonzero. -/
theorem det_qfim_ne_zero_iff (lam L dlamx dlamy dhx dhy : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hL : 0 < L) :
    (qfim lam L dlamx dlamy dhx dhy).det ≠ 0
      ↔ dlamx * dhy - dlamy * dhx ≠ 0 := by
  have hden : 0 < lam - lam ^ 2 := by
    have hfac : lam - lam ^ 2 = lam * (1 - lam) := by ring
    rw [hfac]
    exact mul_pos h0 (by linarith)
  have hk : 0 < L / (lam - lam ^ 2) := div_pos hL hden
  rw [det_qfim]
  constructor
  · intro h hc
    exact h (by simp [hc])
  · intro hc h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (ne_of_gt hk)
    · rw [pow_two] at h'
      exact hc (mul_self_eq_zero.mp h')

end QatlibQuantumMeasurement.Papers.YueGeZheng16
