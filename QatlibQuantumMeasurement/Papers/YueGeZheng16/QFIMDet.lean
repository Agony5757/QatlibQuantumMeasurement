module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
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

/-! ## General 3D Bloch QFIM, Constant-Azimuth Reduction, and Dissipative Qubit (c002) -/

/-- Standard Euclidean inner product on `ℝ³` represented by `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `ℝ³` represented by `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Exact 2-parameter QFIM of a mixed qubit `ρ = ½ (I + w · σ)` (`‖w‖ < 1`) with partial
derivatives `u = ∂_x w` and `v = ∂_y w`:
`F_{ij} = ⟨∂_i w, ∂_j w⟩ + ⟨w, ∂_i w⟩ ⟨w, ∂_j w⟩ / (1 - ‖w‖²)`. -/
noncomputable def blochQFIM (w u v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := (1 - dot3 w w)⁻¹
  !![dot3 u u + c * dot3 w u * dot3 w u, dot3 u v + c * dot3 w u * dot3 w v;
     dot3 u v + c * dot3 w v * dot3 w u, dot3 v v + c * dot3 w v * dot3 w v]

/-- Printed quantum weight `Λ(x, y, θ₀) = (3 + cos(2 θ₀) + 2 cos(4 h) sin²(θ₀)) (1 - 2 λ)²`
from p. 2 below Eq. (16). -/
noncomputable def printedLambdaWeight (lam h θ₀ : ℝ) : ℝ :=
  (3 + Real.cos (2 * θ₀) + 2 * Real.cos (4 * h) * (Real.sin θ₀) ^ 2) * (1 - 2 * lam) ^ 2

/-- Exact Eq. (9) quantum weight `4 (1 - 2 λ)²` for the eigenvector family Eq. (13) with
constant phase `θ(x, y) ≡ θ₀` (independent of `h` and `θ₀`). -/
def exactLambdaWeight (lam : ℝ) : ℝ :=
  4 * (1 - 2 * lam) ^ 2

/-- Dissipative qubit QFIM `F_{γ,x}` from Sec. IV Eqs. (21)–(22) at dimensionless time `t`,
decay rate `γ`, and initial excited-state probability `x`. -/
noncomputable def dissipativeQFIM (t γ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![t ^ 2 * x / (Real.exp (t * γ) - x), t / (x - Real.exp (t * γ));
     t / (x - Real.exp (t * γ)), 1 / (x * Real.exp (t * γ) - x ^ 2)]

/-- Orthogonal diagonalizing matrix `R` from Sec. IV Eq. (25). -/
noncomputable def dissipativeRot (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (1 + (t * x) ^ 2))⁻¹ • !![-(t * x), 1; 1, t * x]

/-- **Claim c002 (General mixed-qubit Bloch QFIM determinant, repaired constant-azimuth
invertibility criterion, and dissipative-qubit diagonalization; Secs. III–IV, Eqs. (12)–(25))**:
1. Exact 3D Bloch QFIM determinant identity: for EVERY mixed qubit Bloch vector `w` with
   `dot3 w w < 1` and arbitrary partial derivatives `u = ∂_x w, v = ∂_y w`,
   `(1 - dot3 w w) * det(blochQFIM w u v) = dot3 (cross3 u v) (cross3 u v) - (dot3 w (cross3 u v))²`.
2. Necessary and sufficient invertibility criterion for ANY mixed qubit (`dot3 w w < 1`):
   `det(blochQFIM w u v) = 0 ↔ cross3 u v = 0` (linear dependence of `∂_x w` and `∂_y w`).
3. Under the constant-azimuth restriction `w = (r sin(2 h) cos θ₀, r sin(2 h) sin θ₀, r cos(2 h))`
   with `r = 1 - 2 λ ∈ (0, 1)`, the exact Bloch QFIM reduces to `qfim lam (exactLambdaWeight lam)
   (-(drx/2)) (-(dry/2)) dhx dhy` (with exact quantum weight `4 (1 - 2 λ)²`, repairing p. 2's
   corrupted `Λ(x, y, θ₀)`), and whenever `sin(2 h) ≠ 0`, `det(F) = 0` holds iff Eq. (18)
   `drx * dw3y - dry * dw3x = 0` holds.
4. Dissipative qubit (Sec. IV Eqs. (20)–(25)): for `x > 0` and `Real.exp (t * γ) > x`,
   `det(dissipativeQFIM t γ x) = 0`, `R * Rᵀ = 1`, and
   `R * dissipativeQFIM t γ x * Rᵀ = !![(1 + t² x²) / (e^{t γ} x - x²), 0; 0, 0]`. -/
theorem bloch_qfim_exact_and_dissipative_qubit :
    (∀ w u v : Fin 3 → ℝ, dot3 w w < 1 →
      (1 - dot3 w w) * (blochQFIM w u v).det =
        dot3 (cross3 u v) (cross3 u v) - (dot3 w (cross3 u v)) ^ 2) ∧
    (∀ w u v : Fin 3 → ℝ, dot3 w w < 1 →
      ((blochQFIM w u v).det = 0 ↔ cross3 u v = 0)) ∧
    (∀ r h θ₀ drx dry dhx dhy : ℝ, 0 < r → r < 1 →
      let w : Fin 3 → ℝ := ![r * Real.sin (2 * h) * Real.cos θ₀,
        r * Real.sin (2 * h) * Real.sin θ₀, r * Real.cos (2 * h)]
      let u : Fin 3 → ℝ := ![drx * Real.sin (2 * h) * Real.cos θ₀ +
          2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx,
        drx * Real.sin (2 * h) * Real.sin θ₀ +
          2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx,
        drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx]
      let v : Fin 3 → ℝ := ![dry * Real.sin (2 * h) * Real.cos θ₀ +
          2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy,
        dry * Real.sin (2 * h) * Real.sin θ₀ +
          2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy,
        dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy]
      let lam := (1 - r) / 2
      blochQFIM w u v = qfim lam (exactLambdaWeight lam) (-(drx / 2)) (-(dry / 2)) dhx dhy ∧
      (Real.sin (2 * h) ≠ 0 →
        ((blochQFIM w u v).det = 0 ↔ drx * v 2 - dry * u 2 = 0))) ∧
    (∀ t γ x : ℝ, 0 < x → x < Real.exp (t * γ) →
      (dissipativeQFIM t γ x).det = 0 ∧
      dissipativeRot t x * (dissipativeRot t x)ᵀ = 1 ∧
      dissipativeRot t x * dissipativeQFIM t γ x * (dissipativeRot t x)ᵀ =
        !![(1 + t ^ 2 * x ^ 2) / (Real.exp (t * γ) * x - x ^ 2), 0; 0, 0]) := by
  have hdet_id : ∀ w u v : Fin 3 → ℝ, dot3 w w < 1 →
      (1 - dot3 w w) * (blochQFIM w u v).det =
        dot3 (cross3 u v) (cross3 u v) - (dot3 w (cross3 u v)) ^ 2 := by
    intro w u v hw
    have h1mw : 1 - dot3 w w ≠ 0 := by linarith
    unfold blochQFIM
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hfactor : (1 - dot3 w w) *
        ((dot3 u u + (1 - dot3 w w)⁻¹ * dot3 w u * dot3 w u) *
            (dot3 v v + (1 - dot3 w w)⁻¹ * dot3 w v * dot3 w v) -
          (dot3 u v + (1 - dot3 w w)⁻¹ * dot3 w u * dot3 w v) *
            (dot3 u v + (1 - dot3 w w)⁻¹ * dot3 w v * dot3 w u)) =
        (1 - dot3 w w) * (dot3 u u * dot3 v v - dot3 u v * dot3 u v) +
        (dot3 u u * (dot3 w v) ^ 2 + dot3 v v * (dot3 w u) ^ 2 -
          2 * dot3 u v * dot3 w u * dot3 w v) := by
      field_simp [h1mw]
      ring
    rw [hfactor]
    unfold dot3 cross3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  refine ⟨hdet_id, ?_, ?_, ?_⟩
  · intro w u v hw
    have h1mw : 0 < 1 - dot3 w w := by linarith
    have hcs : (dot3 w (cross3 u v)) ^ 2 ≤ dot3 w w * dot3 (cross3 u v) (cross3 u v) := by
      set c := cross3 u v
      have hdiff : dot3 w w * dot3 c c - (dot3 w c) ^ 2 =
          (w 0 * c 1 - w 1 * c 0) ^ 2 + (w 0 * c 2 - w 2 * c 0) ^ 2 +
          (w 1 * c 2 - w 2 * c 1) ^ 2 := by
        unfold dot3; ring
      have hnn : 0 ≤ (w 0 * c 1 - w 1 * c 0) ^ 2 + (w 0 * c 2 - w 2 * c 0) ^ 2 +
          (w 1 * c 2 - w 2 * c 1) ^ 2 := by positivity
      linarith
    have hnn_c : 0 ≤ dot3 (cross3 u v) (cross3 u v) := by
      unfold dot3
      nlinarith [sq_nonneg (cross3 u v 0), sq_nonneg (cross3 u v 1), sq_nonneg (cross3 u v 2)]
    have hdet := hdet_id w u v hw
    constructor
    · intro h0
      rw [h0, mul_zero] at hdet
      have hc0 : dot3 (cross3 u v) (cross3 u v) = 0 := by nlinarith
      ext i
      unfold dot3 at hc0
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (cross3 u v 0),
        sq_nonneg (cross3 u v 1), sq_nonneg (cross3 u v 2)]
    · intro hc
      have hc0 : dot3 (cross3 u v) (cross3 u v) = 0 := by simp [hc, dot3]
      have hwc0 : dot3 w (cross3 u v) = 0 := by simp [hc, dot3]
      rw [hc0, hwc0] at hdet
      have : (1 - dot3 w w) * (blochQFIM w u v).det = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h1mw.ne'
  · intro r h θ₀ drx dry dhx dhy hr0 hr1
    dsimp only
    have hsc_t : (Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have hsc_h : (Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * h)
    set w : Fin 3 → ℝ := ![r * Real.sin (2 * h) * Real.cos θ₀,
      r * Real.sin (2 * h) * Real.sin θ₀, r * Real.cos (2 * h)]
    set u : Fin 3 → ℝ := ![drx * Real.sin (2 * h) * Real.cos θ₀ +
        2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx,
      drx * Real.sin (2 * h) * Real.sin θ₀ +
        2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx,
      drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx]
    set v : Fin 3 → ℝ := ![dry * Real.sin (2 * h) * Real.cos θ₀ +
        2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy,
      dry * Real.sin (2 * h) * Real.sin θ₀ +
        2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy,
      dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy]
    have hww : dot3 w w = r ^ 2 := by
      unfold dot3; dsimp [w]
      have h1 : (r * Real.sin (2 * h) * Real.cos θ₀) * (r * Real.sin (2 * h) * Real.cos θ₀) +
          (r * Real.sin (2 * h) * Real.sin θ₀) * (r * Real.sin (2 * h) * Real.sin θ₀) =
          r ^ 2 * (Real.sin (2 * h)) ^ 2 * ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) := by ring
      rw [h1, hsc_t, mul_one]
      have h2 : r ^ 2 * (Real.sin (2 * h)) ^ 2 + r * Real.cos (2 * h) * (r * Real.cos (2 * h)) =
          r ^ 2 * ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by ring
      rw [h2, hsc_h, mul_one]
    have hwu : dot3 w u = r * drx := by
      unfold dot3; dsimp [w, u]
      have hct : (Real.cos θ₀) ^ 2 = 1 - (Real.sin θ₀) ^ 2 := by linarith
      have hch : (Real.cos (2 * h)) ^ 2 = 1 - (Real.sin (2 * h)) ^ 2 := by linarith
      calc (r * Real.sin (2 * h) * Real.cos θ₀) *
            (drx * Real.sin (2 * h) * Real.cos θ₀ +
              2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx) +
          (r * Real.sin (2 * h) * Real.sin θ₀) *
            (drx * Real.sin (2 * h) * Real.sin θ₀ +
              2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx) +
          (r * Real.cos (2 * h)) * (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx)
          = (r * drx * (Real.sin (2 * h)) ^ 2 +
              2 * r ^ 2 * Real.sin (2 * h) * Real.cos (2 * h) * dhx) *
              ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) +
            r * drx * (Real.cos (2 * h)) ^ 2 -
            2 * r ^ 2 * Real.sin (2 * h) * Real.cos (2 * h) * dhx := by ring
        _ = r * drx * ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by
              rw [hsc_t, mul_one]; ring
        _ = r * drx := by rw [hsc_h, mul_one]
    have hwv : dot3 w v = r * dry := by
      unfold dot3; dsimp [w, v]
      calc (r * Real.sin (2 * h) * Real.cos θ₀) *
            (dry * Real.sin (2 * h) * Real.cos θ₀ +
              2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy) +
          (r * Real.sin (2 * h) * Real.sin θ₀) *
            (dry * Real.sin (2 * h) * Real.sin θ₀ +
              2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy) +
          (r * Real.cos (2 * h)) * (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy)
          = (r * dry * (Real.sin (2 * h)) ^ 2 +
              2 * r ^ 2 * Real.sin (2 * h) * Real.cos (2 * h) * dhy) *
              ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) +
            r * dry * (Real.cos (2 * h)) ^ 2 -
            2 * r ^ 2 * Real.sin (2 * h) * Real.cos (2 * h) * dhy := by ring
        _ = r * dry * ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by
              rw [hsc_t, mul_one]; ring
        _ = r * dry := by rw [hsc_h, mul_one]
    have huu : dot3 u u = drx ^ 2 + 4 * r ^ 2 * dhx ^ 2 := by
      unfold dot3; dsimp [u]
      calc (drx * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx) *
            (drx * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx) +
          (drx * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx) *
            (drx * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx) +
          (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx) *
            (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx)
          = (drx * Real.sin (2 * h) + 2 * r * Real.cos (2 * h) * dhx) ^ 2 *
              ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) +
            (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx) ^ 2 := by ring
        _ = (drx ^ 2 + 4 * r ^ 2 * dhx ^ 2) * ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by
              rw [hsc_t, mul_one]; ring
        _ = drx ^ 2 + 4 * r ^ 2 * dhx ^ 2 := by rw [hsc_h, mul_one]
    have hvv : dot3 v v = dry ^ 2 + 4 * r ^ 2 * dhy ^ 2 := by
      unfold dot3; dsimp [v]
      calc (dry * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy) *
            (dry * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy) +
          (dry * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy) *
            (dry * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy) +
          (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy) *
            (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy)
          = (dry * Real.sin (2 * h) + 2 * r * Real.cos (2 * h) * dhy) ^ 2 *
              ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) +
            (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy) ^ 2 := by ring
        _ = (dry ^ 2 + 4 * r ^ 2 * dhy ^ 2) * ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by
              rw [hsc_t, mul_one]; ring
        _ = dry ^ 2 + 4 * r ^ 2 * dhy ^ 2 := by rw [hsc_h, mul_one]
    have huv : dot3 u v = drx * dry + 4 * r ^ 2 * dhx * dhy := by
      unfold dot3; dsimp [u, v]
      calc (drx * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhx) *
            (dry * Real.sin (2 * h) * Real.cos θ₀ + 2 * r * Real.cos (2 * h) * Real.cos θ₀ * dhy) +
          (drx * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhx) *
            (dry * Real.sin (2 * h) * Real.sin θ₀ + 2 * r * Real.cos (2 * h) * Real.sin θ₀ * dhy) +
          (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx) *
            (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy)
          = (drx * Real.sin (2 * h) + 2 * r * Real.cos (2 * h) * dhx) *
              (dry * Real.sin (2 * h) + 2 * r * Real.cos (2 * h) * dhy) *
              ((Real.cos θ₀) ^ 2 + (Real.sin θ₀) ^ 2) +
            (drx * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhx) *
              (dry * Real.cos (2 * h) - 2 * r * Real.sin (2 * h) * dhy) := by ring
        _ = (drx * dry + 4 * r ^ 2 * dhx * dhy) *
              ((Real.cos (2 * h)) ^ 2 + (Real.sin (2 * h)) ^ 2) := by
              rw [hsc_t, mul_one]; ring
        _ = drx * dry + 4 * r ^ 2 * dhx * dhy := by rw [hsc_h, mul_one]
    have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hmat : blochQFIM w u v =
        qfim ((1 - r) / 2) (exactLambdaWeight ((1 - r) / 2)) (-(drx / 2)) (-(dry / 2)) dhx dhy := by
      unfold blochQFIM qfim gradientSum exactLambdaWeight
      rw [hww, hwu, hwv, huu, hvv, huv]
      have hlam_den : (1 - r) / 2 - ((1 - r) / 2) ^ 2 = (1 - r ^ 2) / 4 := by ring
      rw [hlam_den]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [h1mr2] <;> ring
    refine ⟨hmat, ?_⟩
    intro hsin
    rw [hmat, det_qfim]
    have hlam0 : 0 < (1 - r) / 2 := by linarith
    have hlam1 : (1 - r) / 2 < 1 := by linarith
    have hwt : 0 < exactLambdaWeight ((1 - r) / 2) / ((1 - r) / 2 - ((1 - r) / 2) ^ 2) := by
      unfold exactLambdaWeight
      have h1 : (1 - 2 * ((1 - r) / 2)) ^ 2 = r ^ 2 := by ring
      have h2 : (1 - r) / 2 - ((1 - r) / 2) ^ 2 = (1 - r ^ 2) / 4 := by ring
      rw [h1, h2]
      have hpos : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    have hrel : drx * v 2 - dry * u 2 = 4 * r * Real.sin (2 * h) *
        ((-(drx / 2)) * dhy - (-(dry / 2)) * dhx) := by
      dsimp [u, v]; ring
    rw [hrel]
    have hfac_ne : 4 * r * Real.sin (2 * h) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hr0.ne') hsin
    constructor
    · intro h0
      have hsq0 : (-(drx / 2) * dhy - -(dry / 2) * dhx) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hwt.ne'
      have hlin0 : -(drx / 2) * dhy - -(dry / 2) * dhx = 0 := sq_eq_zero_iff.mp hsq0
      rw [hlin0, mul_zero]
    · intro h0
      have hlin0 : -(drx / 2) * dhy - -(dry / 2) * dhx = 0 :=
        (mul_eq_zero.mp h0).resolve_left hfac_ne
      rw [hlin0]; simp
  · intro t γ x hx hexp
    have hdiff : Real.exp (t * γ) - x ≠ 0 := by linarith
    have hdiff' : x - Real.exp (t * γ) ≠ 0 := by linarith
    have hdenx : x * Real.exp (t * γ) - x ^ 2 ≠ 0 := by nlinarith
    have hnorm_pos : 0 < 1 + (t * x) ^ 2 := by positivity
    have hsq : (Real.sqrt (1 + (t * x) ^ 2)) ^ 2 = 1 + (t * x) ^ 2 :=
      Real.sq_sqrt hnorm_pos.le
    have hrt_ne : Real.sqrt (1 + (t * x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
    refine ⟨?_, ?_, ?_⟩
    · unfold dissipativeQFIM
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hdiff, hdiff', hdenx]
      ring
    · unfold dissipativeRot
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← mul_inv, ← sq, hsq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
        field_simp [hnorm_pos.ne'] <;> ring
    · unfold dissipativeRot dissipativeQFIM
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← mul_inv, ← sq, hsq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, smul_eq_mul] <;>
        field_simp [hnorm_pos.ne', hdiff, hdiff', hdenx, hx.ne'] <;> ring

/-! ## Visually Verified Errata Counterexamples (`e001`–`e002`) -/

/-- **Erratum e001 (PDF p. 2, prose below Eq. (16))**:
For the constant-azimuth eigenvector family Eq. (13) with `θ(x, y) ≡ θ₀`, the exact Eq. (9)
quantum Fisher weight is `4 (1 - 2 λ)²` (independent of `h` and `θ₀`). The paper instead
prints `Λ(x, y, θ₀) = (3 + cos(2 θ₀) + 2 cos(4 h) sin²(θ₀)) (1 - 2 λ)²` and claims `Λ ≠ 0`
in general. At `λ = 1/4, θ₀ = π/2, h = π/4`, the printed weight vanishes (`0`) whereas the
exact quantum weight equals `1 ≠ 0`. -/
theorem erratum_e001_eq16_bogus_lambda_weight :
    printedLambdaWeight (1 / 4) (Real.pi / 4) (Real.pi / 2) = 0 ∧
    exactLambdaWeight (1 / 4) = 1 ∧
    printedLambdaWeight (1 / 4) (Real.pi / 4) (Real.pi / 2) ≠ exactLambdaWeight (1 / 4) := by
  have h1 : printedLambdaWeight (1 / 4) (Real.pi / 4) (Real.pi / 2) = 0 := by
    unfold printedLambdaWeight
    rw [show 2 * (Real.pi / 2) = Real.pi by ring,
      show 4 * (Real.pi / 4) = Real.pi by ring,
      Real.cos_pi, Real.sin_pi_div_two]
    norm_num
  have h2 : exactLambdaWeight (1 / 4) = 1 := by
    unfold exactLambdaWeight; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Erratum e002 (PDF p. 2 Eq. (18) main theorem & p. 3 Eqs. (24)–(25) Jacobian)**:
1. The paper's main result Eq. (18) asserts that `∂_x |W| ∂_y w₃ - ∂_y |W| ∂_x w₃ = 0`
   implies `Det(F) = 0` for an arbitrary mixed qubit Bloch vector `W(x, y) = (w₁, w₂, w₃)`.
   Refuted on the equatorial family `W(x, y) = (x cos y, x sin y, 0)` (`0 < x < 1`):
   `w₃ ≡ 0` makes Eq. (18) hold identically (`0 = 0`), yet the exact QFIM is
   `diag((1 - x²)⁻¹, x²)` with `det(F) = x² / (1 - x²) > 0` (strictly invertible!).
2. On p. 3 Eqs. (24)–(25), `[λ₁, λ₂]ᵀ = R(x) [γ, x]ᵀ` applies an `x`-dependent orthogonal
   matrix `R(x)` globally to `[γ, x]ᵀ`, yielding `λ₁(γ, x) = x (1 - t γ) / √(1 + t² x²)`.
   At `t = 1, γ = 0, x = 1`, the actual partial derivative `∂λ₁/∂x` equals `1 / (2 √2)`,
   disagreeing with `R₁₂ = 1 / √2` (so `R` acts on tangent differentials, not global
   coordinates). -/
theorem erratum_e002_eq18_main_criterion_counterexample_and_eq25_jacobian :
    (∀ x y : ℝ, 0 < x → x < 1 →
      let w : Fin 3 → ℝ := ![x * Real.cos y, x * Real.sin y, 0]
      let u : Fin 3 → ℝ := ![Real.cos y, Real.sin y, 0]
      let v : Fin 3 → ℝ := ![-(x * Real.sin y), x * Real.cos y, 0]
      (1 : ℝ) * v 2 - 0 * u 2 = 0 ∧
      blochQFIM w u v = !![(1 - x ^ 2)⁻¹, 0; 0, x ^ 2] ∧
      0 < (blochQFIM w u v).det) ∧
    (HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x ^ 2)) (1 / (2 * Real.sqrt 2)) 1 ∧
      1 / (2 * Real.sqrt 2) ≠ (Real.sqrt (1 + (1 * 1 : ℝ) ^ 2))⁻¹) := by
  constructor
  · intro x y hx0 hx1
    dsimp only
    have hsc : (Real.cos y) ^ 2 + (Real.sin y) ^ 2 = 1 := Real.cos_sq_add_sin_sq y
    have h1mx : 1 - x ^ 2 ≠ 0 := by nlinarith
    have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith
    have hmat : blochQFIM ![x * Real.cos y, x * Real.sin y, 0] ![Real.cos y, Real.sin y, 0]
        ![-(x * Real.sin y), x * Real.cos y, 0] = !![(1 - x ^ 2)⁻¹, 0; 0, x ^ 2] := by
      unfold blochQFIM dot3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hww : x * Real.cos y * (x * Real.cos y) + x * Real.sin y * (x * Real.sin y) + 0 * 0 =
          x ^ 2 := by
        have : x * Real.cos y * (x * Real.cos y) + x * Real.sin y * (x * Real.sin y) =
            x ^ 2 * ((Real.cos y) ^ 2 + (Real.sin y) ^ 2) := by ring
        rw [zero_mul, add_zero, this, hsc, mul_one]
      have hwu : x * Real.cos y * Real.cos y + x * Real.sin y * Real.sin y + 0 * 0 = x := by
        have : x * Real.cos y * Real.cos y + x * Real.sin y * Real.sin y =
            x * ((Real.cos y) ^ 2 + (Real.sin y) ^ 2) := by ring
        rw [zero_mul, add_zero, this, hsc, mul_one]
      have hwv : x * Real.cos y * -(x * Real.sin y) + x * Real.sin y * (x * Real.cos y) + 0 * 0 =
          0 := by ring
      have huu : Real.cos y * Real.cos y + Real.sin y * Real.sin y + 0 * 0 = 1 := by
        have : Real.cos y * Real.cos y + Real.sin y * Real.sin y =
            (Real.cos y) ^ 2 + (Real.sin y) ^ 2 := by ring
        rw [zero_mul, add_zero, this, hsc]
      have hvv : -(x * Real.sin y) * -(x * Real.sin y) + x * Real.cos y * (x * Real.cos y) +
          0 * 0 = x ^ 2 := by
        have : -(x * Real.sin y) * -(x * Real.sin y) + x * Real.cos y * (x * Real.cos y) =
            x ^ 2 * ((Real.cos y) ^ 2 + (Real.sin y) ^ 2) := by ring
        rw [zero_mul, add_zero, this, hsc, mul_one]
      have huv : Real.cos y * -(x * Real.sin y) + Real.sin y * (x * Real.cos y) + 0 * 0 = 0 := by
        ring
      rw [hww, hwu, hwv, huu, hvv, huv]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      field_simp [h1mx]; ring
    refine ⟨by simp, hmat, ?_⟩
    rw [hmat, Matrix.det_fin_two]
    simp
    positivity
  · constructor
    · have hinner : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 2 1 := by
        simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_add (1 : ℝ))
      have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
          (2 / (2 * Real.sqrt (1 + (1 : ℝ) ^ 2))) 1 :=
        hinner.sqrt (by norm_num)
      have hq := (hasDerivAt_id (1 : ℝ)).div hsqrt (by positivity)
      refine hq.congr_deriv ?_
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      change (1 * Real.sqrt (1 + (1 : ℝ) ^ 2) - 1 * (2 / (2 * Real.sqrt (1 + (1 : ℝ) ^ 2)))) /
          Real.sqrt (1 + (1 : ℝ) ^ 2) ^ 2 = 1 / (2 * Real.sqrt 2)
      rw [show (1 + (1 : ℝ) ^ 2) = 2 by norm_num, hsq2]
      field_simp [hrt2]
      nlinarith [hsq2]
    · have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have htwo : (1 + (1 * 1 : ℝ) ^ 2) = 2 := by norm_num
      rw [htwo]
      intro h
      have hmul := congr_arg (fun z => z * (2 * Real.sqrt 2)) h
      field_simp [hrt2] at hmul
      norm_num at hmul

end QatlibQuantumMeasurement.Papers.YueGeZheng16
