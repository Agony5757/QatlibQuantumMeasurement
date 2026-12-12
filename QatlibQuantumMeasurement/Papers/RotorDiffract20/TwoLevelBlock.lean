module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite rotational block in ultrafast diffraction

The J = 0, 1 and m = 0 specialization of Eq. (4) and the per-block
separation described in Supplementary Information 2 of arXiv:2012.11899v1.
The detector is supplied the block-resolved rotational probability. The
diffraction inversion and separation of different m blocks are independent.
-/

namespace QatlibQuantumMeasurement.Papers.RotorDiffract20

open Matrix

/-- The normalized associated Legendre mode at J = 0 and m = 0. -/
public noncomputable def modeZero : ℝ := (Real.sqrt 2)⁻¹

/-- The normalized associated Legendre mode at J = 1 and m = 0. -/
public noncomputable def modeOne (x : ℝ) : ℝ := Real.sqrt 3 * modeZero * x

/-- The actual two-level polynomial and phase signal from Eq. (4).
The phase multiplies the J = 1 to J = 0 term. -/
public noncomputable def blockSignal (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (x : ℝ) (phase : ℂ) : ℂ :=
  (modeZero : ℂ)^2 * ρ 0 0 + (modeOne x : ℂ)^2 * ρ 1 1 +
    (modeZero : ℂ) * (modeOne x : ℂ) * (star phase * ρ 0 1 + phase * ρ 1 0)

private theorem modeZero_sq : modeZero ^ 2 = (1 : ℝ) / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold modeZero
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem rootThree_sq : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem rootThree_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)))

/-- Exact coefficient form of the source's normalized J = 0, 1 block. -/
public theorem blockSignal_coefficients (ρ : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) (z : ℂ) :
    blockSignal ρ x z =
      ρ 0 0 / 2 + 3 * (x : ℂ)^2 * ρ 1 1 / 2 +
        ((Real.sqrt 3 : ℝ) : ℂ) * x * (star z * ρ 0 1 + z * ρ 1 0) / 2 := by
  have h0 : (modeZero : ℂ)^2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, modeZero_sq, Complex.ofReal_div]
    norm_num
  simp only [blockSignal, modeOne, Complex.ofReal_mul]
  calc
    _ = (modeZero : ℂ)^2 *
          (ρ 0 0 + ((Real.sqrt 3 : ℝ) : ℂ)^2 * (x : ℂ)^2 * ρ 1 1 +
            ((Real.sqrt 3 : ℝ) : ℂ) * x * (star z * ρ 0 1 + z * ρ 1 0)) := by ring
    _ = _ := by rw [h0, rootThree_sq]; ring

/-- At the equator the odd angular mode vanishes, isolating the J = 0 weight. -/
public theorem recover_j0 (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * blockSignal ρ 0 1 = ρ 0 0 := by
  simp [blockSignal_coefficients]
  ring

/-- Averaging opposite phases at x = 1 isolates the weighted diagonal.
The equatorial value subtracts the J = 0 population. -/
public theorem recover_j1 (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockSignal ρ 1 1 + blockSignal ρ 1 (-1) - 2 * blockSignal ρ 0 1) / 3 = ρ 1 1 := by
  simp [blockSignal_coefficients]
  ring

/-- The four quarter-cycle phases recover both distinct coherence entries. -/
public theorem recover_coherences (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let a := blockSignal ρ 1 1 - blockSignal ρ 1 (-1)
    let b := blockSignal ρ 1 Complex.I - blockSignal ρ 1 (-Complex.I)
    let w : ℂ := 2 * ((Real.sqrt 3 : ℝ) : ℂ)
    (a + Complex.I * b) / w = ρ 0 1 ∧ (a - Complex.I * b) / w = ρ 1 0 := by
  dsimp
  simp [blockSignal_coefficients, Complex.star_def]
  constructor
  · apply (div_eq_iff (mul_ne_zero (by norm_num) rootThree_ne)).2
    ring_nf
    rw [Complex.I_sq]
    ring
  · apply (div_eq_iff (mul_ne_zero (by norm_num) rootThree_ne)).2
    ring_nf
    rw [Complex.I_sq]
    ring

end QatlibQuantumMeasurement.Papers.RotorDiffract20
