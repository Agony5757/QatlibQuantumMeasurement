module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.CriticalMERA14

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The ascending map of Eq. (11). The rectangular K is P U,
the product of the kept-subspace projection and forward unitary. -/
def ascend (K : Matrix m n ℂ) (O : Matrix n n ℂ) : Matrix m m ℂ := K * O * Kᴴ

/-- A physical state whose forward image is supported entirely on the
kept subspace, written as the pullback of the renormalized state. -/
def stateOnSupport (K : Matrix m n ℂ) (ρ : Matrix m m ℂ) : Matrix n n ℂ := Kᴴ * ρ * K

/-- Cyclicity gives the ascending expectation-value rule of Eqs. (9)–(12)
for an actually supported state. -/
theorem ascending_expectation (K : Matrix m n ℂ) (ρ : Matrix m m ℂ) (O : Matrix n n ℂ) :
    (stateOnSupport K ρ * O).trace = (ρ * ascend K O).trace := by
  unfold stateOnSupport ascend
  calc
    _ = (Kᴴ * (ρ * K * O)).trace := by simp only [Matrix.mul_assoc]
    _ = ((ρ * K * O) * Kᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- On an ascending eigen-observable with coefficient 1/a, Eq. (17)
multiplies the original expectation by a, which is √λ in the source. -/
theorem ascending_eigen_expectation (K : Matrix m n ℂ) (ρ : Matrix m m ℂ)
    (O : Matrix n n ℂ) (O' : Matrix m m ℂ) (a : ℝ) (ha : a ≠ 0)
    (hEigen : ascend K O = ((a : ℂ)⁻¹) • O') :
    (ρ * O').trace.re = a * (stateOnSupport K ρ * O).trace.re := by
  rw [ascending_expectation, hEigen, Matrix.mul_smul, Matrix.trace_smul]
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hMul (z : ℂ) : z = (a : ℂ) * ((a : ℂ)⁻¹ * z) := by
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  change (ρ * O').trace.re = a * (((a : ℂ)⁻¹) * (ρ * O').trace).re
  convert congrArg Complex.re (hMul (ρ * O').trace) using 1
  simp [Complex.mul_re]

/-- Statistical error in the source's inverse-square-root model. -/
noncomputable def shotError (scale shots : ℝ) : ℝ := scale / Real.sqrt shots

/-- The exact increase prescribed by Eq. (22) restores precision for
a positive gain a and positive original sample size under that error law. -/
theorem shot_multiplier (scale a shots : ℝ) (ha : 0 < a) (hshots : 0 < shots) :
    a * shotError scale (a ^ 2 * shots) = shotError scale shots := by
  rw [shotError, shotError, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 hshots)]

end QatlibQuantumMeasurement.Papers.CriticalMERA14
