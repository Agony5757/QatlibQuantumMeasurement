module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Yu21

open scoped Matrix

variable {n : Type*} [Fintype n]

/-- For an equal-purity pair the modified Bures distance in Eq. (3) is
four times the Hilbert–Schmidt distance squared. -/
theorem superfidelity_equal_purity
    (A B : Matrix n n ℂ) (p : ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpA : (A * A).trace.re = p) (hpB : (B * B).trace.re = p) (hp : p ≤ 1) :
    8 * (1 - ((Aᴴ * B).trace.re + Real.sqrt ((1 - p) * (1 - p)))) =
      4 * (((A - B)ᴴ * (A - B)).trace.re) := by
  have hsub := hA.sub hB
  rw [hA.eq, hsub.eq]
  have hroot : Real.sqrt ((1 - p) * (1 - p)) = 1 - p := by
    rw [← pow_two, Real.sqrt_sq (sub_nonneg.mpr hp)]
  rw [hroot]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.trace_mul_comm B A, hpA, hpB]
  ring

end QatlibQuantumMeasurement.Papers.Yu21
