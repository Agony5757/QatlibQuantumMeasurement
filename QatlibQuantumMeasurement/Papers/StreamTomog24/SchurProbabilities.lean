module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.TracePowerBounds

/-! The equality between sequential and joint outcome weights within a
Schur block, as used in Lemma 13 of arXiv:2410.16220v2. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

open QatlibQuantumMeasurement.Papers.MpoTomog24
open scoped Kronecker ComplexOrder

/-- In a Schur block, the conditional Born probability multiplied by the
block weight agrees with the corresponding joint effect. A zero-weight
block makes no contribution. -/
theorem schur_block_born_probability {I H : Type*} [Fintype I] [Fintype H]
    [DecidableEq I] (q N : Matrix H H ℂ) (hq : q.PosSemidef) :
    born ((1 : Matrix I I ℂ) ⊗ₖ N) ((1 : Matrix I I ℂ) ⊗ₖ q) =
      ((Fintype.card I : ℝ) * q.trace.re) *
        (if q.trace.re = 0 then 0 else born N (q.trace.re⁻¹ • q)) := by
  by_cases hz : q.trace.re = 0
  · have hqz : q = 0 := by
      apply hq.trace_eq_zero_iff.mp
      exact Complex.ext hz ((Complex.nonneg_iff.mp hq.trace_nonneg).2.symm)
    simp [hqz, born]
  · rw [ite_eq_right hz]
    simp only [born, ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_kronecker, Matrix.trace_one,
      ← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    field_simp

end QatlibQuantumMeasurement.Papers.StreamTomog24
