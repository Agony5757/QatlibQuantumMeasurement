module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.PauliDesign
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open Matrix QatlibQuantumMeasurement.Papers.SelfCalTomog12
open scoped ComplexOrder MatrixOrder

/-- Squaring the magnitude of a difference of qubit Bloch matrices
gives the scalar identity with the squared coordinate distance over four. -/
theorem bloch_difference_gram (s t : QubitBloch) :
    (qubitMatrix s - qubitMatrix t)ᴴ * (qubitMatrix s - qubitMatrix t) =
      (‖s - t‖ ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let x : ℝ := (s 0 - t 0) / 2
  let y : ℝ := (s 1 - t 1) / 2
  let z : ℝ := (s 2 - t 2) / 2
  have hdiff : qubitMatrix s - qubitMatrix t =
      !![(z : ℂ), (x : ℂ) - Complex.I * (y : ℂ);
        (x : ℂ) + Complex.I * (y : ℂ), -(z : ℂ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qubitMatrix, bloch, x, y, z, Complex.ofReal_div, Complex.ofReal_sub] <;> ring
  have hcoef : ‖s - t‖ ^ 2 / 4 = x ^ 2 + y ^ 2 + z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change ((s 0 - t 0) ^ 2 + (s 1 - t 1) ^ 2 + (s 2 - t 2) ^ 2) / 4 = _
    unfold x y z
    ring
  rw [hdiff, hcoef]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.real_smul]
  all_goals try simp [← Complex.ofReal_pow]
  all_goals ring

/-- The normalized Hilbert–Schmidt distance of Eq. (5) is half the
unsquared Euclidean Bloch distance for a qubit. -/
theorem qubit_hs_eq_bloch (s t : QubitBloch) :
    Real.sqrt (((qubitMatrix s - qubitMatrix t)ᴴ *
      (qubitMatrix s - qubitMatrix t)).trace.re) / Real.sqrt 2 = ‖s - t‖ / 2 := by
  have htrace : (((qubitMatrix s - qubitMatrix t)ᴴ *
      (qubitMatrix s - qubitMatrix t)).trace.re) = ‖s - t‖ ^ 2 / 2 := by
    rw [bloch_difference_gram, Matrix.trace_smul, Matrix.trace_one]
    norm_num [Complex.real_smul, ← Complex.ofReal_pow]
    ring
  rw [htrace, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    div_div, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The qubit case of (A19) is an equality: the trace distance is half
the Euclidean Bloch distance as well. -/
theorem qubit_trace_eq_bloch (s t : QubitBloch) :
    (qubitMatrix s - qubitMatrix t).traceNorm / 2 = ‖s - t‖ / 2 := by
  let D := qubitMatrix s - qubitMatrix t
  let r := ‖s - t‖ / 2
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (by norm_num)
  have hmul : (r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Dᴴ * D := by
    rw [smul_mul_smul_comm, mul_one, show Dᴴ * D = (‖s - t‖ ^ 2 / 4) • 1 from
      bloch_difference_gram s t]
    congr 1
    unfold r
    ring
  have hrmat : 0 ≤ r • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (Matrix.PosSemidef.one.smul hr).nonneg
  have hroot : CFC.sqrt (Dᴴ * D) = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    CFC.sqrt_unique hmul hrmat
  change D.traceNorm / 2 = _
  rw [Matrix.traceNorm, hroot, Matrix.trace_smul, Matrix.trace_one]
  norm_num [r, Complex.real_smul]

end QatlibQuantumMeasurement.Papers.Sugiyama13
