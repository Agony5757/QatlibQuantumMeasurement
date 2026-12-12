module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import QatlibQuantumMeasurement.Papers.QuartitNmr14.IdealReadout

/-! # Table I conditioning of Method 3, observation approach I, arXiv:1410.2440v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.QuartitNmr14

open scoped Matrix Polynomial
open Polynomial

private theorem traceDirection_inner : traceDirection ⬝ᵥ traceDirection = 4 := by
  simp [dotProduct, Fintype.sum_sum_type, traceDirection, rationalTraceDirection]

private theorem charpoly_scalar_add_trace (x y : ℝ) :
    ((x : ℝ) • (1 : Matrix Coordinate Coordinate ℝ) +
      Matrix.vecMulVec (y • traceDirection) traceDirection).charpoly =
      (X - C (x + 4 * y)) * (X - C x) ^ 15 := by
  let P := Matrix.vecMulVec (y • traceDirection) traceDirection
  have hshift : x • (1 : Matrix Coordinate Coordinate ℝ) + P = P - Matrix.scalar Coordinate (-x) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar, Matrix.smul_apply]
      ring
    · simp [Matrix.scalar, Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hcard : Fintype.card Coordinate = 16 := by decide
  change (x • (1 : Matrix Coordinate Coordinate ℝ) + P).charpoly = _
  rw [hshift, Matrix.charpoly_sub_scalar]
  rw [show P = Matrix.vecMulVec (y • traceDirection) traceDirection from rfl,
    Matrix.charpoly_vecMulVec, smul_dotProduct, traceDirection_inner, smul_eq_mul, hcard]
  norm_num only [show 16 - 1 = (15 : ℕ) by decide, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, map_neg]
  simp only [← sub_eq_add_neg]
  rw [show (X - C x) ^ 16 = (X - C x) * (X - C x) ^ 15 from pow_succ' _ 15,
    ← sub_mul, sub_sub, ← map_add, mul_comm y 4]

/-- The exact spectrum in Table I, including the fifteenfold eigenvalue two. -/
theorem normal_charpoly : normal.charpoly = (X - C (6 : ℝ)) * (X - C (2 : ℝ)) ^ 15 := by
  rw [normal_eq]
  simpa only [one_smul, mul_one, show (2 : ℝ) + 4 = 6 by norm_num] using
    charpoly_scalar_add_trace 2 1

private theorem normal_squared : normalᵀ * normal =
    (4 : ℝ) • (1 : Matrix Coordinate Coordinate ℝ) +
      Matrix.vecMulVec ((8 : ℝ) • traceDirection) traceDirection := by
  let P := Matrix.vecMulVec traceDirection traceDirection
  have hPT : Pᵀ = P := by
    ext i j
    simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hPP : P * P = (4 : ℝ) • P := by
    change Matrix.vecMulVec traceDirection traceDirection *
      Matrix.vecMulVec traceDirection traceDirection = (4 : ℝ) • P
    rw [Matrix.vecMulVec_mul_vecMulVec, traceDirection_inner, Matrix.vecMulVec_smul, ← show
      P = Matrix.vecMulVec traceDirection traceDirection from rfl]
  rw [normal_eq]
  change ((2 : ℝ) • (1 : Matrix Coordinate Coordinate ℝ) + P)ᵀ *
    ((2 : ℝ) • (1 : Matrix Coordinate Coordinate ℝ) + P) = _
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hPT, add_mul, mul_add, mul_add,
    Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul, Matrix.mul_smul, mul_one, hPP, Matrix.smul_vecMulVec]
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The squared singular values are the spectrum of `C′ᵀ C′`. -/
theorem normal_squared_spectrum : spectrum ℝ (normalᵀ * normal) = {4, 36} := by
  ext t
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, normal_squared, charpoly_scalar_add_trace]
  norm_num [Polynomial.IsRoot, sub_eq_zero, or_comm]

/-- Eq. (39) applied to the actual normal matrix, using its squared singular spectrum. -/
noncomputable def conditionNumber : ℝ :=
  Real.sqrt (sSup (spectrum ℝ (normalᵀ * normal))) /
    Real.sqrt (sInf (spectrum ℝ (normalᵀ * normal)))

/-- Table I for Method 3 and observation approach I, without the extra identity rotation. -/
theorem conditionNumber_eq_three : conditionNumber = 3 := by
  have h₆ : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [conditionNumber, normal_squared_spectrum, csSup_pair, csInf_pair]
  norm_num [h₆, h₂]

end QatlibQuantumMeasurement.Papers.QuartitNmr14
