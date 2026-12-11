module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Saini25

variable {n : Type*} [Fintype n]

/-- Symmetrized SLD tangent direction, Eq. (12):
`D_X(ρ) = (1/2) • (X * ρ + ρ * X)`.
Here `*` is matrix multiplication; `X` is the paper's `L` (the SLD). -/
noncomputable def tangentMap (X ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (X * ρ + ρ * X)

/-- The finite Hermitian tangent identity of the audit:
`tr(D_X(ρ)) = tr(ρ * X)`.  Both sides are complex traces, i.e. elements
of `ℂ`, not `ℝ`; the paper's `Re Tr(ρ A B)` inner product is recovered by
taking `Complex.re` below. -/
theorem trace_tangentMap (X ρ : Matrix n n ℂ) :
    (tangentMap X ρ).trace = (ρ * X).trace := by
  rw [tangentMap, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm X ρ]
  ring

/-- `X * ρ + ρ * X` is Hermitian whenever `X` and `ρ` are: the two
non-Hermitian cross terms are adjoints of each other. -/
theorem tangentSum_isHermitian {X ρ : Matrix n n ℂ}
    (hX : X.IsHermitian) (hρ : ρ.IsHermitian) :
    (X * ρ + ρ * X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hX.eq, hρ.eq]
  exact add_comm _ _

/-- Hermiticity of the tangent: the `1/2` is a real scalar, so it preserves
self-adjointness. -/
theorem tangentMap_isHermitian {X ρ : Matrix n n ℂ}
    (hX : X.IsHermitian) (hρ : ρ.IsHermitian) :
    (tangentMap X ρ).IsHermitian := by
  have hsum := tangentSum_isHermitian hX hρ
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [tangentMap, hhalf]
  exact hsum.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _))

/-- For Hermitian state and direction matrices the state-direction trace is
real, so the SLD mean is exactly its real trace. -/
theorem trace_product_im_zero {X ρ : Matrix n n ℂ}
    (hX : X.IsHermitian) (hρ : ρ.IsHermitian) : (ρ * X).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (ρ * X).trace = (ρ * X).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hρ.eq,
    Matrix.trace_mul_comm]

/-- A real affine path through a trace-one Hermitian matrix in a centered
Hermitian SLD direction preserves trace exactly. -/
theorem trace_affine_path (X ρ : Matrix n n ℂ) (hX : X.IsHermitian) (hρ : ρ.IsHermitian)
    (htr : ρ.trace = 1) (hmean : (ρ * X).trace.re = 0) (θ : ℝ) :
    (ρ + (θ : ℂ) • tangentMap X ρ).trace = 1 := by
  have hzero : (ρ * X).trace = 0 := Complex.ext hmean (trace_product_im_zero hX hρ)
  rw [Matrix.trace_add, Matrix.trace_smul, trace_tangentMap, hzero, htr]
  simp

end QatlibQuantumMeasurement.Papers.Saini25
