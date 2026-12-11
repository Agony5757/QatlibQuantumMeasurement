module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.BlumeKohout10

open Matrix
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The likelihood with the determinant hedge of arXiv:1001.2029v1.
The determinant of a positive semidefinite complex matrix is real. -/
noncomputable def hedgedLikelihood (β : ℝ) (likelihood : Matrix I I ℂ → ℝ)
    (ρ : Matrix I I ℂ) : ℝ :=
  (ρ.det.re) ^ β * likelihood ρ

/-- A positive determinant hedge excludes a singular maximizing state as
soon as a positive definite feasible competitor has positive likelihood. -/
theorem hedged_maximizer_posDef {β : ℝ} (hβ : 0 < β)
    (likelihood : Matrix I I ℂ → ℝ) {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hL : 0 < likelihood σ)
    (hmax : hedgedLikelihood β likelihood σ ≤ hedgedLikelihood β likelihood ρ) :
    ρ.PosDef := by
  apply hρ.posDef_iff_det_ne_zero.mpr
  intro hz
  have hscore : 0 < hedgedLikelihood β likelihood σ :=
    mul_pos (Real.rpow_pos_of_pos (Complex.pos_iff.mp hσ.det_pos).1 β) hL
  have hzero : hedgedLikelihood β likelihood ρ = 0 := by
    rw [hedgedLikelihood, hz, Complex.zero_re, Real.zero_rpow hβ.ne', zero_mul]
  have hbad := hscore.trans_le hmax
  rw [hzero] at hbad
  exact (lt_irrefl 0) hbad

end QatlibQuantumMeasurement.Papers.BlumeKohout10
