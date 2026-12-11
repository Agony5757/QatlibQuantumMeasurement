module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.PauliDesign
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama12

open Matrix QatlibQuantumMeasurement.Papers.Sugiyama13
open QatlibQuantumMeasurement.Papers.SelfCalTomog12

/-- The Hermitian effect with coefficients `v` and `w` in Eq. (2) of
arXiv:1205.2976v2, written using the existing trace-one Bloch map. -/
noncomputable def affineEffect (v : ℝ) (w : QubitBloch) : Matrix (Fin 2) (Fin 2) ℂ :=
  v • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 : ℝ) • (qubitMatrix w - qubitMatrix 0)

/-- Eqs. (3)–(4) identify the trace pairing with the affine Bloch-coordinate
response. The identity applies in particular when the matrix is a POVM effect. -/
theorem affineEffect_born (s w : QubitBloch) (v : ℝ) :
    (qubitMatrix s * affineEffect v w).trace.re = v + ∑ j : Fin 3, s j * w j := by
  simp [qubitMatrix, affineEffect, bloch, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, Matrix.vecMul_apply, dotProduct, Matrix.one_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im]
  ring

end QatlibQuantumMeasurement.Papers.Sugiyama12
