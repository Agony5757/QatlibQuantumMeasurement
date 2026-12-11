module

import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
public import QatlibQuantumMeasurement.Papers.FerrieMLE18.MatrixFidelity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open Matrix QatlibQuantumMeasurement.Papers.SelfCalTomog12
open QatlibQuantumMeasurement.Papers.FerrieMLE18 (as_bloch bloch_psd_iff bloch_square bloch_trace)
open scoped ComplexOrder MatrixOrder

/-- The three Bloch coordinates of a qubit. -/
abbrev QubitBloch := EuclideanSpace ℝ (Fin 3)

/-- The ordered Bloch parametrization of a trace-one qubit operator. -/
noncomputable def qubitMatrix (s : QubitBloch) : Matrix (Fin 2) (Fin 2) ℂ :=
  bloch (s 0) (s 1) (s 2)

/-- Sign of the Pauli measurement result, with `true` the positive result. -/
def pauliSign (b : Bool) : ℝ := if b then 1 else -1

/-- The rank-one effect for one outcome of the Pauli X, Y or Z setting. -/
noncomputable def pauliEffect (j : Fin 3) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  bloch (if j = 0 then pauliSign b else 0) (if j = 1 then pauliSign b else 0)
    (if j = 2 then pauliSign b else 0)

/-- The closed unit Bloch ball consists exactly of physical qubit states. -/
theorem qubitMatrix_psd_iff (s : QubitBloch) : (qubitMatrix s).PosSemidef ↔ ‖s‖ ≤ 1 := by
  rw [qubitMatrix, bloch_psd_iff]
  have h := EuclideanSpace.real_norm_sq_eq s
  rw [Fin.sum_univ_three] at h
  rw [← h]
  simp

/-- Every trace-one positive semidefinite qubit state is represented in the
closed Bloch ball. -/
theorem exists_qubitBloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) : ∃ s : QubitBloch, ‖s‖ ≤ 1 ∧ qubitMatrix s = ρ := by
  let s : QubitBloch := WithLp.toLp 2
    ![2 * (ρ 0 1).re, -2 * (ρ 0 1).im, (ρ 0 0).re - (ρ 1 1).re]
  have he : qubitMatrix s = ρ := (as_bloch ρ hp.1 ht).symm
  have hps : (qubitMatrix s).PosSemidef := by rw [he]; exact hp
  exact ⟨s, (qubitMatrix_psd_iff s).mp hps, he⟩

/-- Each Pauli effect is a positive semidefinite projection. -/
theorem pauliEffect_projective (j : Fin 3) (b : Bool) :
    (pauliEffect j b).PosSemidef ∧ pauliEffect j b * pauliEffect j b = pauliEffect j b := by
  let x := if j = 0 then pauliSign b else 0
  let y := if j = 1 then pauliSign b else 0
  let z := if j = 2 then pauliSign b else 0
  have h : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    fin_cases j <;> cases b <;> norm_num [x, y, z, pauliSign]
  change (bloch x y z).PosSemidef ∧ bloch x y z * bloch x y z = bloch x y z
  refine ⟨(bloch_psd_iff x y z).2 h.le, ?_⟩
  simpa [h] using bloch_square x y z

/-- The two outcomes of each concrete Pauli setting are complete. -/
theorem sum_pauliEffect (j : Fin 3) : (∑ b, pauliEffect j b) = 1 := by
  rw [Fintype.sum_bool]
  ext x y
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [pauliEffect, pauliSign, bloch, Matrix.one_apply] <;> ring

/-- Real Born probabilities of the Pauli outcomes are the signed affine
Bloch coordinates. -/
theorem pauliBorn (s : QubitBloch) (j : Fin 3) (b : Bool) :
    (qubitMatrix s * pauliEffect j b).trace.re = (1 + pauliSign b * s j) / 2 := by
  fin_cases j <;> cases b <;>
    simp [qubitMatrix, pauliEffect, pauliSign, bloch, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Complex.mul_re] <;> ring

/-- The three Pauli settings distinguish all Hermitian trace-one qubit
operators, so their joint measurement design is informationally complete. -/
theorem pauli_ic (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (h : ∀ j b, (ρ * pauliEffect j b).trace.re = (σ * pauliEffect j b).trace.re) :
    ρ = σ := by
  let s : QubitBloch := WithLp.toLp 2
    ![2 * (ρ 0 1).re, -2 * (ρ 0 1).im, (ρ 0 0).re - (ρ 1 1).re]
  let t : QubitBloch := WithLp.toLp 2
    ![2 * (σ 0 1).re, -2 * (σ 0 1).im, (σ 0 0).re - (σ 1 1).re]
  have hs : ρ = qubitMatrix s := as_bloch ρ hρ htρ
  have ht : σ = qubitMatrix t := as_bloch σ hσ htσ
  rw [hs, ht] at h ⊢
  congr 1
  ext j
  have hj := h j true
  rw [pauliBorn, pauliBorn] at hj
  norm_num [pauliSign] at hj
  linarith

end QatlibQuantumMeasurement.Papers.Sugiyama13
