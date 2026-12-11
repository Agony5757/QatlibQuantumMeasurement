module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import QatlibQuantumMeasurement.Papers.Sugiyama13.PauliDesign

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Lossy Pauli effect (B5)--(B6): the ideal Pauli effect is scaled by the
detection efficiency `η`, and the no-detection effect is `(1 - η) • 1`. -/
noncomputable def lossEffect (η : ℝ) (j : Fin 3) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => η • pauliEffect j true
  | 1 => η • pauliEffect j false
  | 2 => (1 - η) • 1

/-- Each lossy Pauli effect is positive semidefinite for `0 ≤ η ≤ 1`. -/
theorem lossEffect_posSemidef {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (j : Fin 3) (k : Fin 3) : (lossEffect η j k).PosSemidef := by
  fin_cases k
  · simpa [lossEffect] using (pauliEffect_projective j true).1.smul hη0
  · simpa [lossEffect] using (pauliEffect_projective j false).1.smul hη0
  · have h0 : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := Matrix.PosSemidef.one
    simpa [lossEffect] using hone.smul h0

/-- The three lossy effects sum to the identity matrix. -/
theorem sum_lossEffect (η : ℝ) (j : Fin 3) :
    (∑ k : Fin 3, lossEffect η j k) = 1 := by
  have hsum : pauliEffect j true + pauliEffect j false = 1 := by
    simpa [Fintype.sum_bool, add_comm] using sum_pauliEffect j
  rw [Fin.sum_univ_three]
  change η • pauliEffect j true + η • pauliEffect j false + (1 - η) • 1 = 1
  rw [← smul_add, hsum, ← add_smul]
  have hη : η + (1 - η) = (1 : ℝ) := by ring
  rw [hη, one_smul]

/-- The lossy effects form a POVM: they are positive semidefinite and sum to
the identity for `0 ≤ η ≤ 1`. -/
theorem lossEffect_isPOVM {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (j : Fin 3) :
    (∀ k : Fin 3, (lossEffect η j k).PosSemidef) ∧
      (∑ k : Fin 3, lossEffect η j k) = 1 :=
  ⟨fun k => lossEffect_posSemidef hη0 hη1 j k, sum_lossEffect η j⟩

/-- Exact real Born probability of the `+1` outcome under detection loss. -/
theorem lossBorn_plus (η : ℝ) (s : QubitBloch) (j : Fin 3) :
    (qubitMatrix s * lossEffect η j 0).trace.re = η * (1 + s j) / 2 := by
  have h : (qubitMatrix s * lossEffect η j 0).trace.re
      = η * (qubitMatrix s * pauliEffect j true).trace.re := by
    rw [lossEffect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [h, pauliBorn]
  norm_num [pauliSign]
  ring

/-- Exact real Born probability of the `-1` outcome under detection loss. -/
theorem lossBorn_minus (η : ℝ) (s : QubitBloch) (j : Fin 3) :
    (qubitMatrix s * lossEffect η j 1).trace.re = η * (1 - s j) / 2 := by
  have h : (qubitMatrix s * lossEffect η j 1).trace.re
      = η * (qubitMatrix s * pauliEffect j false).trace.re := by
    rw [lossEffect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [h, pauliBorn]
  norm_num [pauliSign]
  ring

/-- Exact real Born probability of the no-detection outcome, assuming the
state has unit real trace. -/
theorem lossBorn_loss (η : ℝ) (s : QubitBloch) (j : Fin 3)
    :
    (qubitMatrix s * lossEffect η j 2).trace.re = 1 - η := by
  have h : (qubitMatrix s * lossEffect η j 2).trace.re
      = (1 - η) * (qubitMatrix s).trace.re := by
    rw [lossEffect, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul]
  rw [h, qubitMatrix, FerrieMLE18.bloch_trace]
  norm_num

/-- The three exact real Born probabilities of the lossy Pauli POVM. -/
theorem lossBorn (η : ℝ) (s : QubitBloch) (j : Fin 3)
    :
    (qubitMatrix s * lossEffect η j 0).trace.re = η * (1 + s j) / 2 ∧
      (qubitMatrix s * lossEffect η j 1).trace.re = η * (1 - s j) / 2 ∧
        (qubitMatrix s * lossEffect η j 2).trace.re = 1 - η :=
  ⟨lossBorn_plus η s j, lossBorn_minus η s j, lossBorn_loss η s j⟩

end QatlibQuantumMeasurement.Papers.Sugiyama13
