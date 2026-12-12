module

public import QatlibQuantumMeasurement.Papers.WignerMulti17.SpinRotation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Two-spin axial tensors and NMR samples in arXiv:1707.08465v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WignerMulti17

open scoped Matrix

/-- The exact two-spin Table III coefficients for the axial ranks 0, 1 and 2,
in Cartesian term order `xx`, `yy`, `zz`, `xy`, `yx`. -/
noncomputable def weight (j : Fin 3) (k : Fin 5) : ℝ :=
  (![![1, 1, 1, 0, 0], ![0, 0, 0, 1, -1], ![-1, -1, 2, 0, 0]] j k : ℝ) /
    Real.sqrt (![3, 2, 6] j)

/-- The two-spin axial tensor `T_{j0}` of Eq. (10) and Table III. -/
noncomputable def axial (j : Fin 3) : TwoSpin :=
  ∑ k, (weight j k : ℂ) • cartesianTerm k

/-- The two-spin axial tensors are Hermitian, as required for Result 2's expectation form. -/
theorem axial_adjoint (j : Fin 3) : (axial j)ᴴ = axial j := by
  rw [axial, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    cartesianTerm_adjoint]

/-- The normalization of a rank-`j` spherical component used in Results 1–3. -/
noncomputable def sphericalScale (j : Fin 3) : ℝ :=
  Real.sqrt ((2 * (j.val : ℝ) + 1) / (4 * Real.pi))

/-- The inverse common rotation of a state in Eq. (14). -/
noncomputable def inverseRotatedState (β α : ℝ) (ρ : TwoSpin) : TwoSpin :=
  (commonRotation β α)ᴴ * ρ * commonRotation β α

/-- The final state in Eq. (13) for the selected Cartesian detector. -/
noncomputable def detectorState (β α : ℝ) (ρ : TwoSpin) (k : Fin 5) : TwoSpin :=
  conjugate (readoutPulse k) (inverseRotatedState β α ρ)

/-- The axial operator-side sample of the bilinear droplet in Eq. (6). -/
noncomputable def axialSample (j : Fin 3) (β α : ℝ) (ρ : TwoSpin) : ℂ :=
  (sphericalScale j : ℂ) * (ρ * conjugate (commonRotation β α) (axial j)).trace

/-- For the axial operators of Table III, Eqs. (5) and (6) have the same trace value. -/
theorem axialSample_eq_hilbertSchmidt (j : Fin 3) (β α : ℝ) (A : TwoSpin) :
    axialSample j β α A =
      (sphericalScale j : ℂ) * ((conjugate (commonRotation β α) (axial j))ᴴ * A).trace := by
  have h : (conjugate (commonRotation β α) (axial j))ᴴ =
      conjugate (commonRotation β α) (axial j) := by
    simp [conjugate, Matrix.conjTranspose_mul, axial_adjoint, Matrix.mul_assoc]
  rw [h, axialSample, Matrix.trace_mul_comm A]

/-- The weighted sum of directly measurable transverse Cartesian readings in Eq. (12). -/
noncomputable def detectedSample (j : Fin 3) (β α : ℝ) (ρ : TwoSpin) : ℂ :=
  (sphericalScale j : ℂ) *
    ∑ k, (weight j k : ℂ) * (detectorState β α ρ k * measurableTerm k).trace

private theorem trace_conjugate_pair {U : TwoSpin} (hU : Uᴴ * U = 1) (ρ C : TwoSpin) :
    (conjugate U ρ * conjugate U C).trace = (ρ * C).trace := by
  calc
    _ = (U * (ρ * (Uᴴ * U) * C) * Uᴴ).trace := by simp [conjugate, Matrix.mul_assoc]
    _ = (U * (ρ * C) * Uᴴ).trace := by rw [hU, Matrix.mul_one]
    _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- A Table V readout on its post-pulse state yields the corresponding Cartesian
expectation on the state after the common inverse rotation. -/
theorem trace_detectorState (β α : ℝ) (ρ : TwoSpin) (k : Fin 5) :
    (detectorState β α ρ k * measurableTerm k).trace =
      (inverseRotatedState β α ρ * cartesianTerm k).trace := by
  rw [← conjugate_readout k, detectorState]
  exact trace_conjugate_pair (readoutPulse_unitary k) _ _

/-- For every pair of angles, Result 3 gives the same sample as the rotated axial
measurement of Result 2 on each actual two-spin bilinear tensor in Table III. -/
theorem axialSample_eq_detectedSample (j : Fin 3) (β α : ℝ) (ρ : TwoSpin) :
    axialSample j β α ρ = detectedSample j β α ρ := by
  have htrace : (ρ * conjugate (commonRotation β α) (axial j)).trace =
      (inverseRotatedState β α ρ * axial j).trace := by
    unfold conjugate inverseRotatedState
    rw [← Matrix.mul_assoc ρ, Matrix.trace_mul_comm _ (commonRotation β α)ᴴ,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold axialSample detectedSample
  rw [htrace, axial, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [trace_detectorState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end QatlibQuantumMeasurement.Papers.WignerMulti17
