module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section

/-! Exact single-qubit self-calibrating tomography in the paper's five settings. -/

namespace QatlibQuantumMeasurement.Papers.SelfCalTomog12

set_option autoImplicit false

/-- The paper's Bloch matrix in the right/left circular basis. -/
noncomputable def bloch (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (z : ℂ)) / 2, ((x : ℂ) - Complex.I * (y : ℂ)) / 2;
     ((x : ℂ) + Complex.I * (y : ℂ)) / 2, (1 - (z : ℂ)) / 2]

/-- Equation (7) for a rotation about the positive x axis. -/
noncomputable def rotateX (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cos (a / 2)), -Complex.I * ↑(Real.sin (a / 2));
     -Complex.I * ↑(Real.sin (a / 2)), ↑(Real.cos (a / 2))]

/-- Equation (7) for a rotation about the positive y axis. -/
noncomputable def rotateY (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cos (a / 2)), -↑(Real.sin (a / 2));
     ↑(Real.sin (a / 2)), ↑(Real.cos (a / 2))]

/-- Twice the Born probability of the right-circular output, minus one. -/
noncomputable def signal (U ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * ((U * ρ * U.conjTranspose) 0 0).re - 1

/-- The five exact normalized observations in equations (16)–(20), in their paper order. -/
noncomputable def readings (a x y z : ℝ) : Fin 5 → ℝ :=
  let ρ := bloch x y z
  ![signal 1 ρ, signal (rotateX a) ρ, signal (rotateY a) ρ,
    signal (rotateX (-(2 * a))) ρ, signal (rotateY (-(2 * a))) ρ]

private theorem sin_half (a : ℝ) :
    Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
  conv_lhs => rw [show a = 2 * (a / 2) by ring]
  exact Real.sin_two_mul _

private theorem cos_half (a : ℝ) :
    Real.cos a = Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 := by
  conv_lhs => rw [show a = 2 * (a / 2) by ring]
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (a / 2)]

private theorem signal_id (x y z : ℝ) : signal 1 (bloch x y z) = z := by
  simp [signal, bloch]
  ring

private theorem signal_x (a x y z : ℝ) :
    signal (rotateX a) (bloch x y z) = z * Real.cos a + y * Real.sin a := by
  rw [sin_half, cos_half]
  simp [signal, rotateX, bloch, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq (a / 2)]

private theorem signal_y (a x y z : ℝ) :
    signal (rotateY a) (bloch x y z) = z * Real.cos a - x * Real.sin a := by
  rw [sin_half, cos_half]
  simp [signal, rotateY, bloch, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq (a / 2)]

/-- Equations (9) and (16)–(20) give these five Bloch coordinate expressions. -/
theorem readings_eq (a x y z : ℝ) :
    readings a x y z =
      ![z, z * Real.cos a + y * Real.sin a, z * Real.cos a - x * Real.sin a,
        z * Real.cos (2 * a) - y * Real.sin (2 * a),
        z * Real.cos (2 * a) + x * Real.sin (2 * a)] := by
  simp [readings, signal_id, signal_x, signal_y, Real.cos_neg, Real.sin_neg,
    sub_eq_add_neg, mul_neg, neg_neg]

private theorem gap_eq (a x y z : ℝ) :
    readings a x y z 4 - readings a x y z 3 =
      -2 * Real.cos a * (readings a x y z 2 - readings a x y z 1) := by
  rw [readings_eq]
  simp [Real.sin_two_mul]
  ring

/-- The relative double-angle and single-angle differences determine the cosine. -/
theorem cos_eq_readings (a x y z : ℝ)
    (hgap : readings a x y z 2 ≠ readings a x y z 1) :
    Real.cos a =
      (readings a x y z 3 - readings a x y z 4) /
        (2 * (readings a x y z 2 - readings a x y z 1)) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hgap))).mpr
  nlinarith [gap_eq a x y z]

private theorem sin_ne (a x y z : ℝ) (hgap : readings a x y z 2 ≠ readings a x y z 1) :
    Real.sin a ≠ 0 := by
  intro h
  apply hgap
  rw [readings_eq]
  simp [h]

private theorem same_angle (a x y z X Y Z : ℝ) (hs : Real.sin a ≠ 0)
    (h : readings a X Y Z = readings a x y z) : X = x ∧ Y = y ∧ Z = z := by
  rw [readings_eq, readings_eq] at h
  have hz : Z = z := by simpa using congrFun h 0
  have hx : Z * Real.cos a - X * Real.sin a = z * Real.cos a - x * Real.sin a := by
    simpa using congrFun h 2
  have hy : Z * Real.cos a + Y * Real.sin a = z * Real.cos a + y * Real.sin a := by
    simpa using congrFun h 1
  subst Z
  refine ⟨?_, ?_, rfl⟩
  · have hx' : X * Real.sin a = x * Real.sin a := by linarith
    exact mul_right_cancel₀ hs hx'
  · have hy' : Y * Real.sin a = y * Real.sin a := by linarith
    exact mul_right_cancel₀ hs hy'

/-- Reversing the rotation angle and both transverse Bloch coordinates preserves the data. -/
theorem phase_ambiguity (a x y z : ℝ) :
    readings (-a) (-x) (-y) z = readings a x y z := by
  rw [readings_eq, readings_eq, show 2 * -a = -(2 * a) by ring]
  simp [Real.cos_neg, Real.sin_neg]

/-- On the principal interval, noncoincident single-angle readings determine the
rotation magnitude and the Bloch state up to the simultaneous sign reversal. -/
theorem recover (a b x y z X Y Z : ℝ) (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi)
    (hgap : readings a x y z 2 ≠ readings a x y z 1) :
    readings b X Y Z = readings a x y z ↔
      (b = a ∧ X = x ∧ Y = y ∧ Z = z) ∨
      (b = -a ∧ X = -x ∧ Y = -y ∧ Z = z) := by
  constructor
  · intro h
    have hg : readings b X Y Z 2 ≠ readings b X Y Z 1 := h ▸ hgap
    have hc : Real.cos |b| = Real.cos |a| := by
      rw [Real.cos_abs, Real.cos_abs, cos_eq_readings b X Y Z hg, h,
        ← cos_eq_readings a x y z hgap]
    have habs : |b| = |a| :=
      Real.injOn_cos ⟨abs_nonneg b, hb⟩ ⟨abs_nonneg a, ha⟩ hc
    rcases abs_eq_abs.mp habs with he | he
    · subst b
      exact Or.inl ⟨rfl, same_angle a x y z X Y Z (sin_ne a x y z hgap) h⟩
    · subst b
      have hf : readings a (-X) (-Y) Z = readings a x y z := by
        simpa using (phase_ambiguity (-a) X Y Z).trans h
      obtain ⟨hx, hy, hz⟩ := same_angle a x y z (-X) (-Y) Z (sin_ne a x y z hgap) hf
      exact Or.inr ⟨rfl, neg_eq_iff_eq_neg.mp hx, neg_eq_iff_eq_neg.mp hy, hz⟩
  · rintro (⟨hb, hx, hy, hz⟩ | ⟨hb, hx, hy, hz⟩)
    · subst b X Y Z
      rfl
    · subst b X Y Z
      exact phase_ambiguity a x y z

/-- The phase-flipped Bloch matrix is conjugation by the Pauli Z matrix. -/
theorem phase_flip (x y z : ℝ) :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    Z * bloch x y z * Z.conjTranspose = bloch (-x) (-y) z := by
  intro Z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, bloch, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

/-- The maximally mixed state returns the same five observations for every angle. -/
theorem mixed_readings (a : ℝ) : readings a 0 0 0 = 0 := by
  rw [readings_eq]
  ext i
  fin_cases i <;> simp

end QatlibQuantumMeasurement.Papers.SelfCalTomog12
