module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TensorDerivative
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix
open scoped Kronecker ComplexConjugate

/-- The relative phases of the nonpolar SIC outcomes. -/
noncomputable def sicPhase (m : Fin 4) : ℂ :=
  let phase := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  if m = 1 then 1 else if m = 2 then phase else conj phase

private theorem sicPhase_unit (m : Fin 4) : sicPhase m * conj (sicPhase m) = 1 := by
  have hreal : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have harg : conj (2 * (Real.pi : ℂ) * Complex.I / 3) =
      -(2 * (Real.pi : ℂ) * Complex.I / 3) := by
    rw [hreal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) *
      conj (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) = 1 := by
    rw [← Complex.exp_conj, harg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold sicPhase
  split
  · simp
  split
  · exact hphase
  · simpa [mul_comm] using hphase

/-- The local rank-one amplitude, with the outcome-specific real scale factored out. -/
noncomputable def sicAmplitude (m : Fin 4) : Bool → ℂ
  | false => 1
  | true => if m = 0 then 0 else (Real.sqrt 2 : ℂ) * conj (sicPhase m)

/-- The nonnegative scale in the local SIC weight. -/
noncomputable def sicScale (m : Fin 4) : ℝ := if m = 0 then 1 / 2 else 1 / 6

/-- The coefficients in Eq. (7) are a scaled outer product, including the
three nontrivial phase choices for the off-diagonal entries. -/
theorem sicWeight_factor (m : Fin 4) (s t : Bool) :
    sicWeight m s t = (sicScale m : ℂ) * (sicAmplitude m s * conj (sicAmplitude m t)) := by
  by_cases h : m = 0
  · cases s <;> cases t <;> norm_num [sicWeight, sicScale, sicAmplitude, h]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases s <;> cases t
  · simp [sicWeight, sicScale, sicAmplitude, h]
  · change (if m = 0 then _ else (Real.sqrt 2 : ℂ) * sicPhase m / 6) = _
    simp [sicScale, sicAmplitude, h]
    ring
  · change (if m = 0 then _ else (Real.sqrt 2 : ℂ) * conj (sicPhase m) / 6) = _
    simp [sicScale, sicAmplitude, h]
    ring
  · simp [sicWeight, sicScale, sicAmplitude, h]
    change (2 / 6 : ℂ) = ((6 : ℂ)⁻¹) *
      ((Real.sqrt 2 : ℂ) * conj (sicPhase m) * ((Real.sqrt 2 : ℂ) * sicPhase m))
    rw [show (Real.sqrt 2 : ℂ) * conj (sicPhase m) * ((Real.sqrt 2 : ℂ) * sicPhase m) =
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (sicPhase m * conj (sicPhase m)) by ring,
      hs, sicPhase_unit, mul_one]
    ring

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The Kraus matrix after fixing the outcome at a single site. -/
noncomputable def sicKraus (C : K → Bool → Matrix I I ℂ) (m : Fin 4) (k : K) :
    Matrix I I ℂ := ∑ s, sicAmplitude m s • C k s

omit [Fintype I] [DecidableEq I] in
/-- Substituting Eq. (5) into Eq. (7) gives a finite sum of double-layer
terms at every physical SIC outcome. -/
theorem sicTensor_mpdo_factor (C : K → Bool → Matrix I I ℂ) (m : Fin 4) :
    sicTensor m (mpdoTensor C) = (sicScale m : ℂ) •
      ∑ k, sicKraus C m k ⊗ₖ (sicKraus C m k).map conj := by
  ext a b
  simp only [sicTensor, mpdoTensor, sicKraus, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul]
  let f (s t : Bool) (k : K) :=
    ((sicScale m : ℂ) * (sicAmplitude m s * conj (sicAmplitude m t))) *
      (C k s a.1 b.1 * conj (C k t a.2 b.2))
  simp_rw [sicWeight_factor, Finset.mul_sum,
    Finset.sum_mul (s := Finset.univ)]
  simp_rw [Finset.mul_sum]
  change (∑ s, ∑ t, ∑ k, f s t k) = _
  calc
    (∑ s, ∑ t, ∑ k, f s t k) = ∑ s, ∑ k, ∑ t, f s t k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ s, ∑ t, f s t k := Finset.sum_comm
    _ = ∑ k, ∑ t, ∑ s, f s t k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun s _ => ?_
      unfold f
      ring

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
