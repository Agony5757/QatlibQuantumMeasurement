module

public import QatlibQuantumMeasurement.Papers.RehacekMin04.TetrahedralPOVM
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

open Matrix
open scoped Matrix BigOperators

variable {J : Type*} [Fintype J]

/-- A qubit density in the fixed Pauli coordinates. Pure inputs have
unit Bloch length. -/
noncomputable def qubit (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  RehacekMin04.rho (x 0, x 1, x 2)

/-- The actual finite one-copy measure-and-prepare output from Eqs. (1) and (12).
For a one-copy completely symmetric set the POVM effects are 2 wⱼ ρⱼ. -/
noncomputable def preparedState (w : J → ℝ) (v : J → Fin 3 → ℝ)
    (input : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, (((2 * w j : ℝ) : ℂ) * (input * qubit (v j)).trace) • qubit (v j)

/-- The single-copy fidelity used in Eq. (3) with a pure input. -/
noncomputable def fidelity (w : J → ℝ) (v : J → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (qubit x * preparedState w v (qubit x)).trace.re

/-- The first weighted moment of the guess Bloch vectors. -/
def meanCoordinate (w : J → ℝ) (v : J → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, w j * v j i

/-- The second weighted moment of the guess Bloch vectors. -/
def secondCoordinate (w : J → ℝ) (v : J → Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  ∑ j, w j * v j i * v j k

private theorem qubit_overlap (x y : Fin 3 → ℝ) :
    (qubit x * qubit y).trace = ((1 + x ⬝ᵥ y) / 2 : ℝ) := by
  rw [qubit, qubit, RehacekMin04.rho, RehacekMin04.rho, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, RehacekMin04.trace_blochOp_mul]
  simp [RehacekMin04.dot3, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  ring

/-- For the actual source measure-and-prepare protocol with one qubit,
the fidelity is the squared-overlap polynomial in the input Bloch vector. -/
theorem fidelity_polynomial (w : J → ℝ) (v : J → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    fidelity w v x = ∑ j, w j * (1 + x ⬝ᵥ v j) ^ 2 / 2 := by
  simp only [fidelity, preparedState, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, qubit_overlap, Complex.re_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private theorem cross_probe (w : J → ℝ) (v : J → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hw : ∑ j, w j = 1) (hMean : ∑ j, w j * (x ⬝ᵥ v j) = 0) :
    fidelity w v x = (1 + ∑ j, w j * (x ⬝ᵥ v j) ^ 2) / 2 := by
  rw [fidelity_polynomial]
  calc
    _ = ∑ j, (w j + 2 * (w j * (x ⬝ᵥ v j)) + w j * (x ⬝ᵥ v j) ^ 2) / 2 := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [← Finset.sum_div]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hMean, mul_zero, add_zero]

/-- In the one-input-qubit case of the source theorem, input-independent
fidelity 2/3 fixes the first Bloch moment and every entry of the second moment.
Only scalar fidelities of normalized pure probes enter this proof. -/
theorem universal_qubit_moments (w : J → ℝ) (v : J → Fin 3 → ℝ)
    (hw : ∑ j, w j = 1)
    (hUniversal : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → fidelity w v x = 2 / 3) :
    (∀ i, meanCoordinate w v i = 0) ∧
      (∀ i k, secondCoordinate w v i k = if i = k then 1 / 3 else 0) := by
  have axisFidelity (i : Fin 3) (a : ℝ) :
      fidelity w v (Pi.single i a) =
        (1 + 2 * a * meanCoordinate w v i + a ^ 2 * secondCoordinate w v i i) / 2 := by
    rw [fidelity_polynomial]
    simp only [single_dotProduct]
    calc
      _ = ∑ j, (w j + (2 * a) * (w j * v j i) + a ^ 2 * (w j * v j i * v j i)) / 2 := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [← Finset.sum_div]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, meanCoordinate, secondCoordinate]
  have hwAxis (i : Fin 3) : meanCoordinate w v i = 0 ∧ secondCoordinate w v i i = 1 / 3 := by
    have hPlus := hUniversal (Pi.single i 1) (by simp)
    have hMinus := hUniversal (Pi.single i (-1)) (by simp)
    rw [axisFidelity] at hPlus hMinus
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun i => (hwAxis i).1, fun i k => ?_⟩
  by_cases hik : i = k
  · subst k
    simpa using (hwAxis i).2
  · let a : ℝ := (Real.sqrt 2)⁻¹
    let x : Fin 3 → ℝ := a • (Pi.single i 1 + Pi.single k 1)
    have ha : a ^ 2 = 1 / 2 := by
      rw [show a = (Real.sqrt 2)⁻¹ by rfl, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hxDot (y : Fin 3 → ℝ) : x ⬝ᵥ y = a * (y i + y k) := by
      simp [x, smul_dotProduct, add_dotProduct, smul_eq_mul, mul_add]
    have hx : x ⬝ᵥ x = 1 := by
      rw [hxDot]
      have hnorm : a * a = 1 / 2 := by simpa only [pow_two] using ha
      simp [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hik, Ne.symm hik]
      nlinarith [hnorm]
    have hMean : ∑ j, w j * (x ⬝ᵥ v j) = 0 := by
      calc
        _ = ∑ j, a * (w j * v j i + w j * v j k) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hxDot]
          ring
        _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          change a * (meanCoordinate w v i + meanCoordinate w v k) = 0
          rw [(hwAxis i).1, (hwAxis k).1, add_zero, mul_zero]
    have hSecond : (∑ j, w j * (x ⬝ᵥ v j) ^ 2) =
        a ^ 2 * (secondCoordinate w v i i + 2 * secondCoordinate w v i k + secondCoordinate w v k k) := by
      calc
        _ = ∑ j, a ^ 2 * (w j * v j i * v j i + 2 * (w j * v j i * v j k) + w j * v j k * v j k) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hxDot]
          ring
        _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, secondCoordinate]
    have hp := hUniversal x hx
    rw [cross_probe w v x hw hMean, hSecond, ha, (hwAxis i).2, (hwAxis k).2] at hp
    rw [ite_eq_right hik]
    linarith

end QatlibQuantumMeasurement.Papers.ChannelFree17
