import Mathlib.LinearAlgebra.Matrix.Notation
import QatlibQuantumMeasurement.Papers.ReapedQST22.ExactReadout

open Matrix QatlibQuantumMeasurement.Papers.ReapedQST22

private def pointerFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private noncomputable def amp : ℂ := (Real.sqrt 2 : ℂ)⁻¹
private noncomputable def ψ : Fin 2 → ℂ := ![amp, Complex.I * amp]

private theorem amp_ne : amp ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

private theorem psi_ne (x : Fin 2) : ψ x ≠ 0 := by
  fin_cases x
  · exact amp_ne
  · exact mul_ne_zero Complex.I_ne_zero amp_ne

example : (ratioMatrix pointerFlip ψ)⁻¹.mulVec (fun x => pointerFlip x.succ 0) (0 : Fin 1) = Complex.I := by
  have hratio : (pointerFlip.mulVec ψ) 1 / ψ 1 = -Complex.I := by
    apply (div_eq_iff (psi_ne 1)).2
    simp only [pointerFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ]
    simp [← mul_assoc, Complex.I_mul_I]
  have hdet : IsUnit (ratioMatrix pointerFlip ψ).det := by
    rw [Matrix.det_fin_one]
    change IsUnit (measuredRatio pointerFlip ψ 1 - pointerFlip 1 1)
    rw [measuredRatio, pointer_ratio _ _ (psi_ne 1), hratio]
    simp [pointerFlip]
  rw [inverse_relative_amplitudes pointerFlip ψ psi_ne hdet]
  simp [ψ, amp_ne]
