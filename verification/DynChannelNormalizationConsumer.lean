import Mathlib.LinearAlgebra.Matrix.StdBasis
import QatlibQuantumMeasurement.Papers.DynChannel24.ICNormalization

open Matrix QatlibQuantumMeasurement.Papers.DynChannel24

example : Submodule.span ℂ (Set.range (normalizedEffects (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2)))) = ⊤ := by
  apply normalizedEffects_span (T := 1)
  · simp
  · simp
  · exact (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).span_eq

example :
    ∑ j : Unit, normalizedEffects
      (Matrix.scalar (Fin 2) (2⁻¹ : ℂ))
      (fun _ : Unit => Matrix.scalar (Fin 2) (4 : ℂ)) j = 1 := by
  apply normalizedEffects_sum (T := Matrix.scalar (Fin 2) (2 : ℂ))
  · rw [← map_mul]
    norm_num
  · rw [← map_mul]
    norm_num
  · rw [← map_mul]
    norm_num
