module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Congruence normalization of an informationally complete family

The normalized family in arXiv:2402.05431v1, Lemma 2.3 and Eq. (2.2).
-/

namespace QatlibQuantumMeasurement.Papers.DynChannel24

open Matrix
open scoped ComplexOrder

variable {d X : Type*} [Fintype d] [DecidableEq d]

private def sandwich (S : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun A := S * A * S
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    change S * (c • A) * S = c • (S * A * S)
    rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq d] in
/-- Each effect is obtained by congruence by the inverse square root of the sum. -/
public def normalizedEffects (S : Matrix d d ℂ) (P : X → Matrix d d ℂ) (i : X) :
    Matrix d d ℂ := S * P i * S

/-- Eq. (2.2) with an explicit square root and its inverse. -/
public theorem normalize_recover (S T A : Matrix d d ℂ)
    (hST : S * T = 1) (hTS : T * S = 1) :
    S * (T * A * T) * S = A := by
  calc
    _ = (S * T) * A * (T * S) := by simp only [Matrix.mul_assoc]
    _ = A := by simp [hST, hTS]

/-- Lemma 2.3. Congruence by the inverse square root preserves informational completeness
as expressed through complex linear spanning of all matrices. -/
public theorem normalizedEffects_span (S T : Matrix d d ℂ) (P : X → Matrix d d ℂ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hspan : Submodule.span ℂ (Set.range P) = ⊤) :
    Submodule.span ℂ (Set.range (normalizedEffects S P)) = ⊤ := by
  apply top_unique
  intro A _
  have hmem : T * A * T ∈ Submodule.span ℂ (Set.range P) := by
    rw [hspan]
    exact Submodule.mem_top
  have himage : (sandwich S) (T * A * T) ∈
      Submodule.span ℂ (Set.range (normalizedEffects S P)) := by
    have heq : Set.range (normalizedEffects S P) = Set.image (sandwich S) (Set.range P) := by
      exact Set.range_comp (sandwich S) P
    rw [heq, ← Submodule.map_span]
    exact Submodule.mem_map.mpr ⟨T * A * T, hmem, rfl⟩
  change S * (T * A * T) * S ∈ _ at himage
  rwa [normalize_recover S T A hST hTS] at himage

omit [DecidableEq d] in
/-- A Hermitian inverse square root preserves positivity of each effect. -/
public theorem normalizedEffects_posSemidef (S : Matrix d d ℂ) (P : X → Matrix d d ℂ)
    (hS : S.IsHermitian) (i : X) (hP : (P i).PosSemidef) :
    (normalizedEffects S P i).PosSemidef := by
  simpa only [normalizedEffects, hS.eq] using hP.mul_mul_conjTranspose_same S

/-- The normalized effects sum to identity when the square of the root is the effect sum. -/
public theorem normalizedEffects_sum [Fintype X] (S T : Matrix d d ℂ) (P : X → Matrix d d ℂ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hroot : (∑ i, P i) = T * T) :
    ∑ i, normalizedEffects S P i = 1 := by
  change (∑ i, sandwich S (P i)) = 1
  rw [← map_sum, hroot]
  change S * (T * T) * S = 1
  calc
    _ = (S * T) * (T * S) := by simp only [Matrix.mul_assoc]
    _ = 1 := by simp [hST, hTS]

end QatlibQuantumMeasurement.Papers.DynChannel24
