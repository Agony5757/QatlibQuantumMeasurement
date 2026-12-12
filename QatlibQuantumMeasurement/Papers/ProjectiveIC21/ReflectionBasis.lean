module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A partitioned unitary basis from projective measurements

Theorem 2 of arXiv:2112.13052v1. For each setting we use the reflections
I − 2P of all but the first outcome. This gives an alternative to the
Fourier construction of Appendix B. Informational completeness is expressed
by the spanning condition from Theorem 1.
-/

@[expose] public section

open scoped Matrix
open Submodule

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21

/-- Operators in dimension d+1, so the omitted first outcome always exists. -/
public abbrev Op (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ

variable {d m : ℕ}

/-- One complete projective measurement with d+1 labelled outcomes. -/
public abbrev Setting (d : ℕ) :=
  { E : Fin (d + 1) → Op d //
    (∀ j, (E j)ᴴ = E j) ∧ (∀ j, E j * E j = E j) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧ ∑ j, E j = 1 }

/-- Reflection in the orthogonal complement of an outcome subspace. -/
public noncomputable def reflect (P : Op d) : Op d := 1 - (P + P)

/-- A reflection of a self-adjoint projector is a unitary. -/
public theorem reflect_unitary (M : Setting d) (j : Fin (d + 1)) :
    (reflect (M.val j))ᴴ * reflect (M.val j) = 1 ∧
      reflect (M.val j) * (reflect (M.val j))ᴴ = 1 := by
  simp only [reflect, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, M.property.1, and_self, sub_mul, mul_sub, Matrix.one_mul,
    Matrix.mul_one, add_mul, mul_add, M.property.2.1]
  abel

/-- Orthogonal outcomes produce commuting reflections within their setting. -/
public theorem reflect_commute (M : Setting d) (i j : Fin (d + 1)) :
    Commute (reflect (M.val i)) (reflect (M.val j)) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  show reflect (M.val i) * reflect (M.val j) =
    reflect (M.val j) * reflect (M.val i)
  simp only [reflect, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    add_mul, mul_add, M.property.2.2.1 i j h, M.property.2.2.1 j i (Ne.symm h)]
  abel

/-- The identity and one block of d reflections for each of m settings. -/
public noncomputable def family (M : Fin m → Setting d) : Option (Fin m × Fin d) → Op d
  | none => 1
  | some (s, j) => reflect ((M s).val j.succ)

/-- The span of all measured effects. -/
public def measured (M : Fin m → Setting d) : Submodule ℂ (Op d) :=
  span ℂ (Set.range fun i : Fin m × Fin (d + 1) => (M i.1).val i.2)

/-- The shared identity and the retained reflections recover all outcome
projectors, including the outcome omitted in each block. -/
public theorem measured_le (M : Fin m → Setting d) :
    measured M ≤ span ℂ (Set.range (family M)) := by
  let S := span ℂ (Set.range (family M))
  have hI : (1 : Op d) ∈ S := subset_span ⟨none, rfl⟩
  have hrest (s : Fin m) (j : Fin d) : (M s).val j.succ ∈ S := by
    have hr : reflect ((M s).val j.succ) ∈ S := subset_span ⟨some (s, j), rfl⟩
    have h := S.smul_mem (1 / 2 : ℂ) (S.sub_mem hI hr)
    rw [reflect, sub_sub_cancel, ← two_smul ℂ, smul_smul] at h
    norm_num at h
    exact h
  refine span_le.mpr ?_
  rintro _ ⟨⟨s,j⟩, rfl⟩
  change (M s).val j ∈ S
  refine Fin.cases ?_ (hrest s) j
  have ht := (M s).property.2.2.2
  rw [Fin.sum_univ_succ] at ht
  rw [eq_sub_of_add_eq ht]
  exact S.sub_mem hI (S.sum_mem fun i _ => hrest s i)

/-- When a setting exists, the two spans are equal. -/
public theorem span_eq (M : Fin (m + 1) → Setting d) :
    span ℂ (Set.range (family M)) = measured M := by
  have hmem (s : Fin (m + 1)) (i : Fin (d + 1)) :
      (M s).val i ∈ measured M := subset_span ⟨(s,i), rfl⟩
  have hI : (1 : Op d) ∈ measured M := by
    rw [← (M 0).property.2.2.2]
    exact (measured M).sum_mem fun i _ => hmem 0 i
  refine le_antisymm (span_le.mpr ?_) (measured_le M)
  rintro _ ⟨_ | ⟨s, j⟩, rfl⟩
  · exact hI
  · exact (measured M).sub_mem hI ((measured M).add_mem (hmem s j.succ) (hmem s j.succ))

/-- In dimension d+1 at least two, informational completeness requires
at least d+2 settings, since every setting shares the identity. -/
public theorem setting_count (hd : 0 < d) (M : Fin m → Setting d)
    (hic : measured M = ⊤) : d + 2 ≤ m := by
  have hspan := measured_le M
  rw [hic, top_le_iff] at hspan
  have h := finrank_range_le_card (R := ℂ) (family M)
  change Module.finrank ℂ ↥(span ℂ (Set.range (family M))) ≤
    Fintype.card (Option (Fin m × Fin d)) at h
  rw [hspan, finrank_top, Module.finrank_matrix] at h
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Module.finrank_self, mul_one] at h
  exact le_of_mul_le_mul_right (by nlinarith : (d + 2) * d ≤ m * d) hd

/-- A spanning family with the minimal number of settings yields a basis
partitioned into the identity and d+2 commuting blocks, each of size d. -/
public theorem unitary_basis (M : Fin (d + 2) → Setting d) (hic : measured M = ⊤) :
    LinearIndependent ℂ (family M) ∧ span ℂ (Set.range (family M)) = ⊤ ∧
      (∀ i, (family M i)ᴴ * family M i = 1 ∧ family M i * (family M i)ᴴ = 1) ∧
      ∀ s i j, Commute (family M (some (s,i))) (family M (some (s,j))) := by
  have hspan := (span_eq M).trans hic
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_, hspan, ?_, ?_⟩
  · rw [Module.finrank_matrix]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Module.finrank_self, mul_one]
    ring
  · rintro (_ | ⟨s, i⟩)
    · simp [family]
    · exact reflect_unitary (M s) i.succ
  · exact fun s i j => reflect_commute (M s) i.succ j.succ

/-- Conversely, once a common spectral resolution of every block has been
chosen, the spanning property of the blocks transfers to those measurements. -/
public theorem spectral_sufficient (M : Fin (d + 2) → Setting d)
    (B : Option (Fin (d + 2) × Fin d) → Op d) (hI : B none = 1)
    (hspan : span ℂ (Set.range B) = ⊤)
    (hdiag : ∀ s i, ∃ c : Fin (d + 1) → ℂ, B (some (s, i)) =
      ∑ j, c j • (M s).val j) : measured M = ⊤ := by
  have hmem (s : Fin (d + 2)) (i : Fin (d + 1)) :
      (M s).val i ∈ measured M := subset_span ⟨(s, i), rfl⟩
  apply top_unique
  rw [← hspan]
  refine span_le.mpr ?_
  rintro _ ⟨_ | ⟨s, i⟩, rfl⟩
  · rw [hI, ← (M 0).property.2.2.2]
    exact (measured M).sum_mem fun j _ => hmem 0 j
  · obtain ⟨c, hc⟩ := hdiag s i
    rw [hc]
    exact (measured M).sum_mem fun j _ => (measured M).smul_mem (c j) (hmem s j)

end QatlibQuantumMeasurement.Papers.ProjectiveIC21
