module

/-
Copyright (c) 2026 The Qatlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib measurement-handoff
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import QatlibQuantumMeasurement.Concepts.UnitReport

@[expose] public section

set_option autoImplicit false

/-!
# Optimal best-guess report for a finite family of Bloch outcome vectors

Source: Bagan et al., arXiv:quant-ph/0412027v2, Sec. II, Eqs. (3) and (6)--(8).

Fix a finite family `V : ι → Bloch` of prior-weighted outcome vectors, i.e. the vectors
`V(χ)` of Eq. (7) for a fixed measurement.  A *report* is a family `m : ι → Bloch` of unit
Bloch vectors, the candidates for the optimal guess `M(χ)` of Eq. (6).  The figure of
merit of Eq. (8) is

  `Δ(m) = ∑ χ, inner ℝ (m χ) (V χ)`,

and the fidelity is `(1 + Δ)/2`.

The Schwarz inequality gives the pointwise bound `inner ℝ (m χ) (V χ) ≤ ‖V χ‖` for a unit
vector `m χ`, hence `Δ(m) ≤ ∑ χ, ‖V χ‖` for every unit report.  The bound is attained by
the normalized report `χ ↦ V χ / ‖V χ‖` on the complement of the zero set
`{χ | V χ = 0}`, where an arbitrary unit vector may be used.  In particular, when `V`
vanishes identically the optimal value is `0` and every unit report attains it.

This file formalizes exactly the report-optimization step of Eqs. (6) and (8): the family
`V` is fixed and equal to the original prior-weighted outcome vectors.  Optimization over
POVMs (Eq. (5)), the integral representation (Eq. (7)), and any scaling of the reported
vectors are separate steps and are not claimed here.
-/

noncomputable section

open Classical

namespace QatlibQuantumMeasurement.Papers.BaganPure04

open QatlibQuantumMeasurement.Concepts

/-- Three-dimensional real Euclidean space, the ambient space of Bloch vectors. -/
abbrev Bloch : Type := EuclideanSpace ℝ (Fin 3)

/-- A concrete unit Bloch vector, used as the report on outcomes whose outcome vector
vanishes. -/
def unitVec : Bloch := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The fallback direction is a unit Bloch vector. -/
@[simp]
theorem norm_unitVec : ‖unitVec‖ = 1 := by
  simp [unitVec]

/-- A report assigns a unit Bloch vector to every outcome. -/
def IsUnitReport {ι : Type*} (m : ι → Bloch) : Prop := ∀ χ, ‖m χ‖ = 1

/-- The normalized report uses the fallback direction when the outcome vector vanishes. -/
def normedReport {ι : Type*} (e : Bloch) (V : ι → Bloch) : ι → Bloch :=
  fun χ => UnitReport.aligned e (V χ)

/-- The normalized report is a unit report when the fallback direction is unit. -/
theorem isUnitReport_normedReport {ι : Type*} {e : Bloch} (he : ‖e‖ = 1)
    (V : ι → Bloch) : IsUnitReport (normedReport e V) :=
  fun χ => UnitReport.norm_aligned he (V χ)

/-- The normalized report attains the pointwise Cauchy–Schwarz bound at each outcome. -/
theorem inner_normedReport {ι : Type*} (V : ι → Bloch) (χ : ι) :
    inner ℝ (normedReport unitVec V χ) (V χ) = ‖V χ‖ :=
  UnitReport.inner_aligned unitVec (V χ)

section FiniteOutcomes

variable {ι : Type*} [Fintype ι]

/-- The value of the figure of merit claimed optimal: the sum of the norms of the
prior-weighted outcome vectors. -/
def totalNorm (V : ι → Bloch) : ℝ := ∑ χ, ‖V χ‖

/-- The figure of merit `Δ = ∑ χ, inner ℝ (m χ) (V χ)` of a report `m` against the
outcome vectors `V` (Eq. (8)). -/
def reportedDelta (m V : ι → Bloch) : ℝ := ∑ χ, inner ℝ (m χ) (V χ)

/-- The best-guess fidelity `(1 + Δ)/2` of a report `m` against `V` (Eq. (8)). -/
def guessFidelity (m V : ι → Bloch) : ℝ := (1 + reportedDelta m V) / 2

/-- Every unit report has figure of merit at most the sum of the norms of the outcome
vectors. -/
theorem reportedDelta_le_totalNorm (m V : ι → Bloch) (hm : IsUnitReport m) :
    reportedDelta m V ≤ totalNorm V := by
  simp only [reportedDelta, totalNorm]
  exact Finset.sum_le_sum fun χ _ => UnitReport.inner_le (hm χ)

/-- The normalized report attains the sum of the norms of the outcome vectors. -/
theorem reportedDelta_normedReport (V : ι → Bloch) :
    reportedDelta (normedReport unitVec V) V = totalNorm V := by
  simp only [reportedDelta, totalNorm]
  exact Finset.sum_congr rfl fun χ _ => inner_normedReport V χ

/-- Degenerate case: when every outcome vector vanishes, the figure of merit of every
unit report is `0`. -/
theorem reportedDelta_zero_outcome (m : ι → Bloch) :
    reportedDelta m (fun _ => (0 : Bloch)) = 0 := by
  simp [reportedDelta]

/-- Degenerate case: the sum of the norms of a vanishing family of outcome vectors is
`0`. -/
theorem totalNorm_zero_outcome :
    totalNorm (fun _ : ι => (0 : Bloch)) = 0 := by
  simp [totalNorm]

/-- Every unit report has fidelity at most `(1 + ∑ χ, ‖V χ‖)/2`. -/
theorem guessFidelity_le (m V : ι → Bloch) (hm : IsUnitReport m) :
    guessFidelity m V ≤ (1 + totalNorm V) / 2 := by
  unfold guessFidelity
  linarith [reportedDelta_le_totalNorm m V hm]

/-- The normalized report attains the optimal fidelity `(1 + ∑ χ, ‖V χ‖)/2`. -/
theorem guessFidelity_normedReport (V : ι → Bloch) :
    guessFidelity (normedReport unitVec V) V = (1 + totalNorm V) / 2 := by
  unfold guessFidelity
  rw [reportedDelta_normedReport]

/-- Main theorem: over all unit reports the figure of merit is maximized by the sum of the
norms of the outcome vectors, and the maximum is attained.  The statement covers the
degenerate case `V ≡ 0`. -/
theorem isGreatest_reportedDelta (V : ι → Bloch) :
    IsGreatest {d : ℝ | ∃ m : ι → Bloch, IsUnitReport m ∧ reportedDelta m V = d}
      (totalNorm V) := by
  refine ⟨⟨normedReport unitVec V, isUnitReport_normedReport norm_unitVec V,
    reportedDelta_normedReport V⟩, ?_⟩
  rintro d ⟨m, hm, rfl⟩
  exact reportedDelta_le_totalNorm m V hm

/-- Main theorem, fidelity form: over all unit reports the fidelity is maximized by
`(1 + ∑ χ, ‖V χ‖)/2`, and the maximum is attained. -/
theorem isGreatest_guessFidelity (V : ι → Bloch) :
    IsGreatest {f : ℝ | ∃ m : ι → Bloch, IsUnitReport m ∧ guessFidelity m V = f}
      ((1 + totalNorm V) / 2) := by
  refine ⟨⟨normedReport unitVec V, isUnitReport_normedReport norm_unitVec V,
    guessFidelity_normedReport V⟩, ?_⟩
  rintro f ⟨m, hm, rfl⟩
  exact guessFidelity_le m V hm

/-- The degenerate case `V ≡ 0`: the optimal fidelity is `1/2`. -/
theorem isGreatest_guessFidelity_zero :
    IsGreatest {f : ℝ | ∃ m : ι → Bloch, IsUnitReport m ∧
      guessFidelity m (fun _ => (0 : Bloch)) = f} ((1 : ℝ) / 2) := by
  have h := isGreatest_guessFidelity (fun _ : ι => (0 : Bloch))
  simpa [totalNorm_zero_outcome] using h

end FiniteOutcomes

end QatlibQuantumMeasurement.Papers.BaganPure04
