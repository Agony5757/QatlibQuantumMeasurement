/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMeasurement.Papers.TMatForm14.TMatrixForms
public import QatlibQuantumMeasurement.Papers.TMatForm14.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Complete algebraic analysis, pole complementarity, and multi-qubit Cholesky universality (1407.7843v2)

This module completes the formalization of R. Bhandari, *An alternative T-matrix for quantum state
tomography*, arXiv:1407.7843v2 (`TMatForm14`), complementing `TMatrixForms.lean`,
`Coordinates.lean`, and `MainResults/ChartDiscrepancies.lean`.

Main results:
1. Exact determinants, rank-1 purity criteria, and pole limits for Forms A, B, C, and D
   (Eqs. (6), (8), (10), (12), (15)–(26)).
2. Exact Bloch-ball Stokes inversion and surjectivity for all four forms (including repaired
   starting-value formulas for Forms C and D matching Eqs. (9) and (11)).
3. Rigorous pole-singularity complementarity between Form A (`1 - s₃`) and Form B (`1 + s₃`),
   together with a formal refutation (`erratum_e003_backup_pole_swapped`) of the paper's p. 5
   remark that Form A serves as a backup for Form B near `s₃ = 1` (the actual backup pole is
   `s₃ = -1`).
4. Constructive arbitrary-dimension complex PSD upper-triangular Cholesky decomposition
   (`exists_upperTriangular_cholesky`), establishing multi-qubit Form B universality in Appendix A
   (Eqs. (A.1)–(A.3)) using `4^n` real coordinates, plus explicit one-qubit and two-qubit matches.
-/

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.TMatForm14

open Matrix
open Qatlib.Papers.AltTMatrix14.Coordinates
open scoped BigOperators ComplexOrder Matrix

/-! ## Section 1: Determinants, purity, and Bloch-ball admissibility -/

/-- Exact determinant of the Stokes density matrix of Eq. (13):
`det(ρ(s)) = (1 - (s₁² + s₂² + s₃²)) / 4`. -/
public theorem det_stokesDensity (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).det =
      (((1 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [stokesDensity]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- A Stokes density matrix (Eq. (13)) is positive semidefinite if and only if its Bloch vector
satisfies `s₁² + s₂² + s₃² ≤ 1` (Eq. (14)). -/
public theorem stokesDensity_posSemidef_iff (s1 s2 s3 : ℝ) :
    (stokesDensity s1 s2 s3).PosSemidef ↔ StokesAdmissible s1 s2 s3 := by
  constructor
  · intro hpsd
    have hdet : 0 ≤ (stokesDensity s1 s2 s3).det := hpsd.det_nonneg
    rw [det_stokesDensity] at hdet
    have hreal : (0 : ℝ) ≤ (1 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)) / 4 := by
      exact_mod_cast hdet
    unfold StokesAdmissible
    linarith
  · intro hadm
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨stokesDensity_isHermitian s1 s2 s3, fun x => ?_⟩
    set a : ℝ := (x 0).re
    set b : ℝ := (x 0).im
    set c : ℝ := (x 1).re
    set d : ℝ := (x 1).im
    have hx0 : x 0 = (a : ℂ) + Complex.I * (b : ℂ) := by
      apply Complex.ext <;> simp [a, b]
    have hx1 : x 1 = (c : ℂ) + Complex.I * (d : ℂ) := by
      apply Complex.ext <;> simp [c, d]
    have hq : star x ⬝ᵥ (stokesDensity s1 s2 s3).mulVec x =
        (((1 + s3) * (a ^ 2 + b ^ 2) + (1 - s3) * (c ^ 2 + d ^ 2) +
          2 * s1 * (a * c + b * d) + 2 * s2 * (a * d - b * c)) / 2 : ℝ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, stokesDensity,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        hx0, hx1, Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hq]
    have hnonneg :
        0 ≤ ((1 + s3) * (a ^ 2 + b ^ 2) + (1 - s3) * (c ^ 2 + d ^ 2) +
          2 * s1 * (a * c + b * d) + 2 * s2 * (a * d - b * c)) / 2 := by
      unfold StokesAdmissible at hadm
      have hsq1 : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 =
          (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
      have h1ms3 : 0 ≤ 1 - s3 := by nlinarith
      have h1ps3 : 0 ≤ 1 + s3 := by nlinarith
      by_cases hp : 1 + s3 = 0
      · have hs3 : s3 = -1 := by linarith
        have hs12 : s1 = 0 ∧ s2 = 0 := by
          have : s1 ^ 2 + s2 ^ 2 ≤ 0 := by nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
        rw [hs3, hs12.1, hs12.2]
        nlinarith
      · have hppos : 0 < 1 + s3 := lt_of_le_of_ne h1ps3 (Ne.symm hp)
        have hcomp :
            (1 + s3) * ((1 + s3) * (a ^ 2 + b ^ 2) + (1 - s3) * (c ^ 2 + d ^ 2) +
              2 * s1 * (a * c + b * d) + 2 * s2 * (a * d - b * c)) =
            ((1 + s3) * a + s1 * c + s2 * d) ^ 2 +
            ((1 + s3) * b + s1 * d - s2 * c) ^ 2 +
            (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) * (c ^ 2 + d ^ 2) := by ring
        have hrhs : 0 ≤ ((1 + s3) * a + s1 * c + s2 * d) ^ 2 +
            ((1 + s3) * b + s1 * d - s2 * c) ^ 2 +
            (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) * (c ^ 2 + d ^ 2) := by
          have hrem : 0 ≤ 1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2 := by linarith
          have hcd : 0 ≤ c ^ 2 + d ^ 2 := by positivity
          nlinarith [sq_nonneg ((1 + s3) * a + s1 * c + s2 * d),
            sq_nonneg ((1 + s3) * b + s1 * d - s2 * c), mul_nonneg hrem hcd]
        nlinarith
    exact_mod_cast hnonneg

/-- Helper: real denominator `t₁² + t₂² + t₃² + t₄²` is nonzero iff at least one parameter is
nonzero. -/
public theorem tDenom_ne_zero_iff (t1 t2 t3 t4 : ℝ) :
    tDenom t1 t2 t3 t4 ≠ 0 ↔ t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 ≠ 0 := by
  have hcast : tDenom t1 t2 t3 t4 = ((t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 : ℝ) : ℂ) := by
    simp [tDenom]
  rw [hcast, Complex.ofReal_ne_zero]

/-- Exact determinant of the Form A density matrix of Eq. (6):
`det(ρ_A) = (t₁ t₂)² / (t₁² + t₂² + t₃² + t₄²)²`. -/
public theorem det_rhoA (t1 t2 t3 t4 : ℝ) :
    (rhoA t1 t2 t3 t4).det =
      ((t1 : ℂ) ^ 2 * (t2 : ℂ) ^ 2) / (tDenom t1 t2 t3 t4) ^ 2 := by
  rw [rhoA_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    tOff, tOffBar]
  ring_nf
  simp [Complex.I_sq]

/-- Exact determinant of the Form B density matrix of Eq. (8):
`det(ρ_B) = (t₁ t₂)² / (t₁² + t₂² + t₃² + t₄²)²`. -/
public theorem det_rhoB (t1 t2 t3 t4 : ℝ) :
    (rhoB t1 t2 t3 t4).det =
      ((t1 : ℂ) ^ 2 * (t2 : ℂ) ^ 2) / (tDenom t1 t2 t3 t4) ^ 2 := by
  rw [rhoB_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    tOff, tOffBar]
  ring_nf
  simp [Complex.I_sq]

/-- Exact determinant of the Form C density matrix generated by Eq. (9):
`det(ρ_C) = t₂² (t₃² + t₄²) / (t₁² + t₂² + t₃² + t₄²)²`. -/
public theorem det_rhoC (t1 t2 t3 t4 : ℝ) :
    (rhoC t1 t2 t3 t4).det =
      ((t2 : ℂ) ^ 2 * ((t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2)) / (tDenom t1 t2 t3 t4) ^ 2 := by
  rw [rhoC_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    tOff, tOffBar]
  ring_nf
  simp [Complex.I_sq]

/-- Exact determinant of the Form D density matrix generated by Eq. (11):
`det(ρ_D) = t₂² (t₃² + t₄²) / (t₁² + t₂² + t₃² + t₄²)²`. -/
public theorem det_rhoD (t1 t2 t3 t4 : ℝ) :
    (rhoD t1 t2 t3 t4).det =
      ((t2 : ℂ) ^ 2 * ((t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2)) / (tDenom t1 t2 t3 t4) ^ 2 := by
  rw [rhoD_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    tOff, tOffBar]
  ring_nf
  simp [Complex.I_sq]

/-- Pure-state criterion for Forms A and B (Sec. 3.1): for nonzero parameters, `det(ρ_B) = 0` iff
`t₁ = 0` or `t₂ = 0`. -/
public theorem det_rhoB_eq_zero_iff {t1 t2 t3 t4 : ℝ}
    (hD : tDenom t1 t2 t3 t4 ≠ 0) :
    (rhoB t1 t2 t3 t4).det = 0 ↔ t1 = 0 ∨ t2 = 0 := by
  rw [det_rhoB, div_eq_zero_iff]
  have hD2 : (tDenom t1 t2 t3 t4) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  simp [hD2]

/-- Pure-state criterion for Forms C and D (Sec. 3.2–3.3, corrected for Eqs. (9)/(11)):
for nonzero parameters, `det(ρ_C) = 0` iff `t₂ = 0` or `t₃ = 0 ∧ t₄ = 0`. -/
public theorem det_rhoC_eq_zero_iff {t1 t2 t3 t4 : ℝ}
    (hD : tDenom t1 t2 t3 t4 ≠ 0) :
    (rhoC t1 t2 t3 t4).det = 0 ↔ t2 = 0 ∨ (t3 = 0 ∧ t4 = 0) := by
  rw [det_rhoC, div_eq_zero_iff]
  have hD2 : (tDenom t1 t2 t3 t4) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hsum : (t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2 = 0 ↔ t3 = 0 ∧ t4 = 0 := by
    have hcast : (t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2 = ((t3 ^ 2 + t4 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_eq_zero]
    constructor
    · intro h; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  simp [hD2, hsum]

/-! ## Section 2: Pole limits and exact Stokes inversion for all four forms -/

/-- Form A pole limit: setting `t₂ = 0` with `t₁² + t₃² + t₄² ≠ 0` gives the north pole
`|0⟩⟨0| = stokesDensity 0 0 1`. -/
public theorem rhoA_pole_t2_zero {t1 t3 t4 : ℝ} (h : t1 ^ 2 + t3 ^ 2 + t4 ^ 2 ≠ 0) :
    rhoA t1 0 t3 t4 = stokesDensity 0 0 1 := by
  have hD : (t1 : ℂ) ^ 2 + (t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  rw [rhoA_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesDensity, tDenom, hD]

/-- Form B pole limit (Eq. (15)): setting `t₂ = 0` with `t₁² + t₃² + t₄² ≠ 0` gives the south pole
`|1⟩⟨1| = stokesDensity 0 0 (-1)`. -/
public theorem rhoB_pole_t2_zero {t1 t3 t4 : ℝ} (h : t1 ^ 2 + t3 ^ 2 + t4 ^ 2 ≠ 0) :
    rhoB t1 0 t3 t4 = stokesDensity 0 0 (-1) := by
  have hD : (t1 : ℂ) ^ 2 + (t3 : ℂ) ^ 2 + (t4 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  rw [rhoB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesDensity, tDenom, hD]

/-- Form C pole limit (Eq. (19)): setting `t₃ = t₄ = 0` with `t₁² + t₂² ≠ 0` gives the south pole
`|1⟩⟨1| = stokesDensity 0 0 (-1)`. -/
public theorem rhoC_pole_t34_zero {t1 t2 : ℝ} (h : t1 ^ 2 + t2 ^ 2 ≠ 0) :
    rhoC t1 t2 0 0 = stokesDensity 0 0 (-1) := by
  have hD : (t1 : ℂ) ^ 2 + (t2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  rw [rhoC_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesDensity, tDenom, tOff, tOffBar, hD]

/-- Form D pole limit (repaired Eq. (23) for Eq. (11)): setting `t₃ = t₄ = 0` with `t₁² + t₂² ≠ 0`
gives the north pole `|0⟩⟨0| = stokesDensity 0 0 1` (contrary to the printed `|1⟩⟨1|` in Eq. (23)). -/
public theorem rhoD_pole_t34_zero {t1 t2 : ℝ} (h : t1 ^ 2 + t2 ^ 2 ≠ 0) :
    rhoD t1 t2 0 0 = stokesDensity 0 0 1 := by
  have hD : (t1 : ℂ) ^ 2 + (t2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  rw [rhoD_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesDensity, tDenom, tOff, tOffBar, hD]

/-- Form A Stokes starting values: for `1 - s₃ ≠ 0`, setting
`t₁² = ((1 - ‖s‖²) / (1 - s₃)²) t₂²`, `t₃ = (s₁ / (1 - s₃)) t₂`, `t₄ = (s₂ / (1 - s₃)) t₂`
reproduces `stokesDensity s₁ s₂ s₃`. -/
public theorem rhoA_eq_stokesDensity_of_startingValues
    (s1 s2 s3 t1 t2 t3 t4 : ℝ)
    (hden : 1 - s3 ≠ 0) (ht2 : t2 ≠ 0)
    (ht1 : t1 ^ 2 = ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) ^ 2) * t2 ^ 2)
    (ht3 : t3 = (s1 / (1 - s3)) * t2)
    (ht4 : t4 = (s2 / (1 - s3)) * t2) :
    rhoA t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  have hdenC : (1 - (s3 : ℂ)) ≠ 0 := by exact_mod_cast hden
  have ht2C : (t2 : ℂ) ≠ 0 := by exact_mod_cast ht2
  have ht1C : (t1 : ℂ) ^ 2 =
      ((1 - (s3 : ℂ) ^ 2 - (s1 : ℂ) ^ 2 - (s2 : ℂ) ^ 2) / (1 - (s3 : ℂ)) ^ 2) * (t2 : ℂ) ^ 2 := by
    exact_mod_cast ht1
  have ht3C : (t3 : ℂ) = ((s1 : ℂ) / (1 - (s3 : ℂ))) * (t2 : ℂ) := by exact_mod_cast ht3
  have ht4C : (t4 : ℂ) = ((s2 : ℂ) / (1 - (s3 : ℂ))) * (t2 : ℂ) := by exact_mod_cast ht4
  have hdenom : tDenom t1 t2 t3 t4 = (2 / (1 - (s3 : ℂ))) * (t2 : ℂ) ^ 2 := by
    unfold tDenom
    rw [ht1C, ht3C, ht4C]
    field_simp [hdenC]
    ring
  rw [rhoA_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stokesDensity, hdenom, ht1C, ht3C, ht4C]
    field_simp [hdenC, ht2C]
    ring
  · simp [stokesDensity, tOffBar, hdenom, ht3C, ht4C]
    field_simp [hdenC, ht2C]
  · simp [stokesDensity, tOff, hdenom, ht3C, ht4C]
    field_simp [hdenC, ht2C]
  · simp [stokesDensity, hdenom]
    field_simp [hdenC, ht2C]

/-- Repaired Form C Stokes starting values (matching Eq. (9) where the off-diagonal carries `t₁`,
fixing the `t₁ ↔ t₂` swap of Eqs. (20)–(22)): valid off the vertical axis `s₁² + s₂² ≠ 0`. -/
public theorem rhoC_eq_stokesDensity_of_startingValues
    (s1 s2 s3 t1 t2 t3 t4 : ℝ)
    (hxy : s1 ^ 2 + s2 ^ 2 ≠ 0) (h1ps3 : 1 + s3 ≠ 0)
    (ht3 : t3 = s1) (ht4 : t4 = s2)
    (ht1 : t1 = (s1 ^ 2 + s2 ^ 2) / (1 + s3))
    (ht2 : t2 ^ 2 = (s1 ^ 2 + s2 ^ 2) * (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (1 + s3) ^ 2) :
    rhoC t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  have hxyC : ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hxy
  have h1ps3C : (1 + (s3 : ℂ)) ≠ 0 := by exact_mod_cast h1ps3
  have ht3C : (t3 : ℂ) = (s1 : ℂ) := by exact_mod_cast ht3
  have ht4C : (t4 : ℂ) = (s2 : ℂ) := by exact_mod_cast ht4
  have ht1C : (t1 : ℂ) = ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) / (1 + (s3 : ℂ)) := by exact_mod_cast ht1
  have ht2C : (t2 : ℂ) ^ 2 =
      ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) * (1 - (s1 : ℂ) ^ 2 - (s2 : ℂ) ^ 2 - (s3 : ℂ) ^ 2) /
        (1 + (s3 : ℂ)) ^ 2 := by exact_mod_cast ht2
  have hdenom : tDenom t1 t2 t3 t4 = 2 * ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) / (1 + (s3 : ℂ)) := by
    unfold tDenom
    rw [ht1C, ht2C, ht3C, ht4C]
    field_simp [h1ps3C]
    ring
  rw [rhoC_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stokesDensity, hdenom, ht3C, ht4C]
    field_simp [hxyC, h1ps3C]
  · simp [stokesDensity, tOffBar, hdenom, ht1C, ht3C, ht4C]
    field_simp [hxyC, h1ps3C]
  · simp [stokesDensity, tOff, hdenom, ht1C, ht3C, ht4C]
    field_simp [hxyC, h1ps3C]
  · simp [stokesDensity, hdenom, ht1C, ht2C]
    field_simp [hxyC, h1ps3C]
    ring

/-- Repaired Form D Stokes starting values (matching Eq. (11) where the off-diagonal carries `t₁`,
fixing Eqs. (24)–(26)): valid off the vertical axis `s₁² + s₂² ≠ 0`. -/
public theorem rhoD_eq_stokesDensity_of_startingValues
    (s1 s2 s3 t1 t2 t3 t4 : ℝ)
    (hxy : s1 ^ 2 + s2 ^ 2 ≠ 0) (h1ms3 : 1 - s3 ≠ 0)
    (ht3 : t3 = s1) (ht4 : t4 = -s2)
    (ht1 : t1 = (s1 ^ 2 + s2 ^ 2) / (1 - s3))
    (ht2 : t2 ^ 2 = (s1 ^ 2 + s2 ^ 2) * (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (1 - s3) ^ 2) :
    rhoD t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  have hxyC : ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hxy
  have h1ms3C : (1 - (s3 : ℂ)) ≠ 0 := by exact_mod_cast h1ms3
  have ht3C : (t3 : ℂ) = (s1 : ℂ) := by exact_mod_cast ht3
  have ht4C : (t4 : ℂ) = -(s2 : ℂ) := by exact_mod_cast ht4
  have ht1C : (t1 : ℂ) = ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) / (1 - (s3 : ℂ)) := by exact_mod_cast ht1
  have ht2C : (t2 : ℂ) ^ 2 =
      ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) * (1 - (s1 : ℂ) ^ 2 - (s2 : ℂ) ^ 2 - (s3 : ℂ) ^ 2) /
        (1 - (s3 : ℂ)) ^ 2 := by exact_mod_cast ht2
  have hdenom : tDenom t1 t2 t3 t4 = 2 * ((s1 : ℂ) ^ 2 + (s2 : ℂ) ^ 2) / (1 - (s3 : ℂ)) := by
    unfold tDenom
    rw [ht1C, ht2C, ht3C, ht4C]
    field_simp [h1ms3C]
    ring
  rw [rhoD_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stokesDensity, hdenom, ht1C, ht2C]
    field_simp [hxyC, h1ms3C]
    ring
  · simp [stokesDensity, tOff, hdenom, ht1C, ht3C, ht4C]
    field_simp [hxyC, h1ms3C]
    ring
  · simp [stokesDensity, tOffBar, hdenom, ht1C, ht3C, ht4C]
    field_simp [hxyC, h1ms3C]
  · simp [stokesDensity, hdenom, ht3C, ht4C]
    field_simp [hxyC, h1ms3C]

/-- Surjectivity of Form A onto the entire qubit Bloch ball (Sec. 2 & Sec. 3.1). -/
public theorem rhoA_surjective_bloch {s1 s2 s3 : ℝ} (hs : StokesAdmissible s1 s2 s3) :
    ∃ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 ∧ rhoA t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  by_cases h : 1 - s3 = 0
  · have hs3 : s3 = 1 := by linarith
    have hs1 : s1 = 0 := by unfold StokesAdmissible at hs; nlinarith
    have hs2 : s2 = 0 := by unfold StokesAdmissible at hs; nlinarith
    refine ⟨1, 0, 0, 0, ?_, ?_⟩
    · rw [tDenom_ne_zero_iff]; norm_num
    · rw [hs1, hs2, hs3]; exact rhoA_pole_t2_zero (by norm_num)
  · have hrad : 0 ≤ (1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) ^ 2 := by
      unfold StokesAdmissible at hs
      exact div_nonneg (by linarith) (sq_nonneg _)
    refine ⟨Real.sqrt ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) ^ 2), 1,
      s1 / (1 - s3), s2 / (1 - s3), ?_, ?_⟩
    · rw [tDenom_ne_zero_iff]; nlinarith [sq_nonneg (Real.sqrt ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) ^ 2)),
        sq_nonneg (s1 / (1 - s3)), sq_nonneg (s2 / (1 - s3))]
    · exact rhoA_eq_stokesDensity_of_startingValues s1 s2 s3 _ 1 _ _ h one_ne_zero
        (by rw [Real.sq_sqrt hrad]; ring) (by ring) (by ring)

/-- Surjectivity of Form B onto the entire qubit Bloch ball (Sec. 2 & Sec. 3.1). -/
public theorem rhoB_surjective_bloch {s1 s2 s3 : ℝ} (hs : StokesAdmissible s1 s2 s3) :
    ∃ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 ∧ rhoB t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  by_cases h : 1 + s3 = 0
  · have hs3 : s3 = -1 := by linarith
    have hs1 : s1 = 0 := by unfold StokesAdmissible at hs; nlinarith
    have hs2 : s2 = 0 := by unfold StokesAdmissible at hs; nlinarith
    refine ⟨1, 0, 0, 0, ?_, ?_⟩
    · rw [tDenom_ne_zero_iff]; norm_num
    · rw [hs1, hs2, hs3]; exact rhoB_pole_t2_zero (by norm_num)
  · have hrad : 0 ≤ (1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 + s3) ^ 2 := by
      unfold StokesAdmissible at hs
      exact div_nonneg (by linarith) (sq_nonneg _)
    refine ⟨Real.sqrt ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 + s3) ^ 2), 1,
      s1 / (1 + s3), -(s2 / (1 + s3)), ?_, ?_⟩
    · rw [tDenom_ne_zero_iff]; nlinarith [sq_nonneg (Real.sqrt ((1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 + s3) ^ 2)),
        sq_nonneg (s1 / (1 + s3)), sq_nonneg (-(s2 / (1 + s3)))]
    · exact rhoB_eq_stokesDensity_of_startingValues s1 s2 s3 _ 1 _ _ h one_ne_zero
        (by rw [Real.sq_sqrt hrad]; ring) (by ring) (by ring)

/-- Surjectivity of Form C onto the entire qubit Bloch ball (including the vertical axis
`s₁ = s₂ = 0`). -/
public theorem rhoC_surjective_bloch {s1 s2 s3 : ℝ} (hs : StokesAdmissible s1 s2 s3) :
    ∃ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 ∧ rhoC t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  by_cases hxy : s1 ^ 2 + s2 ^ 2 = 0
  · have hs1 : s1 = 0 := by nlinarith
    have hs2 : s2 = 0 := by nlinarith
    have h1ms3 : 0 ≤ 1 - s3 := by unfold StokesAdmissible at hs; nlinarith
    have h1ps3 : 0 ≤ 1 + s3 := by unfold StokesAdmissible at hs; nlinarith
    refine ⟨0, Real.sqrt (1 - s3), Real.sqrt (1 + s3), 0, ?_, ?_⟩
    · rw [tDenom_ne_zero_iff, Real.sq_sqrt h1ms3, Real.sq_sqrt h1ps3]; norm_num
    · rw [hs1, hs2, rhoC_eq]
      have hsq1 : ((Real.sqrt (1 - s3) : ℝ) : ℂ) ^ 2 = ((1 - s3 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt h1ms3
      have hsq2 : ((Real.sqrt (1 + s3) : ℝ) : ℂ) ^ 2 = ((1 + s3 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt h1ps3
      have hd : tDenom 0 (Real.sqrt (1 - s3)) (Real.sqrt (1 + s3)) 0 = 2 := by
        simp only [tDenom, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero,
          hsq1, hsq2]
        push_cast; ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [stokesDensity, hd, hsq1, hsq2]
  · have h1ps3 : 1 + s3 ≠ 0 := by
      intro h
      unfold StokesAdmissible at hs
      have hs3 : s3 = -1 := by linarith
      have hle : s1 ^ 2 + s2 ^ 2 ≤ 0 := by nlinarith
      have hge : 0 ≤ s1 ^ 2 + s2 ^ 2 := by positivity
      exact hxy (le_antisymm hle hge)
    have hrad : 0 ≤ (s1 ^ 2 + s2 ^ 2) * (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (1 + s3) ^ 2 := by
      unfold StokesAdmissible at hs
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
    refine ⟨(s1 ^ 2 + s2 ^ 2) / (1 + s3),
      Real.sqrt ((s1 ^ 2 + s2 ^ 2) * (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (1 + s3) ^ 2), s1, s2, ?_, ?_⟩
    · rw [tDenom_ne_zero_iff]
      have hpos : 0 < s1 ^ 2 + s2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      nlinarith [sq_nonneg ((s1 ^ 2 + s2 ^ 2) / (1 + s3)),
        sq_nonneg (Real.sqrt ((s1 ^ 2 + s2 ^ 2) * (1 - s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (1 + s3) ^ 2))]
    · exact rhoC_eq_stokesDensity_of_startingValues s1 s2 s3 _ _ s1 s2 hxy h1ps3 rfl rfl rfl
        (Real.sq_sqrt hrad)

/-- Surjectivity of Form D onto the entire qubit Bloch ball (via basis-swap conjugacy from
Form C). -/
public theorem rhoD_surjective_bloch {s1 s2 s3 : ℝ} (hs : StokesAdmissible s1 s2 s3) :
    ∃ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 ∧ rhoD t1 t2 t3 t4 = stokesDensity s1 s2 s3 := by
  have hs' : StokesAdmissible s1 (-s2) (-s3) := by
    unfold StokesAdmissible at hs ⊢; nlinarith
  obtain ⟨t1, t2, t3, t4, hD, hC⟩ := rhoC_surjective_bloch hs'
  refine ⟨t1, t2, t3, t4, hD, ?_⟩
  rw [rhoD_eq_swap_conj_rhoC, hC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, stokesDensity, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-! ## Section 3: Pole complementarity and Erratum `e003` (p. 5 backup remark) -/

/-- Complementarity of Form A and Form B starting-value denominators: at every point in the Bloch
ball, `max (1 - s₃) (1 + s₃) ≥ 1`, so at least one of Form A (`1 - s₃`) or Form B (`1 + s₃`)
stays strictly bounded away from its pole singularity. -/
public theorem formA_formB_complementary_denominators (s3 : ℝ) :
    1 ≤ max (1 - s3) (1 + s3) := by
  rcases le_total s3 0 with h | h
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

/-- On the lower hemisphere `s₃ ≤ 0`, Form A's starting-value ratios are uniformly bounded by 1:
`(t₁/t₂)² ≤ 1`, `|t₃/t₂| ≤ 1`, and `|t₄/t₂| ≤ 1`. -/
public theorem formA_bounded_on_lower_hemisphere {s1 s2 s3 : ℝ}
    (hs : StokesAdmissible s1 s2 s3) (hs3 : s3 ≤ 0) :
    (1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 - s3) ^ 2 ≤ 1 ∧
      |s1 / (1 - s3)| ≤ 1 ∧ |s2 / (1 - s3)| ≤ 1 := by
  unfold StokesAdmissible at hs
  have h1 : 1 ≤ 1 - s3 := by linarith
  have hpos : 0 < 1 - s3 := by linarith
  have h1sq : (1 - s3) ^ 2 = 1 - 2 * s3 + s3 ^ 2 := by ring
  refine ⟨(div_le_one (sq_pos_of_pos hpos)).2 (by nlinarith), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- On the upper hemisphere `0 ≤ s₃`, Form B's starting-value ratios are uniformly bounded by 1:
`(t₁/t₂)² ≤ 1`, `|t₃/t₂| ≤ 1`, and `|t₄/t₂| ≤ 1`. -/
public theorem formB_bounded_on_upper_hemisphere {s1 s2 s3 : ℝ}
    (hs : StokesAdmissible s1 s2 s3) (hs3 : 0 ≤ s3) :
    (1 - s3 ^ 2 - s1 ^ 2 - s2 ^ 2) / (1 + s3) ^ 2 ≤ 1 ∧
      |s1 / (1 + s3)| ≤ 1 ∧ |-(s2 / (1 + s3))| ≤ 1 := by
  unfold StokesAdmissible at hs
  have h1 : 1 ≤ 1 + s3 := by linarith
  have hpos : 0 < 1 + s3 := by linarith
  refine ⟨(div_le_one (sq_pos_of_pos hpos)).2 (by nlinarith), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_neg, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Confirmed Erratum `e003` (arXiv:1407.7843v2, p. 5, "Further Remarks"): the paper asserts
that "if one chooses to employ Form B in the MLE process, then Form A serves as a backup in the
vicinity of `s₃ = 1`." In fact, the poles are reversed:
1. At `s = (0, 0, 1)`, Form B is nonsingular (`1 + s₃ = 2`, realized with `t₂ = 1 ≠ 0`), while
   every Form A realization forces `t₂ = 0` (`1 - s₃ = 0`, Form A's own singular pole).
2. At `s = (0, 0, -1)`, every Form B realization forces `t₂ = 0` (`1 + s₃ = 0`, Form B's singular
   pole), while Form A is nonsingular (`1 - s₃ = 2`, realized with `t₂ = 1 ≠ 0`). -/
public theorem erratum_e003_backup_pole_swapped :
    (rhoB 0 1 0 0 = stokesDensity 0 0 1 ∧
      ∀ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 →
        rhoA t1 t2 t3 t4 = stokesDensity 0 0 1 → t2 = 0) ∧
    (rhoA 0 1 0 0 = stokesDensity 0 0 (-1) ∧
      ∀ t1 t2 t3 t4 : ℝ, tDenom t1 t2 t3 t4 ≠ 0 →
        rhoB t1 t2 t3 t4 = stokesDensity 0 0 (-1) → t2 = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact rhoB_eq_stokesDensity_of_startingValues 0 0 1 0 1 0 0 (by norm_num) one_ne_zero
      (by norm_num) (by norm_num) (by norm_num)
  · intro t1 t2 t3 t4 hD hEq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hEq
    rw [rhoA_eq] at h11
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      stokesDensity, sub_self, zero_div, Complex.ofReal_zero] at h11
    have ht2 : (t2 : ℂ) ^ 2 = 0 := (div_eq_zero_iff.mp h11).resolve_right hD
    exact_mod_cast sq_eq_zero_iff.mp ht2
  · exact rhoA_eq_stokesDensity_of_startingValues 0 0 (-1) 0 1 0 0 (by norm_num) one_ne_zero
      (by norm_num) (by norm_num) (by norm_num)
  · intro t1 t2 t3 t4 hD hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hEq
    rw [rhoB_eq] at h00
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, stokesDensity,
      add_neg_cancel, zero_div, Complex.ofReal_zero] at h00
    have ht2 : (t2 : ℂ) ^ 2 = 0 := (div_eq_zero_iff.mp h00).resolve_right hD
    exact_mod_cast sq_eq_zero_iff.mp ht2

/-! ## Section 4: Appendix A multi-qubit Form B Cholesky universality (Eqs. (A.1)–(A.3)) -/

/-- Predicate: a square complex matrix is upper triangular with real diagonal entries
(the multi-qubit Form B structure of Appendix A, Eq. (A.1)). -/
public def IsUpperTriRealDiag {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, j < i → T i j = 0) ∧ (∀ i : Fin d, (T i i).im = 0)

/-- The decoded Form B coordinate matrix `chartMatrix u` is always upper triangular with real
diagonal entries (Eq. (A.1)). -/
public theorem chartMatrix_isUpperTriRealDiag {d : ℕ} (u : TCoordinate d → ℝ) :
    IsUpperTriRealDiag (chartMatrix u) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hnotlt : ¬ (i < j) := not_lt_of_gt hij
    have hne : i ≠ j := ne_of_gt hij
    simp [chartMatrix, hnotlt, hne]
  · simp [chartMatrix]

/-- For every nonzero coordinate vector `u`, the normalized Form B matrix
`normalized (chartMatrix u)` is a valid density matrix (Hermitian, positive semidefinite,
and trace one). -/
public theorem normalized_chartMatrix_density {d : ℕ} (u : TCoordinate d → ℝ) (hu : u ≠ 0) :
    (normalized (chartMatrix u)).IsHermitian ∧
      (normalized (chartMatrix u)).PosSemidef ∧
      (normalized (chartMatrix u)).trace = 1 := by
  have hT : chartMatrix u ≠ 0 := by
    intro h0
    apply hu
    apply chart_matrix_injective d
    have hzero : chartMatrix (0 : TCoordinate d → ℝ) = 0 := by
      ext i j
      by_cases hlt : i < j
      · apply Complex.ext <;> simp [chartMatrix, hlt]
      · by_cases heq : i = j
        · subst heq; apply Complex.ext <;> simp [chartMatrix]
        · simp [chartMatrix, hlt, heq]
    exact h0.trans hzero.symm
  have htr_ne : ((chartMatrix u)ᴴ * chartMatrix u).trace ≠ 0 :=
    trace_conjTranspose_mul_self_ne_zero _ hT
  have htr_nonneg : 0 ≤ ((chartMatrix u)ᴴ * chartMatrix u).trace :=
    trace_conjTranspose_mul_self_nonneg _
  have htr_re_pos : 0 < ((chartMatrix u)ᴴ * chartMatrix u).trace.re := by
    have hre := (Complex.nonneg_iff.mp htr_nonneg).1
    have him := (Complex.nonneg_iff.mp htr_nonneg).2.symm
    rcases lt_or_eq_of_le hre with hpos | hzero
    · exact hpos
    · exfalso; exact htr_ne (Complex.ext hzero.symm him)
  have hinv_eq : (((chartMatrix u)ᴴ * chartMatrix u).trace)⁻¹ =
      ((((chartMatrix u)ᴴ * chartMatrix u).trace.re)⁻¹ : ℝ) := by
    have him := (Complex.nonneg_iff.mp htr_nonneg).2.symm
    have htr_eq : ((chartMatrix u)ᴴ * chartMatrix u).trace =
        (((chartMatrix u)ᴴ * chartMatrix u).trace.re : ℂ) := Complex.ext rfl him
    conv_lhs => rw [htr_eq]
    rw [← Complex.ofReal_inv]
  have hpsd : (normalized (chartMatrix u)).PosSemidef := by
    rw [normalized, hinv_eq]
    have hreal : ((((chartMatrix u)ᴴ * chartMatrix u).trace.re⁻¹ : ℝ) : ℂ) •
        ((chartMatrix u)ᴴ * chartMatrix u) =
        (((chartMatrix u)ᴴ * chartMatrix u).trace.re⁻¹ : ℝ) •
        ((chartMatrix u)ᴴ * chartMatrix u) := by
      ext i j; simp [Complex.real_smul]
    rw [hreal]
    exact (posSemidef_conjTranspose_mul_self (chartMatrix u)).smul (inv_nonneg.mpr htr_re_pos.le)
  exact ⟨hpsd.isHermitian, hpsd, trace_normalized_eq_one_of_ne_zero _ hT⟩

/-- Scale invariance of the normalized Form B chart: multiplying all real coordinates by any
nonzero real scalar `c` leaves `normalized (chartMatrix u)` unchanged. -/
public theorem normalized_chartMatrix_smul {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (u : TCoordinate d → ℝ) :
    normalized (chartMatrix (fun k => c * u k)) = normalized (chartMatrix u) := by
  have hscale : chartMatrix (fun k => c * u k) = (c : ℂ) • chartMatrix u := by
    ext i j
    by_cases hlt : i < j
    · apply Complex.ext <;> simp [chartMatrix, hlt]
    · by_cases heq : i = j
      · subst heq; apply Complex.ext <;> simp [chartMatrix]
      · simp [chartMatrix, hlt, heq]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hc2 : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hcC
  rw [normalized, normalized, hscale]
  have hgram : ((c : ℂ) • chartMatrix u)ᴴ * ((c : ℂ) • chartMatrix u) =
      ((c : ℂ) ^ 2) • ((chartMatrix u)ᴴ * chartMatrix u) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq]
  rw [hgram, Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  congr 1
  field_simp [hc2]

/-- Helper: every entry of a positive semidefinite complex matrix with zero diagonal entry `A 0 0`
has zero first row `A 0 j = 0`. -/
private theorem psd_row_zero_of_diag_zero {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : A.PosSemidef) (h00 : A 0 0 = 0) (j : Fin d) : A 0 j.succ = 0 := by
  by_contra hne
  set z : ℂ := A 0 j.succ
  set b : ℝ := (A j.succ j.succ).re
  have hb_nonneg : 0 ≤ A j.succ j.succ := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single j.succ 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
  have hb_im : (A j.succ j.succ).im = 0 := (Complex.nonneg_iff.mp hb_nonneg).2.symm
  have hsym : A j.succ 0 = star z := by
    have hH := congrArg (fun M => M j.succ 0) hA.isHermitian
    simpa [Matrix.conjTranspose_apply, z] using hH.symm
  set t : ℝ := (b + 1) / Complex.normSq z
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  let x : Fin (d + 1) → ℂ :=
    -(t : ℂ) • Pi.single 0 z + Pi.single j.succ (1 : ℂ)
  have hquad_nonneg : 0 ≤ star x ⬝ᵥ A.mulVec x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  have hquad_val : star x ⬝ᵥ A.mulVec x =
      ((b - 2 * t * Complex.normSq z : ℝ) : ℂ) := by
    have h0ne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hx0 : x 0 = -(t : ℂ) * z := by simp [x, h0ne]
    have hxj : x j.succ = 1 := by simp [x, h0ne.symm]
    have hx_other : ∀ k : Fin (d + 1), k ≠ 0 → k ≠ j.succ → x k = 0 := by
      intro k hk0 hkj; simp [x, hk0, hkj]
    have hmul : ∀ i : Fin (d + 1), (A.mulVec x) i = A i 0 * x 0 + A i j.succ * x j.succ := by
      intro i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, A i k.succ * x k.succ = A i j.succ * x j.succ := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
          have hkjs : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
          simp [hx_other k.succ hk0 hkjs]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [htail]
    have hdot : star x ⬝ᵥ A.mulVec x =
        star (x 0) * (A.mulVec x 0) + star (x j.succ) * (A.mulVec x j.succ) := by
      rw [dotProduct, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, star x k.succ * A.mulVec x k.succ =
          star x j.succ * A.mulVec x j.succ := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
          have hkjs : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
          simp [Pi.star_apply, hx_other k.succ hk0 hkjs]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [htail]; rfl
    rw [hdot, hmul 0, hmul j.succ, hx0, hxj, h00, hsym]
    have hAjj : A j.succ j.succ = (b : ℂ) := Complex.ext rfl hb_im
    rw [hAjj]
    have hstar_z_mul : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) :=
      (Complex.normSq_eq_conj_mul_self (z := z)).symm
    change star (-(t : ℂ) * z) * (0 * (-(t : ℂ) * z) + z * 1) +
      star (1 : ℂ) * (star z * (-(t : ℂ) * z) + (b : ℂ) * 1) = _
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
      zero_mul, zero_add, mul_one, one_mul, star_one]
    calc
      -(t : ℂ) * (starRingEnd ℂ) z * z + ((starRingEnd ℂ) z * (-(t : ℂ) * z) + (b : ℂ)) =
          (b : ℂ) - 2 * (t : ℂ) * ((starRingEnd ℂ) z * z) := by ring
      _ = ((b - 2 * t * Complex.normSq z : ℝ) : ℂ) := by
            rw [hstar_z_mul]; push_cast; ring
  rw [hquad_val] at hquad_nonneg
  have hreal : 0 ≤ b - 2 * t * Complex.normSq z := by exact_mod_cast hquad_nonneg
  have ht_mul : t * Complex.normSq z = b + 1 := by
    dsimp [t]; field_simp [hns_pos.ne']
  have hb_ge : 0 ≤ b := (Complex.nonneg_iff.mp hb_nonneg).1
  linarith

/-- Helper: reconstruct the `TCoordinate (d + 1)` real coordinate map from a real top-left
diagonal entry `t`, a top-row vector `w : Fin d → ℂ`, and a sub-coordinate map `u : TCoordinate d → ℝ`. -/
private def consTCoord {d : ℕ} (t : ℝ) (w : Fin d → ℂ) (u : TCoordinate d → ℝ) :
    TCoordinate (d + 1) → ℝ
  | .inl i => Fin.cases t (fun k => u (.inl k)) i
  | .inr (⟨(i, j), hij⟩, bit) =>
      if h0 : i = 0 then
        let k : Fin d := j.pred (by intro hj0; rw [h0, hj0] at hij; exact lt_irrefl _ hij)
        if bit then (w k).im else (w k).re
      else
        let i' : Fin d := i.pred h0
        let j' : Fin d := j.pred (by intro hj0; rw [hj0] at hij; exact Nat.not_lt_zero _ hij)
        have hij' : i' < j' := by
          change i.val - 1 < j.val - 1
          have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
          have hij_val : i.val < j.val := hij
          omega
        u (.inr (⟨(i', j'), hij'⟩, bit))

/-- Block evaluation of `chartMatrix (consTCoord t w u)`. -/
private theorem chartMatrix_consTCoord {d : ℕ} (t : ℝ) (w : Fin d → ℂ)
    (u : TCoordinate d → ℝ) :
    chartMatrix (consTCoord t w u) 0 0 = (t : ℂ) ∧
    (∀ j : Fin d, chartMatrix (consTCoord t w u) 0 j.succ = w j) ∧
    (∀ i : Fin d, chartMatrix (consTCoord t w u) i.succ 0 = 0) ∧
    (∀ i j : Fin d, chartMatrix (consTCoord t w u) i.succ j.succ = chartMatrix u i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [chartMatrix, consTCoord]
  · intro j
    have hlt : (0 : Fin (d + 1)) < j.succ := Fin.succ_pos j
    apply Complex.ext <;> simp [chartMatrix, consTCoord, hlt]
  · intro i
    have hnotlt : ¬ (i.succ < 0) := not_lt_of_gt (Fin.succ_pos i)
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [chartMatrix, hnotlt, hne]
  · intro i j
    by_cases hlt : i < j
    · have hlts : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hlt
      apply Complex.ext <;>
        simp [chartMatrix, consTCoord, hlt, hlts, Fin.succ_ne_zero]
    · by_cases heq : i = j
      · subst heq
        apply Complex.ext <;> simp [chartMatrix, consTCoord]
      · have hnotlts : ¬ (i.succ < j.succ) := fun h => hlt (Fin.succ_lt_succ_iff.mp h)
        have hnes : i.succ ≠ j.succ := fun h => heq (Fin.succ_injective _ h)
        simp [chartMatrix, hlt, heq, hnotlts, hnes]

/-- Constructive arbitrary-dimension complex PSD upper-triangular Cholesky decomposition
(Appendix A, Eq. (A.1)): every `d × d` positive semidefinite complex matrix `A` admits a real
coordinate vector `u : TCoordinate d → ℝ` with nonnegative diagonal entries such that
`(chartMatrix u)ᴴ * (chartMatrix u) = A`. -/
public theorem exists_upperTriangular_cholesky :
    ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef →
      ∃ u : TCoordinate d → ℝ,
        (∀ i : Fin d, 0 ≤ u (.inl i)) ∧
        (chartMatrix u)ᴴ * chartMatrix u = A
  | 0, A, _ => by
      refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_⟩
      ext i j; exact Fin.elim0 i
  | d + 1, A, hA => by
      have ha_nonneg : 0 ≤ A 0 0 := by
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single 0 1)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
      set a : ℝ := (A 0 0).re
      have ha_ge : 0 ≤ a := (Complex.nonneg_iff.mp ha_nonneg).1
      have ha_im : (A 0 0).im = 0 := (Complex.nonneg_iff.mp ha_nonneg).2.symm
      have hA00 : A 0 0 = (a : ℂ) := Complex.ext rfl ha_im
      let v : Fin d → ℂ := fun j => A 0 j.succ
      let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => A i.succ j.succ
      have hH_col : ∀ i : Fin d, A i.succ 0 = star (v i) := by
        intro i
        have hH := congrArg (fun M => M i.succ 0) hA.isHermitian
        simpa [Matrix.conjTranspose_apply, v] using hH.symm
      by_cases ha0 : a = 0
      · have hA00_zero : A 0 0 = 0 := by rw [hA00, ha0]; simp
        have hv0 : ∀ j : Fin d, v j = 0 := fun j => psd_row_zero_of_diag_zero hA hA00_zero j
        have hB_psd : B.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun y => ?_⟩
          · ext i j
            have hH := congrArg (fun M => M i.succ j.succ) hA.isHermitian
            simpa [B, Matrix.conjTranspose_apply] using hH
          · let x : Fin (d + 1) → ℂ := Fin.cons 0 y
            have hq : 0 ≤ star x ⬝ᵥ A.mulVec x :=
              (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
            have hEq : star x ⬝ᵥ A.mulVec x = star y ⬝ᵥ B.mulVec y := by
              simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x, B]
            simpa [hEq] using hq
        obtain ⟨u', hu'_nonneg, hu'_eq⟩ := exists_upperTriangular_cholesky B hB_psd
        let u := consTCoord 0 (fun _ => 0) u'
        refine ⟨u, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [u, consTCoord]
          · simpa [u, consTCoord] using hu'_nonneg k
        · obtain ⟨h00, h0j, hi0, hij⟩ := chartMatrix_consTCoord 0 (fun _ => 0) u'
          ext i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
              u, h00, hi0, hA00_zero]
          · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
              u, h00, h0j, hi0, hv0 j', v]
          · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
              u, h00, h0j, hi0, hH_col i', hv0 i']
          · have hsub := congrArg (fun M => M i' j') hu'_eq
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
              u, h0j, hij, B] using hsub
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm ha0)
        set t : ℝ := Real.sqrt a
        have ht_pos : 0 < t := Real.sqrt_pos.mpr ha_pos
        have ht_sq : t ^ 2 = a := Real.sq_sqrt ha_ge
        let w : Fin d → ℂ := fun j => ((t⁻¹ : ℝ) : ℂ) * v j
        let S : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.of fun i j => B i j - star (w i) * w j
        have hS_psd : S.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun yf => ?_⟩
          · ext i j
            have hH := congrArg (fun M => M i.succ j.succ) hA.isHermitian
            have hB_H : star (B j i) = B i j := by
              simpa [B, Matrix.conjTranspose_apply] using hH
            simp [S, Matrix.conjTranspose_apply, hB_H, mul_comm]
          · set s : ℂ := ∑ j : Fin d, v j * yf j
            let x : Fin (d + 1) → ℂ := Fin.cons (-(((a⁻¹ : ℝ) : ℂ) * s)) yf
            have hq : 0 ≤ star x ⬝ᵥ A.mulVec x :=
              (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
            have hEq : star x ⬝ᵥ A.mulVec x = star yf ⬝ᵥ S.mulVec yf := by
              have hx_dot : star x ⬝ᵥ A.mulVec x =
                  star (x 0) * (A 0 0 * x 0 + s) +
                  ∑ i : Fin d, star (yf i) * (star (v i) * x 0 + (B.mulVec yf) i) := by
                simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Pi.star_apply, x,
                  Fin.cons_zero, Fin.cons_succ, B, v, s, hH_col, Matrix.of_apply]
              have hsum_v : ∑ i : Fin d, star (yf i) * (star (v i) * x 0) = star s * x 0 := by
                have hstar_s : star s = ∑ i : Fin d, star (yf i) * star (v i) := by
                  simp [s, star_sum, mul_comm]
                rw [hstar_s, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
              have hsum_w :
                  ∑ i : Fin d, star (yf i) * ∑ j : Fin d, (star (w i) * w j) * yf j =
                    ((a⁻¹ : ℝ) : ℂ) * (star s * s) := by
                have hw1 : ∀ i : Fin d,
                    ∑ j : Fin d, (star (w i) * w j) * yf j =
                      star (w i) * (((t⁻¹ : ℝ) : ℂ) * s) := by
                  intro i
                  have hre : ∑ j : Fin d, (star (w i) * w j) * yf j =
                      ∑ j : Fin d, star (w i) * (w j * yf j) :=
                    Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
                  rw [hre, ← Finset.mul_sum]
                  congr 1
                  simp only [w, s, Finset.mul_sum, mul_assoc]
                simp_rw [hw1]
                have hpull :
                    ∑ i : Fin d, star (yf i) * (star (w i) * (((t⁻¹ : ℝ) : ℂ) * s)) =
                      (((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (star s * s) := by
                  have hstar_s : star s = ∑ i : Fin d, star (yf i) * star (v i) := by
                    simp [s, star_sum, mul_comm]
                  have hrhs : (((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (star s * s) =
                      ∑ i : Fin d, (((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) *
                        ((star (yf i) * star (v i)) * s) := by
                    rw [hstar_s, Finset.sum_mul, Finset.mul_sum]
                  rw [hrhs]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal]
                  ring
                rw [hpull]
                congr 1
                have ht2 : t⁻¹ * t⁻¹ = a⁻¹ := by
                  rw [← mul_inv, ← sq, ht_sq]
                exact_mod_cast ht2
              have hS_dot : star yf ⬝ᵥ S.mulVec yf =
                  star yf ⬝ᵥ B.mulVec yf - ((a⁻¹ : ℝ) : ℂ) * (star s * s) := by
                have h1 : ∀ i : Fin d, (S.mulVec yf) i =
                    (B.mulVec yf) i - ∑ j : Fin d, (star (w i) * w j) * yf j := by
                  intro i
                  simp [Matrix.mulVec, dotProduct, S, sub_mul, Finset.sum_sub_distrib]
                calc
                  star yf ⬝ᵥ S.mulVec yf =
                      ∑ i : Fin d, star (yf i) * ((B.mulVec yf) i - ∑ j : Fin d, (star (w i) * w j) * yf j) := by
                    simp [dotProduct, h1]
                  _ = (∑ i : Fin d, star (yf i) * (B.mulVec yf) i) -
                      (∑ i : Fin d, star (yf i) * ∑ j : Fin d, (star (w i) * w j) * yf j) := by
                    simp_rw [mul_sub, Finset.sum_sub_distrib]
                  _ = star yf ⬝ᵥ B.mulVec yf - ((a⁻¹ : ℝ) : ℂ) * (star s * s) := by
                    rw [hsum_w]; rfl
              rw [hx_dot, hS_dot]
              have hsplit :
                  ∑ i : Fin d, star (yf i) * (star (v i) * x 0 + (B.mulVec yf) i) =
                    star s * x 0 + star yf ⬝ᵥ B.mulVec yf := by
                simp_rw [mul_add, Finset.sum_add_distrib, hsum_v]; rfl
              rw [hsplit, hA00]
              have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
              simp only [x, Fin.cons_zero, star_neg, star_mul', Complex.star_def,
                Complex.ofReal_inv]
              field_simp [haC]
              ring
            simpa [hEq] using hq
        obtain ⟨u', hu'_nonneg, hu'_eq⟩ := exists_upperTriangular_cholesky S hS_psd
        let u := consTCoord t w u'
        refine ⟨u, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun k => ?_) i
          · simpa [u, consTCoord] using ht_pos.le
          · simpa [u, consTCoord] using hu'_nonneg k
        · obtain ⟨h00, h0j, hi0, hij⟩ := chartMatrix_consTCoord t w u'
          have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
          have htsqC : (t : ℂ) * (t : ℂ) = (a : ℂ) := by
            have : (t : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast ht_sq
            simpa [sq] using this
          ext i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
              u, h00, hi0, hA00, htsqC]
          · dsimp only [u]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [Matrix.conjTranspose_apply, h00, h0j, hi0, star_zero, zero_mul,
              Finset.sum_const_zero, add_zero]
            simp only [w, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
            change (t : ℂ) * ((t : ℂ)⁻¹ * A 0 j'.succ) = A 0 j'.succ
            rw [← mul_assoc, mul_inv_cancel₀ htC, one_mul]
          · dsimp only [u]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [Matrix.conjTranspose_apply, h00, h0j, hi0, mul_zero,
              Finset.sum_const_zero, add_zero]
            simp only [w, star_mul', Complex.star_def, Complex.ofReal_inv,
              map_inv₀, Complex.conj_ofReal, hH_col i']
            rw [mul_comm ((t : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ htC, mul_one]
          · have hsub := congrArg (fun M => M i' j') hu'_eq
            have hS_ij : S i' j' = A i'.succ j'.succ - star (w i') * w j' := rfl
            dsimp only [u]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [Matrix.conjTranspose_apply, h0j, hij]
            have htail :
                ∑ k : Fin d, star (chartMatrix u' k i') * chartMatrix u' k j' =
                  A i'.succ j'.succ - star (w i') * w j' := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hS_ij] using hsub
            rw [htail]
            ring

/-- Multi-qubit Form B universality (Appendix A, Eq. (A.1)): every `n`-qubit density matrix
(`ρ.PosSemidef ∧ ρ.trace = 1`, of dimension `2^n`) is realized by `normalized (chartMatrix u)`
for some `4^n`-dimensional real coordinate vector `u : TCoordinate (2^n) → ℝ`. -/
public theorem exists_chartMatrix_normalized_eq (n : ℕ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ u : TCoordinate (2 ^ n) → ℝ,
      (∀ i : Fin (2 ^ n), 0 ≤ u (.inl i)) ∧
      normalized (chartMatrix u) = ρ := by
  obtain ⟨u, hnonneg, hgram⟩ := exists_upperTriangular_cholesky ρ hpsd
  refine ⟨u, hnonneg, ?_⟩
  rw [normalized, hgram, htr, inv_one, one_smul]

/-- Explicit 1-qubit match (Appendix A, Eq. (A.2)): `chartMatrix` at `d = 2` reproduces `formB`
with its 4 real parameters `t₂, t₁, t₃, t₄`. -/
public theorem chartMatrix_one_qubit_eq_formB (t1 t2 t3 t4 : ℝ) :
    let u : TCoordinate 2 → ℝ := fun c => match c with
      | .inl ⟨0, _⟩ => t2
      | .inl ⟨1, _⟩ => t1
      | .inr (_, false) => t3
      | .inr (_, true) => t4
    chartMatrix u = formB t1 t2 t3 t4 := by
  intro u
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [chartMatrix, formB, tOff, u]

/-- Explicit 2-qubit Form B structure (Appendix A, Eq. (A.3)): at `n = 2` (`d = 4`),
`TCoordinate 4` has `16` real coordinates and `chartMatrix u` is a `4 × 4` upper-triangular
matrix with real diagonal entries and 6 complex strict-upper entries. -/
public theorem chartMatrix_two_qubit_spec (u : TCoordinate 4 → ℝ) :
    Fintype.card (TCoordinate (2 ^ 2)) = 16 ∧
    IsUpperTriRealDiag (chartMatrix u) := by
  refine ⟨?_, chartMatrix_isUpperTriRealDiag u⟩
  simpa using qubit_coordinate_count 2

end QatlibQuantumMeasurement.Papers.TMatForm14
