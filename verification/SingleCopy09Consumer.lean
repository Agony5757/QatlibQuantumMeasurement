module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.SingleCopy09.StateRestorationAndTomography

open QatlibQuantumMeasurement.Papers.SingleCopy09
open scoped Matrix

/-- Theorem 1 (Sec. II): exact expected restoration time `T(ρ_A) = χ · d ≤ d²` for a 2-Schmidt qutrit state. -/
example :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    expectedRestoreTime p (3 : ℝ) p = (2 : ℝ) * 3 ∧
    expectedRestoreTime p (3 : ℝ) p ≤ (3 : ℝ) ^ 2 := by
  have hp : ∀ i : Fin 2, 0 < (![1 / 3, 2 / 3] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hsum : ∑ i : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  exact ⟨theorem1_expected_restore_time_eq hp hsum (by norm_num),
    theorem1_expected_restore_time_le_sq hp hsum (by norm_num) (by norm_num)⟩

/-- Coherent measurement oracle circuit (Sec. II–V): phase kickback `O_P (|v⟩ ⊗ |-⟩) = (2P - I)|v⟩ ⊗ |-⟩`. -/
example (P : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    coherentOracle P *ᵥ vecKron v minusKet = vecKron (((2 : ℂ) • P - 1) *ᵥ v) minusKet :=
  coherentOracle_phase_kickback P v

/-- Sec. III: POVM reduction to projective measurement via Stinespring dilation preserves norm and probability. -/
example (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) (i : Fin 2) :
    (ptraceA (ketBra (povmDilatedState A φ) (povmDilatedState A φ))) i i =
      hinner φ (((A i)ᴴ * A i) *ᵥ φ) :=
  povm_reduction_prob_eq A φ i

/-- Sec. IV: Jordan 2D plane Eqs. (5)–(8) and alternating-projections resource bound. -/
example :
    hinner (jordanPsi (1 / 4)) (jordanPsi (1 / 4)) = 1 ∧
    hinner (jordanPsiPerp (1 / 4)) (jordanPsiPerp (1 / 4)) = 1 ∧
    hinner (jordanPsi (1 / 4)) (jordanPsiPerp (1 / 4)) = 0 ∧
    ((Real.sqrt (1 / 4) : ℝ) : ℂ) • jordanPsi (1 / 4) -
        ((Real.sqrt (1 - 1 / 4) : ℝ) : ℂ) • jordanPsiPerp (1 / 4) = ![1, 0] ∧
    ((Real.sqrt (1 - 1 / 4) : ℝ) : ℂ) • jordanPsi (1 / 4) +
        ((Real.sqrt (1 / 4) : ℝ) : ℂ) • jordanPsiPerp (1 / 4) = ![0, 1] ∧
    hinner (![1, 0] : Fin 2 → ℂ) (jordanPsi (1 / 4)) *
      star (hinner (![1, 0] : Fin 2 → ℂ) (jordanPsi (1 / 4))) = ((1 / 4 : ℝ) : ℂ) ∧
    hinner (![0, 1] : Fin 2 → ℂ) (jordanPsiPerp (1 / 4)) *
      star (hinner (![0, 1] : Fin 2 → ℂ) (jordanPsiPerp (1 / 4))) = ((1 / 4 : ℝ) : ℂ) :=
  jordan_plane_eqs5_to_8 (q := 1 / 4) (by norm_num) (by norm_num)

/-- Sec. V: phase-estimation walk `W_i = e^{-2iθσ_y}` Eqs. (10)–(11), median lemma, Theorem 2 & erratum `e001`. -/
example (θ : ℝ) :
    let P2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let v : Fin 2 → ℂ := ![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)]
    let Q2 : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • ketBra v v - 1
    P2 * Q2 = wiRotationMat θ :=
  wi_eq_rotation_eq10 θ

example :
    (∑ k ∈ (Finset.range (5 + 1)).filter (fun k => 5 < 2 * k),
      (Nat.choose 5 k : ℝ) * (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (5 - k)) ≤
      (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ^ 5 :=
  median_lemma_strict_majority 5

example :
    let t := Nat.ceil (Real.logb 2 (3 * Real.pi / (1 / 10 : ℝ))) + 2
    let r := Nat.ceil (Real.logb 2 ((4 : ℝ) / (2 * (1 / 10 : ℝ))) / Real.logb 2 (2 / Real.sqrt 3))
    2 * (4 : ℝ) * (r : ℝ) * ((2 : ℝ) ^ t + 1) ≤
      324 * Real.pi * ((4 : ℝ) / (1 / 10 : ℝ)) * Real.logb 2 ((4 : ℝ) / (1 / 10 : ℝ)) :=
  theorem2_phaseEst_asymptotic_bound (d := 4) (δ := 1 / 10) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)

example :
    let δ := Real.pi
    let t := Nat.ceil (Real.logb 2 (3 * Real.pi / δ)) + 2
    t = 4 ∧ (2 : ℝ) ^ t = 16 ∧ 12 * Real.pi / δ = 12 ∧ (12 * Real.pi / δ < (2 : ℝ) ^ t) :=
  eq13_printed_12pi_bound_fails
