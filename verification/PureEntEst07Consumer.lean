module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.PureEntEst07.BellSDPLocc

open QatlibQuantumMeasurement.Papers.PureEntEst07
open scoped ComplexOrder

/-- Concrete Bell-state prior `p = (1/2, 1/4, 1/6, 1/12)` with top two probabilities `p 0 + p 1 = 3/4`. -/
private noncomputable def bellPrior : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 6, 1 / 12]

/-- Eq. (7) strict primal feasibility (p. 3): maximally mixed `(I₂/2)^{⊗3} ⊗ (I₂/2)` is strictly
positive definite, a 3-copy PPT symmetric extension, and satisfies `tr_B(2 • ρ) = I₂`. -/
example :
    let rhoA : Matrix (Fin 2) (Fin 2) ℂ := ((1 / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let rhoB : Matrix (Fin 2) (Fin 2) ℂ := ((1 / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let E := kron (tensorPow (n := 3) rhoA) rhoB
    E.PosDef ∧
      IsConcretePPTSymExt (n := 2) (kron rhoA rhoB) E ∧
      partialTraceB ((2 : ℂ) • kron rhoA rhoB) = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  maximallyMixed_strict_pptSymExt 2 2 2 (by decide) (by decide)

/-- Confirmed Erratum `e001` (PDF p. 4): exact partial transpose `ψ_k^{T_A} = (1/2) I - ψ_{3-k}`
and disproof of the printed formula `ψ₁^{T_A} = I - 2 ψ₄`. -/
example (k : Fin 4) :
    partialTransposeA (bellProj k) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellProj (Fin.rev k) :=
  partialTransposeA_bellProj k

example :
    partialTransposeA (bellProj 0) ≠
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - (2 : ℂ) • bellProj 3 :=
  partialTransposeA_bellProj_ne_printed

/-- Matrix-level PPT upper bound `F_S^{(1)} ≤ p 0 + p 1 = 3/4` for EVERY Eq. (13)-feasible `Λ_ABC`. -/
example (ΛABC : Matrix TriBellIdx TriBellIdx ℂ)
    (hΛ : ΛABC.PosSemidef) (hΛA : (triPTA ΛABC).PosSemidef)
    (hΛB : (triPTB ΛABC).PosSemidef) (hΛC : (triPTC ΛABC).PosSemidef)
    (hΛtr : partialTraceB ΛABC = 1) :
    (bellEnsemble bellPrior * ΛABC).trace.re ≤ 3 / 4 := by
  have hbound := bell_ppt_bound_le_top_two bellPrior 0 1 (by decide)
    (fun k => by fin_cases k <;> simp [bellPrior])
    (fun k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [bellPrior]; norm_num
      · simp [bellPrior]; norm_num)
    ΛABC hΛ hΛA hΛB hΛC hΛtr
  have hval : bellPrior 0 + bellPrior 1 = 3 / 4 := by simp [bellPrior]; norm_num
  linarith

/-- Explicit LOCC protocol attains exact fidelity `p 0 + p 1 = 3 / 4` (and also `p 0 + p 3 = 7 / 12`
for non-adjacent Bell pairs via `Z ⊗ Z`). -/
example :
    ∃ (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (guess : Fin 2 × Fin 2 → Fin 4),
      (∀ x, (E x).PosSemidef) ∧ (∀ y, (F y).PosSemidef) ∧
      (∑ x : Fin 2, E x = 1) ∧ (∑ y : Fin 2, F y = 1) ∧
      (bellEnsemble bellPrior * localBellStrategy E F guess).trace.re = 3 / 4 := by
  obtain ⟨E, F, g, hE, hF, hEs, hFs, hfid⟩ := bell_locc_achieves_pair bellPrior 0 1 (by decide)
  exact ⟨E, F, g, hE, hF, hEs, hFs, by norm_num [bellPrior] at hfid; exact hfid⟩

example :
    ∃ (E F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (guess : Fin 2 × Fin 2 → Fin 4),
      (∀ x, (E x).PosSemidef) ∧ (∀ y, (F y).PosSemidef) ∧
      (∑ x : Fin 2, E x = 1) ∧ (∑ y : Fin 2, F y = 1) ∧
      (bellEnsemble bellPrior * localBellStrategy E F guess).trace.re = 7 / 12 := by
  obtain ⟨E, F, g, hE, hF, hEs, hFs, hfid⟩ := bell_locc_achieves_pair bellPrior 0 3 (by decide)
  exact ⟨E, F, g, hE, hF, hEs, hFs, by norm_num [bellPrior] at hfid; exact hfid⟩
