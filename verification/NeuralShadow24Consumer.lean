module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.NeuralShadow24.NeuralShadowLoss

open QatlibQuantumMeasurement.Papers.NeuralShadow24
open scoped Matrix

/-- Eq. (5) & (7): exact inverse of the depolarizing channel and identity-channel strength `1/(d+1)`. -/
example (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    depolChannel ((1 / 5 : ℂ)⁻¹) (depolChannel (1 / 5 : ℂ) ρ) = ρ :=
  depolChannel_inv (f := (1 / 5 : ℂ)) (by norm_num) (by norm_num) ρ

example : depolStrength 4 4 = 1 / (4 + 1) :=
  depolStrength_identity (d := 4) (by norm_num)

/-- Eqs. (6), (11), (12): noiseless classical shadow, unit trace, and real loss reduction. -/
example (φ : Fin 2 → ℂ) (hφ : ketInner φ φ = 1) :
    Matrix.trace (noisyShadow (1 / 3 : ℂ) φ) = 1 :=
  noisyShadow_trace (by norm_num) (1 / 3 : ℂ) φ hφ

example (avgOverlapSq : ℝ) :
    shadowLossReal 4 (1 / (4 + 1)) avgOverlapSq = 2 - (4 + 1) * avgOverlapSq :=
  shadowLoss_noiseless_eq12 (d := 4) (by norm_num) avgOverlapSq

/-- Eq. (22) & Sec. III A: affine noise relation and strictly positive unmitigated offset. -/
example (avgOverlapSq : ℝ) (hzero : shadowLossReal 4 (1 / 10) avgOverlapSq = 0) :
    shadowLossReal 4 (1 / (4 + 1)) avgOverlapSq = (4 - 1) * (1 - (4 + 1) * (1 / 10)) / 4 ∧
    0 < shadowLossReal 4 (1 / (4 + 1)) avgOverlapSq :=
  unmitigated_loss_positive_offset (d := 4) (f := 1 / 10) (by norm_num) (by norm_num) (by norm_num) hzero

/-- Eq. (23): single-qubit amplitude damping trace preservation and `n`-qubit channel strength. -/
example (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (ad1Channel p ρ) = Matrix.trace ρ ∧
    ad1Channel p !![1, 0; 0, 0] 0 0 = 1 ∧
    ad1Channel p !![0, 0; 0, 1] 1 1 = (p : ℂ) :=
  ad1Channel_trace_and_diag p ρ

/-- Sec. III B: single-qubit Pauli blind spot on phase-GHZ states (`a = (0, 1)` contains `I`). -/
example (θ₁ θ₂ : ℝ) :
    let a : Fin 2 → Fin 4 := ![0, 1]
    let P : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
      Matrix.of fun r c => ∏ k : Fin 2, pauliMat (a k) (r k) (c k)
    (∑ r, ∑ c, star (phaseGHZ 2 θ₁ r) * P r c * phaseGHZ 2 θ₁ c) =
      (∑ r, ∑ c, star (phaseGHZ 2 θ₂ r) * P r c * phaseGHZ 2 θ₂ c) :=
  phaseGHZ_blind_to_non_full_XY_pauli ![0, 1] ⟨0, Or.inl rfl⟩ θ₁ θ₂
