module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2107.03923v1, p. 2. The calibrated slow-signal model
takes the x-polarized, weak-probe approximation of Eqs. (5a)–(5b) as input.
The basis order is +1, 0, −1. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.QutritOpt21

open scoped Matrix Real

/-- The qutrit density-matrix coordinates in the ground-state basis. -/
abbrev Qutrit := Matrix (Fin 3) (Fin 3) ℂ

/-- The signed population difference C in the fixed paper. -/
def contrast (ρ : Qutrit) : ℝ := (ρ 2 2).re - (ρ 0 0).re

/-- The second harmonic at phase θ = 2ΩL t, with A + iB = ρ₁,₋₁. -/
def harmonic (ρ : Qutrit) (θ : ℝ) : ℝ :=
  (ρ 0 2).re * Real.sin θ - (ρ 0 2).im * Real.cos θ

/-- Rotation and ellipticity gradients. The gain g includes ζ and the decay factor. -/
def signals (Γ Δ g θ : ℝ) (ρ : Qutrit) : ℝ × ℝ :=
  (g * (Γ * harmonic ρ θ + Δ * contrast ρ),
   g * (2 * Δ * harmonic ρ θ - Γ / 2 * contrast ρ))

/-- Inverse readout of the oscillating component. -/
def readOsc (Γ Δ g : ℝ) (s : ℝ × ℝ) : ℝ :=
  (Γ * s.1 + 2 * Δ * s.2) / (g * (Γ ^ 2 + 4 * Δ ^ 2))

/-- Inverse readout of the constant component. -/
def readPop (Γ Δ g : ℝ) (s : ℝ × ℝ) : ℝ :=
  (4 * Δ * s.1 - 2 * Γ * s.2) / (g * (Γ ^ 2 + 4 * Δ ^ 2))

variable (Γ Δ g θ : ℝ) (ρ σ : Qutrit)

/-- Positive excited-state linewidth guarantees an invertible line shape,
even at zero detuning. -/
theorem line_nonzero (hΓ : 0 < Γ) : Γ ^ 2 + 4 * Δ ^ 2 ≠ 0 := by
  nlinarith [sq_pos_of_pos hΓ, sq_nonneg Δ]

/-- The weighted rotation and ellipticity cancel the population term. -/
theorem recover_osc (hΓ : 0 < Γ) (hg : g ≠ 0) :
    readOsc Γ Δ g (signals Γ Δ g θ ρ) = harmonic ρ θ := by
  rw [readOsc, div_eq_iff (mul_ne_zero hg (line_nonzero Γ Δ hΓ))]
  unfold signals
  dsimp only
  ring

/-- The complementary weighted combination cancels the coherence term. -/
theorem recover_pop (hΓ : 0 < Γ) (hg : g ≠ 0) :
    readPop Γ Δ g (signals Γ Δ g θ ρ) = contrast ρ := by
  rw [readPop, div_eq_iff (mul_ne_zero hg (line_nonzero Γ Δ hΓ))]
  unfold signals
  dsimp only
  ring

/-- Two calibrated phases with independent decay gains recover the full
outer coherence, including the minus sign on its imaginary part. -/
theorem recover_outer (g₀ g₁ : ℝ) (hΓ : 0 < Γ) (h₀ : g₀ ≠ 0) (h₁ : g₁ ≠ 0) :
    (readOsc Γ Δ g₁ (signals Γ Δ g₁ (π / 2) ρ) : ℂ) -
      (readOsc Γ Δ g₀ (signals Γ Δ g₀ 0 ρ) : ℂ) * Complex.I = ρ 0 2 := by
  rw [recover_osc Γ Δ g₁ _ ρ hΓ h₁, recover_osc Γ Δ g₀ _ ρ hΓ h₀]
  simp [harmonic, Complex.re_add_im]

/-- The two readout traces agree at all phases exactly when the outer
coherence and population difference agree. -/
theorem trace_iff (gain : ℝ → ℝ) (hΓ : 0 < Γ) (h₀ : gain 0 ≠ 0)
    (h₁ : gain (π / 2) ≠ 0) :
    (∀ x, signals Γ Δ (gain x) x ρ = signals Γ Δ (gain x) x σ) ↔
      ρ 0 2 = σ 0 2 ∧ contrast ρ = contrast σ := by
  constructor
  · intro h
    constructor
    · have he := recover_outer Γ Δ ρ _ _ hΓ h₀ h₁
      rw [h, h, recover_outer Γ Δ σ _ _ hΓ h₀ h₁] at he
      exact he.symm
    · rw [← recover_pop Γ Δ _ 0 ρ hΓ h₀, h, recover_pop Γ Δ _ 0 σ hΓ h₀]
  · rintro ⟨hc, hp⟩ x
    simp only [signals, harmonic, hc, hp]

/-- The real spin-one y rotation through π/2, with c = 1/√2. -/
def quarterTurn (c : ℝ) : Qutrit :=
  !![1 / 2, -(c : ℂ), 1 / 2; (c : ℂ), 0, -(c : ℂ); 1 / 2, (c : ℂ), 1 / 2]

/-- The rotation rows are orthonormal at the spin-one scale. -/
theorem quarter_unitary (c : ℝ) (hc : c ^ 2 = 1 / 2) :
    quarterTurn c * (quarterTurn c)ᴴ = 1 := by
  have hs : (c : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hc, Complex.ofReal_div, Complex.ofReal_one]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      map_ofNat] <;> ring_nf <;> rw [hs] <;> norm_num

/-- Equation (8). Subtracting the extreme populations after the pulse exposes
the symmetric combination of adjacent coherences. -/
theorem turned_difference (c : ℝ) :
    let τ := quarterTurn c * ρ * (quarterTurn c)ᴴ
    τ 0 0 - τ 2 2 = -(c : ℂ) * (ρ 2 1 + ρ 1 2 + ρ 0 1 + ρ 1 0) := by
  dsimp only
  simp only [Matrix.mul_apply]
  simp [quarterTurn, Fin.sum_univ_succ, map_ofNat]
  ring

end QatlibQuantumMeasurement.Papers.QutritOpt21
