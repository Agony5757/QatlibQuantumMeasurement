module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.RandUnitary09.OrbitDimensionAndPSI

open QatlibQuantumMeasurement.Papers.RandUnitary09
open Filter Topology

/-- Sec. II: Cartan obstruction `dim D₀ = d - 1`, `dim B ≥ d - 2`, and universal orbit upper bound `d² - d + 1`. -/
example (O : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.finrank ℂ (cartanDiagSubspace 4) = 3 ∧
    2 ≤ Module.finrank ℂ (missingDiagSubspace O) :=
  cartan_and_missing_finrank (by norm_num) O

example (φ : Fin 4 → ℝ) (O : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit (diagU φ) O))) ≤ 4 * 4 - 4 + 1 :=
  orbit_span_finrank_le φ O

/-- Sec. II: asymptotic vanishing of the missing diagonal fraction `(d - 2) / (d² - 1) → 0`. -/
example : Tendsto (fun d : ℕ => ((d : ℝ) - 2) / ((d : ℝ) ^ 2 - 1)) atTop (𝓝 0) :=
  missing_fraction_tendsto_zero

/-- Confirmed erratum `e001`: Eq. (11) condition 3 requires `mod 2π` (`φ = ![0, 2π]` gives `U = I`). -/
example :
    let φ : Fin 2 → ℝ := ![0, 2 * Real.pi]
    φ 1 - φ 0 ≠ 0 ∧ φ 0 - φ 1 ≠ 0 ∧ φ 1 - φ 0 ≠ φ 0 - φ 1 ∧
    diagU φ = 1 ∧ ∀ (O : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ), orbit (diagU φ) O n = O :=
  eq11_cond3_requires_mod_two_pi

/-- Sec. III–IV: PSD `2×2` minor, pure-state PSI closed-form recovery, and spin-3 kicked-top counts. -/
example (ψ : Fin 3 → ℂ) (h1 : ψ 1 ≠ 0) (h2 : ψ 2 ≠ 0) :
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => ψ a * star (ψ b)
    (ρ 0 0).re * (ρ 1 1).re = ‖ρ 0 1‖ ^ 2 ∧
    (ρ 0 0).re = (‖ρ 0 1‖ * ‖ρ 0 2‖) / ‖ρ 1 2‖ :=
  pure_state_psi_complete_recovery ψ 0 1 2 h1 h2

example : (3 + 4) * (3 + 4) - (3 + 4) + 1 - 2 * 3 * 4 = 19 ∧ 7 * 7 - 7 + 1 = 43 :=
  kicked_top_spin3_rank_counts
