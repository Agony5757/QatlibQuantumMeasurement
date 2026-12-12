module

import QatlibQuantumMeasurement.Papers.SwapNPA14.MomentBound

open scoped Matrix
open QatlibQuantumMeasurement.Papers.SwapNPA14

/-- Apply a Bell dual witness directly to physical operator words, without solving the SDP. -/
example (M : Fin 125 → Matrix (Fin 8) (Fin 8) ℂ) (ψ : Fin 8 → ℂ)
    (A : Fin 8604 → Matrix (Fin 125) (Fin 125) ℂ) (δ y : Fin 8604 → ℝ)
    (B F C : Matrix (Fin 125) (Fin 125) ℂ) (q t : ℝ)
    (hid : ∀ i, value (A i) ((columns M ψ)ᴴ * columns M ψ) = δ i)
    (hbell : value B ((columns M ψ)ᴴ * columns M ψ) = q)
    (hcert : F = Cᴴ * C + (t : ℂ) • B + ∑ i, (y i : ℂ) • A i) :
    t * q + ∑ i, y i * δ i ≤ value F ((columns M ψ)ᴴ * columns M ψ) :=
  dual_bound A δ y B F _ q t C (moment_feasible _ A δ B q hid hbell) hcert
