module

import QatlibQuantumMeasurement.Papers.HOMQudit22.DipTomography

open QatlibQuantumMeasurement.Papers.HOMQudit22
open scoped ComplexConjugate

example {s : Setup} (hs : gain s ≠ 0) (ρ : Fin 2 → Fin 2 → ℂ)
    (h : ρ 1 0 = conj (ρ 0 1)) (ht : ∑ i, (ρ i i).re = 1) :
    decode (∑ i, dip s (ρ i i).re 0)
      (dip s (ρ 0 0).re 0) (dip s (ρ 1 1).re 0)
      (dip s (overlap ρ (pair 0 1 1) / 2) 0)
      (dip s (overlap ρ (pair 0 1 (-Complex.I)) / 2) 0) = ρ 0 1 :=
  recover_entry hs ρ ht 0 1 h (fun _ => 0) 0 0

example (s : Setup) (h : s.matched = 0) (dark : ℝ) :
    dip s 1 dark = dip s 0 dark := by rw [blind s h, blind s h]
