module

import QatlibQuantumMeasurement.Papers.PathStokes23.PathBlocks

open QatlibQuantumMeasurement.Papers.PathStokes23
open scoped ComplexConjugate

/-- Recover the H0,V1 coherence with the signs and conjugation of Eq. (7). -/
example (ρ : State) (h : ∀ i j, ρ j i = conj (ρ i j)) :
    conj (((read ρ).two.s2 + Complex.I * (read ρ).two.s3) / 2) =
      ρ (false,false) (true,true) :=
  congrArg (fun m : State => m (false,false) (true,true)) (reconstruct ρ h)

example (ρ : State) (h : ρ.trace = 1) (h0 : ((read ρ).one false).s0 = 1) :
    ((read ρ).one true).s0 = 0 := by
  rw [normalized ρ h, h0, sub_self]
