module

import QatlibQuantumMeasurement.Papers.FrioFixed12.FrioReduction

open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.FrioFixed12
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

example {d : ℕ} (E F X Y : Operator d) (hE : E.PosSemidef) (hF : F.PosSemidef)
    (h : (E + F).PosDef) (hX : IsDensityOperator X) (hY : IsDensityOperator Y) :
    ∃ K : (Operator d)ˣ, (K : Operator d) = CFC.sqrt (E + F) ∧
      transformedEffect K E + transformedEffect K F = 1 ∧
      IsDensityOperator (conditionalState K X) ∧ IsDensityOperator (conditionalState K Y) := by
  obtain ⟨K, hK, _, _, hnorm⟩ := whiten_of_posDef E F hE hF h
  exact ⟨K, hK, hnorm, conditionalState_density K X hX, conditionalState_density K Y hY⟩
