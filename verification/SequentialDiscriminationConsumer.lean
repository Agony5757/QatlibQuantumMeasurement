module

import QatlibQuantumMeasurement.Papers.RuleOfThree20.RuleOfThreeRisk

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.RuleOfThree20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

example {d : ℕ} (I : Instrument (Fin 2) d d) (E X Y : Operator d)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y)
    (hsX : E * X = (3 / 4 : ℂ) • X) (hsY : E * Y = (1 / 4 : ℂ) • Y)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) :
    IsGreatest (recordSuccessSet I X Y 3) (27 / 32) := by
  have hY' : E * Y = ((1 - (3 / 4 : ℝ) : ℝ) : ℂ) • Y := by
    convert hsY using 2
    norm_num
  have h := (rule_of_three I E X Y hE hEc hX hY (3 / 4) (by norm_num) (by norm_num)
    (by push_cast; exact hsX) hY' h0 h1).2.2
  convert h using 1
  norm_num
