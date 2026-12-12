module

import QatlibQuantumMeasurement.Papers.MarginalFix22.Imposition

open QatlibQuantumMeasurement.Papers.MarginalFix22
open Qatlib.Foundations.PureStateMath

/-- Even a repeated imposition contributes its own indexed intersection. -/
example (P : Fin 2 → Operator 4 →ₗ[ℂ] Operator 4) (τ : Fin 2 → Operator 4) (X : Operator 4) :
    sweep P τ [0, 1, 0] X = X + ((selections [0, 1, 0]).map (term P τ X)).sum :=
  closed_form P τ _ X

/-- An arbitrary qubit marginal is recovered from its extension by a qutrit. -/
example (A : Operator 2) : PartialTrace (extend 3 A) = A :=
  trace_extend (by decide) A
