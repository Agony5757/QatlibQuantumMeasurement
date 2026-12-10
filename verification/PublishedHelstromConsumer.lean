module

import QatlibQuantumMeasurement.Papers.CryptoDisting99.Helstrom

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Papers.CryptoDisting99.Equivalence

example {D : ℕ} (ρ σ : Operator D) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) :
    quantumErrProb ρ σ hρ hσ + traceDistance ρ σ / 2 = 1 / 2 := by
  rw [proposition1_error_eq]
  ring
