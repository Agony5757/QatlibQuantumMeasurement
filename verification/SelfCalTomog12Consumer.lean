module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
import QatlibQuantumMeasurement.Papers.SelfCalTomog12.MultiqubitAndMLE

open QatlibQuantumMeasurement.Papers.SelfCalTomog12

/-! Ordinary consumer exercising the compiled public API of `SelfCalTomog12` across
`Recovery` and `MultiqubitAndMLE`. -/

/-- Single-qubit equatorial rotations, equal-readings classification & non-uniqueness witness. -/
example (a x y z : ℝ) :
    readings a x y z 2 = readings a x y z 1 ↔ (x + y) * Real.sin a = 0 :=
  equal_readings_iff a x y z

example := equal_readings_nonunique_witness

/-- Arbitrary `n`-qubit `2^n` local `σ_z` ambiguity & conditional multi-qubit exact recovery. -/
example {n : ℕ} (σ : Fin n → Bool) (α : Fin n → ℝ) (c : (Fin n → Fin 4) → ℝ)
    (k : Fin n → Option (Fin 5)) :
    multiqubitSignal (localFlipAngles σ α) (localZFlipTable σ c) k =
      multiqubitSignal α c k :=
  multiqubit_localZ_phase_ambiguity σ α c k

/-- Sec. 2.3 Cholesky MLE physicality & 1-qubit Bloch surjectivity, plus Sec. 4.1 Confirmed Erratum `e001`. -/
example (x y z : ℝ) (hphys : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    ∃ t₁ t₂ t₃ t₄ : ℝ, gramDensity (cholesky1Q t₁ t₂ t₃ t₄) = blochMat x y z :=
  cholesky1Q_surjective_bloch x y z hphys

example := erratum_sec4_born_prob_missing_square
