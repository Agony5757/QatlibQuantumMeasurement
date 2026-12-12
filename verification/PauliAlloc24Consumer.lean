module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.PauliAlloc24.PauliAllocationLandscape

open QatlibQuantumMeasurement.Papers.PauliAlloc24

/-- Single-qubit Pauli POVM & Hilbert–Schmidt orthogonality. -/
example (k : Fin 4) :
    pauliProjPlus k + pauliProjMinus k = 1 ∧
    pauliProjPlus k * pauliProjPlus k = pauliProjPlus k ∧
    pauliProjMinus k * pauliProjMinus k = pauliProjMinus k ∧
    pauliProjPlus k * pauliProjMinus k = 0 ∧
    pauli1 k = pauliProjPlus k + pauliSign k • pauliProjMinus k :=
  pauli1_povm_and_orthonormal.2.2 k

/-- Lemma 6: Burer–Monteiro factor geometry for aligned factors `U, Y`. -/
example (U Y : Matrix (Fin 2) (Fin 2) ℂ) (hUY : IsHermPSD (U.conjTranspose * Y)) :
    2 * (Real.sqrt 2 - 1) * frobNormSq ((U - Y) * U.conjTranspose) ≤
      frobNormSq (U * U.conjTranspose - Y * Y.conjTranspose) :=
  (factor_geometry_lemma6 U Y hUY).1

/-- Theorem 3 & confirmed erratum `e001`: exact `hExact` quadratic solver, strict monotonicity,
and `16 * landscapeAlpha = 56 + 8√2 > 67.3 > 53.7`. -/
example :
    hExact 0 < hExact 0.05 ∧ hPaper 0 < hPaper 0.05 :=
  thm3_landscape_solver_monotone_and_erratum_e001.2.2.1 0 0.05 (by norm_num) (by norm_num) (by norm_num)

example :
    53.7 < 16 * landscapeAlpha ∧ 67.3 < 16 * landscapeAlpha ∧
    landscapeQuadCoeff 0.09 < 1.5 - 15.7 * 0.09 :=
  thm3_landscape_solver_monotone_and_erratum_e001.2.2.2

/-- Theorem 4 & Eq. (32): convex projection contraction onto the density-matrix set. -/
example (X P ρstar : Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : (hsInner (X - P) (ρstar - P)).re ≤ 0) :
    frobNorm (P - ρstar) ≤ frobNorm (X - ρstar) :=
  (optimal_km_allocation_and_projection_eq32 (ι := Fin 2)).2.2 X P ρstar hproj
