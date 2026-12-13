module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.DistPLS26.DistributedPLS

open QatlibQuantumMeasurement.Papers.DistPLS26
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! Ordinary consumer exercising the compiled public API of `DistPLS26.DistributedPLS`. -/

/-- Sec. II (Eqs. 3–6) & Appendix A: multi-node 2-design POVM, LS estimator, and exact unbiasedness. -/
example {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (hv : ∀ j : Fin M, IsProjectiveTwoDesign (v j))
    (ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    ∑ k : TupleIdx m, measMap v ρ k • lsSnapshot v k = ρ :=
  (node_two_design_ls_estimator_eq3_eq6_appA v hv).2.2.2.2.2.2 ρ

/-- Appendix B (Eqs. B4–B18): spectral bound `R = d / N`, entangled second moment & variance bound. -/
example {M : ℕ} (hM : 1 ≤ M) {d m : Fin M → ℕ} (hd2 : ∀ j : Fin M, 2 ≤ d j)
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (hv : ∀ j : Fin M, IsProjectiveTwoDesign (v j))
    (ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ) (hρ : IsDensityMatrix ρ)
    {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ M * effDim d = ∏ j : Fin M, (2 * (d j : ℝ) - 1) :=
  (single_shot_operator_norm_and_second_moment_eqB6_eqB18 hM hd2 v hv ρ hρ hN).2.2.1

/-- Appendix B, Proposition 1 (Eq. B20): `‖ρ - ρ̂‖₁ ≤ 4 r ‖ρ - L‖_∞`. -/
example {α : Type*} [Fintype α] [DecidableEq α]
    (ρ ρHat L : Matrix α α ℂ) (hρ : IsDensityMatrix ρ) (hL : L.IsHermitian)
    (hproj : IsHSProjection ρHat L) {r : ℕ}
    (hr : Module.finrank ℂ (LinearMap.range ρ.mulVecLin) ≤ r ∨
          Module.finrank ℂ (LinearMap.range ρHat.mulVecLin) ≤ r) :
    (ρ - ρHat).traceNorm ≤ 4 * (r : ℝ) * ‖ρ - L‖ :=
  pls_projection_traceNorm_le_four_r_opNorm_prop1 ρ ρHat L hρ hL hproj hr

/-- Sec. III, Theorem 1 & Corollaries 1–2 (Eqs. 8–10). -/
example {M : ℕ} (hM : 1 ≤ M) {d : Fin M → ℕ} (hd2 : ∀ j : Fin M, 2 ≤ d j)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (tailOp tailTr : ℝ → ℝ)
    (hmon : ∀ t : ℝ, 0 < t → tailTr (4 * (r : ℝ) * t) ≤ tailOp t)
    (hbern : ∀ t : ℝ, 0 < t → t ≤ (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) →
      tailOp t ≤ (totalDim d : ℝ) * Real.exp (- 3 * t ^ 2 / (8 * (((2 : ℝ) ^ M * effDim d) / (N : ℝ)))))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    tailTr ε ≤ (totalDim d : ℝ) *
      Real.exp (- 3 * ε ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d)) :=
  (distributed_pls_concentration_thm1_cor1_cor2 hM hd2 hN hr tailOp tailTr hmon hbern).1 ε hε0 hε1

/-- Sec. IV: sharp partial-transpose trace-norm bound & repaired Theorem 2 negativity bound. -/
example {dA dB : ℕ} (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTransposeB X).traceNorm ≤ (min dA dB : ℝ) * X.traceNorm :=
  partialTransposeB_traceNorm_le X

example {dA dB : ℕ} (ρ σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    |negativity ρ - negativity σ| ≤ ((min dA dB : ℝ) / 2) * (ρ - σ).traceNorm :=
  (negativity_lip_repaired_thm2 ρ σ).2.1

/-- Appendix D (Eqs. D1–D3): validity and exact rank 8 of noisy distributed GHZ state. -/
example : Module.finrank ℂ (LinearMap.range (noisyGHZ 2 (by norm_num) (1 / 2)).mulVecLin) = 8 :=
  (noisyGHZ_density_and_rank8_appD (K := 2) (by norm_num) (by norm_num) (by norm_num)).2

/-- Confirmed errata `e001`–`e004`. -/
example := erratum_e001_thm2_negativity_partial_transpose_counterexample (d := 3) (by norm_num)
example := erratum_e002_eq6_missing_outer_parentheses
example := erratum_e003_eqB14_entangled_second_moment_counterexample
example := erratum_e004_eqB9_min_eigenvalue_counterexample (N := 1) (by norm_num)
