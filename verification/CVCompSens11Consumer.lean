module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing
import QatlibQuantumMeasurement.Papers.CVCompSens11.CertificationAndTruncation

open QatlibQuantumMeasurement.Papers.CVCompSens11
open scoped BigOperators ComplexOrder ENNReal Matrix
open MeasureTheory

/-! Ordinary consumer exercising the compiled public API of `CVCompSens11` across
`CVCompressedSensing` and `CertificationAndTruncation`. -/

/-- Sec. 3.1.2 conditioned approximate tight frame Eqs. (25)–(27). -/
example {n r m : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hm : 1 ≤ m)
    {muC pBad errCond : ℝ} (hmuC : muC ≤ 1 / (16 * Real.sqrt r * (n : ℝ) ^ 2 * (m : ℝ)))
    (hpBad_nn : 0 ≤ pBad) (hunion : pBad ≤ (m : ℝ) * muC)
    (heq26 : errCond * (1 - pBad) ≤ pBad + (n : ℝ) ^ 2 * pBad) :
    errCond ≤ 1 / (8 * Real.sqrt r) :=
  (conditioned_tight_frame_bound_eq25_eq27 hn hr hmuC hpBad_nn hunion hm heq26).2.2.2

/-- Sec. 3.2 & Appendix Lemma 8 (measure-theoretic probability inversion via Fubini + Markov). -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (bad : Set (X × Y)) (hbad : MeasurableSet bad)
    {p β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    (hrow : ∀ x : X, μY {y : Y | (x, y) ∈ bad} ≤ p) :
    μY {y : Y | β ≤ μX {x : X | (x, y) ∈ bad}} ≤ p / β :=
  (lemma8_probability_inversion μX μY bad hbad hβ0 hβtop hrow).2

/-- Sec. 4.2 noisy low-rank truncation Eq. (66). -/
example {n q : ℕ} (S rho : Fin n → ℝ) (hrank : ∀ i : Fin n, q ≤ (i : ℕ) → rho i = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (heq65 : ∑ i : Fin n, (S i - rho i) ^ 2 ≤ δ ^ 2) :
    Real.sqrt (∑ i : Fin n, ((if (i : ℕ) < q then S i else 0) - rho i) ^ 2) ≤ 2 * δ :=
  (noisy_low_rank_truncation_eq65_eq67 S rho hrank hδ heq65).2

/-- Confirmed Erratum `e002` (App. Eqs. 94–96) and repaired SDP Schur complement. -/
example (A : Matrix (Fin 1) (Fin 1) ℂ) :
    ¬ (Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℂ) A A 1).PosSemidef :=
  erratum_e002_and_repaired_sdp_schur_eq94_eq96.{0, 0}.1 A

example {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpsd : (Matrix.fromBlocks A B B 1).PosSemidef) :
    (B * B).trace.re ≤ A.trace.re :=
  (erratum_e002_and_repaired_sdp_schur_eq94_eq96.{_, 0}.2.2.1 hA hB).2 hpsd

/-- Confirmed Erratum `e001` (Sec. 4.2 Eq. 62 & App. Eqs. 97–99 coherent Fock truncation refutation)
and repaired universal gentle-measurement bound `2 √ε`. -/
example :
    (1 / 4 : ℝ) < Real.sqrt (4 * (1 / 4 : ℝ) - 3 * (1 / 4 : ℝ) ^ 2) ∧
    Real.sqrt (4 * (1 / 4 : ℝ) - 3 * (1 / 4 : ℝ) ^ 2) ≤ 2 * Real.sqrt (1 / 4 : ℝ) :=
  let h := erratum_e001_fock_truncation_coherent_counterexample.1 (1 / 4) (by norm_num) (by norm_num)
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
