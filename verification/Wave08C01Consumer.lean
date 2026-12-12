module

import QatlibQuantumMeasurement.Papers.AbstainQST12.AbstentionEstimation
import QatlibQuantumMeasurement.Papers.AdaptHelp22.AdaptiveLearning
import QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing
import QatlibQuantumMeasurement.Papers.CVShadow22.CVClassicalShadow
import QatlibQuantumMeasurement.Papers.DispPhoton09.DisplacedPhoton
import QatlibQuantumMeasurement.Papers.EntTradeoff24.EntanglementTradeoff
import QatlibQuantumMeasurement.Papers.FidLower22.FidelityLowerBound
import QatlibQuantumMeasurement.Papers.FirstOrder10.FirstOrderAsymptotic
import QatlibQuantumMeasurement.Papers.HighEffQST10.QNDTomography
import QatlibQuantumMeasurement.Papers.IncompVerif12.IncompleteVerification
import QatlibQuantumMeasurement.Papers.IterState07.IterativeStateDet
import QatlibQuantumMeasurement.Papers.PureEntEst07.PureEntanglementEst
import QatlibQuantumMeasurement.Papers.PureNoRegret24.PureNoRegret
import QatlibQuantumMeasurement.Papers.RankModel12.RankModelSelection
import QatlibQuantumMeasurement.Papers.SelectiveQST12.SelectiveTomography
import QatlibQuantumMeasurement.Papers.SketchTomo25.SketchTomography

/-!
Ordinary downstream consumer exercising all sixteen Wave 8 C01 paper modules
(staging waves 8 and 9).
-/

-- 1. AdaptHelp22
private example (ρ : Matrix (Fin 2) (Fin 2) ℝ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∑ z, M z = 1) :
    ∑ z, QatlibQuantumMeasurement.Papers.AdaptHelp22.bornProb ρ M z = ρ.trace :=
  QatlibQuantumMeasurement.Papers.AdaptHelp22.sum_bornProb_eq_trace ρ M hM

-- 2. EntTradeoff24
private example (d : ℕ) (eps : ℝ) :
    QatlibQuantumMeasurement.Papers.EntTradeoff24.copyComplexity d 1 eps = (d : ℝ) ^ 3 / eps ^ 2 :=
  QatlibQuantumMeasurement.Papers.EntTradeoff24.copyComplexity_one d eps

-- 3. FidLower22
private example {F delta eps : ℝ} (h1 : 1 - eps ≤ F) (h2 : delta ^ 2 ≤ 1 - F) :
    delta ^ 2 ≤ eps :=
  QatlibQuantumMeasurement.Papers.FidLower22.fuchsVanDeGraaff_sq_le_infidelity h1 h2

-- 4. HighEffQST10
private example (p0 p1 : ℝ) (h : p0 + p1 = 1) : p0 - p1 = 2 * p0 - 1 :=
  QatlibQuantumMeasurement.Papers.HighEffQST10.rz_from_populations p0 p1 h

-- 5. IncompVerif12
private example (X : QatlibQuantumMeasurement.Papers.IncompVerif12.QubitBlock)
    (hX : X.Positive) : 0 ≤ X.det :=
  QatlibQuantumMeasurement.Papers.IncompVerif12.qubitBlock_det_nonneg X hX

-- 6. PureNoRegret24
private example (ov : ℝ) :
    0 ≤ QatlibQuantumMeasurement.Papers.PureNoRegret24.pureFidelity ov :=
  QatlibQuantumMeasurement.Papers.PureNoRegret24.pureFidelity_nonneg ov

-- 7. SelectiveQST12
private example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) (hρ : ρ.conjTranspose = ρ) :
    QatlibQuantumMeasurement.Papers.SelectiveQST12.densityCoeff ρ b a =
      star (QatlibQuantumMeasurement.Papers.SelectiveQST12.densityCoeff ρ a b) :=
  QatlibQuantumMeasurement.Papers.SelectiveQST12.densityCoeff_conj ρ a b hρ

-- 8. SketchTomo25
private example (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (h : QatlibQuantumMeasurement.Papers.SketchTomo25.IsDensityMatrix ρ) : ρ.trace = 1 :=
  QatlibQuantumMeasurement.Papers.SketchTomo25.IsDensityMatrix.trace_eq_one ρ h

-- 9. AbstainQST12
private example (f p : Fin 3 → ℝ) (hf : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ QatlibQuantumMeasurement.Papers.AbstainQST12.averageFidelity f p :=
  QatlibQuantumMeasurement.Papers.AbstainQST12.averageFidelity_nonneg f p hf hp

-- 10. CVCompSens11
private example : 0 < QatlibQuantumMeasurement.Papers.CVCompSens11.rankScale 2 :=
  QatlibQuantumMeasurement.Papers.CVCompSens11.rankScale_pos (by norm_num)

-- 11. CVShadow22
private example (σ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2) :
    QatlibQuantumMeasurement.Papers.CVShadow22.shadowEstimator σ r c =
      ((4 : ℕ) : ℂ)⁻¹ * ∑ i, σ i r c :=
  QatlibQuantumMeasurement.Papers.CVShadow22.shadowEstimator_apply σ r c

-- 12. DispPhoton09
private example (n : ℕ) :
    QatlibQuantumMeasurement.Papers.DispPhoton09.fockParity n *
      QatlibQuantumMeasurement.Papers.DispPhoton09.fockParity n = 1 :=
  QatlibQuantumMeasurement.Papers.DispPhoton09.fockParity_mul_self n

-- 13. FirstOrder10
private example (S : QatlibQuantumMeasurement.Papers.FirstOrder10.SLDTriple 2) :
    S.qfi = (S.rho * (S.L * S.L)).trace :=
  QatlibQuantumMeasurement.Papers.FirstOrder10.SLDTriple.qfi_eq S

-- 14. IterState07
private example (r : Fin 2 → ℝ) (i j : Fin 2) :
    QatlibQuantumMeasurement.Papers.IterState07.scaleMatrix r i j =
      if i = j then (r i : ℂ) else 0 :=
  QatlibQuantumMeasurement.Papers.IterState07.scaleMatrix_apply r i j

-- 15. PureEntEst07
private example (p : Fin 2 → ℝ) (A B : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i x, 0 ≤ A i x) (hB : ∀ i x, 0 ≤ B i x) :
    0 ≤ QatlibQuantumMeasurement.Papers.PureEntEst07.averageFidelity p A B :=
  QatlibQuantumMeasurement.Papers.PureEntEst07.averageFidelity_nonneg p A B hp hA hB

-- 16. RankModel12
private example (d r : ℕ) :
    QatlibQuantumMeasurement.Papers.RankModel12.rankParamCount d r =
      2 * (d : ℝ) * (r : ℝ) - (r : ℝ) ^ 2 - 1 :=
  QatlibQuantumMeasurement.Papers.RankModel12.rankParamCount_expand d r
