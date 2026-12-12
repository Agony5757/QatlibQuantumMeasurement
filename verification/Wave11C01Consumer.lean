module

import QatlibQuantumMeasurement.Papers.AuxHilbert19.FiniteDilation
import QatlibQuantumMeasurement.Papers.BlindQST20.TensorDemixing
import QatlibQuantumMeasurement.Papers.DynDecohQST20.DynamicTomography
import QatlibQuantumMeasurement.Papers.FewBasisQST20.CoherenceReconstruction
import QatlibQuantumMeasurement.Papers.FourDMin3P19.BandedTomography
import QatlibQuantumMeasurement.Papers.FourierPure20.FourierTomography
import QatlibQuantumMeasurement.Papers.InterferoQST20.InterferometricRecovery
import QatlibQuantumMeasurement.Papers.IntrinBayes19.CredibleRegionLayerIntegral
import QatlibQuantumMeasurement.Papers.LocalRandQST19.LocalRandomInversion
import QatlibQuantumMeasurement.Papers.MSEAdaptPure20.AdaptiveMeanSquareError
import QatlibQuantumMeasurement.Papers.SelectQST19.SelectiveTomography
import QatlibQuantumMeasurement.Papers.SelfCalErr19.CalibrationErrors
import QatlibQuantumMeasurement.Papers.SmoothMeas19.SmoothedEstimation
import QatlibQuantumMeasurement.Papers.TrustCV19.FockTailBounds
import QatlibQuantumMeasurement.Papers.WavePrec19.WavefunctionPrecision

/-! Downstream applications from the fixed-source C01 Wave 11 modules. -/

open scoped Matrix
open MeasureTheory

namespace QatlibQuantumMeasurement.Papers

private example (V : Matrix (Fin 3) (Fin 2) ℂ)
    (P : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (rho : Matrix (Fin 2) (Fin 2) ℂ) :
    ((V * rho * Vᴴ) * P 0).trace =
      AuxHilbert19.bornProb (AuxHilbert19.naimarkElem V P) rho 0 :=
  AuxHilbert19.naimark_born V P rho 0

private example (A : ((Fin 2 × Fin 2 × Fin 2) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (xi : Fin 2 → ℂ) (rhos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    BlindQST20.demixData A ((2 : ℂ) • xi) (fun i => ((2 : ℂ)⁻¹) • rhos i) =
      BlindQST20.demixData A xi rhos :=
  BlindQST20.demixData_gauge A xi rhos (by norm_num)

private example (ξ : Fin 2 → ℝ) (h : ξ 0 ≠ ξ 1) :
    (DynDecohQST20.vandermonde2 ξ).det ≠ 0 :=
  DynDecohQST20.vandermonde2_det_ne_zero ξ h

private example {psi phi : Fin 2 → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hpsi : psi 0 = (r : ℂ)) (hphi : phi 0 = (r : ℂ))
    (h_pop : ∀ i, FewBasisQST20.absSq (phi i) = FewBasisQST20.absSq (psi i))
    (h_bal : ∀ i j, FewBasisQST20.absSq (phi i + phi j) =
      FewBasisQST20.absSq (psi i + psi j))
    (h_imag : ∀ i j, FewBasisQST20.absSq (phi i + Complex.I * phi j) =
      FewBasisQST20.absSq (psi i + Complex.I * psi j)) :
    phi = psi :=
  FewBasisQST20.pure_state_recovery hr hpsi hphi h_pop h_bal h_imag

private example (mu p lam : ℝ) :
    FourDMin3P19.expectedCounts 10 mu p lam ≤ 10 * (mu * p + lam) :=
  FourDMin3P19.expectedCounts_le_linear (by norm_num)

private example (a b p q : ℝ) :
    3 * FourierPure20.probD a b p q 0 - (a ^ 2 + b ^ 2) =
      2 * a * b * Real.cos (q - p) := by
  simpa only [sub_zero] using FourierPure20.probD_recover a b p q 0

private example (theta mu phi phase : ℝ) (hpos : 0 < mu * Real.sin theta)
    (hpeak : InterferoQST20.intensity theta mu phi phase =
      InterferoQST20.intensity theta mu phi phi) : Real.cos (phase - phi) = 1 :=
  (InterferoQST20.intensity_eq_peak_iff theta mu phi phase hpos).mp hpeak

private example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (likelihood : α → ℝ) (hL : Measurable likelihood) (hInt : Integrable likelihood μ)
    (hnonneg : ∀ x, 0 ≤ likelihood x) (hmax : ∀ x, likelihood x ≤ 1)
    (hZ : (0 : ℝ) < ∫ x, likelihood x ∂μ) :
    (∫ x in {x | 1 / 2 ≤ likelihood x}, likelihood x ∂μ) / (∫ x, likelihood x ∂μ) =
      ((1 / 2) * μ.real {x | 1 / 2 ≤ likelihood x} +
        ∫ t in (1 / 2 : ℝ)..1, μ.real {x | t ≤ likelihood x}) /
        (∫ t in (0 : ℝ)..1, μ.real {x | t ≤ likelihood x}) :=
  IntrinBayes19.credibility_eq_layer_integral μ likelihood hL hInt hnonneg hmax
    (1 / 2) (by norm_num) (by norm_num) hZ

private example (design invert : Matrix (Fin 3) (Fin 3) ℂ)
    (hinvert : design * invert = 1) (data : Fin 3 → ℂ) :
    design.mulVec (invert.mulVec data) = data :=
  LocalRandQST19.linear_inversion_reproduces design invert hinvert data

private example (copies : ℝ) : MSEAdaptPure20.mseUnitary 2 copies = 4 / copies := by
  norm_num [MSEAdaptPure20.mseUnitary_eq]

private example (eps delta : ℝ) (heps : 0 < eps) (hdelta : 0 < delta) :
    4 * Real.exp (-(SelectQST19.copiesBound eps delta * eps ^ 2) / 4) = delta :=
  SelectQST19.tail_bound_copiesBound eps delta heps hdelta

private example (η η' e : ℝ) (hη : |η - η'| ≤ e) :
    |(1 / 2) * η - (1 / 2) * η'| ≤ (1 / 2) * e :=
  SelfCalErr19.ratio_error_propagation (1 / 2) η η' e (by norm_num) hη

private example (r s : ℝ) : SmoothMeas19.blochMSE r s =
    2 * (SmoothMeas19.blochTraceDistance r s) ^ 2 :=
  SmoothMeas19.blochMSE_eq_two_mul_traceDistance_sq r s

private example (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (n : ℕ) :
    TrustCV19.diagonalTraceDistance p (TrustCV19.fockTruncate p 2) n ≤
      TrustCV19.meanEnergy p n / (2 * ((2 : ℝ) + 1)) :=
  TrustCV19.diagonalTraceDistance_truncate_le p hp 2 n

private example (phase : ℝ) (hphase : Real.sin phase ≠ 0) :
    WavePrec19.fisherBinary ((1 + Real.cos phase) / 2) (-(Real.sin phase) / 2) = 1 :=
  WavePrec19.fisherBinary_phase phase hphase

end QatlibQuantumMeasurement.Papers
