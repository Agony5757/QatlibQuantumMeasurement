module

import QatlibQuantumMeasurement.Papers.Subcycle23.ModeTransform

open QatlibQuantumMeasurement.Papers.Subcycle23
open MeasureTheory

/-- At zero squeezing (`ζ_S = 0, ζ_T = 0`), the transformed characteristic function degenerates
to the single-mode marginal `χ_TM(β, 0)` with no conjugate mixing. -/
example (χTM : ℂ × ℂ → ℂ) (β : ℂ) :
    chiSA zeroSingleSqueeze zeroTwoModeSqueeze χTM β = χTM (β, 0) :=
  chiSA_zero_squeezing χTM β

/-- With nonzero single-mode and two-mode squeezing, the transformed arguments explicitly track
both `β` and its conjugate `star β` with opposite signs across the two modes. -/
example (rS φS rT : ℝ) (β : ℂ) :
    let pS := singleSqueezeOfHyperbolic rS φS
    let pT := twoModeSqueezeOfHyperbolic rT
    reducedArg pS pT β =
      ((pT.μT : ℂ) * ((pS.μS : ℂ) * β - pS.νS * star β), -(pT.νT : ℂ) * star β) :=
  rfl

/-- Nonzero squeezing preserves the unit Jacobian determinant `det[D β̃_SA] = 1` and induces an
explicit thermal broadening and phase-sensitive conjugate cross term on the vacuum state. -/
example (rS φS rT : ℝ) (β : ℂ) :
    let pS := singleSqueezeOfHyperbolic rS φS
    let pT := twoModeSqueezeOfHyperbolic rT
    LinearMap.det (squeezeLinearMap pS) = 1 ∧
      ‖(reducedArg pS pT β).1‖ ^ 2 + ‖(reducedArg pS pT β).2‖ ^ 2 =
        (pT.μT ^ 2 * (pS.μS ^ 2 + ‖pS.νS‖ ^ 2) + pT.νT ^ 2) * ‖β‖ ^ 2 -
          2 * pT.μT ^ 2 * pS.μS * (pS.νS * (star β) ^ 2).re :=
  ⟨det_squeezeLinearMap _, vacuum_transformed_norm_sq _ _ β⟩

/-- For any nonzero nonlinear squeezing strength `θ ≠ 0`, the ordering parameter obeys `s̃ < -1`
and the Eq. (37) Fourier integrand for the two-mode vacuum is Lebesgue integrable. -/
example (rS φS rT : ℝ) {θ : ℝ} (hθ : θ ≠ 0) (z : ℂ) :
    let pS := singleSqueezeOfHyperbolic rS φS
    let pT := twoModeSqueezeOfHyperbolic rT
    orderingParam θ < -1 ∧
      Integrable
        (fun β : ℂ =>
          vacuumChiTM (reducedArg pS pT β) *
            Complex.exp (-2 * Complex.I * ((β * star z).im : ℂ) +
              (orderingParam θ : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) / 2))
        volume := by
  intro pS pT
  refine ⟨orderingParam_lt_neg_one hθ, ?_⟩
  have hs : orderingParam θ < 0 := by linarith [orderingParam_lt_neg_one hθ]
  have hmeas : AEStronglyMeasurable (chiSA pS pT vacuumChiTM) volume := by
    unfold chiSA vacuumChiTM reducedArg squeezeArg
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hbound : ∀ p : ℂ × ℂ, ‖vacuumChiTM p‖ ≤ 1 := by
    intro p
    unfold vacuumChiTM
    rw [Complex.norm_exp]
    have hre : (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) / 2)).re =
        -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) := by
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    rw [hre]
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by positivity
    linarith
  exact integrable_quasiprob_integrand pS pT hs hmeas hbound z
