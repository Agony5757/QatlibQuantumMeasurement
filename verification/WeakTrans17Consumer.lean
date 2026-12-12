module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.WeakTrans17.RemoteWeakValue

open QatlibQuantumMeasurement.Papers.WeakTrans17
open scoped Matrix Kronecker

/-- Concrete qubit parameters for Bell-diagonal resource `c = (1, -1, 1)` (maximally entangled). -/
private def bellC : Fin 3 → ℝ := ![1, -1, 1]
private def axisX : Fin 3 → ℝ := ![1, 0, 0]
private def axisY : Fin 3 → ℝ := ![0, 1, 0]

/-- Eq. (1) erratum `e001` witness: unscaled weak values do not generally form a normalized state. -/
example :
    ∃ (b₀ ψ : Fin 2 → ℂ),
      (∀ k, b₀ k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ∧
      (∑ k : Fin 2, ‖ψ k‖ ^ 2 = 1) ∧
      (∑ j : Fin 2, star (b₀ j) * ψ j ≠ 0) ∧
      (∑ k : Fin 2, ‖pureProjWeakValue b₀ ψ k‖ ^ 2) ≠ 1 :=
  weakValue_sum_not_normalized_in_general

/-- SM Eq. (14): exact Set 1 Bob expectation on the Bell-diagonal resource. -/
example (g wIm : ℝ) :
    (blochObs axisX * set1BobStateFirstOrder g wIm (blochObs axisX) (bellDiagState bellC)).trace =
      -(((2 * g * wIm : ℝ) : ℂ)) *
        ((axisX 0 : ℂ) * (axisX 0 : ℂ) * (bellC 0 : ℂ) +
         (axisX 1 : ℂ) * (axisX 1 : ℂ) * (bellC 1 : ℂ) +
         (axisX 2 : ℂ) * (axisX 2 : ℂ) * (bellC 2 : ℂ)) :=
  bellDiag_set1_eq14 g wIm bellC axisX axisX

/-- Corrected SM Eq. (15): exact Set 2 weak-partial-value and Bob expectation on Bell-diagonal resource. -/
example (g : ℝ) (wI : ℂ) :
    weakPartialValue projZMinus (blochObs axisY) (bellDiagState bellC) = -(axisY 2 : ℂ) ∧
    (blochObs axisX *
        set2BobStateFirstOrder g wI (weakPartialValue projZMinus (blochObs axisY) (bellDiagState bellC))
          projZMinus (blochObs axisY) (bellDiagState bellC)).trace =
      -((axisX 2 : ℂ) * (bellC 2 : ℂ))
        - (2 : ℂ) * (g : ℂ) * (wI.re : ℂ) *
            ((axisX 0 : ℂ) * (axisY 1 : ℂ) * (bellC 0 : ℂ) - (axisX 1 : ℂ) * (axisY 0 : ℂ) * (bellC 1 : ℂ))
        - (2 : ℂ) * (g : ℂ) * (wI.im : ℂ) *
            ((axisX 0 : ℂ) * (axisY 0 : ℂ) * (bellC 0 : ℂ) + (axisX 1 : ℂ) * (axisY 1 : ℂ) * (bellC 1 : ℂ)) :=
  bellDiag_set2_eq15_corrected g wI bellC axisY axisX

/-- Bell-diagonal purity formula on p. 4: `Tr(ρ_AB²) = (1 + c₁² + c₂² + c₃²) / 4`. -/
example :
    (bellDiagState bellC * bellDiagState bellC).trace =
      (1 / 4 : ℂ) * (1 + (bellC 0 : ℂ) ^ 2 + (bellC 1 : ℂ) ^ 2 + (bellC 2 : ℂ) ^ 2) :=
  bellDiagState_purity bellC

/-- Confirmed erratum `e002`/`e003` concrete witness (`-2` vs printed `+2`). -/
example :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let m : Fin 3 → ℝ := ![1, 0, 0]
    let wI : ℂ := Complex.I
    let wA := weakPartialValue projZMinus (blochObs n) (bellDiagState c)
    (blochObs m * set2BobStateFirstOrder 1 wI wA projZMinus (blochObs n) (bellDiagState c)).trace =
      -2 :=
  eq5_and_eq15_printed_sign_fails

/-- Confirmed erratum `e004` counterexample on tensor commutators. -/
example :
    (σZ ⊗ₖ (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (σZ ⊗ₖ (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) -
      (σZ ⊗ₖ (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (σZ ⊗ₖ (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠
    (σZ * σZ - σZ * σZ) ⊗ₖ
      ((σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
       (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
  tensor_commutator_ne_commutator_tensor

/-- Separable classically correlated resource (`c = (0, 0, 1)`) suffices for Set 1 extraction. -/
example (g wIm : ℝ) :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    let n : Fin 3 → ℝ := ![0, 0, 1]
    (blochObs n * set1BobStateFirstOrder g wIm (blochObs n) (bellDiagState c)).trace =
      -((2 * g * wIm : ℝ) : ℂ) :=
  classical_correlated_separable_state_works g wIm

/-- Confirmed erratum `e005` witnesses: orthogonal input state gives zero post-selection
probability, and the true Born probability `1/2` differs from the printed purity ratio `1/4`. -/
example (g : ℝ) (PI A : Matrix (Fin 2) (Fin 2) ℂ) (ρAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let πPlus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σX)
    let ρMinus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - σX)
    (ptraceIA ((πPlus ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        weakInteractFirstOrder g PI ρMinus A ρAB)).trace = 0 :=
  set1_postselection_prob_vanishes_orthogonal g PI A ρAB

example :
    let πPlus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σX)
    let ρZero : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σZ)
    let ρAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 4 : ℂ) • 1
    let ρ : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ := ρZero ⊗ₖ ρAB
    let P : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ := πPlus ⊗ₖ 1
    (P * ρ).trace = (1 / 2 : ℂ) ∧
    (P * (ρ * ρ)).trace / (P * ρ).trace = (1 / 4 : ℂ) ∧
    (P * ρ).trace ≠ (P * (ρ * ρ)).trace / (P * ρ).trace :=
  born_prob_ne_purity_ratio
