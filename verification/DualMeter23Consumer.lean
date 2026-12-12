module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QatlibQuantumMeasurement.Papers.DualMeter23.WeightedMeter

open QatlibQuantumMeasurement.Papers.DualMeter23
open scoped Matrix Kronecker

/-- Concrete qubit density matrix with an imaginary off-diagonal entry `ρ_{0,1} = (1 - 2i) / 5`. -/
private noncomputable def complexQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), (1 - 2 * Complex.I) / 5;
     (1 + 2 * Complex.I) / 5, (2 / 5 : ℂ)]

private theorem complexQubit_hermitian : complexQubitᴴ = complexQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexQubit, Matrix.conjTranspose_apply]
  ring

/-- Reconstruct the complex off-diagonal coordinate `ρ_{0,1}` at `g = π / 4` (`sin(2g) = 1`). -/
example :
    complexQubit 0 1 =
      ((sigmaPlus * postselectedMeter (0 : Fin 2) 1 1 (Real.pi / 4) complexQubit).trace +
        (sigmaMinus * postselectedMeter (0 : Fin 2) 1 0 (Real.pi / 4) complexQubit).trace) /
      (2 * (Real.sin (2 * (Real.pi / 4)) : ℂ)) :=
  offDiag_eq_div_two_sin (by decide) (by
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h, Real.sin_pi_div_two]; norm_num) complexQubit

/-- Swapping the indices `(0, 1) ↔ (1, 0)` conjugates the combined weighted postselection trace. -/
example (g : ℝ) :
    (sigmaPlus * postselectedMeter (1 : Fin 2) 0 0 g complexQubit).trace +
      (sigmaMinus * postselectedMeter (1 : Fin 2) 0 1 g complexQubit).trace =
      star ((sigmaPlus * postselectedMeter (0 : Fin 2) 1 1 g complexQubit).trace +
        (sigmaMinus * postselectedMeter (0 : Fin 2) 1 0 g complexQubit).trace) :=
  weighted_postselection_sum_swap_conj (by decide) g complexQubit_hermitian

/-- At zero coupling `g = 0`, both postselection meter traces vanish identically, confirming the
division formula cannot be inverted when `sin(2g) = 0`. -/
example :
    (sigmaPlus * postselectedMeter (0 : Fin 2) 1 1 0 complexQubit).trace = 0 ∧
      (sigmaMinus * postselectedMeter (0 : Fin 2) 1 0 0 complexQubit).trace = 0 :=
  weighted_postselection_zero_coupling (by decide) complexQubit

/-- Exact matrix-exponential coupling unitary holds for a qutrit off-diagonal pair `(0, 2)`. -/
example (g : ℝ) :
    NormedSpace.exp (-(Complex.I * (g : ℂ)) • (efficientObs (0 : Fin 3) 2 ⊗ₖ pauliY)) =
      couplingUnitary (0 : Fin 3) 2 g :=
  exp_coupling_eq_couplingUnitary (by decide) g

/-- Two-qubit collective recovery (Eq. (3)) for the anti-diagonal entry `⟨00|ρ|11⟩`. -/
example (ρ : Matrix (MultiIdx (fun _ : Fin 2 => 2)) (MultiIdx (fun _ : Fin 2 => 2)) ℂ) :
    ρ (fun _ => 0) (fun _ => 1) =
      ((multiSigmaPlus (fun _ => 0) (fun _ => 1) *
          multiPostselectedMeter (fun _ => 0) (fun _ => 1) (fun _ => 1) (Real.pi / 4) ρ).trace +
        (multiSigmaMinus (fun _ => 0) (fun _ => 1) *
          multiPostselectedMeter (fun _ => 0) (fun _ => 1) (fun _ => 0) (Real.pi / 4) ρ).trace) /
      (2 * (Real.sin (2 * (Real.pi / 4)) : ℂ) ^
        Fintype.card (ActiveSite (d := fun _ : Fin 2 => 2) (fun _ => 0) (fun _ => 1))) :=
  multi_offDiag_eq_div_two_sin_pow (fun _ => 0) (fun _ => 1) (by
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h, Real.sin_pi_div_two]; norm_num) ρ
