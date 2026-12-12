module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.OptOscNet16

open Matrix
open scoped BigOperators Kronecker

variable {C M Mode : Type*} [Fintype C] [Fintype M] [Fintype Mode]
  [DecidableEq C] [DecidableEq M]

/-- The source normal-mode quadrature at phase θ for the supplied
annihilation operator, in a finite matrix model. -/
noncomputable def normalQuadrature (b : Matrix M M ℂ) (θ : ℝ) : Matrix M M ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (Complex.exp (-Complex.I * (θ : ℂ)) • b + Complex.exp (Complex.I * (θ : ℂ)) • bᴴ)

/-- The mode weights √2 |βⱼ| in Eq. (36). -/
noncomputable def displacementGain (magnitudes : Mode → ℝ) (j : Mode) : ℝ :=
  Real.sqrt 2 * magnitudes j

/-- The sum of mechanical quadratures selected by one displacement setting. -/
def mechanicalReadout (Q : Mode → Matrix M M ℂ) (gain : Mode → ℝ) : Matrix M M ℂ :=
  ∑ j, (gain j : ℂ) • Q j

/-- The calibrated Eq. (36) cavity momentum after the phase-free interaction,
represented on the product of the cavity and mechanical spaces. -/
def cavityReadout (P : Matrix C C ℂ) (Q : Mode → Matrix M M ℂ)
    (gain : Mode → ℝ) : Matrix (C × M) (C × M) ℂ :=
  P ⊗ₖ (1 : Matrix M M ℂ) - (1 : Matrix C C ℂ) ⊗ₖ mechanicalReadout Q gain

/-- The raw moment measured on the actual product optical and mechanical state. -/
def readoutMoment (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (gain : Mode → ℝ) (k : ℕ) : ℂ :=
  ((V ⊗ₖ ρ) * cavityReadout P Q gain ^ k).trace

omit [Fintype Mode] in
/-- The square-root displacement convention allows a prescribed nonnegative
gain to be specified by its magnitude, independently of the choice of phase. -/
theorem displacementGain_normalized (gain : Mode → ℝ) (j : Mode) :
    displacementGain (fun i => gain i / Real.sqrt 2) j = gain j := by
  unfold displacementGain
  rw [← mul_div_assoc, mul_comm (Real.sqrt 2),
    mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]

private theorem kronecker_power (A : Matrix C C ℂ) (B : Matrix M M ℂ) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- The exact binomial moment relation in Eq. (15) for a single addressed
mode, and its network form before expanding the selected mechanical sum
into the individual multinomial terms of Eq. (37). -/
theorem readout_aggregate_moments (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (gain : Mode → ℝ) (n : ℕ) :
    readoutMoment V ρ P Q gain n =
      ∑ k ∈ Finset.antidiagonal n, n.choose k.1 •
        ((V * P ^ k.1).trace * (ρ * (-mechanicalReadout Q gain) ^ k.2).trace) := by
  let A := P ⊗ₖ (1 : Matrix M M ℂ)
  let B := (1 : Matrix C C ℂ) ⊗ₖ (-mechanicalReadout Q gain)
  have hComm : Commute A B := by
    show A * B = B * A
    simp [A, B, ← Matrix.mul_kronecker_mul]
  have hReadout : cavityReadout P Q gain = A + B := by
    have hNeg : B = -((1 : Matrix C C ℂ) ⊗ₖ mechanicalReadout Q gain) := by
      ext x y
      simp [B]
    rw [cavityReadout, hNeg, sub_eq_add_neg]
  rw [readoutMoment, hReadout, hComm.add_pow']
  simp only [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp only [A, B, kronecker_power, one_pow,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_one, Matrix.one_mul]

/-- The first moment in Eq. (37): for centered optical vacuum, the measured
moment is the negative of the selected mechanical first moment. -/
theorem readout_first (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (gain : Mode → ℝ)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0) :
    readoutMoment V ρ P Q gain 1 = -(ρ * mechanicalReadout Q gain).trace := by
  simp [readoutMoment, cavityReadout, Matrix.mul_sub, Matrix.trace_sub,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hV, hρ, hCentered]

private theorem square_readout (P : Matrix C C ℂ) (B : Matrix M M ℂ) :
    (P ⊗ₖ (1 : Matrix M M ℂ) - (1 : Matrix C C ℂ) ⊗ₖ B) ^ 2 =
      (P ^ 2) ⊗ₖ (1 : Matrix M M ℂ) - P ⊗ₖ B - P ⊗ₖ B +
        (1 : Matrix C C ℂ) ⊗ₖ (B ^ 2) := by
  calc
    _ = (P ⊗ₖ (1 : Matrix M M ℂ)) * (P ⊗ₖ (1 : Matrix M M ℂ)) -
        (P ⊗ₖ (1 : Matrix M M ℂ)) * ((1 : Matrix C C ℂ) ⊗ₖ B) -
        ((1 : Matrix C C ℂ) ⊗ₖ B) * (P ⊗ₖ (1 : Matrix M M ℂ)) +
        ((1 : Matrix C C ℂ) ⊗ₖ B) * ((1 : Matrix C C ℂ) ⊗ₖ B) := by noncomm_ring
    _ = _ := by simp [← Matrix.mul_kronecker_mul, pow_two]

/-- The second moment in Eq. (37) separates the calibrated optical
vacuum variance from the squared mechanical readout. No product assumption
on the state of the mechanical modes is needed. -/
theorem readout_second (V : Matrix C C ℂ) (ρ : Matrix M M ℂ) (P : Matrix C C ℂ)
    (Q : Mode → Matrix M M ℂ) (gain : Mode → ℝ)
    (hV : V.trace = 1) (hρ : ρ.trace = 1) (hCentered : (V * P).trace = 0) :
    readoutMoment V ρ P Q gain 2 =
      (V * P ^ 2).trace + (ρ * mechanicalReadout Q gain ^ 2).trace := by
  rw [readoutMoment, cavityReadout, square_readout]
  simp [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hV, hρ, hCentered]

end QatlibQuantumMeasurement.Papers.OptOscNet16
