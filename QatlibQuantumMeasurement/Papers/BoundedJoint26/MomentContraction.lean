module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.MeasurementIsometry

@[expose] public section

/-!
# Swap contractions of a supplied second moment

Section 5.3.2 of arXiv:2609.10514v2 contracts a doubled-space second moment
against a support block. We establish the matrix identities conditional on
the supplied moment, independently of its stochastic derivation.
-/

open scoped Matrix Kronecker

namespace QatlibQuantumMeasurement.Papers.BoundedJoint26

open QatlibQuantumMeasurement.Papers.MpoTomog24 (copySwap frobeniusSq trace_square_re_eq_frobeniusSq)

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "F" => (copySwap : Matrix (I × I) (I × I) ℂ)

private theorem copySwap_mul_apply (A : Matrix (I × I) (I × I) ℂ) (i j : I × I) :
    (F * A) i j = A i.swap j := by
  rw [Matrix.mul_apply]
  have hs (b : I × I) : i = b.swap ↔ b = i.swap := by
    constructor <;> intro h <;> simpa using (congrArg Prod.swap h).symm
  simp [copySwap, hs]

private theorem copySwap_sq : F * F = 1 := by
  ext i j
  rw [copySwap_mul_apply]
  simp [copySwap, Matrix.one_apply]

private theorem trace_swap_tensor_self (A : Matrix I I ℂ) :
    (F * (A ⊗ₖ A)).trace = (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  conv_rhs => simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [copySwap_mul_apply]
  exact mul_comm _ _

/-- The pointwise compression identity used in Eq. (111). -/
theorem frobeniusSq_compression_eq_swap (Q E : Matrix I I ℂ)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hE : E.IsHermitian) :
    frobeniusSq (Q * E * Q) = (F * (Q ⊗ₖ Q) * (E ⊗ₖ E)).trace.re := by
  have hH : (Q * E * Q).IsHermitian := by
    change (Q * E * Q)ᴴ = Q * E * Q
    simp only [Matrix.conjTranspose_mul, hQ.eq, hE.eq, Matrix.mul_assoc]
  have hSquare : (Q * E * Q) * (Q * E * Q) = Q * E * Q * E * Q := by
    calc
      _ = (Q * E) * (Q * Q) * E * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQQ]
  have hTrace : (Q * E * Q * E * Q).trace = ((Q * E) * (Q * E)).trace := by
    calc
      _ = (Q * (Q * E * Q * E)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q * Q) * E * Q * E).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQQ, Matrix.mul_assoc (Q * E) Q E]
  rw [← trace_square_re_eq_frobeniusSq _ hH, hSquare, hTrace, Matrix.mul_assoc F (Q ⊗ₖ Q) (E ⊗ₖ E),
    ← Matrix.mul_kronecker_mul, trace_swap_tensor_self]

/-- The doubled-space matrix expression on the right of Eq. (112).
`jMean` denotes the supplied expected outcome width. -/
noncomputable def gaussianCenteredMoment (ρ : Matrix I I ℂ) (N s jMean : ℝ) :
    Matrix (I × I) (I × I) ℂ :=
  (-N⁻¹) • (ρ ⊗ₖ ρ) + N⁻¹ • (((ρ ⊗ₖ (1 : Matrix I I ℂ)) + ((1 : Matrix I I ℂ) ⊗ₖ ρ)) * F) +
    (jMean / (N * s)) • F

/-- The algebraic contraction in Eq. (114). A block `Q` annihilating `ρ`
removes both state-dependent terms of the supplied Eq. (112) moment. -/
theorem offSupport_moment_trace (ρ Q : Matrix I I ℂ) (N s jMean : ℝ) (hρ : Q * ρ = 0) :
    (F * (Q ⊗ₖ Q) * gaussianCenteredMoment ρ N s jMean).trace =
      ((jMean / (N * s) : ℝ) : ℂ) * Q.trace ^ 2 := by
  have hA : (Q ⊗ₖ Q) * (ρ ⊗ₖ ρ) = 0 := by
    simp [← Matrix.mul_kronecker_mul, hρ]
  have hB : (Q ⊗ₖ Q) * (((ρ ⊗ₖ (1 : Matrix I I ℂ)) +
      ((1 : Matrix I I ℂ) ⊗ₖ ρ)) * F) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_add]
    simp [← Matrix.mul_kronecker_mul, hρ]
  have hC : (F * (Q ⊗ₖ Q) * F).trace = Q.trace ^ 2 := by
    rw [Matrix.trace_mul_cycle, copySwap_sq, Matrix.one_mul, Matrix.trace_kronecker, pow_two]
  have hMoment : (Q ⊗ₖ Q) * gaussianCenteredMoment ρ N s jMean =
      (jMean / (N * s)) • ((Q ⊗ₖ Q) * F) := by
    simp only [gaussianCenteredMoment, Matrix.mul_add, Matrix.mul_smul, hA, hB, smul_zero,
      zero_add]
  rw [Matrix.mul_assoc, hMoment, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    ← Matrix.mul_assoc, hC]

end QatlibQuantumMeasurement.Papers.BoundedJoint26
