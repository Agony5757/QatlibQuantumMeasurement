module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Acharya25

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Definition 1.3, Eq. (1): the measurement information channel of an
outcome family `M` acting on a matrix `A`,
`MIC(A) = ∑ a, (tr (M a * A) / tr (M a)) • M a`. -/
noncomputable def mic (M : α → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a, ((M a * A).trace / (M a).trace) • M a

/-- Definition 1.3, Eq. (1) (trace identity): if every outcome operator has
nonzero trace and the outcome operators sum to the identity, then the MIC
preserves the trace, `tr (MIC A) = tr A`. -/
theorem trace_mic (M : α → Matrix ι ι ℂ) (hM : ∀ a, (M a).trace ≠ 0)
    (hsum : ∑ a, M a = 1) (A : Matrix ι ι ℂ) :
    (mic M A).trace = A.trace := by
  have hterm : ∀ a, (((M a * A).trace / (M a).trace) • M a).trace
      = (M a * A).trace := by
    intro a
    rw [Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ (hM a)]
  calc (mic M A).trace
      = ∑ a, (((M a * A).trace / (M a).trace) • M a).trace := by
        rw [mic, Matrix.trace_sum]
    _ = ∑ a, (M a * A).trace := by simp only [hterm]
    _ = ((∑ a, M a) * A).trace := by rw [Finset.sum_mul, Matrix.trace_sum]
    _ = A.trace := by rw [hsum, Matrix.one_mul]

/-- Definition 1.3, Eq. (1) (identity fixed point): under the same
hypotheses, the MIC fixes the identity, `MIC 1 = 1`. -/
theorem mic_one (M : α → Matrix ι ι ℂ) (hM : ∀ a, (M a).trace ≠ 0)
    (hsum : ∑ a, M a = 1) : mic M 1 = 1 := by
  have hterm : ∀ a, (((M a * 1).trace / (M a).trace) • M a) = M a := by
    intro a
    rw [Matrix.mul_one, div_self (hM a), one_smul]
  calc mic M 1 = ∑ a, M a := by
        rw [mic]
        exact Finset.sum_congr rfl (fun a _ => hterm a)
    _ = 1 := hsum

end QatlibQuantumMeasurement.Papers.Acharya25
