module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialNormalize

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

variable {d : ℕ}

/-- A nonzero traceless Hermitian perturbation is a positive multiple of the
difference of two density matrices. -/
theorem trace_zero_density_difference (A : Operator d) (hA : A.IsHermitian)
    (ht : A.trace = 0) (hn : A ≠ 0) :
    ∃ (x y : Operator d) (t : ℝ), IsDensityOperator x ∧ IsDensityOperator y ∧
      0 < t ∧ A = ((t : ℝ) : ℂ) • (x - y) := by
  let V := A⁺
  let W := A⁻
  have hpart : V - W = A := CFC.posPart_sub_negPart A hA
  have hV : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)
  have hW : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)
  have htr : V.trace = W.trace := sub_eq_zero.mp (by rw [← Matrix.trace_sub,hpart,ht])
  have hnonzero : V.trace ≠ 0 := by
    intro hz
    have hvz := hV.trace_eq_zero_iff.mp hz
    have hwz := hW.trace_eq_zero_iff.mp (htr ▸ hz)
    apply hn
    simpa [hvz,hwz] using hpart.symm
  let t := V.trace.re
  have htrV : (t : ℂ) = V.trace := by
    apply Complex.ext
    · simp [t]
    · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp hV.trace_nonneg).2
  have htpos : 0 < t := lt_of_le_of_ne (Complex.nonneg_iff.mp hV.trace_nonneg).1
    (fun h => hnonzero (by rw [← htrV, ← h]; simp))
  let x := ((t⁻¹ : ℝ) : ℂ) • V
  let y := ((t⁻¹ : ℝ) : ℂ) • W
  have hnorm : ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ htpos.ne', Complex.ofReal_one]
  refine ⟨x, y, t, ?_, ?_, htpos, ?_⟩
  · exact ⟨hV.smul (by exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr htpos.le, by simp⟩), by
      rw [show x.trace = ((t⁻¹ : ℝ) : ℂ) * V.trace by simp [x, Matrix.trace_smul], ← htrV, hnorm]⟩
  · exact ⟨hW.smul (by exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr htpos.le, by simp⟩), by
      rw [show y.trace = ((t⁻¹ : ℝ) : ℂ) * W.trace by simp [y, Matrix.trace_smul], ← htr, ← htrV, hnorm]⟩
  change A = (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • V - ((t⁻¹ : ℝ) : ℂ) • W)
  rw [smul_sub, smul_smul, smul_smul, mul_comm (t : ℂ), hnorm, one_smul, one_smul, hpart]

end QatlibQuantumMeasurement.Papers.SeqTomog20
