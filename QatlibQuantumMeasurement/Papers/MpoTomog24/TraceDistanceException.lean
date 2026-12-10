module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.TracePowerBounds
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-! Counterexample to the unrestricted trace-norm comparison in Lemma 4. -/

public section

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open MatrixOrder
open scoped Matrix.Norms.Frobenius ComplexOrder

set_option autoImplicit false

private def truth : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else 0

private def delta : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal fun i => if i.val < 4 then 1 else -1

private theorem delta_herm : delta.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  change star (fun i : Fin 8 => if i.val < 4 then (1 : ℂ) else -1) = _
  funext i
  simp only [Pi.star_apply]
  split <;> simp

private theorem delta_square : delta * delta = 1 := by
  rw [delta, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]

/-- The printed estimate in Lemma 4 fails even for Hermitian trace-one
estimates and an exactly rank-one truth state. -/
theorem mpo_trace_norm_bound_counterexample :
    ∃ Y X : Matrix (Fin 8) (Fin 8) ℂ,
    Y.PosSemidef ∧ Y.rank = 1 ∧ Y.trace = 1 ∧ X.IsHermitian ∧ X.trace = 1 ∧
      2 * ‖X-Y‖ < (X-Y).traceNorm := by
  have hTruthPSD : truth.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [truth]
    split <;> norm_num
  have hTruthRank : truth.rank = 1 := by
    rw [truth, Matrix.rank_diagonal]
    let e : {i : Fin 8 // (if i = 0 then (1 : ℂ) else 0) ≠ 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun i => Subtype.ext (by
          symm
          by_contra hi
          exact i.2 (ite_eq_right hi))
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (by simp)
  have hTruthTrace : truth.trace = 1 := by simp [truth, Matrix.trace_diagonal]
  have hDeltaTrace : delta.trace = 0 := by
    norm_num [delta, Matrix.trace_diagonal, Fin.sum_univ_succ]
  have hTraceNorm : delta.traceNorm = 8 := by
    unfold Matrix.traceNorm
    rw [delta_herm.eq, delta_square, CFC.sqrt_one]
    norm_num [Matrix.trace_one]
  have hFrob : ‖delta‖^2 = 8 := by
    rw [← frobeniusSq_eq_norm_sq, ← trace_square_re_eq_frobeniusSq delta delta_herm,
      delta_square]
    norm_num [Matrix.trace_one]
  refine ⟨truth, truth+delta, hTruthPSD, hTruthRank, hTruthTrace, hTruthPSD.1.add delta_herm, ?_, ?_⟩
  · rw [Matrix.trace_add, hTruthTrace, hDeltaTrace, add_zero]
  · rw [add_sub_cancel_left, hTraceNorm]
    have h : ‖delta‖ < 4 := by
      by_contra! h
      nlinarith only [hFrob, mul_nonneg (show 0 ≤ ‖delta‖ - 4 by linarith) (show 0 ≤ ‖delta‖+4 by positivity)]
    linarith only [h]

end QatlibQuantumMeasurement.Papers.MpoTomog24
