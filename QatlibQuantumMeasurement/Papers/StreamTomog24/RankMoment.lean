module

public import QuantumInfo.ForMathlib.HermitianMat.CFC
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The rank-controlled trace-norm second moment used in Eq. (125). -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The squared trace norm of a Hermitian matrix is at most its rank
times its squared Hilbert–Schmidt norm. -/
theorem traceNorm_sq_le_rank_mul_norm_sq (A : HermitianMat I ℂ) :
    A.mat.traceNorm^2 ≤ (A.mat.rank : ℝ) * ‖A‖^2 := by
  classical
  let eigenvalues := A.H.eigenvalues
  let s := Finset.univ.filter fun i : I => eigenvalues i ≠ 0
  have hRank : A.mat.rank = s.card := by
    rw [A.H.rank_eq_card_non_zero_eigs]
    exact Fintype.card_subtype (fun i => eigenvalues i ≠ 0)
  have hTrace : A.mat.traceNorm = ∑ i ∈ s, |eigenvalues i| := by
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hz : eigenvalues i = 0 := by simpa [s] using hi
    simp [hz]
  have hSquare : ‖A‖^2 = ∑ i ∈ s, (eigenvalues i)^2 := by
    rw [HermitianMat.norm_eq_sum_eigenvalues_sq A]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hz : eigenvalues i = 0 := by simpa [s] using hi
    simp [hz]
  rw [hTrace, hSquare, hRank]
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |eigenvalues i|))

/-- The rank of a difference of two matrices is at most the sum of the ranks. -/
private theorem rank_difference_le (A B : Matrix I I ℂ) :
    (A-B).rank ≤ A.rank+B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hLin : (A-B).mulVecLin = A.mulVecLin - B.mulVecLin := by
    ext x i
    simp
  rw [hLin]
  have hRange : LinearMap.range (A.mulVecLin - B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  exact (Submodule.finrank_mono hRange).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- For an ensemble of rank-at-most-r estimates and a rank-at-most-r truth,
the weighted squared trace-norm error is at most 2r times the weighted
squared Hilbert–Schmidt error, as in Eq. (125). -/
theorem trace_second_moment_le_of_rank {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o)
    (truth : HermitianMat I ℂ) (est : Ω → HermitianMat I ℂ) {r : ℕ}
    (hTruth : truth.mat.rank ≤ r) (hEst : ∀ o, (est o).mat.rank ≤ r) :
    (∑ o, p o * (est o - truth).mat.traceNorm^2) ≤
      (2*r : ℝ) * ∑ o, p o * ‖est o - truth‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  have hRank : (est o - truth).mat.rank ≤ 2*r := by
    change ((est o).mat-truth.mat).rank ≤ _
    simpa only [two_mul] using (rank_difference_le _ _).trans (Nat.add_le_add (hEst o) hTruth)
  have hReal : ((est o - truth).mat.rank : ℝ) ≤ 2*r := by exact_mod_cast hRank
  calc
    _ ≤ p o * (((est o - truth).mat.rank : ℝ) * ‖est o-truth‖^2) :=
      mul_le_mul_of_nonneg_left (traceNorm_sq_le_rank_mul_norm_sq _) (hp o)
    _ ≤ p o * ((2*r : ℝ)*‖est o-truth‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hReal (sq_nonneg _)) (hp o)
    _ = _ := by ring

/-- The conditional Hilbert–Schmidt bound in Eq. (124), together with
the rank bounds, gives the trace-norm moment bound in Eq. (112). The
inequality uses unnormalized success weights, including zero mass. -/
theorem conditional_trace_moment_le {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o)
    (truth : HermitianMat I ℂ) (est : Ω → HermitianMat I ℂ) {r : ℕ}
    (hTruth : truth.mat.rank ≤ r) (hEst : ∀ o, (est o).mat.rank ≤ r)
    {d n η : ℝ} (hn : 0 < n) (hη : η < 1)
    (hFrob : (∑ o, p o * ‖est o - truth‖^2) ≤
      (∑ o, p o) * ((4*d-3)/((1-η)*n) + 4*η/(1-η))) :
    (∑ o, p o * (est o - truth).mat.traceNorm^2) ≤
      (∑ o, p o) * (8*r*(d+η*n)/((1-η)*n)) := by
  have hGap : 0 < 1-η := sub_pos.mpr hη
  have hScale :
      (2*r : ℝ) * ((4*d-3)/((1-η)*n) + 4*η/(1-η)) ≤
        8*r*(d+η*n)/((1-η)*n) := by
    have heq : 4*η/(1-η) = 4*η*n/((1-η)*n) := by field_simp
    rw [heq, ← add_div]
    simp only [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (mul_pos hGap hn).le
    nlinarith only [Nat.cast_nonneg (α := ℝ) r]
  calc
    _ ≤ (2*r : ℝ) * ∑ o, p o * ‖est o-truth‖^2 :=
      trace_second_moment_le_of_rank p hp truth est hTruth hEst
    _ ≤ (2*r : ℝ) * ((∑ o, p o)*((4*d-3)/((1-η)*n)+4*η/(1-η))) :=
      mul_le_mul_of_nonneg_left hFrob (by positivity)
    _ = (∑ o, p o) * ((2*r : ℝ) * ((4*d-3)/((1-η)*n)+4*η/(1-η))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (Finset.sum_nonneg fun o _ => hp o)

end QatlibQuantumMeasurement.Papers.StreamTomog24
