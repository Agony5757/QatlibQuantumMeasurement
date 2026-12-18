module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.EntSecant13.WState

@[expose] public section

/-!
# Exact rank three and the exceptional W state (`EntSecant13`)

The two-qubit slices of the three-qubit W vector form the matrix pencil `[[0, 1], [1, 0]]`
and `[[1, 0], [0, 0]]`. A direct determinant calculation shows that these two matrices
cannot lie in the span of two rank-one matrices. Consequently W has exact secant rank
three and, together with the approximation in `WState`, is exceptional at border rank two.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators

private def wSliceZero : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private def wSliceOne : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

private theorem wSliceZero_det_sub_smul (t : ℂ) :
    (wSliceZero - t • wSliceOne).det = -1 := by
  simp [wSliceZero, wSliceOne, Matrix.det_fin_two, smul_eq_mul]

private theorem wSliceOne_det : wSliceOne.det = 0 := by
  norm_num [wSliceOne, Matrix.det_fin_two]

private theorem wSliceOne_ne_zero : wSliceOne ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [wSliceOne] at h00

private theorem not_two_rank_one_span
    (S E U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.det = 0) (hV : V.det = 0) (hEdet : E.det = 0) (hEne : E ≠ 0)
    (hpencil : ∀ t : ℂ, (S - t • E).det = -1)
    (p q r s : ℂ) (hS : S = p • U + q • V) (hE : E = r • U + s • V) : False := by
  let B := U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1
  have hUcoord := hU
  have hVcoord := hV
  rw [Matrix.det_fin_two] at hUcoord hVcoord
  have hSdet : S.det = -1 := by simpa using hpencil 0
  have hScoef : p * q * B = -1 := by
    rw [hS, Matrix.det_fin_two] at hSdet
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hSdet
    dsimp [B]
    linear_combination hSdet - p ^ 2 * hUcoord - q ^ 2 * hVcoord
  have hEcoef : r * s * B = 0 := by
    rw [hE, Matrix.det_fin_two] at hEdet
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEdet
    dsimp [B]
    linear_combination hEdet - r ^ 2 * hUcoord - s ^ 2 * hVcoord
  have hB : B ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hScoef
    norm_num at hScoef
  have hrs : r * s = 0 := by
    have hprod : (r * s) * B = 0 := by simpa [mul_assoc] using hEcoef
    exact (mul_eq_zero.mp hprod).resolve_right hB
  rcases mul_eq_zero.mp hrs with hr | hs
  · have hsne : s ≠ 0 := by
      intro hszero
      apply hEne
      rw [hE, hr, hszero]
      simp
    have hEV : E = s • V := by simpa [hr] using hE
    have hpU : p • U = S - (q / s) • E := by
      rw [hS, hEV]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hsne]
      ring
    have hdetzero : (p • U).det = 0 := by simp [hU]
    have hdetminus : (S - (q / s) • E).det = -1 := hpencil (q / s)
    rw [← hpU, hdetzero] at hdetminus
    norm_num at hdetminus
  · have hrne : r ≠ 0 := by
      intro hrzero
      apply hEne
      rw [hE, hs, hrzero]
      simp
    have hEU : E = r • U := by simpa [hs] using hE
    have hqV : q • V = S - (p / r) • E := by
      rw [hS, hEU]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hrne]
      ring
    have hdetzero : (q • V).det = 0 := by simp [hV]
    have hdetminus : (S - (p / r) • E).det = -1 := hpencil (p / r)
    rw [← hqV, hdetzero] at hdetminus
    norm_num at hdetminus

/-- The three-qubit W vector cannot be written as a sum of two decomposable tensors. -/
public theorem wState_not_rankAtMost_two : ¬ RankAtMost separableCone 2 wState := by
  rintro ⟨f, hf, hsum⟩
  rw [Fin.sum_univ_two] at hsum
  rcases hf 0 with ⟨a, b, c, habc⟩
  rcases hf 1 with ⟨d, e, g, hdeg⟩
  rw [habc, hdeg] at hsum
  have hS : wSliceZero =
      c 0 • Matrix.vecMulVec a b + g 0 • Matrix.vecMulVec d e := by
    ext i j
    have h := congr_fun (congr_fun (congr_fun hsum i) j) 0
    fin_cases i <;> fin_cases j <;>
      simp [wSliceZero, product3, wState, basis3, basisVector,
        Matrix.vecMulVec_apply, smul_eq_mul] at h ⊢ <;> simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
  have hE : wSliceOne =
      c 1 • Matrix.vecMulVec a b + g 1 • Matrix.vecMulVec d e := by
    ext i j
    have h := congr_fun (congr_fun (congr_fun hsum i) j) 1
    fin_cases i <;> fin_cases j <;>
      simp [wSliceOne, product3, wState, basis3, basisVector,
        Matrix.vecMulVec_apply, smul_eq_mul] at h ⊢ <;> simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
  exact not_two_rank_one_span wSliceZero wSliceOne
    (Matrix.vecMulVec a b) (Matrix.vecMulVec d e)
    (Matrix.det_vecMulVec a b) (Matrix.det_vecMulVec d e)
    wSliceOne_det wSliceOne_ne_zero wSliceZero_det_sub_smul
    (c 0) (g 0) (c 1) (g 1) hS hE

/-- The three-qubit W vector has exact secant rank three. -/
public theorem wState_rank_three :
    RankAtMost separableCone 3 wState ∧ ¬ RankAtMost separableCone 2 wState :=
  ⟨wState_rankAtMost_three, wState_not_rankAtMost_two⟩

/-- The W vector is exceptional at border rank two: it lies in the closure of the rank-two
locus but has no two-term decomposition. -/
public theorem wState_exceptionalAt_two : ExceptionalAt separableCone 2 wState :=
  ⟨wState_borderRankAtMost_two, wState_not_rankAtMost_two⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
