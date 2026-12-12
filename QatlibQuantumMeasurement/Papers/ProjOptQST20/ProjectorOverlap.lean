module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ProjOptQST20

open Matrix

variable {n : ℕ}

/-- A Hermitian idempotent has trace equal to its rank, because its eigenvalues
are the indicators of its nonzero eigenspaces. -/
theorem trace_rank (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  classical
  let C := Unitary.conjStarAlgAut ℂ _ (star hP.eigenvectorUnitary)
  have hD : C P = diagonal (fun i => (hP.eigenvalues i : ℂ)) :=
    hP.conjStarAlgAut_star_eigenvectorUnitary
  have hI : diagonal (fun i => (hP.eigenvalues i : ℂ)) *
      diagonal (fun i => (hP.eigenvalues i : ℂ)) =
      diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    rw [← hD, ← map_mul, hIdemP]
  have hE (i : Fin n) : (hP.eigenvalues i : ℂ) = if hP.eigenvalues i ≠ 0 then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hI
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at h
    by_cases hz : hP.eigenvalues i = 0
    · simp [hz]
    · have hzC : (hP.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast hz
      rw [ite_eq_left hz]
      apply mul_left_cancel₀ hzC
      simpa using h
  rw [hP.trace_eq_sum_eigenvalues, hP.rank_eq_card_non_zero_eigs]
  simp [hE, Finset.sum_ite, Fintype.card_subtype]

/-- The traceless version of a rank-`l` projector in Eq. (1). -/
noncomputable def centered (P : Matrix (Fin n) (Fin n) ℂ) (l : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  P - ((l : ℂ) / (n : ℂ)) • 1

/-- Subtracting the trace component gives a trace-zero operator. -/
theorem trace_center [NeZero n] (P : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l) :
    (centered P l).trace = 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [centered, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, trace_rank P hP hIdemP, hRankP]
  rw [div_mul_cancel₀ _ hn, sub_self]

/-- Centering two projectors of the same rank subtracts `l^2/n` from their
Hilbert–Schmidt trace pairing. -/
theorem center_overlap [NeZero n] (P Q : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l)
    (hQ : Q.IsHermitian) (hIdemQ : Q * Q = Q) (hRankQ : Q.rank = l) :
    ((centered P l).conjTranspose * centered Q l).trace =
      (P * Q).trace - (l : ℂ) ^ 2 / (n : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [centered, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP.eq,
    Matrix.conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fin, trace_rank P hP hIdemP, trace_rank Q hQ hIdemQ, hRankP, hRankQ]
  field_simp
  ring

/-- The squared Hilbert–Schmidt norm of a centered rank-`l` projector is
`l - l^2/n`, the diagonal Gram entry used in Eq. (1). -/
theorem center_norm_sq [NeZero n] (P : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l) :
    ((centered P l).conjTranspose * centered P l).trace =
      (l : ℂ) - (l : ℂ) ^ 2 / (n : ℂ) := by
  rw [center_overlap P P l hP hIdemP hRankP hP hIdemP hRankP, hIdemP, trace_rank P hP hIdemP, hRankP]

/-- Centered projectors are Hilbert–Schmidt orthogonal exactly when their
uncentered trace overlap is the mutual-unbiasedness value used in Eq. (3). -/
theorem orth_iff [NeZero n] (P Q : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l)
    (hQ : Q.IsHermitian) (hIdemQ : Q * Q = Q) (hRankQ : Q.rank = l) :
    ((centered P l).conjTranspose * centered Q l).trace = 0 ↔
      (P * Q).trace = (l : ℂ) ^ 2 / (n : ℂ) := by
  rw [center_overlap P Q l hP hIdemP hRankP hQ hIdemQ hRankQ, sub_eq_zero]

/-- The squared chordal distance between the subspaces represented by the two
rank-`l` orthogonal projectors, as used in Eq. (3). -/
noncomputable def chordalSq (P Q : Matrix (Fin n) (Fin n) ℂ) (l : ℕ) : ℝ :=
  (l : ℝ) - (P.conjTranspose * Q).trace.re

/-- For centered orthogonal projectors the chordal distance has the value in
Eq. (3). This is the pairwise identity used for the subspace construction. -/
theorem chordal_eq [NeZero n] (P Q : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l)
    (hQ : Q.IsHermitian) (hIdemQ : Q * Q = Q) (hRankQ : Q.rank = l)
    (hOrth : ((centered P l).conjTranspose * centered Q l).trace = 0) :
    chordalSq P Q l = (l : ℝ) * ((n : ℝ) - (l : ℝ)) / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hPair := (orth_iff P Q l hP hIdemP hRankP hQ hIdemQ hRankQ).mp hOrth
  simp only [chordalSq, hP.eq, hPair, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

/-- At half dimension the pairwise value in Eq. (3) reduces to Eq. (4). -/
theorem chordal_half [NeZero n] (P Q : Matrix (Fin n) (Fin n) ℂ) (l : ℕ)
    (hP : P.IsHermitian) (hIdemP : P * P = P) (hRankP : P.rank = l)
    (hQ : Q.IsHermitian) (hIdemQ : Q * Q = Q) (hRankQ : Q.rank = l)
    (hOrth : ((centered P l).conjTranspose * centered Q l).trace = 0)
    (hHalf : 2 * l = n) : chordalSq P Q l = (n : ℝ) / 4 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hl : (l : ℝ) = (n : ℝ) / 2 := (eq_div_iff (by norm_num)).mpr (by
    exact_mod_cast (Nat.mul_comm l 2).trans hHalf)
  rw [chordal_eq P Q l hP hIdemP hRankP hQ hIdemQ hRankQ hOrth, hl]
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.ProjOptQST20
