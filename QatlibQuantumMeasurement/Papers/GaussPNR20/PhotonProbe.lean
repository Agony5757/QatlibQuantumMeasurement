module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Photon-number moments of Gaussian channel probes

Kumar, Sengupta and Arvind, arXiv:2004.06649v1, Sections III.A and IV.
The model uses the exact total photon-number mean of Eqs. (29)–(30), the
unit-coordinate displacements of Eq. (67), and the centered Gaussian channel
of Eqs. (61)–(62). The counterexample concerns the data consisting of full
first-probe moments and only the unit-displaced number means of the remaining
probe in one mode. The number means are ideal expectation values.
-/

open scoped BigOperators ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.GaussPNR20

@[expose] public section

noncomputable section

/-- The unit displacement vector of Eqs. (63) and (67). -/
def basis {ι : Type*} [DecidableEq ι] (j : ι) : ι → ℝ :=
  fun i => if i = j then 1 else 0

/-- The total photon-number mean of Eq. (29), where (n) is the number of modes. -/
def numberMean {ι : Type*} [Fintype ι] (n : ℕ)
    (d : ι → ℝ) (V : Matrix ι ι ℝ) : ℝ :=
  (V.trace + (∑ i, d i ^ 2) - n) / 2

/-- The displaced photon-number mean of Eq. (30) for unit coordinate displacement. -/
def displacedMean {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (d : ι → ℝ) (V : Matrix ι ι ℝ) (j : ι) : ℝ :=
  numberMean n (fun i => d i + basis j i) V

/-- The exact Eq. (35)/(67) subtraction using the undisplaced mean of that probe. -/
theorem displacedMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (d : ι → ℝ) (V : Matrix ι ι ℝ) (j : ι) :
    displacedMean n d V j = numberMean n d V + d j + 1 / 2 := by
  have hsq : ∀ i, (d i + basis j i) ^ 2 = d i ^ 2 +
      if i = j then 2 * d j + 1 else 0 := by
    intro i
    by_cases h : i = j
    · subst i
      simp only [basis, ite_true]
      ring
    · simp [basis, h]
  have hsum : (∑ i, (d i + basis j i) ^ 2) =
      (∑ i, d i ^ 2) + (2 * d j + 1) := by
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold displacedMean numberMean
  rw [hsum]
  ring

/-- Eq. (67) recovers a coordinate with its own undisplaced number mean. -/
theorem recover_mean {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (d : ι → ℝ) (V : Matrix ι ι ℝ) (j : ι) :
    displacedMean n d V j - numberMean n d V - 1 / 2 = d j := by
  rw [displacedMean_eq]
  ring

/-- Eq. (37) recovers the trace of the covariance from the number mean and readout mean. -/
theorem recover_trace {ι : Type*} [Fintype ι] (n : ℕ)
    (d : ι → ℝ) (V : Matrix ι ι ℝ) :
    2 * numberMean n d V - (∑ i, d i ^ 2) + n = V.trace := by
  unfold numberMean
  ring

/-- Output mean of the coherent probe with input mean (e_j), from Eq. (62). -/
def coherentMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) : ι → ℝ :=
  A *ᵥ basis j

/-- Every standard coherent probe reads the corresponding column of (A). -/
theorem coherentMean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j i : ι) : coherentMean A j i = A i j := by
  simp [coherentMean, Matrix.mulVec, dotProduct, basis, mul_ite]

/-- The common output covariance ((AA^T+B)/2) of the standard coherent probes. -/
def coherentCov {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A * Aᵀ + B)

/-- All coherent output means and one output covariance identify both channel matrices. -/
theorem channel_eq_of_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B A' B' : Matrix ι ι ℝ)
    (hmean : ∀ j, coherentMean A j = coherentMean A' j)
    (hcov : coherentCov A B = coherentCov A' B') : A = A' ∧ B = B' := by
  have hA : A = A' := by
    ext i j
    simpa only [coherentMean_apply] using congrFun (hmean j) i
  subst A'
  refine ⟨rfl, ?_⟩
  ext i j
  have h := congrFun (congrFun hcov i) j
  simp only [coherentCov, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
  linarith

/-- Measuring each probe's own baseline makes all displaced means sufficient with one covariance. -/
theorem channel_eq_of_numbers {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (A B A' B' : Matrix ι ι ℝ)
    (hcov : coherentCov A B = coherentCov A' B')
    (hbase : ∀ j, numberMean n (coherentMean A j) (coherentCov A B) =
      numberMean n (coherentMean A' j) (coherentCov A' B'))
    (hdisplaced : ∀ j i, displacedMean n (coherentMean A j) (coherentCov A B) i =
      displacedMean n (coherentMean A' j) (coherentCov A' B') i) : A = A' ∧ B = B' := by
  refine channel_eq_of_moments A B A' B' (fun j => funext fun i => ?_) hcov
  rw [← recover_mean n (coherentMean A j) (coherentCov A B) i, hbase j, hdisplaced j i]
  exact recover_mean n (coherentMean A' j) (coherentCov A' B') i

/-- The one-mode symplectic form in the paper's ((q,p)) order. -/
def omega : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- The Hermitian matrix in the one-mode channel criterion (61). -/
def cpMatrix (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (B i j : ℂ) + Complex.I *
    ((omega i j - (A * omega * Aᵀ) i j : ℝ) : ℂ)

/-- The paper's one-mode centered Gaussian channel conditions. -/
def admissible (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  B.PosSemidef ∧ (cpMatrix A B).PosSemidef

/-- The data of Sec. IV in one mode: full first-probe moments and the second probe's two shifts. -/
def reducedData (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) :=
  (coherentMean A 0, coherentCov A B, displacedMean 1 (coherentMean A 1) (coherentCov A B))

private def eraseA : Matrix (Fin 2) (Fin 2) ℝ := 0

private def eraseB : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 3]

private def keepA : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, -1]

private def keepB : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

private theorem erase_admissible : admissible eraseA eraseB := by
  constructor
  · have h : eraseB = Matrix.diagonal (fun _ => (3 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [eraseB, Matrix.diagonal]
    rw [h, Matrix.posSemidef_diagonal_iff]
    exact fun _ => by norm_num
  · let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 0]
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ => 2)
    have h : cpMatrix eraseA eraseB = Tᴴ * T + D := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cpMatrix, eraseA, eraseB, T, D, omega, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.diagonal] <;> ring
    rw [h]
    exact (Matrix.posSemidef_conjTranspose_mul_self T).add
      (Matrix.posSemidef_diagonal_iff.mpr (fun _ => by norm_num))

private theorem keep_admissible : admissible keepA keepB := by
  constructor
  · let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
    have h : keepB = Tᴴ * T + 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [keepB, T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [h]
    exact (Matrix.posSemidef_conjTranspose_mul_self T).add Matrix.PosSemidef.one
  · let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1 + Complex.I; 0, 0]
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    have h : cpMatrix keepA keepB = Tᴴ * T + D := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cpMatrix, keepA, keepB, T, D, omega, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.diagonal] <;>
        ring_nf
      norm_num [pow_two, Complex.I_mul_I]
    rw [h]
    refine (Matrix.posSemidef_conjTranspose_mul_self T).add (Matrix.posSemidef_diagonal_iff.mpr ?_)
    intro i
    fin_cases i <;> norm_num

/-- The two physically admissible channels agree on every scalar used by the reduced protocol.
Their second output means and undisplaced number means differ. -/
theorem reduced_protocol_collision :
    ∃ A B A' B' : Matrix (Fin 2) (Fin 2) ℝ,
      admissible A B ∧ admissible A' B' ∧ reducedData A B = reducedData A' B' ∧
      coherentMean A 1 ≠ coherentMean A' 1 ∧
      numberMean 1 (coherentMean A 1) (coherentCov A B) ≠
        numberMean 1 (coherentMean A' 1) (coherentCov A' B') := by
  have hcov : coherentCov eraseA eraseB = coherentCov keepA keepB := by
    ext i j
    simp only [coherentCov, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [eraseA, eraseB, keepA, keepB]
  refine ⟨eraseA, eraseB, keepA, keepB, erase_admissible, keep_admissible, ?_, ?_, ?_⟩
  · have hfirst : coherentMean eraseA 0 = coherentMean keepA 0 := by
      funext i
      fin_cases i <;> norm_num [coherentMean_apply, eraseA, keepA]
    have hshift : displacedMean 1 (coherentMean eraseA 1) (coherentCov eraseA eraseB) =
        displacedMean 1 (coherentMean keepA 1) (coherentCov keepA keepB) := by
      rw [← hcov]
      funext i
      fin_cases i <;>
        norm_num [displacedMean_eq, numberMean, coherentMean_apply, coherentCov, eraseA,
          eraseB, keepA, Matrix.trace, Fin.sum_univ_two]
    exact congrArg₂ Prod.mk hfirst (congrArg₂ Prod.mk hcov hshift)
  · intro h
    have hentry := congrFun h 0
    norm_num [coherentMean_apply, eraseA, keepA] at hentry
  · rw [← hcov]
    norm_num [numberMean, coherentMean_apply, coherentCov, eraseA, eraseB, keepA,
      Matrix.trace, Fin.sum_univ_two]

end
end
end QatlibQuantumMeasurement.Papers.GaussPNR20
