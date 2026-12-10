module

public import QatlibQuantumMeasurement.Papers.FerrieMLE18.PauliPosterior
public import Mathlib.Analysis.Matrix.Order
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
import Mathlib.Tactic.FinCases

/-! The six-state posterior evaluated with the paper's matrix root fidelity. -/

public section

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

open QatlibQuantumMeasurement.Papers.SelfCalTomog12

/-- The paper's root fidelity given by the trace of the square-root compression. -/
noncomputable def matrixRootFidelity (P ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt P * ρ * CFC.sqrt P)).trace.re

/-- The rank-one matrix of a state vector. -/
@[expose] def projector (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec v (star v)

/-- A state-vector outer product is positive semidefinite. -/
theorem projector_psd (v : Fin 2 → ℂ) : (projector v).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- A unit state-vector outer product is idempotent. -/
theorem projector_idem (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    projector v * projector v = projector v := by
  rw [projector, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

/-- With a pure first argument, the matrix root fidelity is the square root
of the corresponding Born probability. -/
theorem matrix_root_pure (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    matrixRootFidelity (projector v) ρ = Real.sqrt (star v ⬝ᵥ ρ.mulVec v).re := by
  let P := projector v
  let p := (star v ⬝ᵥ ρ.mulVec v).re
  have hP : P.PosSemidef := projector_psd v
  have hPP : P * P = P := projector_idem v hv
  have hp : 0 ≤ p := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1
  have hpCast : (↑p : ℂ) = star v ⬝ᵥ ρ.mulVec v := by
    have hIm := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).2
    exact Complex.ext rfl hIm
  have hcompress : P * ρ * P = p • P := by
    change projector v * ρ * projector v = p • projector v
    rw [projector, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, hpCast]
    ring
  have hs : CFC.sqrt (p • P) = Real.sqrt p • P := by
    apply CFC.sqrt_unique _ (hP.smul (Real.sqrt_nonneg p)).nonneg
    rw [smul_mul_smul_comm, hPP, ← pow_two, Real.sq_sqrt hp]
  have htrace : P.trace = 1 := by
    rw [show P = projector v from rfl, projector, Matrix.trace_vecMulVec, dotProduct_comm, hv]
  change (CFC.sqrt (CFC.sqrt P * ρ * CFC.sqrt P)).trace.re = Real.sqrt p
  rw [CFC.sqrt_unique hPP hP.nonneg, hcompress, hs, Matrix.trace_smul, htrace]
  simp [Complex.real_smul]

/-- The six normalized state vectors of the two Pauli eigenstates for each axis. -/
noncomputable def pauliState (j : Fin 6) : Fin 2 → ℂ :=
  let a : ℂ := ↑(Real.sqrt (1 / 2))
  ![![1, 0], ![0, 1], ![a, a], ![a, -a], ![a, Complex.I * a], ![a, -Complex.I * a]] j

/-- Each of the six Pauli eigenvectors has unit norm. -/
theorem pauli_state_unit (j : Fin 6) : star (pauliState j) ⬝ᵥ pauliState j = 1 := by
  have ha := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  apply Complex.ext
  · fin_cases j <;>
      simp [pauliState, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.mul_re,
        Complex.mul_im] <;> nlinarith
  · fin_cases j <;>
      simp [pauliState, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.mul_re,
        Complex.mul_im]

/-- The six Pauli probabilities of a Bloch matrix are its signed coordinate probabilities. -/
theorem pauli_probabilities (x y z : ℝ) :
    (fun j => (star (pauliState j) ⬝ᵥ (bloch x y z).mulVec (pauliState j)).re) =
      ![(1 + z) / 2, (1 - z) / 2, (1 + x) / 2, (1 - x) / 2, (1 + y) / 2, (1 - y) / 2] := by
  have ha := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  funext j
  fin_cases j <;>
    simp [pauliState, bloch, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Complex.mul_re, Complex.mul_im]
  · linear_combination ((1 + x) / 4) * ha
  · linear_combination ((1 - x) / 4) * ha
  · linear_combination ((1 + y) / 4) * ha
  · linear_combination ((1 - y) / 4) * ha

/-- The posterior mean of the paper's matrix root fidelity over six pure states. -/
@[expose] noncomputable def matrixPauliReward (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (∑ j, matrixRootFidelity (projector (pauliState j)) ρ) / 6

/-- The exact matrix-root-fidelity objective equals the computed Bloch reward. -/
theorem matrix_pauli_reward_eq (x y z : ℝ) (h : (bloch x y z).PosSemidef) :
    matrixPauliReward (bloch x y z) = pauliReward x y z := by
  unfold matrixPauliReward
  simp_rw [matrix_root_pure _ (pauli_state_unit _) _ h]
  change (∑ j, Real.sqrt ((fun j =>
    (star (pauliState j) ⬝ᵥ (bloch x y z).mulVec (pauliState j)).re) j)) / 6 = _
  rw [pauli_probabilities]
  simp [Fin.sum_univ_succ, pauliReward, axisReward]
  ring

/-- Every Bloch matrix has unit trace. -/
theorem bloch_trace (x y z : ℝ) : (bloch x y z).trace = 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, bloch]
  ring

private theorem bloch_hermitian (x y z : ℝ) : (bloch x y z).IsHermitian := by
  change (bloch x y z).conjTranspose = bloch x y z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- The Bloch square differs from the Bloch matrix by a scalar identity. -/
theorem bloch_square (x y z : ℝ) :
    bloch x y z * bloch x y z + ((1 - (x^2 + y^2 + z^2)) / 4) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = bloch x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bloch, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- The finite-dimensional density constraint for a trace-one Bloch matrix. -/
theorem bloch_psd_iff (x y z : ℝ) :
    (bloch x y z).PosSemidef ↔ x^2 + y^2 + z^2 ≤ 1 := by
  constructor
  · intro h
    have hd : 0 ≤ (bloch x y z).det.re := (Complex.nonneg_iff.mp h.det_nonneg).1
    rw [Matrix.det_fin_two] at hd
    simp [bloch, Complex.mul_re, Complex.mul_im] at hd
    nlinarith
  · intro h
    have hpos : (bloch x y z * bloch x y z).PosSemidef := by
      simpa only [(bloch_hermitian x y z).eq] using
        Matrix.posSemidef_conjTranspose_mul_self (bloch x y z)
    rw [← bloch_square x y z]
    exact hpos.add (Matrix.PosSemidef.one.smul (show 0 ≤ (1 - (x^2 + y^2 + z^2)) / 4 by linarith))

/-- Every Hermitian trace-one qubit matrix has these Bloch coordinates. -/
theorem as_bloch (A : Matrix (Fin 2) (Fin 2) ℂ) (hH : A.IsHermitian)
    (ht : A.trace = 1) :
    A = bloch (2 * (A 0 1).re) (-2 * (A 0 1).im) ((A 0 0).re - (A 1 1).re) := by
  have hi₀ : (A 0 0).im = 0 := by
    have he := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at he
    linarith
  have hi₁ : (A 1 1).im = 0 := by
    have he := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at he
    linarith
  have hl : A 1 0 = star (A 0 1) := by
    simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 0).symm
  have hsum : (A 0 0).re + (A 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re ht
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bloch, hl, hi₀, hi₁, Complex.mul_re, Complex.mul_im] <;> linarith

/-- The maximally mixed qubit is the unique maximizer of the paper's
matrix root-fidelity objective for a posterior supported on six pure states. -/
theorem matrix_pauli_unique_mixed (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    matrixPauliReward ρ ≤ matrixPauliReward (bloch 0 0 0) ∧
      (matrixPauliReward ρ = matrixPauliReward (bloch 0 0 0) ↔ ρ = bloch 0 0 0) := by
  let x := 2 * (ρ 0 1).re
  let y := -2 * (ρ 0 1).im
  let z := (ρ 0 0).re - (ρ 1 1).re
  have he : ρ = bloch x y z := as_bloch ρ hρ.isHermitian ht
  have hp : (bloch x y z).PosSemidef := he ▸ hρ
  have hc : (bloch 0 0 0).PosSemidef := (bloch_psd_iff 0 0 0).mpr (by norm_num)
  have hk := pauli_reward_max x y z ((bloch_psd_iff x y z).mp hp)
  have hleft : matrixPauliReward ρ = pauliReward x y z :=
    congrArg matrixPauliReward he |>.trans (matrix_pauli_reward_eq x y z hp)
  rw [hleft, matrix_pauli_reward_eq 0 0 0 hc]
  refine ⟨hk.1, ?_⟩
  constructor
  · intro h
    obtain ⟨hx, hy, hz⟩ := hk.2.mp h
    simpa [hx, hy, hz] using he
  · intro h
    exact hleft.symm.trans (congrArg matrixPauliReward h) |>.trans (matrix_pauli_reward_eq 0 0 0 hc)

/-- The paper's root infidelity of the unique Bayes estimate is strictly
smaller than that of any normalized rank-one estimate on this posterior. -/
theorem matrix_pauli_pure_loss_strict (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    1 - matrixPauliReward (bloch 0 0 0) < 1 - matrixPauliReward (projector v) := by
  have ht : (projector v).trace = 1 := by
    rw [projector, Matrix.trace_vecMulVec, dotProduct_comm, hv]
  have hh := matrix_pauli_unique_mixed (projector v) (projector_psd v) ht
  have hn : projector v ≠ bloch 0 0 0 := by
    intro he
    have hh := projector_idem v hv
    rw [he] at hh
    have he₀ := congrArg (fun R : Matrix (Fin 2) (Fin 2) ℂ => (R 0 0).re) hh
    norm_num [bloch, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at he₀
  linarith [lt_of_le_of_ne hh.1 (fun h => hn (hh.2.mp h))]

end QatlibQuantumMeasurement.Papers.FerrieMLE18
