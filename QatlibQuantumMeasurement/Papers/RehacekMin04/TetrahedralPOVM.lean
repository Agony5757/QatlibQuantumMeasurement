module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Minimal qubit tomography

Formalization of the tetrahedral minimal four-outcome SIC-POVM and linear state
reconstruction of J. Řeháček, B.-G. Englert, and D. Kaszlikowski,
*Minimal qubit tomography* (arXiv:quant-ph/0405084v1), Eqs. (2.1)–(2.2),
(2.5)–(2.7), and (2.9)–(2.12).
-/

namespace QatlibQuantumMeasurement.Papers.RehacekMin04

open scoped ComplexOrder

@[expose] public section

noncomputable section

/-- Real three-vector representing a qubit Bloch vector `a = (aₓ, a_y, a_z)`. -/
public abbrev Vec3 := ℝ × ℝ × ℝ

/-- Euclidean inner product on `Vec3`. -/
public def dot3 (a b : Vec3) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Pauli matrix `σₓ`. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y`. -/
public def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ_z`. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Operator `1 + a · σ` appearing in Eqs. (2.2) and (2.9). -/
public def blochOp (a : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (a.1 : ℂ) • pauliX + (a.2.1 : ℂ) • pauliY + (a.2.2 : ℂ) • pauliZ

/-- Eq. (2.2): qubit statistical operator `ρ = (1/2)(1 + s · σ)`. -/
public def rho (s : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • blochOp s

/-- Eq. (2.6): the four unit tetrahedral vectors `a_j`, indexed by `Fin 4`. -/
public def tetraVec (j : Fin 4) : Vec3 :=
  match j with
  | ⟨0, _⟩ => ((Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹)
  | ⟨1, _⟩ => ((Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹)
  | ⟨2, _⟩ => (-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹)
  | ⟨3, _⟩ => (-(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹)

/-- Eq. (2.9): minimal four-outcome tetrahedral POVM elements
`P_j = (1/4)(1 + a_j · σ)`. -/
public def tetraPOVM (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • blochOp (tetraVec j)

/-- Dual reconstruction operators `Q_j = 6 P_j - 1 = (1/2)(1 + 3 a_j · σ)` of
Eqs. (2.11)–(2.12). -/
public def dualOp (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (6 : ℂ) • tetraPOVM j - 1

/-- Born probability `p_j = (1/4)(1 + a_j · s)` of Eq. (2.10). -/
public def bornProb (s : Vec3) (j : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * (1 + dot3 (tetraVec j) s)

private theorem inv_sqrt_three_sq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Eq. (2.5): pairwise inner products of the tetrahedral quartet,
`a_j · a_k = (4/3) δ_{jk} - 1/3`. -/
public theorem tetraVec_dot (j k : Fin 4) :
    dot3 (tetraVec j) (tetraVec k) = if j = k then 1 else -(1 / 3 : ℝ) := by
  have h3 := inv_sqrt_three_sq
  fin_cases j <;> fin_cases k <;> simp [tetraVec, dot3] <;> nlinarith [h3]

/-- Eq. (2.7): the four tetrahedral vectors sum to zero. -/
public theorem tetraVec_sum_zero :
    (∑ j : Fin 4, (tetraVec j).1) = 0 ∧
    (∑ j : Fin 4, (tetraVec j).2.1) = 0 ∧
    (∑ j : Fin 4, (tetraVec j).2.2) = 0 := by
  simp [Fin.sum_univ_four, tetraVec]

/-- Tight-frame resolution of `ℝ³`: `∑_j (a_j · s) a_j = (4/3) s`. -/
public theorem tetraVec_frame (s : Vec3) :
    (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).1) = (4 / 3 : ℝ) * s.1 ∧
    (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).2.1) = (4 / 3 : ℝ) * s.2.1 ∧
    (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).2.2) = (4 / 3 : ℝ) * s.2.2 := by
  have h3 := inv_sqrt_three_sq
  simp only [Fin.sum_univ_four, tetraVec, dot3]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (4 * s.1) * h3
  · linear_combination (4 * s.2.1) * h3
  · linear_combination (4 * s.2.2) * h3

/-- Trace of `blochOp a` is `2`. -/
public theorem blochOp_trace (a : Vec3) : (blochOp a).trace = 2 := by
  simp [blochOp, Matrix.trace, Fin.sum_univ_two, pauliX, pauliY, pauliZ]
  ring

/-- Trace of `rho s` is `1`. -/
public theorem rho_trace (s : Vec3) : (rho s).trace = 1 := by
  rw [rho, Matrix.trace_smul, blochOp_trace]
  norm_num

/-- Trace of the product of two Bloch operators:
`Tr((1 + a · σ)(1 + b · σ)) = 2(1 + a · b)`. -/
public theorem trace_blochOp_mul (a b : Vec3) :
    (blochOp a * blochOp b).trace = 2 * (1 + (dot3 a b : ℂ)) := by
  simp [blochOp, dot3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliY, pauliZ]
  ring_nf
  simp [Complex.I_sq]

/-- Eq. (2.9): completeness of the minimal tetrahedral POVM, `∑_j P_j = 1`. -/
public theorem tetraPOVM_complete : ∑ j : Fin 4, tetraPOVM j = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_four, tetraPOVM, blochOp, tetraVec, pauliX, pauliY, pauliZ] <;>
    ring

/-- Eq. (2.9): each tetrahedral POVM element is rank-one sub-idempotent,
`P_j² = (1/2) P_j`. -/
public theorem tetraPOVM_sq (j : Fin 4) :
    tetraPOVM j * tetraPOVM j = ((1 / 2 : ℝ) : ℂ) • tetraPOVM j := by
  have h3 : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
    have h : ((Real.sqrt 3)⁻¹ ^ 2 : ℝ) = (1 / 3 : ℝ) := by
      rw [sq]
      exact inv_sqrt_three_sq
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, h]
    norm_num
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [tetraPOVM, blochOp, tetraVec, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;>
    simp only [Complex.I_sq, h3] <;>
    ring

/-- Each tetrahedral POVM element is Hermitian (`P_j† = P_j`). -/
public theorem tetraPOVM_isHermitian (j : Fin 4) : (tetraPOVM j).IsHermitian := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [tetraPOVM, blochOp, tetraVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply] <;>
    ring

/-- Eq. (2.9): each tetrahedral POVM element is positive semidefinite. -/
public theorem tetraPOVM_posSemidef (j : Fin 4) : (tetraPOVM j).PosSemidef := by
  have hsq : tetraPOVM j = ((2 : ℝ) : ℂ) • ((tetraPOVM j).conjTranspose * tetraPOVM j) := by
    rw [(tetraPOVM_isHermitian j).eq, tetraPOVM_sq j, smul_smul]
    norm_num
  rw [hsq]
  exact (Matrix.posSemidef_conjTranspose_mul_self (tetraPOVM j)).smul (by norm_num)

/-- Symmetric informationally complete (SIC) Gram matrix:
`Tr(P_j P_k) = 1/4` if `j = k` and `1/12` if `j ≠ k`. -/
public theorem tetraPOVM_trace_mul (j k : Fin 4) :
    (tetraPOVM j * tetraPOVM k).trace = if j = k then (1 / 4 : ℂ) else (1 / 12 : ℂ) := by
  have hmul : (tetraPOVM j * tetraPOVM k).trace =
      (1 / 16 : ℂ) * (blochOp (tetraVec j) * blochOp (tetraVec k)).trace := by
    simp only [tetraPOVM, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul,
      smul_eq_mul]
    norm_num
  rw [hmul, trace_blochOp_mul, tetraVec_dot]
  split_ifs <;> norm_num

/-- Eq. (2.10): Born rule for the tetrahedral POVM,
`Tr(ρ(s) P_j) = (1/4)(1 + a_j · s)`. -/
public theorem born_rule (s : Vec3) (j : Fin 4) :
    (rho s * tetraPOVM j).trace = (bornProb s j : ℂ) := by
  have hmul : (rho s * tetraPOVM j).trace =
      (1 / 8 : ℂ) * (blochOp s * blochOp (tetraVec j)).trace := by
    simp only [rho, tetraPOVM, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul,
      smul_eq_mul]
    norm_num
  have hcomm : dot3 s (tetraVec j) = dot3 (tetraVec j) s := by
    unfold dot3
    ring
  rw [hmul, trace_blochOp_mul, hcomm]
  unfold bornProb
  push_cast
  ring

/-- Normalization of the four Born probabilities: `∑_j p_j = 1`. -/
public theorem sum_bornProb (s : Vec3) : ∑ j : Fin 4, bornProb s j = 1 := by
  have hz := tetraVec_sum_zero
  simp only [Fin.sum_univ_four, bornProb, dot3, tetraVec] at hz ⊢
  linarith

/-- Eq. (2.11): linear Bloch-vector reconstruction `s = 3 ∑_j p_j a_j`. -/
public theorem bloch_reconstruction (s : Vec3) :
    3 * (∑ j : Fin 4, bornProb s j * (tetraVec j).1) = s.1 ∧
    3 * (∑ j : Fin 4, bornProb s j * (tetraVec j).2.1) = s.2.1 ∧
    3 * (∑ j : Fin 4, bornProb s j * (tetraVec j).2.2) = s.2.2 := by
  have hfr := tetraVec_frame s
  have hz := tetraVec_sum_zero
  have h1 : ∑ j : Fin 4, bornProb s j * (tetraVec j).1 =
      (1 / 4 : ℝ) * (∑ j : Fin 4, (tetraVec j).1) +
      (1 / 4 : ℝ) * (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).1) := by
    simp only [bornProb, Fin.sum_univ_four]
    ring
  have h2 : ∑ j : Fin 4, bornProb s j * (tetraVec j).2.1 =
      (1 / 4 : ℝ) * (∑ j : Fin 4, (tetraVec j).2.1) +
      (1 / 4 : ℝ) * (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).2.1) := by
    simp only [bornProb, Fin.sum_univ_four]
    ring
  have h3 : ∑ j : Fin 4, bornProb s j * (tetraVec j).2.2 =
      (1 / 4 : ℝ) * (∑ j : Fin 4, (tetraVec j).2.2) +
      (1 / 4 : ℝ) * (∑ j : Fin 4, dot3 (tetraVec j) s * (tetraVec j).2.2) := by
    simp only [bornProb, Fin.sum_univ_four]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hz.1, hfr.1]; ring
  · rw [h2, hz.2.1, hfr.2.1]; ring
  · rw [h3, hz.2.2, hfr.2.2]; ring

/-- Eqs. (2.11)–(2.12): exact linear state reconstruction from the four Born
probabilities via the dual frame `Q_j = 6 P_j - 1`: `∑_j p_j Q_j = ρ(s)`. -/
public theorem state_reconstruction (s : Vec3) :
    ∑ j : Fin 4, (bornProb s j : ℂ) • dualOp j = rho s := by
  have hrec := bloch_reconstruction s
  have hsum := sum_bornProb s
  have h1 : (∑ j : Fin 4, (bornProb s j : ℂ) * ((tetraVec j).1 : ℂ)) = ((s.1 / 3 : ℝ) : ℂ) := by
    have : (∑ j : Fin 4, bornProb s j * (tetraVec j).1) = s.1 / 3 := by linarith [hrec.1]
    exact_mod_cast this
  have h2 : (∑ j : Fin 4, (bornProb s j : ℂ) * ((tetraVec j).2.1 : ℂ)) = ((s.2.1 / 3 : ℝ) : ℂ) := by
    have : (∑ j : Fin 4, bornProb s j * (tetraVec j).2.1) = s.2.1 / 3 := by linarith [hrec.2.1]
    exact_mod_cast this
  have h3 : (∑ j : Fin 4, (bornProb s j : ℂ) * ((tetraVec j).2.2 : ℂ)) = ((s.2.2 / 3 : ℝ) : ℂ) := by
    have : (∑ j : Fin 4, bornProb s j * (tetraVec j).2.2) = s.2.2 / 3 := by linarith [hrec.2.2]
    exact_mod_cast this
  have h0 : (∑ j : Fin 4, (bornProb s j : ℂ)) = 1 := by exact_mod_cast hsum
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  ext i k
  fin_cases i <;> fin_cases k
  · simp [Fin.sum_univ_four, dualOp, tetraPOVM, rho, blochOp, pauliX, pauliY, pauliZ]
    push_cast at h1 h2 h3 ⊢
    linear_combination (1 / 2 : ℂ) * h0 + (3 / 2 : ℂ) * h3
  · simp [Fin.sum_univ_four, dualOp, tetraPOVM, rho, blochOp, pauliX, pauliY, pauliZ]
    push_cast at h1 h2 h3 ⊢
    linear_combination (3 / 2 : ℂ) * h1 - (3 / 2 : ℂ) * Complex.I * h2
  · simp [Fin.sum_univ_four, dualOp, tetraPOVM, rho, blochOp, pauliX, pauliY, pauliZ]
    push_cast at h1 h2 h3 ⊢
    linear_combination (3 / 2 : ℂ) * h1 + (3 / 2 : ℂ) * Complex.I * h2
  · simp [Fin.sum_univ_four, dualOp, tetraPOVM, rho, blochOp, pauliX, pauliY, pauliZ]
    push_cast at h1 h2 h3 ⊢
    linear_combination (1 / 2 : ℂ) * h0 - (3 / 2 : ℂ) * h3

end

end

end QatlibQuantumMeasurement.Papers.RehacekMin04
