module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.JamesQubit01

open Matrix
open scoped ComplexOrder ComplexConjugate

/-- The operators on the four-dimensional two-qubit Hilbert space. -/
abbrev Operator := Matrix (Fin 4) (Fin 4) ℂ

/-- The rank-one measurement operator of a ket. -/
def projector (v : Fin 4 → ℂ) : Operator :=
  vecMulVec v (star v)

/-- The expectation of an operator in a ket, as in Eq. (3.12). -/
def response (v : Fin 4 → ℂ) (A : Operator) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

/-- The expectation of an operator in a ket equals the trace pairing with
the outer-product projector, as used in Eq. (3.6). -/
theorem response_trace (v : Fin 4 → ℂ) (A : Operator) :
    response v A = (A * projector v).trace := by
  rw [response, projector, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- A normalized ket has a positive semidefinite, trace-one, idempotent
measurement projector. -/
theorem projector_state (v : Fin 4 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (projector v).PosSemidef ∧ (projector v).trace = 1 ∧ projector v * projector v = projector v := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_, ?_⟩
  · rw [projector, Matrix.trace_vecMulVec, dotProduct_comm, hv]
  · rw [projector, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

/-- The ideal measurement response on a positive semidefinite matrix is
nonnegative in the real order on complex numbers. -/
theorem response_nonneg (v : Fin 4 → ℂ) {A : Operator} (hA : A.PosSemidef) :
    0 ≤ response v A :=
  hA.dotProduct_mulVec_nonneg v

private theorem response_real (v : Fin 4 → ℂ) {A : Operator} (hA : A.IsHermitian) :
    ((response v A).re : ℂ) = response v A := by
  have hconj : conj (response v A) = response v A := by
    rw [response_trace]
    change star (A * projector v).trace = (A * projector v).trace
    have hP : (projector v).IsHermitian := (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hP.eq,
      Matrix.trace_mul_comm]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp hconj
  simp [hx]

/-- The trace coefficients in Eq. (3.10). -/
def coefficients (Γ : Fin 16 → Operator) (A : Operator) : Fin 16 → ℂ :=
  fun μ => (Γ μ * A).trace

/-- The 16-term matrix assembly in Eq. (3.8). -/
def assemble (Γ : Fin 16 → Operator) (r : Fin 16 → ℂ) : Operator :=
  ∑ μ, r μ • Γ μ

/-- The supplied Hermitian, trace-orthonormal basis and its expansion
identity in Eqs. (3.7)–(3.8). -/
def IsTraceBasis (Γ : Fin 16 → Operator) : Prop :=
  (∀ μ, (Γ μ).IsHermitian) ∧
    (∀ μ ν, (Γ μ * Γ ν).trace = if μ = ν then 1 else 0) ∧
      ∀ A, A = assemble Γ (coefficients Γ A)

/-- The 16 by 16 design matrix of the actual normalized-ket responses,
with rows indexed by measurement settings and columns by basis operators. -/
def design (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ) :
    Matrix (Fin 16) (Fin 16) ℂ :=
  fun ν μ => response (ψ ν) (Γ μ)

/-- For a Hermitian basis, the design entries in Eq. (3.12) are real. -/
theorem design_real (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (ν μ : Fin 16) :
    ((design Γ ψ ν μ).re : ℂ) = design Γ ψ ν μ :=
  response_real (ψ ν) (hΓ.1 μ)

/-- The ideal counts share a common positive real exposure scale, viewed
in complex coordinates for the matrix algebra. -/
def idealCounts (N : ℝ) (ψ : Fin 16 → Fin 4 → ℂ) (A : Operator) : Fin 16 → ℂ :=
  fun ν => (N : ℂ) * response (ψ ν) A

/-- Positive exposure gives nonnegative ideal counts for a positive
semidefinite state. -/
theorem idealCounts_nonneg (ψ : Fin 16 → Fin 4 → ℂ) {N : ℝ} (hN : 0 < N)
    {A : Operator} (hA : A.PosSemidef) (ν : Fin 16) : 0 ≤ idealCounts N ψ A ν :=
  mul_nonneg (Complex.zero_le_real.mpr hN.le) (response_nonneg (ψ ν) hA)

private theorem response_assemble (Γ : Fin 16 → Operator) (v : Fin 4 → ℂ)
    (c : Fin 16 → ℂ) : response v (assemble Γ c) = ∑ μ, c μ * response v (Γ μ) := by
  rw [response_trace]
  simp only [assemble, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← response_trace]

/-- Eq. (3.11) follows by measuring the basis expansion with each ket. -/
theorem count_design (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (N : ℝ) (A : Operator) :
    idealCounts N ψ A = (N : ℂ) • (design Γ ψ *ᵥ coefficients Γ A) := by
  funext ν
  change (N : ℂ) * response (ψ ν) A = (N : ℂ) * ((design Γ ψ) *ᵥ coefficients Γ A) ν
  congr 1
  conv_lhs => rw [hΓ.2.2 A]
  rw [response_assemble]
  exact Finset.sum_congr rfl fun μ _ => mul_comm _ _

/-- Eq. (3.13) recovers the trace coefficients using the inverse of the
actual design matrix at a positive exposure scale. -/
theorem recover_coeff (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) {N : ℝ} (hN : 0 < N)
    (A : Operator) :
    (N : ℂ)⁻¹ • ((design Γ ψ)⁻¹ *ᵥ idealCounts N ψ A) = coefficients Γ A := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [count_design Γ ψ hΓ, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hNc, one_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]

/-- The dual matrices in Eq. (3.15), with the inverse indices as fixed by
Eq. (B.2). -/
noncomputable def dual (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (ν : Fin 16) : Operator :=
  assemble Γ (fun μ => (design Γ ψ)⁻¹ μ ν)

/-- The matrix expression of Eq. (3.14) with a supplied exposure scale. -/
noncomputable def reconstruct (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (N : ℝ) (data : Fin 16 → ℂ) : Operator :=
  (N : ℂ)⁻¹ • ∑ ν, data ν • dual Γ ψ ν

private theorem assemble_inverse (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (data : Fin 16 → ℂ) :
    assemble Γ ((design Γ ψ)⁻¹ *ᵥ data) = ∑ ν, data ν • dual Γ ψ ν := by
  simp only [assemble, Matrix.mulVec, dotProduct, dual, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by rw [mul_comm]

/-- With a nonsingular design and positive exposure, reconstruction from
ideal counts recovers the original two-qubit operator. -/
theorem recover_state (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) {N : ℝ} (hN : 0 < N)
    (A : Operator) : reconstruct Γ ψ N (idealCounts N ψ A) = A := by
  calc
    reconstruct Γ ψ N (idealCounts N ψ A) =
        assemble Γ ((N : ℂ)⁻¹ • ((design Γ ψ)⁻¹ *ᵥ idealCounts N ψ A)) := by
      rw [reconstruct, ← assemble_inverse]
      simp [assemble, Finset.smul_sum, smul_smul]
    _ = A := by rw [recover_coeff Γ ψ hΓ hB hN, ← hΓ.2.2 A]

/-- The dual matrices reproduce the Kronecker responses of Eq. (B.3). -/
theorem dual_response (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hB : IsUnit (design Γ ψ).det) (a b : Fin 16) :
    response (ψ a) (dual Γ ψ b) = if a = b then 1 else 0 := by
  calc
    response (ψ a) (dual Γ ψ b) = (design Γ ψ * (design Γ ψ)⁻¹) a b := by
      rw [dual, response_assemble, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    _ = if a = b then 1 else 0 := by rw [Matrix.mul_nonsing_inv _ hB, Matrix.one_apply]

/-- Normalized measurement kets give the identity sum of App. B.8. -/
theorem dual_sum_one (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det)
    (hψ : ∀ ν, star (ψ ν) ⬝ᵥ ψ ν = 1) :
    ∑ ν, dual Γ ψ ν = 1 := by
  simpa [reconstruct, idealCounts, response, hψ] using
    recover_state Γ ψ hΓ hB (by norm_num : (0 : ℝ) < 1) 1

/-- Contracting the Appendix B completeness relation gives the identity
from the dual traces weighting the measurement projectors. -/
theorem trace_contraction (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) :
    ∑ ν, (dual Γ ψ ν).trace • projector (ψ ν) = 1 := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  have ht := congrArg Matrix.trace (recover_state Γ ψ hΓ hB (by norm_num : (0 : ℝ) < 1) A)
  simp only [reconstruct, idealCounts, Complex.ofReal_one, inv_one, one_smul, one_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at ht
  simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← response_trace, mul_comm _ (response _ _), mul_one] using ht

/-- Taking the trace of Eq. (3.14) gives the exposure calibration
of Eq. (3.17) for a unit-trace state. -/
theorem scale_from_dual (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) {N : ℝ} (hN : 0 < N)
    (A : Operator) (hA : A.trace = 1) :
    ∑ ν, idealCounts N ψ A ν * (dual Γ ψ ν).trace = (N : ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht := congrArg Matrix.trace (recover_state Γ ψ hΓ hB hN A)
  simp only [reconstruct, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hA] at ht
  calc
    _ = (N : ℂ) * ((N : ℂ)⁻¹ * ∑ ν, idealCounts N ψ A ν * (dual Γ ψ ν).trace) := by
      rw [← mul_assoc, mul_inv_cancel₀ hNc, one_mul]
    _ = (N : ℂ) := by rw [ht, mul_one]

/-- If a specified subset of the projectors sums to the identity, its
ideal count sum equals the exposure, as in Eq. (3.19). -/
theorem scale_from_subset (ψ : Fin 16 → Fin 4 → ℂ) (S : Finset (Fin 16))
    (hS : ∑ ν ∈ S, projector (ψ ν) = 1) (N : ℝ) (A : Operator) (hA : A.trace = 1) :
    ∑ ν ∈ S, idealCounts N ψ A ν = (N : ℂ) := by
  simp only [idealCounts, response_trace]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hS, mul_one, hA, mul_one]

/-- Eq. (3.20) with the count sum of a supplied identity-resolving subset. -/
theorem recover_state_from_subset (Γ : Fin 16 → Operator) (ψ : Fin 16 → Fin 4 → ℂ)
    (hΓ : IsTraceBasis Γ) (hB : IsUnit (design Γ ψ).det) (S : Finset (Fin 16))
    (hS : ∑ ν ∈ S, projector (ψ ν) = 1) {N : ℝ} (hN : 0 < N)
    (A : Operator) (hA : A.trace = 1) :
    (∑ ν ∈ S, idealCounts N ψ A ν)⁻¹ • (∑ ν, idealCounts N ψ A ν • dual Γ ψ ν) = A := by
  rw [scale_from_subset ψ S hS N A hA]
  exact recover_state Γ ψ hΓ hB hN A

end QatlibQuantumMeasurement.Papers.JamesQubit01
