module

public import QatlibQuantumMeasurement.Papers.CramerMPS10.FidelityWitness
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-! Local energy certificates for the approximating quenched state,
Supplement VIII.D, Corollary 7 and Theorem 9. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LanyonMPS16

open Matrix
open QatlibQuantumMeasurement.Concepts.OverlapLaws
open QatlibQuantumMeasurement.Papers.CramerMPS10
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The rank-one projector onto an eigenvector of the certificate Hamiltonian. -/
noncomputable def groundProjector {G : Matrix I I ℂ} (hG : G.IsHermitian) (g : I) : Matrix I I ℂ :=
  Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary
    (Matrix.diagonal (fun i => if i = g then 1 else 0))

/-- Both inequalities in Supplement Eq. (106), for the specified unit-gap
parent Hamiltonian. The second inequality uses the actual trace-norm error
and the Hamiltonian's operator norm. -/
theorem fidelity_ge_of_quench_energy (G ρ : Matrix I I ℂ) (hG : G.IsHermitian)
    (hρ : ρ.PosSemidef) (hTrace : ρ.trace = 1) (g : I)
    (hGround : hG.eigenvalues g = 0) (hGap : ∀ i, i ≠ g → 1 ≤ hG.eigenvalues i) :
    1 - ‖G‖ * (ρ-groundProjector hG g).traceNorm ≤ (1 - (G*ρ).trace.re) ∧
      1 - (G*ρ).trace.re ≤ (Matrix.trace (groundProjector hG g * ρ)).re := by
  let U := hG.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ (star U)
  let p := groundProjector hG g
  let d := Matrix.diagonal (fun i : I => if i = g then (1:ℂ) else 0)
  have hp : e p = d := by
    change Unitary.conjStarAlgAut ℂ _ (star U) (Unitary.conjStarAlgAut ℂ _ U d) = d
    rw [← Unitary.conjStarAlgAut_symm]
    exact (Unitary.conjStarAlgAut ℂ _ U).symm_apply_apply d
  have hGd : e G = Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) :=
    hG.conjStarAlgAut_star_eigenvectorUnitary
  have hF : (Matrix.trace (p*ρ)).re = (e ρ g g).re := by
    rw [← trace_conj_unitary (star U)]
    change (Matrix.trace (e (p*ρ))).re = _
    rw [map_mul, hp]
    simp only [d, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hZero : Matrix.trace (G*p) = 0 := by
    rw [← trace_conj_unitary (star U)]
    change Matrix.trace (e (G*p)) = 0
    rw [map_mul, hGd, hp]
    simp only [d, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hGround,
      Complex.ofReal_zero]
  have hDifference : (Matrix.trace (G*(ρ-p))).re = (G*ρ).trace.re := by
    simp only [Matrix.mul_sub, Matrix.trace_sub, hZero, sub_zero]
  have hEnergy : (G*ρ).trace.re ≤ ‖G‖ * (ρ-p).traceNorm := calc
    _ = (Matrix.trace (G*(ρ-p))).re := hDifference.symm
    _ ≤ ‖(G*(ρ-p)).trace‖ := Complex.re_le_norm _
    _ ≤ (G*(ρ-p)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ _ := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
  change 1 - ‖G‖*(ρ-p).traceNorm ≤ 1-(G*ρ).trace.re ∧ 1-(G*ρ).trace.re ≤ (p*ρ).trace.re
  refine ⟨sub_le_sub_left hEnergy 1, ?_⟩
  rw [hF]
  have h := energy_ge_gap_mul_infidelity G ρ hG hρ hTrace g 1 hGround hGap
  simp only [one_mul] at h ⊢
  linarith

/-- Corollary 7 for a parent Hamiltonian of operator norm at most N/Ω+1.
The unit spectral gap gives the fidelity bound and trace-norm control
gives the associated upper bound on energy. -/
theorem fidelity_ge_of_fixed_width_parent (G ρ : Matrix I I ℂ) (hG : G.IsHermitian)
    (hρ : ρ.PosSemidef) (hTrace : ρ.trace = 1) (g : I)
    (hGround : hG.eigenvalues g = 0) (hGap : ∀ i, i ≠ g → 1 ≤ hG.eigenvalues i)
    {N Ω : ℝ} (hNorm : ‖G‖ ≤ N/Ω+1) :
    1 - (N/Ω+1)*(ρ-groundProjector hG g).traceNorm ≤ 1-(G*ρ).trace.re ∧
      1-(G*ρ).trace.re ≤ (Matrix.trace (groundProjector hG g*ρ)).re := by
  obtain ⟨hLower,hUpper⟩ := fidelity_ge_of_quench_energy G ρ hG hρ hTrace g hGround hGap
  have h := mul_le_mul_of_nonneg_right hNorm (Matrix.traceNorm_nonneg (ρ-groundProjector hG g))
  exact ⟨(sub_le_sub_left h 1).trans hLower,hUpper⟩

/-- The numerical step in Supplement Eqs. (113)–(116). The input trace-norm
approximation error is bounded by I/(2N) minus the laboratory discrepancy.
The certificate operator-norm bound is N/Ω+1. -/
theorem infidelity_le_of_quench_approximation (G ρ exactState : Matrix I I ℂ)
    (hG : G.IsHermitian) (hρ : ρ.PosSemidef) (hTrace : ρ.trace = 1)
    (g : I) (hGround : hG.eigenvalues g = 0)
    (hGap : ∀ i, i ≠ g → 1 ≤ hG.eigenvalues i)
    {N Ω Imax : ℝ} (hN : 1 ≤ N) (hΩ : 1 ≤ Ω)
    (hNorm : ‖G‖ ≤ N/Ω+1)
    (hApprox : (exactState-groundProjector hG g).traceNorm ≤
      Imax/(2*N) - (ρ-exactState).traceNorm) :
    1-Imax ≤ 1-(G*ρ).trace.re ∧
      1-(G*ρ).trace.re ≤ (Matrix.trace (groundProjector hG g*ρ)).re := by
  let p := groundProjector hG g
  have hDiff : (ρ-p).traceNorm ≤ Imax/(2*N) := by
    rw [show ρ-p = (ρ-exactState)+(exactState-p) by abel]
    have h := Matrix.traceNorm_add_le (ρ-exactState) (exactState-p)
    change (exactState-p).traceNorm ≤ _ at hApprox
    linarith only [h, hApprox]
  have hBound : ‖G‖ ≤ 2*N := by
    refine hNorm.trans ?_
    have hRatio : N/Ω ≤ N := div_le_self (by linarith only [hN]) hΩ
    linarith only [hRatio,hN]
  have hErr : ‖G‖ * (ρ-p).traceNorm ≤ Imax := by
    calc
      _ ≤ (2*N)*(ρ-p).traceNorm := mul_le_mul_of_nonneg_right hBound (Matrix.traceNorm_nonneg _)
      _ ≤ (2*N)*(Imax/(2*N)) := mul_le_mul_of_nonneg_left hDiff (by linarith only [hN])
      _ = _ := by field_simp
  obtain ⟨hLower,hUpper⟩ := fidelity_ge_of_quench_energy G ρ hG hρ hTrace g hGround hGap
  exact ⟨(sub_le_sub_left hErr 1).trans hLower,hUpper⟩

end QatlibQuantumMeasurement.Papers.LanyonMPS16
