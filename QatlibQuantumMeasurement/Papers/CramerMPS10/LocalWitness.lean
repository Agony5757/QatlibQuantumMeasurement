module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumMeasurement.Papers.CramerMPS10.FidelityWitness

@[expose] public section

open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

open Qatlib.Foundations.PureStateMath (PartialTrace)

private theorem trace_local_mul {d e : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    Matrix.trace ((L ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) * ρ) =
      Matrix.trace (L * PartialTrace ρ) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, PartialTrace,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

private theorem trace_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (A : Matrix I I ℂ) : Matrix.trace (A.submatrix e e) = A.trace :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The lift of a local observable acts on its block and as identity on its complement. -/
def liftObservable {I : Type*} {d e : ℕ} (split : Fin d × Fin e ≃ I)
    (L : Matrix (Fin d) (Fin d) ℂ) : Matrix I I ℂ :=
  (L ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)).submatrix split.symm split.symm

/-- The expectation of a lifted observable equals its expectation in the block reduction. -/
theorem trace_liftObservable {I : Type*} [Fintype I] {d e : ℕ}
    (split : Fin d × Fin e ≃ I) (L : Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix I I ℂ) :
    (liftObservable split L * ρ).trace =
      (L * PartialTrace (ρ.submatrix split split)).trace := by
  rw [← trace_reindex split, ← Matrix.submatrix_mul_equiv _ _ split split split]
  have h : (liftObservable split L).submatrix split split =
      L ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ) := by
    ext i j
    simp [liftObservable]
  rw [h, trace_local_mul]

private theorem projection_trace_estimate {d : ℕ} (L ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hL : IsStarProjection L) : (L * ρ).trace.re ≤ (L * σ).trace.re + (ρ - σ).traceNorm := by
  have hLip : ‖L‖ ≤ 1 := hL.norm_le
  have hAbs : ‖(L * (ρ - σ)).trace‖ ≤ (ρ - σ).traceNorm := calc
    _ ≤ (L * (ρ - σ)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖L‖ * (ρ - σ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hLip (Matrix.traceNorm_nonneg (ρ - σ))
  have hReal := (Complex.re_le_norm ((L * (ρ - σ)).trace)).trans hAbs
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at hReal
  linarith

/-- Both lower bounds of Cramer's Eq. (4). Each block input is an estimate of the
actual reduced density matrix within its trace-norm error. The Hamiltonian is
constructed from local projectors and its zero-energy state is identified by the
specified eigenbasis index. -/
theorem fidelity_ge_of_local_estimates {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (d e : B → ℕ) (split : ∀ i, Fin (d i) × Fin (e i) ≃ I)
    (L σ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (ε : B → ℝ)
    (ρ H : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hH : H.IsHermitian) (hHsum : H = ∑ i, liftObservable (split i) (L i))
    (hL : ∀ i, IsStarProjection (L i))
    (hε : ∀ i, (PartialTrace (ρ.submatrix (split i) (split i)) - σ i).traceNorm ≤ ε i)
    (g : I) (Δ : ℝ) (hΔ : 0 < Δ) (hground : hH.eigenvalues g = 0)
    (hgap : ∀ i, i ≠ g → Δ ≤ hH.eigenvalues i) :
    let f := ((Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary)) ρ g g).re
    let actual := ∑ i, ((L i * PartialTrace (ρ.submatrix (split i) (split i))).trace).re
    let estimated := ∑ i, (((L i * σ i).trace).re + ε i)
    1 - actual / Δ ≤ f ∧ 1 - estimated / Δ ≤ 1 - actual / Δ := by
  intro f actual estimated
  have hEnergy : (H * ρ).trace.re = actual := by
    simp only [hHsum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, trace_liftObservable, actual]
  have hF := energy_ge_gap_mul_infidelity H ρ hH hρ htrace g Δ hground hgap
  rw [hEnergy] at hF
  have hEst : actual ≤ estimated := by
    dsimp only [actual, estimated]
    apply Finset.sum_le_sum
    intro i _
    exact (projection_trace_estimate (L i) _ (σ i) (hL i)).trans (add_le_add_right (hε i) _)
  constructor
  · have hb : 1 - f ≤ actual / Δ := (le_div_iff₀ hΔ).mpr (by simpa [mul_comm, f] using hF)
    linarith
  · exact sub_le_sub_left (div_le_div_of_nonneg_right hEst hΔ.le) _

end QatlibQuantumMeasurement.Papers.CramerMPS10
