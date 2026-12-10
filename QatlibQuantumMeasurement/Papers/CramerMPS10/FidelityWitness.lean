module

public import Mathlib.Analysis.Matrix.PosDef
public import QatlibQuantumMeasurement.Concepts.UnitaryOverlap
public import QatlibQuantumMeasurement.Papers.CramerMPS10.EnergyCertificate

@[expose] public section

open scoped Matrix ComplexOrder

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

open QatlibQuantumMeasurement.Concepts.OverlapLaws

/-- In the energy eigenbasis of a Hamiltonian with a unique zero-energy ground state,
its expectation in a density matrix bounds the ground-state infidelity times the
spectral gap, as in Eq. (3) of arXiv:1101.4366v1. -/
theorem energy_ge_gap_mul_infidelity {I : Type*} [Fintype I] [DecidableEq I]
    (H ρ : Matrix I I ℂ) (hH : H.IsHermitian) (hρ : ρ.PosSemidef)
    (hρtrace : ρ.trace = 1) (g : I) (Δ : ℝ)
    (hground : hH.eigenvalues g = 0) (hgap : ∀ i, i ≠ g → Δ ≤ hH.eigenvalues i) :
    Δ * (1 - ((Unitary.conjStarAlgAut ℂ _ (star hH.eigenvectorUnitary)) ρ g g).re) ≤
      (Matrix.trace (H * ρ)).re := by
  let V := star hH.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ V
  let w : I → ℝ := fun i => (e ρ i i).re
  have hρ' : (e ρ).PosSemidef := by
    change (Unitary.conjStarAlgAut ℂ _ V ρ).PosSemidef
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact hρ.mul_mul_conjTranspose_same _
  have hw (i : I) : 0 ≤ w i := (Complex.nonneg_iff.mp (hρ'.diag_nonneg : 0 ≤ e ρ i i)).1
  have ht : (e ρ).trace = 1 := (trace_conj_unitary V ρ).trans hρtrace
  have hsum : ∑ i, w i = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re, w] using congrArg Complex.re ht
  have hH' : e H = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have henergy : (Matrix.trace (H * ρ)).re = ∑ i, hH.eigenvalues i * w i := by
    rw [← trace_conj_unitary V (H * ρ)]
    change (Matrix.trace (e (H * ρ))).re = _
    rw [map_mul, hH']
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, w]
  change Δ * (1 - w g) ≤ _
  rw [henergy]
  exact spectral_energy_lower_bound hground hgap hw hsum

end QatlibQuantumMeasurement.Papers.CramerMPS10
