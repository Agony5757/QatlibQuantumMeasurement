module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The undiluted likelihood cycle and nonnegative first-order coefficient

arXiv:quant-ph/0611244v1, Eqs. (6)–(8) and (13)–(14).
-/

namespace QatlibQuantumMeasurement.Papers.DilutedMLE06

open Matrix
open scoped ComplexOrder Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The coefficient in Eqs. (13)–(14) is nonnegative for a Hermitian score
with unit score expectation in a density matrix. -/
public theorem score_trace_ge_one (R ρ : Matrix d d ℂ) (hR : R.IsHermitian)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hs : (R * ρ).trace = 1) :
    1 ≤ (R * ρ * R).trace.re := by
  have hH : (R - 1).IsHermitian := hR.sub Matrix.isHermitian_one
  have hPSD : ((R - 1) * ρ * (R - 1)).PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same (R - 1)
    rw [hH.eq] at h
    exact h
  have htrace : ((R - 1) * ρ * (R - 1)).trace = (R * ρ * R).trace - 1 := by
    have hsr : (ρ * R).trace = 1 := (Matrix.trace_mul_comm ρ R).trans hs
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      hs, hsr, ht]
    ring
  have h : 0 ≤ ((R - 1) * ρ * (R - 1)).trace.re := by
    let reHom : ℂ →+ ℝ :=
      { toFun := Complex.re, map_zero' := Complex.zero_re, map_add' := Complex.add_re }
    change 0 ≤ reHom (∑ i, ((R - 1) * ρ * (R - 1)) i i)
    rw [map_sum]
    exact Finset.sum_nonneg fun _ _ => (Complex.nonneg_iff.mp hPSD.diag_nonneg).1
  rwa [htrace, Complex.sub_re, Complex.one_re, sub_nonneg] at h

/-- The normalized undiluted update N[R ρ R] in Eq. (6). -/
public noncomputable def undilutedStep (R ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (R * ρ * R).trace⁻¹ • (R * ρ * R)

/-- The two computational projectors used for the counterexample. -/
public def computationalProjector (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = j then 1 else 0

/-- Experimental counts in the order of the two computational outcomes. -/
public def counts (j : Fin 2) : ℂ := if j = 0 then 1 else 2

/-- Eq. (5) for the prescribed two-outcome data, retaining the physical Born denominator. -/
public noncomputable def qubitScore (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, ((counts j / (∑ i, counts i)) / (computationalProjector j * ρ).trace) •
    computationalProjector j

/-- The two observations define the likelihood p₀ p₁². -/
public def qubitLikelihood (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (computationalProjector 0 * ρ).trace.re * (computationalProjector 1 * ρ).trace.re ^ 2

/-- The initial maximally mixed diagonal state in Eq. (7). -/
public noncomputable def initialQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => 1 / 2

/-- The first updated state printed in Eq. (7). -/
public noncomputable def updatedQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 / 5 else 4 / 5

private theorem score_diagonal (v : Fin 2 → ℂ) :
    qubitScore (Matrix.diagonal v) =
      Matrix.diagonal (fun j => (counts j / 3) / v j) := by
  have hp (j : Fin 2) : (computationalProjector j * Matrix.diagonal v).trace = v j := by
    fin_cases j <;>
      simp [computationalProjector, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp_rw [qubitScore, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, counts, computationalProjector, Matrix.diagonal_apply]

private theorem step_diagonal (r v : Fin 2 → ℂ) :
    undilutedStep (Matrix.diagonal r) (Matrix.diagonal v) =
      Matrix.diagonal (fun i =>
        (∑ j : Fin 2, r j * v j * r j)⁻¹ * (r i * v i * r i)) := by
  simp only [undilutedStep, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    ← Matrix.diagonal_smul]
  rfl

/-- Eq. (7) gives diagonal weights 1/5 and 4/5 after one undiluted update. -/
public theorem undiluted_first_step :
    undilutedStep (qubitScore initialQubit) initialQubit = updatedQubit := by
  rw [initialQubit, score_diagonal, step_diagonal, updatedQubit]
  congr
  funext i
  fin_cases i <;> norm_num [counts, Fin.sum_univ_two]

/-- Eq. (8) returns to the maximally mixed state after the second update. -/
public theorem undiluted_second_step :
    undilutedStep (qubitScore updatedQubit) updatedQubit = initialQubit := by
  rw [updatedQubit, score_diagonal, step_diagonal, initialQubit]
  congr
  funext i
  fin_cases i <;> norm_num [counts, Fin.sum_univ_two]

/-- The step returning to the initial state strictly lowers the likelihood. -/
public theorem likelihood_drops_on_return :
    qubitLikelihood (undilutedStep (qubitScore updatedQubit) updatedQubit) <
      qubitLikelihood updatedQubit := by
  rw [undiluted_second_step]
  norm_num [qubitLikelihood, initialQubit, updatedQubit, computationalProjector,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, Complex.div_re]

end QatlibQuantumMeasurement.Papers.DilutedMLE06
