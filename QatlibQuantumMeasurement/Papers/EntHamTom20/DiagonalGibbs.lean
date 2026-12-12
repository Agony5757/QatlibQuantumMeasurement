module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The commuting longitudinal sector of arXiv:2009.09000v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.EntHamTom20

open scoped Matrix Kronecker ComplexOrder

abbrev Configuration := Fin 2 × Fin 2
abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev RegisterMatrix := Matrix Configuration Configuration ℂ

/-- The two longitudinal fields and the two-spin `ZZ` coupling. -/
structure Couplings where
  left : ℝ
  right : ℝ
  pair : ℝ

/-- The computational eigenvalue of `σᶻ`. -/
def spinSign (s : Fin 2) : ℝ := ![1, -1] s

/-- The actual Pauli `σᶻ` operator. -/
def spinZ : SpinMatrix := Matrix.diagonal fun s => (spinSign s : ℂ)

/-- The chosen commuting sector retains the Eq. (2) local fields and the Eq. (C3) pair. -/
def energy (c : ℝ) (g : Couplings) (s : Configuration) : ℝ :=
  c + g.left * spinSign s.1 + g.right * spinSign s.2 + g.pair * spinSign s.1 * spinSign s.2

/-- The entanglement Hamiltonian of the chosen sector. -/
def hamiltonian (c : ℝ) (g : Couplings) : RegisterMatrix :=
  Matrix.diagonal fun s => (energy c g s : ℂ)

/-- The chosen sector is the actual sum of local `Z` generators and the `ZZ` correction. -/
theorem hamiltonian_pauli (c : ℝ) (g : Couplings) :
    hamiltonian c g = (c : ℂ) • 1 + (g.left : ℂ) • (spinZ ⊗ₖ (1 : SpinMatrix)) +
      (g.right : ℂ) • ((1 : SpinMatrix) ⊗ₖ spinZ) + (g.pair : ℂ) • (spinZ ⊗ₖ spinZ) := by
  have hone : (1 : SpinMatrix) = Matrix.diagonal (fun _ => (1 : ℂ)) := Matrix.diagonal_one.symm
  rw [hone, spinZ, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal]
  ext s t
  by_cases h : s = t
  · subst t
    simp [hamiltonian, energy, Matrix.smul_apply]
    ring
  · simp [hamiltonian, Matrix.smul_apply, h]

/-- The unnormalized Gibbs weights and the real partition function. -/
noncomputable def weight (c : ℝ) (g : Couplings) (s : Configuration) : ℝ :=
  Real.exp (-energy c g s)

noncomputable def partition (c : ℝ) (g : Couplings) : ℝ := ∑ s, weight c g s

/-- The finite partition function is strictly positive. -/
theorem partition_pos (c : ℝ) (g : Couplings) : 0 < partition c g := by
  unfold partition
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

/-- The actual normalized matrix exponential of Appendix A. -/
noncomputable def gibbsState (c : ℝ) (g : Couplings) : RegisterMatrix :=
  let E := NormedSpace.exp (-hamiltonian c g)
  E.trace⁻¹ • E

/-- Each commuting-state population is its normalized Boltzmann weight. -/
noncomputable def population (c : ℝ) (g : Couplings) (s : Configuration) : ℝ :=
  weight c g s / partition c g

private theorem exponential_eq (c : ℝ) (g : Couplings) :
    NormedSpace.exp (-hamiltonian c g) = Matrix.diagonal (fun s => (weight c g s : ℂ)) := by
  have hneg : -hamiltonian c g = Matrix.diagonal (fun s => ((-energy c g s : ℝ) : ℂ)) := by
    ext s t
    by_cases h : s = t <;> simp [hamiltonian, h]
  rw [hneg, Matrix.exp_diagonal]
  congr 1
  funext s
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, weight, Complex.ofReal_exp]

/-- The trace of the Gibbs numerator agrees with the scalar partition function. -/
theorem trace_exponential_eq_partition (c : ℝ) (g : Couplings) :
    (NormedSpace.exp (-hamiltonian c g)).trace = (partition c g : ℂ) := by
  rw [exponential_eq, Matrix.trace_diagonal, partition, Complex.ofReal_sum]

/-- The prescribed matrix exponential has the exact four Boltzmann populations. -/
theorem gibbsState_diagonal (c : ℝ) (g : Couplings) :
    gibbsState c g = Matrix.diagonal (fun s => (population c g s : ℂ)) := by
  unfold gibbsState
  dsimp only
  rw [trace_exponential_eq_partition, exponential_eq]
  ext s t
  by_cases h : s = t <;>
    simp [Matrix.smul_apply, h, population, div_eq_mul_inv, mul_comm]

/-- Each normalized Gibbs population is strictly positive. -/
theorem population_pos (c : ℝ) (g : Couplings) (s : Configuration) : 0 < population c g s :=
  div_pos (Real.exp_pos _) (partition_pos c g)

/-- The exact populations sum to one. -/
theorem sum_population (c : ℝ) (g : Couplings) : ∑ s, population c g s = 1 := by
  simp only [population, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (partition_pos c g).ne'

/-- This Gibbs sector produces a legitimate density matrix for every real parameter. -/
theorem gibbsState_density (c : ℝ) (g : Couplings) :
    (gibbsState c g).PosSemidef ∧ (gibbsState c g).trace = 1 := by
  rw [gibbsState_diagonal, Matrix.posSemidef_diagonal_iff, Matrix.trace_diagonal,
    ← Complex.ofReal_sum, sum_population, Complex.ofReal_one]
  refine ⟨?_, rfl⟩
  intro s
  exact_mod_cast (population_pos c g s).le

/-- The scalar energy offset is a gauge in the normalized Gibbs populations. -/
theorem population_shift (c : ℝ) (g : Couplings) (s : Configuration) :
    population c g s = population 0 g s := by
  have hw (t : Configuration) : weight c g t = Real.exp (-c) * weight 0 g t := by
    have he : -energy c g t = -c + -energy 0 g t := by unfold energy; ring
    rw [weight, weight, he, Real.exp_add]
  have hz : partition c g = Real.exp (-c) * partition 0 g := by
    simp_rw [partition, hw, Finset.mul_sum]
  rw [population, population, hw, hz]
  field_simp [Real.exp_ne_zero, (partition_pos 0 g).ne']

/-- In this sector the probability log is the energy plus one common normalization offset. -/
theorem log_population (c : ℝ) (g : Couplings) (s : Configuration) :
    Real.log (population c g s) = -energy c g s - Real.log (partition c g) := by
  rw [population, weight, Real.log_div (Real.exp_pos _).ne' (partition_pos c g).ne', Real.log_exp]

end QatlibQuantumMeasurement.Papers.EntHamTom20
