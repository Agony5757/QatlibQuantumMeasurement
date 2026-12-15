module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumMeasurement.Papers.HamProtocol21.TwoRateChannel

/-! # Born shots and their finite expectation for arXiv:2102.10132v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.HamProtocol21

open scoped Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

variable {d : ℕ}

/-- A unitary on the finite computational basis. -/
abbrev Unitary (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

/-- Eq. (5): the unitary `exp(−itH)` for a Hermitian Hamiltonian. -/
noncomputable def evolution (H : Operator d) (hH : H.IsHermitian) (t : ℝ) : Unitary d :=
  ⟨HamiltonianEvolution H t, hamiltonianEvolution_unitary hH t⟩

/-- The computational-basis projector `|b⟩⟨b|`. -/
def basisProjection (b : Fin d) : Operator d := Matrix.diagonal (Pi.single b 1)

private theorem trace_basisProjection (b : Fin d) : (basisProjection b).trace = 1 := by
  simp [basisProjection, Matrix.trace, Matrix.diag]

private theorem unitary_mul_adjoint (U : Unitary d) : (U : Operator d) * (U : Operator d)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp U.property)

private theorem unitary_adjoint_mul (U : Unitary d) : (U : Operator d)ᴴ * (U : Operator d) = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp U.property)

/-- Eq. (1): a computational-basis readout `b` becomes the back-rotated rank-one snapshot. -/
def snapshot (U : Unitary d) (b : Fin d) : Operator d :=
  (U : Operator d)ᴴ * basisProjection b * (U : Operator d)

/-- The uncorrected computational snapshot has trace one. -/
theorem snapshot_trace (U : Unitary d) (b : Fin d) : (snapshot U b).trace = 1 := by
  rw [snapshot, Matrix.trace_mul_cycle, unitary_mul_adjoint, one_mul, trace_basisProjection]

/-- The uncorrected computational snapshot is positive semidefinite. -/
theorem snapshot_posSemidef (U : Unitary d) (b : Fin d) : (snapshot U b).PosSemidef := by
  have hb : (basisProjection b).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : i = b
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]
  simpa only [snapshot, Matrix.conjTranspose_conjTranspose] using
    hb.mul_mul_conjTranspose_same (U : Operator d)ᴴ

/-- The conditional Born probability `⟨b|U ρ U†|b⟩` for the observed outcome. -/
def bornProbability (U : Unitary d) (ρ : Operator d) (b : Fin d) : ℝ :=
  (((U : Operator d) * ρ * (U : Operator d)ᴴ) b b).re

/-- Conditional Born weights are nonnegative for positive semidefinite states. -/
theorem bornProbability_nonneg (U : Unitary d) {ρ : Operator d} (hρ : ρ.PosSemidef) (b : Fin d) :
    0 ≤ bornProbability U ρ b := by
  have hb := (hρ.mul_mul_conjTranspose_same (U : Operator d)).diag_nonneg (i := b)
  exact (Complex.nonneg_iff.mp hb).1

/-- The conditional Born weights sum to the trace of the input state. -/
theorem sum_bornProbability (U : Unitary d) (ρ : Operator d) :
    ∑ b, bornProbability U ρ b = ρ.trace.re := by
  let T : Operator d := (U : Operator d) * ρ * (U : Operator d)ᴴ
  change (∑ b, Complex.reAddGroupHom (T b b)) = ρ.trace.re
  rw [← map_sum]
  change T.trace.re = ρ.trace.re
  rw [show T = (U : Operator d) * ρ * (U : Operator d)ᴴ from rfl,
    Matrix.trace_mul_cycle, unitary_adjoint_mul, one_mul]

variable {A : Type*} [Fintype A]

/-- Joint probability of a finite ensemble setting and its conditional Born outcome. -/
def jointWeight (w : A → ℝ) (U : A → Unitary d) (ρ : Operator d) (j : A) (b : Fin d) : ℝ :=
  w j * bornProbability (U j) ρ b

/-- Nonnegative normalized ensemble weights and a density matrix give a joint probability law. -/
theorem jointWeight_probability (w : A → ℝ) (U : A → Unitary d) (ρ : Operator d)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (∀ j b, 0 ≤ jointWeight w U ρ j b) ∧ (∑ j, ∑ b, jointWeight w U ρ j b) = 1 := by
  refine ⟨fun j b => mul_nonneg (hw j) (bornProbability_nonneg (U j) hρ b), ?_⟩
  simp only [jointWeight, ← Finset.mul_sum, sum_bornProbability, htrace, Complex.one_re,
    mul_one, hsum]

/-- The exact finite Born average in Eq. (1) before reconstruction. -/
noncomputable def averageSnapshot (w : A → ℝ) (U : A → Unitary d) (ρ : Operator d) : Operator d :=
  ∑ j, ∑ b, (jointWeight w U ρ j b : ℂ) • snapshot (U j) b

/-- The expectation of the individual Eq. (11) post-processed snapshots. -/
noncomputable def averageReconstruction (a b : ℂ) (w : A → ℝ) (U : A → Unitary d)
    (ρ : Operator d) : Operator d :=
  ∑ j, ∑ k, (jointWeight w U ρ j k : ℂ) • reconstruction a b (snapshot (U j) k)

private theorem averageReconstruction_eq (a b : ℂ) (w : A → ℝ) (U : A → Unitary d)
    (ρ : Operator d) : averageReconstruction a b w U ρ = reconstruction a b (averageSnapshot w U ρ) := by
  simp [averageReconstruction, averageSnapshot, map_sum]

/-- Eqs. (1), (2), and (11): a finite Born average is reconstructed without bias if it equals
the two-rate model of Eq. (7) with both transmissions nonzero. -/
theorem averageReconstruction_unbiased [NeZero d] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (w : A → ℝ) (U : A → Unitary d) (ρ : Operator d)
    (haveraged : averageSnapshot w U ρ = twoRateChannel a b ρ) :
    averageReconstruction a b w U ρ = ρ := by
  rw [averageReconstruction_eq, haveraged, reconstruction_channel ha hb]

/-- The reconstruction sends a discrepancy in the model for the averaged channel to its
linear image under the Eq. (11) inverse. -/
theorem averageReconstruction_bias [NeZero d] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (w : A → ℝ) (U : A → Unitary d) (ρ : Operator d) :
    averageReconstruction a b w U ρ - ρ =
      reconstruction a b (averageSnapshot w U ρ - twoRateChannel a b ρ) := by
  rw [map_sub, reconstruction_channel ha hb, averageReconstruction_eq]

/-- The finite random-Hamiltonian protocol applies Eq. (11) to the Born snapshots of actual
unitary evolutions. The Eq. (8) coefficients apply when the supplied channel identity is exact. -/
theorem hamiltonianReconstruction_unbiased [NeZero d] (w : A → ℝ)
    (H : A → Operator d) (hH : ∀ j, (H j).IsHermitian) (t r₁ r₂ : ℝ)
    (ha : offTransmission d r₁ r₂ ≠ 0) (hb : diagTransmission d r₁ r₂ ≠ 0)
    (ρ : Operator d)
    (haveraged : averageSnapshot w (fun j => evolution (H j) (hH j) t) ρ =
      twoRateChannel (offTransmission d r₁ r₂) (diagTransmission d r₁ r₂) ρ) :
    averageReconstruction (offTransmission d r₁ r₂) (diagTransmission d r₁ r₂)
      w (fun j => evolution (H j) (hH j) t) ρ = ρ := by
  apply averageReconstruction_unbiased _ _ w _ ρ haveraged
  · exact_mod_cast ha
  · exact_mod_cast hb

/-- Eq. (3): the unbiased matrix reconstruction gives an unbiased linear observable estimate. -/
theorem averageObservable_unbiased [NeZero d] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (w : A → ℝ) (U : A → Unitary d) (ρ O : Operator d)
    (haveraged : averageSnapshot w U ρ = twoRateChannel a b ρ) :
    ∑ j, ∑ k, (jointWeight w U ρ j k : ℂ) * (O * reconstruction a b (snapshot (U j) k)).trace =
      (O * ρ).trace := by
  have h := congrArg (fun X => (O * X).trace) (averageReconstruction_unbiased ha hb w U ρ haveraged)
  simpa [averageReconstruction, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum] using h

end QatlibQuantumMeasurement.Papers.HamProtocol21
