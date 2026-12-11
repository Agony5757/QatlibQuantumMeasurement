module

public import QatlibQuantumMeasurement.Concepts.FiniteEvent
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDLaw
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MultivarCR
public import QatlibQuantumMeasurement.Papers.Schwemmer13.OverlapBias

@[expose] public section

set_option autoImplicit false

/-!
# Physical estimates in the one-qubit SIC experiment

The one-qubit product SIC shares an observation across two computational
basis preparations. Its true product measure therefore witnesses the finite
overlap obstruction for the diagonal of a physical estimate.
-/

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory
open scoped BigOperators ComplexOrder

/-- The computational-basis projector for a one-site qubit word. -/
noncomputable def basisState (b : Bool) : WordMatrix 1 :=
  Matrix.single (fun _ => b) (fun _ => b) (1 : ℂ)

/-- Both computational-basis projectors have unit trace. -/
theorem basisTrace (b : Bool) : (basisState b).trace = 1 :=
  Matrix.trace_single_eq_same _ _

/-- A computational-basis projector is positive semidefinite. -/
theorem basisPSD (b : Bool) : (basisState b).PosSemidef := by
  rw [basisState, ← Matrix.diagonal_single]
  apply Matrix.PosSemidef.diagonal
  intro j
  rw [Pi.single_apply]
  split <;> simp

/-- The single-word mass reduces to the corresponding diagonal coefficient
of the one-qubit SIC effect. -/
theorem basisWeight (b : Bool) (w : Fin 1 → Fin 4) :
    sicBornWeight (basisState b) w = (sicWeight (w 0) b b).re := by
  rw [sicBornWeight, basisTrace, Complex.one_re, div_one, basisState, Matrix.trace_single_mul]
  simp [wordEffect]

/-- Every outcome has a nonnegative Born weight at a basis preparation. -/
theorem basisWeightNN (b : Bool) (w : Fin 1 → Fin 4) :
    0 ≤ sicBornWeight (basisState b) w := by
  rw [basisWeight]
  by_cases h : w 0 = 0 <;> cases b <;> norm_num [sicWeight, h]

/-- The actual independent product-SIC law for a computational-basis
preparation and a finite number of repeated measurements. -/
noncomputable def basisLaw (M : ℕ) (b : Bool) :
    Measure (Fin M → (Fin 1 → Fin 4)) :=
  sicBornIIDLaw M (basisState b) (by simp [basisTrace]) (basisWeightNN b)

/-- The tuple with SIC label one on every shot has positive mass
under each of the two basis preparations. -/
theorem basisOverlap (M : ℕ) (b : Bool) :
    0 < (basisLaw M b).real {fun _ _ => (1 : Fin 4)} := by
  rw [basisLaw, sicBornIIDLaw_singleton, iidMass]
  apply Finset.prod_pos
  intro j hj
  rw [basisWeight]
  cases b <;> norm_num [sicWeight]

/-- The expectation of the real first diagonal entry cannot be correct
simultaneously at the two basis preparations for any always-physical estimate
from the same finite sample space and the actual SIC measurement law. -/
theorem sicBasisBias (M : ℕ) (T : (Fin M → (Fin 1 → Fin 4)) → WordMatrix 1)
    (hpsd : ∀ x, (T x).PosSemidef) (htr : ∀ x, (T x).trace = 1) :
    ¬ ((∫ x, (T x (fun _ => false) (fun _ => false)).re ∂basisLaw M false) = 1 ∧
       (∫ x, (T x (fun _ => false) (fun _ => false)).re ∂basisLaw M true) = 0) := by
  let f := fun x => (T x (fun _ => false) (fun _ => false)).re
  have hb (b) : IsProbabilityMeasure (basisLaw M b) := by
    unfold basisLaw sicBornIIDLaw
    infer_instance
  let := hb false
  let := hb true
  change ¬ ((∫ x, f x ∂basisLaw M false) = 1 ∧ (∫ x, f x ∂basisLaw M true) = 0)
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hf (x) := Schwemmer13.realDiag_unit (hpsd x) (htr x) (fun _ => false)
  refine Schwemmer13.noEndpointMeans
    (fun x => (basisLaw M false).real {x}) (fun x => (basisLaw M true).real {x}) f
    (fun x => measureReal_nonneg) (fun x => measureReal_nonneg)
    (fun x => (hf x).1) (fun x => (hf x).2) ?_
    (fun _ _ => 1) (basisOverlap M false) (basisOverlap M true)
  simp only [basisLaw, sicBornIIDLaw_singleton]
  exact iidMass_sum _ (sum_sicBornWeight _ (by simp [basisTrace]))

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
