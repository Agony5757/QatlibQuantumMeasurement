module

public import QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation
import all QatlibQuantumMeasurement.Papers.NussCher09.MeasurableApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The finite overlap of two lower step densities is a lower bound on
the actual measured overlap. Each cell volume enters both finite laws. -/

public section

open Set Filter MeasureTheory

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.NussCher09

universe u

private def copiesToPi (I : Type u) : (n : ℕ) → CopyIndex.{u,u} I n ≃ (Fin n → I)
  | 0 => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | n + 1 => (Equiv.prodCongr (Equiv.refl I) (copiesToPi I n)).trans (Fin.consEquiv fun _ => I)

private theorem copies_weight {I : Type u} (a : I → ℝ) (n : ℕ) (x : CopyIndex.{u,u} I n) :
    copyWeight a n x = ∏ i, a (copiesToPi I n x i) := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change a x.1 * copyWeight a n x.2 = a x.1 * ∏ i, a (copiesToPi I n x.2 i)
    rw [ih]

/-- The finite mass assigned to a cell by a density that is constant on the cell. -/
noncomputable def cellWeight {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    (μ : Measure X) (label : X → I) (a : I → ℝ) (i : I) : ℝ :=
  (Measure.map label μ).real {i} * a i

private theorem product_cell_mass {I : Type*} [MeasurableSpace I] (ν : Measure I)
    [SigmaFinite ν] {n : ℕ} (z : Fin n → I) :
    (Measure.pi fun _ => ν).real {z} = ∏ i, ν.real {z i} := by
  simp only [measureReal_def]
  rw [← Set.univ_pi_singleton z, Measure.pi_pi, ENNReal.toReal_prod]

/-- Discretizing two lower step densities on a common finite partition computes
their exact measured product overlap. -/
theorem measured_overlap_step {X : Type*} {I : Type u} [Fintype I]
    [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsFiniteMeasure μ] (label : X → I) (hl : Measurable label)
    (a b : I → ℝ) (n : ℕ) :
    measuredOverlap μ (a ∘ label) (b ∘ label) n =
      productOverlap (cellWeight μ label a) (cellWeight μ label b) n := by
  let ν := μ.map label
  let f := fun z : Fin n → I => min (∏ i, a (z i)) (∏ i, b (z i))
  have hn := measurePreserving_pi (fun _ : Fin n => μ) (fun _ => ν)
    (f := fun _ => label) (fun _ => ⟨hl, rfl⟩)
  have hf : Integrable f (Measure.pi fun _ => ν) := Integrable.of_finite
  unfold measuredOverlap productOverlap
  change (∫ xs : Fin n → X, f (fun i => label (xs i)) ∂(Measure.pi fun _ => μ)) = _
  have hfMap : AEStronglyMeasurable f
      (Measure.map (fun (xs : Fin n → X) i => label (xs i)) (Measure.pi fun _ => μ)) := by
    rw [hn.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hn.measurable.aemeasurable hfMap, hn.map_eq, integral_fintype hf]
  symm
  apply Fintype.sum_equiv (copiesToPi I n)
  intro x
  rw [copies_weight, copies_weight, product_cell_mass]
  simp only [cellWeight, Finset.prod_mul_distrib, smul_eq_mul, f]
  exact (mul_min_of_nonneg _ _ (Finset.prod_nonneg fun i _ => by positivity)).symm

/-- Finite step laws dominated by the two densities give a lower bound on
their measured product overlap, at every copy count. -/
theorem finite_overlap_le_measured {X : Type*} {I : Type u} [Fintype I]
    [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsFiniteMeasure μ] (label : X → I) (hl : Measurable label)
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (p q : X → ℝ) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hla : ∀ x, a (label x) ≤ p x) (hlb : ∀ x, b (label x) ≤ q x) (n : ℕ) :
    productOverlap (cellWeight μ label a) (cellWeight μ label b) n ≤ measuredOverlap μ p q n := by
  rw [← measured_overlap_step μ label hl]
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hp : Integrable (fun xs : Fin n → X => ∏ i, p (xs i)) ν :=
    Integrable.fintype_prod fun _ => hpi
  have hq : Integrable (fun xs : Fin n → X => ∏ i, q (xs i)) ν :=
    Integrable.fintype_prod fun _ => hqi
  have hf : Integrable (fun xs : Fin n → X => min (∏ i, p (xs i)) (∏ i, q (xs i))) ν :=
    hp.inf hq
  unfold measuredOverlap
  have hn : 0 ≤ᵐ[ν] (fun xs : Fin n → X => min (∏ i, a (label (xs i))) (∏ i, b (label (xs i)))) :=
    Eventually.of_forall fun xs => le_min
      (Finset.prod_nonneg fun i _ => ha (label (xs i)))
      (Finset.prod_nonneg fun i _ => hb (label (xs i)))
  refine integral_mono_of_nonneg hn hf (Eventually.of_forall fun xs => ?_)
  exact min_le_min
    (Finset.prod_le_prod₀ (fun i _ => ha (label (xs i))) (fun i _ => hla (xs i)))
    (Finset.prod_le_prod₀ (fun i _ => hb (label (xs i))) (fun i _ => hlb (xs i)))

end QatlibQuantumMeasurement.Papers.NussCher09
