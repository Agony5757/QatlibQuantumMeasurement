module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDFisher
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICStatistics
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Independence.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory ProbabilityTheory Matrix

section
variable {W : Type*} [MeasurableSpace W]

/-- The joint law of M independent observations with the same one-shot PMF. -/
noncomputable def iidLaw (M : ℕ) (p : PMF W) : Measure (Fin M → W) :=
  Measure.pi fun _ : Fin M => p.toMeasure

/-- The joint iid law is a probability measure, including the empty tuple. -/
instance iidLaw_probability (M : ℕ) (p : PMF W) : IsProbabilityMeasure (iidLaw M p) := by
  unfold iidLaw
  infer_instance

/-- Under the joint law the M observation coordinates are independent. -/
theorem iidLaw_independent (M : ℕ) (p : PMF W) :
    iIndepFun (fun i (w : Fin M → W) => w i) (iidLaw M p) := by
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

variable [MeasurableSingletonClass W]

/-- The real mass of a complete observation tuple is the product of its
single-draw masses. -/
theorem iidLaw_singleton (M : ℕ) (p : PMF W) (w : Fin M → W) :
    (iidLaw M p).real {w} = iidMass (fun a => (p a).toReal) w := by
  unfold iidLaw iidMass
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end

/-- The single-shot PMF induced by a finite normalized real probability vector. -/
noncomputable def finiteLaw {W : Type*} [Fintype W] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hsum : ∑ w, p w = 1) : PMF W :=
  PMF.ofFintype (fun w => ENNReal.ofReal (p w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp w), hsum, ENNReal.ofReal_one])

/-- The finite PMF has the original real probability at every outcome. -/
theorem finiteLaw_apply {W : Type*} [Fintype W] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hsum : ∑ w, p w = 1) (w : W) : (finiteLaw p hp hsum w).toReal = p w := by
  rw [finiteLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp w)]

/-- The actual product measure of M repeated product-SIC measurements of
the same word-indexed state. -/
noncomputable def sicBornIIDLaw {N : ℕ} (M : ℕ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (htr : ρ.trace.re ≠ 0) (hp : ∀ w, 0 ≤ sicBornWeight ρ w) :
    Measure (Fin M → (Fin N → Fin 4)) :=
  iidLaw M (finiteLaw (sicBornWeight ρ) hp (sum_sicBornWeight ρ htr))

/-- The observed iid tuple has real mass equal to the product of the
one-word Born weights. -/
theorem sicBornIIDLaw_singleton {N : ℕ} (M : ℕ)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (htr : ρ.trace.re ≠ 0) (hp : ∀ w, 0 ≤ sicBornWeight ρ w)
    (w : Fin M → (Fin N → Fin 4)) :
    (sicBornIIDLaw M ρ htr hp).real {w} = iidMass (sicBornWeight ρ) w := by
  unfold sicBornIIDLaw
  rw [iidLaw_singleton]
  simp_rw [finiteLaw_apply]

/-- The repeated normalized physical MPDO sampler has exactly the
independent product law of the one-shot chain. -/
theorem chainIIDLaw_singleton {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (C : List (K → Bool → Matrix I I ℂ))
    (hpos : 0 < (densityOperator (C.map mpdoTensor)).trace.re) (M : ℕ)
    (w : Fin M → (Fin (C.map mpdoTensor).length → Fin 4)) :
    (iidLaw M (chainPMF C hpos)).real {w} = iidMass (chainWeight C) w := by
  rw [iidLaw_singleton]
  simp_rw [chainPMF_apply]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
