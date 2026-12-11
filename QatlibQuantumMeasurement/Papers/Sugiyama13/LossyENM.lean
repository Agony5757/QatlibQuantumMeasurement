module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.LossyEffects
public import QatlibQuantumMeasurement.Papers.Sugiyama13.LossyInverse
public import QatlibQuantumMeasurement.Papers.Sugiyama13.BlochDistance
public import QatlibQuantumMeasurement.Papers.Sugiyama13.CountModel
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder

private noncomputable def lossyProb (η : ℝ) (s : QubitBloch) (j a : Fin 3) : ℝ :=
  lossyOffset η a + lossyRow η a * s j

private theorem lossyProb_nonneg {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {s : QubitBloch} (hs : ‖s‖ ≤ 1) (j a : Fin 3) : 0 ≤ lossyProb η s j a := by
  have hsq : (s j) ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ j)
  have hunit : (s j) ^ 2 ≤ 1 := hsq.trans (by nlinarith [norm_nonneg s])
  have hj : |s j| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hunit)
  fin_cases a
  · change 0 ≤ η / 2 + η / 2 * s j
    have hp : 0 ≤ η / 2 * (1 + s j) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp hj).1])
    linarith
  · change 0 ≤ η / 2 + -(η / 2) * s j
    have hp : 0 ≤ η / 2 * (1 - s j) :=
      mul_nonneg (by positivity) (by linarith [(abs_le.mp hj).2])
    linarith
  · simpa [lossyProb, lossyOffset, lossyRow] using sub_nonneg.mpr hη1

/-- The categorical law of a Pauli measurement with an explicit
no-detection outcome. -/
noncomputable def lossyPauliLaw (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j : Fin 3) : Measure (Fin 3) :=
  (PMF.ofFintype (fun a => ENNReal.ofReal (lossyProb η s j a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => lossyProb_nonneg hη0 hη1 hs j a)]
    have hp : ∑ a, lossyProb η s j a = 1 := by
      simp [Fin.sum_univ_three, lossyProb, lossyOffset, lossyRow]
      ring
    rw [hp, ENNReal.ofReal_one])).toMeasure

/-- Each lossy Pauli law is a probability measure. -/
instance lossyPauliLaw_probability (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j : Fin 3) :
    IsProbabilityMeasure (lossyPauliLaw η hη0 hη1 s hs j) := by
  unfold lossyPauliLaw
  infer_instance

private theorem lossyPauliLaw_weight (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j a : Fin 3) :
    (lossyPauliLaw η hη0 hη1 s hs j).real {a} = lossyProb η s j a := by
  unfold lossyPauliLaw
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (lossyProb_nonneg hη0 hη1 hs j a)]

/-- The categorical law has exactly the operator Born probability of each
lossy Pauli effect (B5)–(B6). -/
theorem lossyPauliLaw_singleton (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j a : Fin 3) :
    (lossyPauliLaw η hη0 hη1 s hs j).real {a} =
      (qubitMatrix s * lossEffect η j a).trace.re := by
  rw [lossyPauliLaw_weight]
  fin_cases a
  · change lossyProb η s j 0 = (qubitMatrix s * lossEffect η j 0).trace.re
    rw [lossBorn_plus]
    change η / 2 + η / 2 * s j = _
    ring
  · change lossyProb η s j 1 = (qubitMatrix s * lossEffect η j 1).trace.re
    rw [lossBorn_minus]
    change η / 2 + -(η / 2) * s j = _
    ring
  · change lossyProb η s j 2 = (qubitMatrix s * lossEffect η j 2).trace.re
    rw [lossBorn_loss]
    simp [lossyProb, lossyOffset, lossyRow]

/-- The finite trial data records all three outcomes, including lost shots. -/
abbrev LossyPauliData (n : Fin 3 → ℕ) := Trial n → Fin 3

/-- The linear estimate from the lossy Pauli categorical frequencies. -/
noncomputable def lossyPauliFit (η : ℝ) (n : Fin 3 → ℕ) (data : LossyPauliData n) : QubitBloch :=
  frequencyFit (M := fun _ : Fin 3 => Fin 3) n data (lossyInverse η) (fun _ => lossyOffset η)

private theorem exists_lossyProjection (η : ℝ) (n : Fin 3 → ℕ) (data : LossyPauliData n) :
    ∃ v : QubitBloch, ‖v‖ ≤ 1 ∧
      ∀ x : QubitBloch, ‖x‖ ≤ 1 →
        ‖lossyPauliFit η n data - v‖ ^ 2 ≤ ‖lossyPauliFit η n data - x‖ ^ 2 := by
  let V := Metric.closedBall (0 : QubitBloch) 1
  have hn : V.Nonempty := ⟨0, by simp [V]⟩
  obtain ⟨v, hv, hm, _⟩ := exists_bounded_projection hn Metric.isClosed_closedBall.isComplete
    (convex_closedBall _ _) (lossyPauliFit η n data)
  refine ⟨v, by simpa [V, Metric.mem_closedBall, dist_zero_right] using hv, ?_⟩
  intro x hx
  exact hm x (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hx)

/-- The lossy ENM estimator projects the affine fit onto the physical ball. -/
noncomputable def lossyPauliENM (η : ℝ) (n : Fin 3 → ℕ) (data : LossyPauliData n) : QubitBloch :=
  (exists_lossyProjection η n data).choose

/-- The projected lossy estimate is a positive semidefinite trace-one qubit
operator. -/
theorem lossyPauliENM_physical (η : ℝ) (n : Fin 3 → ℕ) (data : LossyPauliData n) :
    (qubitMatrix (lossyPauliENM η n data)).PosSemidef ∧
      (qubitMatrix (lossyPauliENM η n data)).trace = 1 := by
  exact ⟨(qubitMatrix_psd_iff _).2 (exists_lossyProjection η n data).choose_spec.1,
    FerrieMLE18.bloch_trace _ _ _⟩

/-- For ideal axes with efficiency η, the actual trace-distance error law
obeys the A18 Hoeffding bound with η² times the shot count in each setting. -/
theorem lossyPauliENM_trace_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (n : Fin 3 → ℕ) (hn : ∀ j, n j ≠ 0) (s : QubitBloch) (hs : ‖s‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial n => lossyPauliLaw η hη.le hη1 s hs t.1).real
      {data | δ < (qubitMatrix (lossyPauliENM η n data) - qubitMatrix s).traceNorm / 2} ≤
      ∑ i : Fin 3, 2 * Real.exp (-(2 * η ^ 2 * n i * δ ^ 2) / 3) := by
  simp_rw [qubit_trace_eq_bloch]
  let V := Metric.closedBall (0 : QubitBloch) 1
  have hV : Convex ℝ V := convex_closedBall _ _
  have hmem (data : LossyPauliData n) : lossyPauliENM η n data ∈ V := by
    simpa [lossyPauliENM, V, Metric.mem_closedBall, dist_zero_right]
      using (exists_lossyProjection η n data).choose_spec.1
  have hmin : ∀ data x, x ∈ V →
      ‖lossyPauliFit η n data - lossyPauliENM η n data‖ ^ 2 ≤ ‖lossyPauliFit η n data - x‖ ^ 2 := by
    intro data x hx
    exact (exists_lossyProjection η n data).choose_spec.2 x
      (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hx)
  have hprob (j a : Fin 3) : (lossyPauliLaw η hη.le hη1 s hs j).real {a}
      = lossyOffset η a + ∑ k, lossyDesign η j a k * s k := by
    rw [lossyPauliLaw_weight, Finset.sum_eq_single j]
    · simp [lossyProb, lossyDesign]
    · intro k _ hk
      simp [lossyDesign, Ne.symm hk]
    · simp
  have tail := enm_product_hs_error_le (M := fun _ : Fin 3 => Fin 3) (by decide : 0 < 3)
    n hn (lossyPauliLaw η hη.le hη1 s hs) (lossyDesign η) (lossyInverse η)
    (fun _ => lossyOffset η) s hprob (lossy_inverse_left η hη.ne') hV
    (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hs)
    (lossyPauliENM η n) hmem hmin (fun i j => -lossyRadius η i j) (lossyRadius η)
    (lossy_coeff_range η hη) hδ
  refine tail.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [lossy_coeff_width]
  congr 2
  field_simp [hη.ne', Nat.cast_ne_zero.mpr (hn i)]
  ring

/-- The balanced one-qubit and nonunit-efficiency instance of Eq. (22),
where the total trial count is 3n. -/
theorem lossyPauliENM_balanced (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (n : ℕ) (hn : n ≠ 0) (s : QubitBloch) (hs : ‖s‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial (fun _ : Fin 3 => n) => lossyPauliLaw η hη.le hη1 s hs t.1).real
      {data | δ < (qubitMatrix (lossyPauliENM η (fun _ => n) data) - qubitMatrix s).traceNorm / 2}
        ≤ 6 * Real.exp (-(2 * η ^ 2 * (3 * n : ℕ) * δ ^ 2) / 9) := by
  refine (lossyPauliENM_trace_bound η hη hη1 (fun _ => n) (fun _ => hn) s hs hδ).trans_eq ?_
  have hexp : -(2 * η ^ 2 * (n : ℝ) * δ ^ 2) / 3 =
      -(2 * η ^ 2 * (3 * n : ℕ) * δ ^ 2) / 9 := by
    push_cast
    ring
  rw [hexp]
  simp [nsmul_eq_mul]
  ring

end QatlibQuantumMeasurement.Papers.Sugiyama13
