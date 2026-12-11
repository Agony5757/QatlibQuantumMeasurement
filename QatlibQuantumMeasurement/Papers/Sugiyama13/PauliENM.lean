module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.BlochDistance
public import QatlibQuantumMeasurement.Papers.Sugiyama13.CountModel
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder

private noncomputable def pauliProb (s : QubitBloch) (j : Fin 3) (b : Bool) : ℝ :=
  (1 + pauliSign b * s j) / 2

private theorem pauliProb_nonneg {s : QubitBloch} (hs : ‖s‖ ≤ 1) (j : Fin 3) (b : Bool) :
    0 ≤ pauliProb s j b := by
  have hsq : (s j) ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ j)
  have hunit : (s j) ^ 2 ≤ 1 := hsq.trans (by nlinarith [norm_nonneg s])
  have hj : |s j| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hunit)
  cases b <;> simp [pauliProb, pauliSign] <;> linarith [(abs_le.mp hj).1, (abs_le.mp hj).2]

/-- The actual categorical measure induced by one Pauli measurement on a
physical Bloch state. -/
noncomputable def pauliLaw (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j : Fin 3) : Measure Bool :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (pauliProb s j b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add
      (pauliProb_nonneg hs j true) (pauliProb_nonneg hs j false)]
    have hp : pauliProb s j true + pauliProb s j false = 1 := by
      simp [pauliProb, pauliSign]
      ring
    rw [hp, ENNReal.ofReal_one])).toMeasure

instance pauliLaw_probability (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j : Fin 3) :
    IsProbabilityMeasure (pauliLaw s hs j) := by
  unfold pauliLaw
  infer_instance

/-- The singletons in the sample law have the concrete operator Born
probabilities. -/
theorem pauliLaw_singleton (s : QubitBloch) (hs : ‖s‖ ≤ 1) (j : Fin 3) (b : Bool) :
    (pauliLaw s hs j).real {b} = (qubitMatrix s * pauliEffect j b).trace.re := by
  unfold pauliLaw
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (pauliProb_nonneg hs j b), pauliBorn]
  rfl

/-- The Pauli affine design in Eq. (9). -/
noncomputable def pauliDesign (j : Fin 3) (b : Bool) (k : Fin 3) : ℝ :=
  if j = k then pauliSign b / 2 else 0

/-- The inverse row recovers a Bloch coordinate by subtracting the negative
frequency from the positive frequency in its own setting. -/
def pauliInverse (i j : Fin 3) (b : Bool) : ℝ :=
  if i = j then pauliSign b else 0

/-- The concrete inverse recovers all three Bloch coordinates. -/
theorem pauli_inverse_left (i k : Fin 3) :
    (∑ j, ∑ b, pauliInverse i j b * pauliDesign j b k) = if i = k then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]
    by_cases h : i = k <;> norm_num [pauliInverse, pauliDesign, pauliSign, h]
  · intro j _ hj
    simp [pauliInverse, Ne.symm hj]
  · simp

/-- The finite trial data of the three Pauli settings. -/
abbrev PauliData (n : Fin 3 → ℕ) := Trial n → Bool

/-- The linear least-squares fit from the three empirical Pauli differences. -/
noncomputable def pauliFit (n : Fin 3 → ℕ) (data : PauliData n) : QubitBloch :=
  frequencyFit (M := fun _ : Fin 3 => Bool) n data pauliInverse (fun _ _ => 1 / 2)

private theorem exists_pauliProjection (n : Fin 3 → ℕ) (data : PauliData n) :
    ∃ v : QubitBloch, ‖v‖ ≤ 1 ∧
      ∀ x : QubitBloch, ‖x‖ ≤ 1 → ‖pauliFit n data - v‖ ^ 2 ≤ ‖pauliFit n data - x‖ ^ 2 := by
  let V := Metric.closedBall (0 : QubitBloch) 1
  have hn : V.Nonempty := ⟨0, by simp [V]⟩
  obtain ⟨v, hv, hm, _⟩ :=
    exists_bounded_projection hn Metric.isClosed_closedBall.isComplete
      (convex_closedBall _ _) (pauliFit n data)
  refine ⟨v, by simpa [V, Metric.mem_closedBall, dist_zero_right] using hv, ?_⟩
  intro x hx
  exact hm x (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hx)

/-- The ENM estimator obtained by projecting the Pauli fit onto the
closed physical Bloch ball. -/
noncomputable def pauliENM (n : Fin 3 → ℕ) (data : PauliData n) : QubitBloch :=
  (exists_pauliProjection n data).choose

/-- The concrete Pauli estimator has a physical qubit density matrix. -/
theorem pauliENM_physical (n : Fin 3 → ℕ) (data : PauliData n) :
    (qubitMatrix (pauliENM n data)).PosSemidef ∧
      (qubitMatrix (pauliENM n data)).trace = 1 := by
  exact ⟨(qubitMatrix_psd_iff _).2 (exists_pauliProjection n data).choose_spec.1,
    FerrieMLE18.bloch_trace _ _ _⟩

private def pauliRadius (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The one-qubit Pauli version of (A18), under the actual product of
the Born laws of the three settings and at positive shot counts. -/
theorem pauliENM_hs_bound (n : Fin 3 → ℕ) (hn : ∀ j, n j ≠ 0)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial n => pauliLaw s hs t.1).real
      {data | δ < ‖pauliENM n data - s‖ / 2} ≤
      ∑ i : Fin 3, 2 * Real.exp (-(2 * n i * δ ^ 2) / 3) := by
  let V := Metric.closedBall (0 : QubitBloch) 1
  have hV : Convex ℝ V := convex_closedBall _ _
  have hmem : ∀ data, pauliENM n data ∈ V := fun data =>
    by simpa [pauliENM, V, Metric.mem_closedBall, dist_zero_right] using (exists_pauliProjection n data).choose_spec.1
  have hmin : ∀ data x, x ∈ V →
       ‖pauliFit n data - pauliENM n data‖ ^ 2 ≤ ‖pauliFit n data - x‖ ^ 2 := by
    intro data x hx
    exact (exists_pauliProjection n data).choose_spec.2 x
      (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hx)
  have hprob (j : Fin 3) (b : Bool) :
      (pauliLaw s hs j).real {b} = 1 / 2 + ∑ k, pauliDesign j b k * s k := by
    rw [pauliLaw_singleton, pauliBorn, Finset.sum_eq_single j]
    · simp [pauliDesign]
      ring
    · intro k _ hk
      simp [pauliDesign, Ne.symm hk]
    · simp
  have hb (i j : Fin 3) (b : Bool) :
      pauliInverse i j b ∈ Set.Icc (-pauliRadius i j) (pauliRadius i j) := by
    by_cases h : i = j <;> cases b <;> norm_num [pauliInverse, pauliRadius, h, pauliSign]
  have hcore := enm_product_hs_error_le (M := fun _ : Fin 3 => Bool) (by decide : 0 < 3)
    n hn (pauliLaw s hs) pauliDesign pauliInverse (fun _ _ => 1 / 2) s hprob pauli_inverse_left
    hV (by simpa [V, Metric.mem_closedBall, dist_zero_right] using hs)
    (pauliENM n) hmem hmin (fun i j => -pauliRadius i j) pauliRadius hb hδ
  refine hcore.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwidth : (∑ j : Fin 3, (pauliRadius i j - -pauliRadius i j) ^ 2 / n j) = 4 / n i := by
    rw [Finset.sum_eq_single i]
    · norm_num [pauliRadius]
    · intro j _ hj
      simp [pauliRadius, Ne.symm hj]
    · simp
  rw [hwidth]
  congr 2
  field_simp [Nat.cast_ne_zero.mpr (hn i)]
  ring

/-- The same bound for the normalized operator Hilbert–Schmidt distance
of the estimated and true qubit states. -/
theorem pauliENM_operator_hs_bound (n : Fin 3 → ℕ) (hn : ∀ j, n j ≠ 0)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial n => pauliLaw s hs t.1).real
      {data | let D := qubitMatrix (pauliENM n data) - qubitMatrix s
              δ < Real.sqrt ((Dᴴ * D).trace.re) / Real.sqrt 2} ≤
      ∑ i : Fin 3, 2 * Real.exp (-(2 * n i * δ ^ 2) / 3) := by
  simp_rw [qubit_hs_eq_bloch]
  exact pauliENM_hs_bound n hn s hs hδ

/-- The operator trace-distance error of the actual Pauli ENM estimator
obeys the same one-qubit bound, by the exact metric identity. -/
theorem pauliENM_trace_bound (n : Fin 3 → ℕ) (hn : ∀ j, n j ≠ 0)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial n => pauliLaw s hs t.1).real
      {data | δ < (qubitMatrix (pauliENM n data) - qubitMatrix s).traceNorm / 2} ≤
      ∑ i : Fin 3, 2 * Real.exp (-(2 * n i * δ ^ 2) / 3) := by
  simp_rw [qubit_trace_eq_bloch]
  exact pauliENM_hs_bound n hn s hs hδ

/-- With `n` trials per setting, the one-qubit, unit-efficiency case of
Eq. (22) gives a trace-distance failure bound at total count `3 * n`. -/
theorem pauliENM_balanced_trace (n : ℕ) (hn : n ≠ 0)
    (s : QubitBloch) (hs : ‖s‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun t : Trial (fun _ : Fin 3 => n) => pauliLaw s hs t.1).real
      {data | δ < (qubitMatrix (pauliENM (fun _ => n) data) - qubitMatrix s).traceNorm / 2} ≤
      6 * Real.exp (-(2 * (3 * n : ℕ) * δ ^ 2) / 9) := by
  refine (pauliENM_trace_bound (fun _ => n) (fun _ => hn) s hs hδ).trans_eq ?_
  have hexp : -(2 * (n : ℝ) * δ ^ 2) / 3 = -(2 * (3 * n : ℕ) * δ ^ 2) / 9 := by
    push_cast
    ring
  rw [hexp]
  simp [nsmul_eq_mul]
  ring

end QatlibQuantumMeasurement.Papers.Sugiyama13
