module

public import QatlibQuantumMeasurement.Papers.Sugiyama13.HilbertSchmidtTail

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Sugiyama13

open MeasureTheory ProbabilityTheory

variable {J : Type*} {M : J → Type*} [Fintype J] [∀ j, Fintype (M j)]
  [∀ j, DecidableEq (M j)]

/-- The linear least-squares estimator (9) for a supplied inverse-design
row family and affine offset, using the empirical frequencies. -/
noncomputable def frequencyFit {d : ℕ} (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (B : Fin d → (j : J) → M j → ℝ) (offset : (j : J) → M j → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ∑ j, ∑ a, B i j a * (outcomeFrequency n y j a - offset j a))

/-- An affine probability model and a left inverse of its design turn the
actual linear least-squares error into the centered frequencies (A8). -/
theorem frequencyFit_sub_truth {d : ℕ} (n : J → ℕ) (y : (t : Trial n) → M t.1)
    (A : (j : J) → M j → Fin d → ℝ) (B : Fin d → (j : J) → M j → ℝ)
    (offset p : (j : J) → M j → ℝ) (truth : EuclideanSpace ℝ (Fin d))
    (hprob : ∀ j a, p j a = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    (i : Fin d) :
    (frequencyFit n y B offset - truth) i = centeredFrequencyScore n y p (B i) := by
  have hmean : (∑ j, ∑ a, B i j a * (p j a - offset j a)) = truth i := by
    let g (j : J) (a : M j) (k : Fin d) := B i j a * (A j a k * truth k)
    calc
      _ = ∑ j, ∑ a, ∑ k, g j a k := by simp_rw [hprob, add_sub_cancel_left, Finset.mul_sum, g]
      _ = ∑ j, ∑ k, ∑ a, g j a k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ a, g j a k := Finset.sum_comm
      _ = ∑ k, (∑ j, ∑ a, B i j a * A j a k) * truth k := by
        simp only [g, Finset.sum_mul, mul_assoc]
      _ = _ := by simp [hleft, ite_mul]
  change (∑ j, ∑ a, B i j a * (outcomeFrequency n y j a - offset j a)) - truth i = _
  rw [← hmean]
  unfold centeredFrequencyScore
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

variable [∀ j, MeasurableSpace (M j)] [∀ j, MeasurableSingletonClass (M j)]

/-- Independent categorical sampling is realized by the product of the
setting laws over the actual trial indices. This yields (A18) for the
least-squares estimator (9) projected onto the convex feasible set. -/
theorem enm_product_hs_error_le {d : ℕ} (hd : 0 < d)
    (n : J → ℕ) (hn : ∀ j, n j ≠ 0) (ν : (j : J) → Measure (M j))
    [∀ j, IsProbabilityMeasure (ν j)]
    (A : (j : J) → M j → Fin d → ℝ) (B : Fin d → (j : J) → M j → ℝ)
    (offset : (j : J) → M j → ℝ)
    (truth : EuclideanSpace ℝ (Fin d))
    (hprob : ∀ j a, (ν j).real {a} = offset j a + ∑ k, A j a k * truth k)
    (hleft : ∀ i k, (∑ j, ∑ a, B i j a * A j a k) = if i = k then 1 else 0)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : Convex ℝ V) (ht : truth ∈ V)
    (enm : ((t : Trial n) → M t.1) → EuclideanSpace ℝ (Fin d))
    (hmem : ∀ y, enm y ∈ V)
    (hmin : ∀ y x, x ∈ V →
      ‖frequencyFit n y B offset - enm y‖ ^ 2 ≤ ‖frequencyFit n y B offset - x‖ ^ 2)
    (lo hi : Fin d → J → ℝ) (hb : ∀ i j a, B i j a ∈ Set.Icc (lo i j) (hi i j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi (fun t : Trial n => ν t.1)).real {y | δ < ‖enm y - truth‖ / 2} ≤
      ∑ i, 2 * Real.exp (-(8 * δ ^ 2) / (d * ∑ j, (hi i j - lo i j) ^ 2 / n j)) := by
  let ν' (t : Trial n) := ν t.1
  let : ∀ t, IsProbabilityMeasure (ν' t) := fun t => inferInstanceAs (IsProbabilityMeasure (ν t.1))
  let y (t : Trial n) (x : (t : Trial n) → M t.1) := x t
  have hind : iIndepFun y (Measure.pi ν') :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hmargin (t : Trial n) (a : M t.1) :
      (Measure.pi ν').real {x | y t x = a} = (ν t.1).real {a} :=
    (measurePreserving_eval ν' t).measureReal_preimage (measurableSet_singleton a).nullMeasurableSet
  exact enm_count_hs_error_le (Measure.pi ν') hd hV ht (fun x => frequencyFit n x B offset) enm
    hmem hmin n hn y (fun t => measurable_pi_apply t) hind (fun j a => (ν j).real {a}) B
    hmargin lo hi hb
    (fun x i => frequencyFit_sub_truth n x A B offset _ truth hprob hleft i) hδ

end QatlibQuantumMeasurement.Papers.Sugiyama13
