module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The finite neighborhood argument for the amplification in Lemma 23. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

/-- A maximal closed neighborhood of radius 2ε meets the strict majority
of samples within ε of the target. Its center is therefore within 3ε. -/
theorem dist_le_three_of_majority {X : Type*} [PseudoMetricSpace X] {c : ℕ}
    (xs : Fin (2*c) → X) (truth : X) (ε : ℝ) (center : Fin (2*c))
    (hCenter : ∀ j, ((Finset.univ : Finset (Fin (2*c))).filter
      (fun i => dist (xs i) (xs j) ≤ 2*ε)).card ≤
      (Finset.univ.filter (fun i => dist (xs i) (xs center) ≤ 2*ε)).card)
    (hMajority : c < ((Finset.univ : Finset (Fin (2*c))).filter
      (fun i => dist (xs i) truth ≤ ε)).card) :
    dist (xs center) truth ≤ 3*ε := by
  classical
  let good := Finset.univ.filter fun i => dist (xs i) truth ≤ ε
  let hood := fun j => Finset.univ.filter fun i => dist (xs i) (xs j) ≤ 2*ε
  obtain ⟨anchor, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le c) hMajority)
  change anchor ∈ good at ha
  have hInside {i : Fin (2*c)} (hi : i ∈ good) : dist (xs i) truth ≤ ε :=
    (Finset.mem_filter.mp hi).2
  have hsub : good ⊆ hood anchor := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have ht := dist_triangle (xs i) truth (xs anchor)
    rw [dist_comm truth] at ht
    linarith only [ht, hInside hi, hInside ha]
  have hcards : good.card ≤ (hood center).card :=
    (Finset.card_le_card hsub).trans (hCenter anchor)
  have hmeet : ¬ Disjoint good (hood center) := by
    intro hd
    have htotal := Finset.card_le_univ (good ∪ hood center)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at htotal
    change c < good.card at hMajority
    omega
  obtain ⟨i, hi, hc⟩ := Finset.not_disjoint_iff.mp hmeet
  have ht := dist_triangle (xs center) (xs i) truth
  have hClose : dist (xs i) (xs center) ≤ 2*ε := (Finset.mem_filter.mp hc).2
  rw [dist_comm (xs center) (xs i)] at ht
  linarith only [ht, hInside hi, hClose]


set_option maxHeartbeats 1000000 in
/-- Under a finite product law, the probability of a specified set of
trials all failing is the one-trial failure probability to its size. -/
theorem product_mass_all_bad {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p : Ω → ℝ) (hMass : ∑ o, p o = 1)
    (bad : Ω → Prop) [DecidablePred bad] (s : Finset J) :
    (∑ x : J → Ω, if s.filter (fun j => bad (x j)) = s then ∏ j, p (x j) else 0) =
      (∑ o, if bad o then p o else 0)^s.card := by
  calc
    _ = ∑ x : J → Ω, ∏ j, if j ∈ s then (if bad (x j) then p (x j) else 0) else p (x j) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ j ∈ s, bad (x j)
      · rw [ite_eq_left (Finset.filter_eq_self.mpr h)]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j ∈ s
        · rw [ite_eq_left hj, ite_eq_left (h j hj)]
        · rw [ite_eq_right hj]
      · push Not at h
        obtain ⟨j, hj, hj'⟩ := h
        rw [ite_eq_right (fun h => hj' ((Finset.filter_eq_self.mp h) j hj))]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hj, hj']
    _ = ∏ j : J, ∑ o : Ω, if j ∈ s then (if bad o then p o else 0) else p o :=
      (Fintype.prod_sum (fun (j : J) (o : Ω) =>
        if j ∈ s then (if bad o then p o else 0) else p o)).symm
    _ = ∏ j : J, if j ∈ s then (∑ o : Ω, if bad o then p o else 0) else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ s <;> simp [hj, hMass]
    _ = _ := by rw [Fintype.prod_ite_mem, Finset.prod_const]

/-- For independent runs of a finite estimator, the probability that at least c
of the 2c runs fail is bounded by (4ξ)^c when a single run fails with probability
at most ξ. This is the finite union bound in Eqs. (B10)–(B12). -/
theorem product_mass_half_bad_le {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (hMass : ∑ o, p o = 1)
    (bad : Ω → Prop) [DecidablePred bad] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hBad : (∑ o, if bad o then p o else 0) ≤ ξ) (c : ℕ) :
    (∑ x : Fin (2*c) → Ω, if c ≤ (Finset.univ.filter (fun j => bad (x j))).card
      then ∏ j, p (x j) else 0) ≤ (4*ξ)^c := by
  let sets := (Finset.univ : Finset (Fin (2*c))).powersetCard c
  calc
    _ ≤ ∑ x : Fin (2*c) → Ω, ∑ s ∈ sets,
        if s.filter (fun j => bad (x j)) = s then ∏ j, p (x j) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
        have hmem : s ∈ sets :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
        have hbad : ∀ j ∈ s, bad (x j) := fun j hj => (Finset.mem_filter.mp (hs hj)).2
        have hterm := Finset.single_le_sum
          (f := fun t => if t.filter (fun j => bad (x j)) = t then ∏ j, p (x j) else 0)
          (fun t _ => by split_ifs; exacts [Finset.prod_nonneg fun j _ => hp (x j), le_rfl]) hmem
        simpa only [ite_eq_left (Finset.filter_eq_self.mpr hbad)] using hterm
      · apply Finset.sum_nonneg
        intro s _
        split_ifs; exacts [Finset.prod_nonneg fun j _ => hp (x j), le_rfl]
    _ = ∑ s ∈ sets, ∑ x : Fin (2*c) → Ω,
        if s.filter (fun j => bad (x j)) = s then ∏ j, p (x j) else 0 := Finset.sum_comm
    _ ≤ ∑ _s ∈ sets, ξ^c := by
      apply Finset.sum_le_sum
      intro s hs
      rw [product_mass_all_bad p hMass bad s, (Finset.mem_powersetCard.mp hs).2]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => by split_ifs; exacts [hp o, le_rfl]) hBad _
    _ = ((2*c).choose c : ℝ) * ξ^c := by
      simp [sets, Finset.card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hξ c)
      exact_mod_cast ((Nat.choose_le_two_pow (2*c) c).trans_eq (by rw [pow_mul]; rfl))


/-- Repeating a finite estimator independently 2c times and choosing a center
of maximal neighborhood size increases the radius by at most a factor of
three and gives failure probability at most (4ξ)^c, as in Lemma 23. -/
theorem finite_product_amplification {Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (hMass : ∑ o, p o = 1)
    (est : Ω → X) (truth : X) (ε : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hBad : (∑ o, if ε < dist (est o) truth then p o else 0) ≤ ξ)
    {c : ℕ} (center : (Fin (2*c) → Ω) → Fin (2*c))
    (hCenter : ∀ (x : Fin (2*c) → Ω) (j : Fin (2*c)), ((Finset.univ : Finset (Fin (2*c))).filter
      (fun i => dist (est (x i)) (est (x j)) ≤ 2*ε)).card ≤
      (Finset.univ.filter (fun i => dist (est (x i)) (est (x (center x))) ≤ 2*ε)).card) :
    (∑ x : Fin (2*c) → Ω, if 3*ε < dist (est (x (center x))) truth
      then ∏ i, p (x i) else 0) ≤ (4*ξ)^c := by
  let bad := fun o => ε < dist (est o) truth
  refine le_trans ?_ (product_mass_half_bad_le p hp hMass bad hξ hBad c)
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hOut hCount hCount
  · exact le_rfl
  · exfalso
    let good := (Finset.univ : Finset (Fin (2*c))).filter fun i => dist (est (x i)) truth ≤ ε
    have hSum : good.card + (Finset.univ.filter (fun i => bad (x i))).card = 2*c := by
      simpa [good, bad, not_le] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2*c)))) (p := fun i => dist (est (x i)) truth ≤ ε)
    have hGood : c < good.card := by omega
    exact (not_lt_of_ge (dist_le_three_of_majority
      (est ∘ x) truth ε (center x) (hCenter x) hGood)) hOut
  · exact Finset.prod_nonneg fun i _ => hp (x i)
  · exact le_rfl


/-- For a positive number of repetition pairs, a maximal-neighborhood
estimator exists and achieves the finite failure bound of Lemma 23. -/
theorem exists_finite_product_amplification {Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (hMass : ∑ o, p o = 1)
    (est : Ω → X) (truth : X) (ε : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hBad : (∑ o, if ε < dist (est o) truth then p o else 0) ≤ ξ)
    (c : ℕ) (hc : 0 < c) :
    ∃ aggregate : (Fin (2*c) → Ω) → X,
      (∑ x : Fin (2*c) → Ω, if 3*ε < dist (aggregate x) truth
        then ∏ i, p (x i) else 0) ≤ (4*ξ)^c := by
  classical
  let count (x : Fin (2*c) → Ω) (j : Fin (2*c)) :=
    (Finset.univ.filter (fun i => dist (est (x i)) (est (x j)) ≤ 2*ε)).card
  have hMax (x : Fin (2*c) → Ω) : ∃ j, ∀ i, count x i ≤ count x j := by
    have hNonempty : (Finset.univ : Finset (Fin (2*c))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ (count x) hNonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩
  let center := fun x => (hMax x).choose
  exact ⟨fun x => est (x (center x)),
    finite_product_amplification p hp hMass est truth ε hξ hBad center
      (fun x i => (hMax x).choose_spec i)⟩

end QatlibQuantumMeasurement.Papers.StreamTomog24
