module

public import QatlibQuantumMeasurement.Papers.Pepstomo25.GridContraction

/-! # Site replacement and rank-one measurements, arXiv:2509.16852v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Pepstomo25

open scoped Matrix

variable {q p d : ℕ} {B : Bond q p → Type*} [∀ e, Fintype (B e)]

/-- Row-major numbering of sites for the one-site replacements in Eq. (49). -/
abbrev siteOrder : Site q p ≃ Fin ((q + 1) * (p + 1)) := finProdFinEquiv

/-- The term of the tensor difference with core `A - C` at site `k`, earlier cores from `A`,
and later cores from `C`. -/
def differenceCores (A C : OperatorCores B d) (k : Fin ((q + 1) * (p + 1))) :
    OperatorCores B d :=
  fun v i j s => if siteOrder v < k then A v i j s
    else if siteOrder v = k then A v i j s - C v i j s else C v i j s

private theorem prod_sub_eq_replace {S : Type*} [Fintype S] [LinearOrder S] (f g : S → ℂ) :
    (∏ i, f i) - (∏ i, g i) =
      ∑ i, ∏ j, if j < i then f j else if j = i then f j - g j else g j := by
  have h := Finset.prod_sub_ordered' Finset.univ f (fun i => f i - g i)
  simp only [sub_sub_cancel] at h
  rw [h, sub_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  let mix (j : S) := if j < i then f j else if j = i then f j - g j else g j
  let earlier := Finset.univ.filter (fun j : S => j < i)
  let later := Finset.univ.filter (fun j : S => i < j)
  have hpart : earlier ∪ later = Finset.univ.erase i := by
    ext j
    simp only [earlier, later, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · exact fun h => h.elim ne_of_lt ne_of_gt
    · exact lt_or_gt_of_ne
  have hdisjoint : Disjoint earlier later := by
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    exact lt_asymm (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  have hf : (∏ j ∈ earlier, mix j) = ∏ j ∈ earlier, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [mix, (Finset.mem_filter.mp hj).2]
  have hg : (∏ j ∈ later, mix j) = ∏ j ∈ later, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp [mix, hj'.not_gt, hj'.ne']
  change _ = ∏ j, mix j
  rw [← Finset.mul_prod_erase Finset.univ mix (Finset.mem_univ i), ← hpart,
    Finset.prod_union hdisjoint, hf, hg]
  simp only [earlier, later, mix, lt_irrefl, ↓reduceIte]
  ac_rfl

/-- The `qp`-term expansion in the proof of Eq. (49), for the actual rectangular contractions
with potentially different rank on each internal bond. -/
theorem contractOperator_sub_eq_sum (A C : OperatorCores B d) :
    contractOperator A - contractOperator C =
      ∑ k : Fin ((q + 1) * (p + 1)), contractOperator (differenceCores A C k) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply, contractOperator]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have reindex (f : Site q p → ℂ) : (∏ v, f v) = ∏ k, f (siteOrder.symm k) :=
    Fintype.prod_equiv siteOrder f _ (fun v => by simp)
  simp_rw [reindex]
  simpa only [differenceCores, Equiv.apply_symm_apply] using
    prod_sub_eq_replace
      (fun k => A (siteOrder.symm k) (i (siteOrder.symm k)) (j (siteOrder.symm k)) (fun e => s e.1))
      (fun k => C (siteOrder.symm k) (i (siteOrder.symm k)) (j (siteOrder.symm k)) (fun e => s e.1))

/-- The trace functional for a rank-one measurement of an operator on the grid. -/
noncomputable def population (φ : Configuration q p d → ℂ)
    (X : Matrix (Configuration q p d) (Configuration q p d) ℂ) : ℂ :=
  (Matrix.vecMulVec φ (star φ) * X).trace

/-- Eq. (19) for a pure PEPS: the projective population value is the squared overlap
between the outcome vector and the contracted PEPS amplitude. -/
theorem population_densityCores (φ : Configuration q p d → ℂ) (A : StateCores B d) :
    population φ (contractOperator (densityCores A)) =
      (Complex.normSq (star φ ⬝ᵥ contractState A) : ℂ) := by
  rw [contract_densityCores, population, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm φ (star (contractState A)), Matrix.star_dotProduct (contractState A) φ]
  exact Complex.mul_conj _

/-- Each rank-one measurement of the difference of two PEPOs is the sum of the corresponding
one-site-difference measurements, as used in Eq. (49). -/
theorem population_sub_eq_sum (φ : Configuration q p d → ℂ) (A C : OperatorCores B d) :
    population φ (contractOperator A) - population φ (contractOperator C) =
      ∑ k : Fin ((q + 1) * (p + 1)), population φ (contractOperator (differenceCores A C k)) := by
  simp only [population, ← Matrix.trace_sub, ← Matrix.mul_sub, contractOperator_sub_eq_sum,
    Matrix.mul_sum, Matrix.trace_sum]

end QatlibQuantumMeasurement.Papers.Pepstomo25
