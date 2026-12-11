module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PrefixTrace

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A qubit MPDO site has one bond matrix for each pair of physical indices. -/
abbrev SiteTensor (I : Type*) := Bool → Bool → Matrix (I × I) (I × I) ℂ

/-- Contract the unobserved sites, summing over the four SIC outcomes at each site. -/
noncomputable def summedSuffix : List (SiteTensor I) → Matrix (I × I) (I × I) ℂ
  | [] => 1
  | A :: sites => (∑ m : Fin 4, sicTensor m A) * summedSuffix sites

/-- The real mass of a prefix, with the remaining sites marginalized. -/
noncomputable def prefixMass (L : Matrix (I × I) (I × I) ℂ) (sites : List (SiteTensor I)) : ℝ :=
  (L * summedSuffix sites).trace.re

/-- The real trace weight of a complete word, contracting site tensors in order. -/
noncomputable def wordMass (L : Matrix (I × I) (I × I) ℂ) :
    (sites : List (SiteTensor I)) → (Fin sites.length → Fin 4) → ℝ
  | [], _ => L.trace.re
  | A :: sites, w => wordMass (L * sicTensor (w 0) A) sites (fun i => w i.succ)

/-- Extending a prefix by each of the four outcomes preserves its total mass. -/
theorem prefixMass_split (L : Matrix (I × I) (I × I) ℂ) (A : SiteTensor I)
    (sites : List (SiteTensor I)) :
    prefixMass L (A :: sites) = ∑ m : Fin 4, prefixMass (L * sicTensor m A) sites := by
  simp only [prefixMass, summedSuffix, ← Matrix.mul_assoc L]
  rw [trace_mul_sum_sicTensor]
  change Complex.reAddGroupHom (∑ m : Fin 4, (L * sicTensor m A * summedSuffix sites).trace) = _
  exact map_sum Complex.reAddGroupHom _ _

/-- A marginalized prefix trace is the sum of all its complete descendant weights. -/
theorem sum_wordMass (L : Matrix (I × I) (I × I) ℂ) (sites : List (SiteTensor I)) :
    (∑ w : Fin sites.length → Fin 4, wordMass L sites w) = prefixMass L sites := by
  induction sites generalizing L with
  | nil =>
      have : Unique (Fin 0 → Fin 4) := Pi.uniqueOfIsEmpty _
      simp [wordMass, prefixMass, summedSuffix]
  | cons A sites ih =>
      let e : (Fin 4 × (Fin sites.length → Fin 4)) ≃ (Fin (sites.length + 1) → Fin 4) :=
        Fin.consEquiv (fun _ => Fin 4)
      let f := fun p : Fin 4 × (Fin sites.length → Fin 4) =>
        wordMass (L * sicTensor p.1 A) sites p.2
      let g := fun w : Fin (sites.length + 1) → Fin 4 => wordMass L (A :: sites) w
      have h := Fintype.sum_equiv e f g (by
        intro p
        rcases p with ⟨m, w⟩
        simp [f, g, e, Fin.consEquiv, wordMass])
      change (∑ w, g w) = prefixMass L (A :: sites)
      rw [← h, Fintype.sum_prod_type]
      change (∑ m : Fin 4, ∑ w : Fin sites.length → Fin 4,
        wordMass (L * sicTensor m A) sites w) = prefixMass L (A :: sites)
      simp_rw [ih]
      exact (prefixMass_split L A sites).symm

/-- At a nonzero-mass prefix, the four conditional factors sum to one. -/
theorem sum_conditionalMass (L : Matrix (I × I) (I × I) ℂ) (A : SiteTensor I)
    (sites : List (SiteTensor I)) (h : prefixMass L (A :: sites) ≠ 0) :
    (∑ m : Fin 4, prefixMass (L * sicTensor m A) sites / prefixMass L (A :: sites)) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← prefixMass_split, ← div_eq_mul_inv, div_self h]

/-- With nonnegative joint weights and positive prefix mass, the next-outcome
ratios are nonnegative and sum to one. -/
theorem conditionalMass_distribution (L : Matrix (I × I) (I × I) ℂ) (A : SiteTensor I)
    (sites : List (SiteTensor I)) (hp : 0 < prefixMass L (A :: sites))
    (hw : ∀ w : Fin (sites.length + 1) → Fin 4, 0 ≤ wordMass L (A :: sites) w) :
    (∀ m : Fin 4, 0 ≤ prefixMass (L * sicTensor m A) sites / prefixMass L (A :: sites)) ∧
      (∑ m : Fin 4, prefixMass (L * sicTensor m A) sites / prefixMass L (A :: sites)) = 1 := by
  refine ⟨?_, sum_conditionalMass L A sites hp.ne'⟩
  intro m
  apply div_nonneg _ hp.le
  rw [← sum_wordMass]
  exact Finset.sum_nonneg fun w _ => hw (Fin.cons m w)

/-- Multiply the successive descendant-to-parent ratios of the sampling procedure. -/
noncomputable def chainMass (L : Matrix (I × I) (I × I) ℂ) :
    (sites : List (SiteTensor I)) → (Fin sites.length → Fin 4) → ℝ
  | [], _ => 1
  | A :: sites, w =>
      let next := L * sicTensor (w 0) A
      (prefixMass next sites / prefixMass L (A :: sites)) * chainMass next sites (fun i => w i.succ)

/-- For nonnegative joint weights, the product of successive ratios times the initial
mass is the complete word weight. A zero-mass prefix has only zero-mass descendants. -/
theorem chainMass_mul_prefixMass (L : Matrix (I × I) (I × I) ℂ) (sites : List (SiteTensor I))
    (w : Fin sites.length → Fin 4) (hw : ∀ z : Fin sites.length → Fin 4, 0 ≤ wordMass L sites z) :
    chainMass L sites w * prefixMass L sites = wordMass L sites w := by
  induction sites generalizing L with
  | nil => simp [chainMass, prefixMass, summedSuffix, wordMass]
  | cons A sites ih =>
      by_cases hp : prefixMass L (A :: sites) = 0
      · have hle : wordMass L (A :: sites) w ≤ prefixMass L (A :: sites) := by
          rw [← sum_wordMass]
          exact Finset.single_le_sum (f := wordMass L (A :: sites)) (fun z _ => hw z)
            (Finset.mem_univ w)
        have hz : wordMass L (A :: sites) w = 0 := le_antisymm (hp ▸ hle) (hw w)
        simp [hp, hz]
      · let next := L * sicTensor (w 0) A
        let tail := fun i : Fin sites.length => w i.succ
        have hnext (z : Fin sites.length → Fin 4) : 0 ≤ wordMass next sites z :=
          hw (Fin.cons (w 0) z)
        change (prefixMass next sites / prefixMass L (A :: sites)) * chainMass next sites tail *
          prefixMass L (A :: sites) = wordMass next sites tail
        rw [← ih next tail hnext]
        field_simp [hp]

/-- The sampling product recovers the normalized joint weight for every word, including
words with a zero-mass proper prefix. -/
theorem chainMass_eq_joint (L : Matrix (I × I) (I × I) ℂ) (sites : List (SiteTensor I))
    (w : Fin sites.length → Fin 4) (hp : prefixMass L sites ≠ 0)
    (hw : ∀ z : Fin sites.length → Fin 4, 0 ≤ wordMass L sites z) :
    chainMass L sites w = wordMass L sites w / prefixMass L sites :=
  (eq_div_iff hp).mpr (chainMass_mul_prefixMass L sites w hw)

/-- If the initial mass is nonzero, the normalized joint weights sum to one. -/
theorem sum_normalized_wordMass (L : Matrix (I × I) (I × I) ℂ) (sites : List (SiteTensor I))
    (hp : prefixMass L sites ≠ 0) :
    (∑ w : Fin sites.length → Fin 4, wordMass L sites w / prefixMass L sites) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_wordMass, ← div_eq_mul_inv, div_self hp]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
