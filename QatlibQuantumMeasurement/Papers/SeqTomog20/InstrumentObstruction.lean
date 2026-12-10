module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialNecessity

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

variable {O : Type*} [Fintype O] {d : ℕ}

private theorem recordEffect_zero (I : Instrument O d d) (word : Fin 0 → O) :
    recordEffect I 0 word = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [trace_recordEffect, one_mul]
  rfl

private theorem traceDual_sandwich (Φ : Operator d →ₗ[ℂ] Operator d) (K B : Operator d)
    (hΦ : ∀ A, Φ A = K * A * K) : traceDual Φ B = K * B * K := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [trace_dual_mul, hΦ]
  calc
    (B * (K * A * K)).trace = (((B * K) * A) * K).trace := by simp only [mul_assoc]
    _ = (K * ((B * K) * A)).trace := Matrix.trace_mul_comm _ _
    _ = (K * B * K * A).trace := by simp only [mul_assoc]

private theorem commute_record_of_commute_branch (I : Instrument O d d)
    (K : O → Operator d) (hK : ∀ j A, I.branch j A = K j * A * K j)
    (D : Operator d) (h : ∀ j, Commute (K j) D) (n : ℕ) (word : Fin n → O) :
    Commute (recordEffect I n word) D := by
  induction n with
  | zero => rw [recordEffect_zero]; exact Commute.one_left D
  | succ n ih =>
    rw [recordEffect_succ, traceDual_sandwich _ _ _ (hK (word 0))]
    exact ((h (word 0)).mul_left (ih (Fin.tail word))).mul_left (h (word 0))

private theorem commute_of_record_span (I : Instrument O d d) (n : ℕ) (D : Operator d)
    (hspan : Submodule.span ℂ (Set.range (recordEffect I n)) = ⊤)
    (h : ∀ word, Commute (recordEffect I n word) D) (A : Operator d) : Commute A D := by
  have ha : A ∈ Submodule.span ℂ (Set.range (recordEffect I n)) := by rw [hspan]; trivial
  induction ha using Submodule.span_induction with
  | mem B hb =>
    obtain ⟨word, rfl⟩ := hb
    exact h word
  | zero => exact Commute.zero_left D
  | add B C _ _ hb hc => exact hb.add_left hc
  | smul c B _ hb =>
    show (c • B) * D = D * (c • B)
    rw [Matrix.smul_mul, Matrix.mul_smul, hb.eq]

private theorem matrices_not_commutative (hd : 1 < d) :
    ¬ ∀ A B : Operator d, Commute A B := by
  intro h
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  have he := (h (Matrix.single i i 1) (Matrix.single i j 1)).eq
  have hz : (Matrix.single i j (1 : ℂ) : Operator d) * Matrix.single i i 1 = 0 := by
    simp [hij.symm]
  rw [Matrix.single_mul_single_same, mul_one, hz] at he
  have hs := congrArg (fun M : Operator d => M i j) he
  simp at hs

/-- Proposition 2 of Zhuravlev and Filippov. The records of a two-outcome
Lüders instrument fail to determine every density operator in dimension greater
than one, regardless of the number of repetitions. The branches are compression
by the positive square roots of complementary effects. -/
theorem luders_not_informationally_complete (I : Instrument (Fin 2) d d) (n : ℕ)
    (hd : 1 < d) (E : Operator d) (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) :
    ¬ (∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → Fin 2,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) := by
  intro hinj
  have hspan := spanning_of_injective_record_probs I n hinj
  let K : Fin 2 → Operator d := fun j => if j = 0 then CFC.sqrt E else CFC.sqrt (1 - E)
  have hK (j : Fin 2) (A : Operator d) : I.branch j A = K j * A * K j := by
    fin_cases j
    · simpa [K] using h0 A
    · simpa [K] using h1 A
  have hc : Commute E (1 - E) := (Commute.one_right E).sub_right (Commute.refl E)
  have hroot : Commute (CFC.sqrt E) (CFC.sqrt (1 - E)) := by
    rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc,
      cfc_nnreal_eq_real _ E (Matrix.nonneg_iff_posSemidef.mpr hE),
      cfc_nnreal_eq_real _ (1 - E) (Matrix.nonneg_iff_posSemidef.mpr hEc)]
    exact ((hc.cfc_real _).symm.cfc_real _).symm
  have hkk (i j : Fin 2) : Commute (K i) (K j) := by
    fin_cases i <;> fin_cases j
    · apply Commute.refl
    · simpa [K] using hroot
    · simpa [K] using hroot.symm
    · apply Commute.refl
  have hkr (word : Fin n → Fin 2) (j : Fin 2) : Commute (K j) (recordEffect I n word) :=
    (commute_record_of_commute_branch I K hK (K j) (fun i => hkk i j) n word).symm
  apply matrices_not_commutative hd
  intro A B
  apply commute_of_record_span I n B hspan
  intro word
  apply Commute.symm
  apply commute_of_record_span I n (recordEffect I n word) hspan
  intro other
  exact commute_record_of_commute_branch I K hK _ (hkr word) n other

private theorem branchEffect_eq (I : Instrument O d d) (j : O) :
    traceDual (I.branch j) 1 = recordEffect I 1 (fun _ => j) := by
  rw [recordEffect_succ, recordEffect_zero]

private theorem recordEffect_le_one (I : Instrument O d d) (n : ℕ) (word : Fin n → O) :
    recordEffect I n word ≤ 1 := by
  simpa only [sum_recordEffect] using
    (Finset.single_le_sum (f := recordEffect I n)
      (fun w _ => Matrix.nonneg_iff_posSemidef.mpr (recordEffect_posSemidef I n w))
      (Finset.mem_univ word))

private theorem traceDual_branch_mono (I : Instrument O d d) (j : O) :
    Monotone (traceDual (I.branch j)) := by
  intro A B hab
  simp only [traceDual_eq_dual]
  have hpositive : MatrixMap.IsPositive (I.branch j : MatrixMap (Fin d) (Fin d) ℂ) :=
    fun _ hA => (I.cp j).positive hA
  apply sub_nonneg.mp
  rw [← map_sub]
  exact Matrix.nonneg_iff_posSemidef.mpr (hpositive.dual <|
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hab))

private theorem sum_branchEffect (I : Instrument O d d) :
    (∑ j, traceDual (I.branch j) 1) = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  simp only [Finset.sum_mul, Matrix.trace_sum, trace_dual_mul, one_mul]
  rw [← Matrix.trace_sum, I.total]

private theorem commute_sharp_record (I : Instrument O d d)
    (hproj : ∀ j, IsStarProjection (traceDual (I.branch j) 1))
    (k : O) (n : ℕ) (word : Fin n → O) :
    Commute (recordEffect I n word) (traceDual (I.branch k) 1) := by
  classical
  cases n with
  | zero => rw [recordEffect_zero]; exact Commute.one_left _
  | succ n =>
    let P := fun j => traceDual (I.branch j) 1
    let j := word 0
    let A := recordEffect I (n + 1) word
    have ha0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr (recordEffect_posSemidef I (n + 1) word)
    have hap : A ≤ P j := by
      change recordEffect I (n + 1) word ≤ _
      rw [recordEffect_succ]
      exact traceDual_branch_mono I j (recordEffect_le_one I n (Fin.tail word))
    change Commute A (P k)
    by_cases h : k = j
    · subst k
      rcases (hproj j).mul_right_and_mul_left_of_nonneg_of_le ha0 hap with ⟨hr, hl⟩
      exact hr.trans hl.symm
    · have hne : j ≠ k := Ne.symm h
      have hnonneg (o : O) : 0 ≤ P o := by
        change 0 ≤ traceDual (I.branch o) 1
        rw [branchEffect_eq]
        exact Matrix.nonneg_iff_posSemidef.mpr (recordEffect_posSemidef I 1 (fun _ => o))
      have hp : P j + P k ≤ 1 := calc
        P j + P k = ∑ o ∈ ({j, k} : Finset O), P o := by simp [hne]
        _ ≤ ∑ o, P o := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun o _ _ => hnonneg o)
        _ = 1 := sum_branchEffect I
      have hp' : P j ≤ 1 - P k := le_sub_iff_add_le.mpr hp
      rcases (hproj k).one_sub.mul_right_and_mul_left_of_nonneg_of_le ha0 (hap.trans hp') with
        ⟨hr, hl⟩
      have hzR : A * P k = 0 := by
        simpa only [mul_sub, mul_one, sub_eq_self] using hr
      have hzL : P k * A = 0 := by
        simpa only [sub_mul, one_mul, sub_eq_self] using hl
      exact hzR.trans hzL.symm

private theorem central_projection_zero_or_one (hd : 1 < d) (P : Operator d)
    (hp : IsStarProjection P) (hc : ∀ A : Operator d, Commute A P) :
    P = 0 ∨ P = 1 := by
  have h : P ∈ Set.center (Operator d) := Semigroup.mem_center_iff.mpr fun A => (hc A).eq
  rw [Matrix.center_eq_scalar_image] at h
  obtain ⟨c, _, hcP⟩ := h
  have hid : P * P = P := hp.isIdempotentElem
  rw [← hcP, ← map_mul] at hid
  let i : Fin d := ⟨0, by omega⟩
  have hid' : c * c = c := by
    simpa [Matrix.scalar_apply] using congrArg (fun M : Operator d => M i i) hid
  have hc' : c * (c - 1) = 0 := by rw [mul_sub, hid', mul_one, sub_self]
  rcases mul_eq_zero.mp hc' with hz | ho
  · left
    rw [← hcP, hz, map_zero]
  · right
    rw [← hcP, sub_eq_zero.mp ho, map_one]

private theorem recordEffect_zero_or_one (I : Instrument O d d)
    (h : ∀ j, traceDual (I.branch j) 1 = 0 ∨ traceDual (I.branch j) 1 = 1)
    (n : ℕ) (word : Fin n → O) : recordEffect I n word = 0 ∨ recordEffect I n word = 1 := by
  induction n with
  | zero => exact Or.inr (recordEffect_zero I word)
  | succ n ih =>
    rw [recordEffect_succ]
    rcases ih (Fin.tail word) with hz | ho
    · left
      rw [hz, traceDual_eq_dual, map_zero]
    · rw [ho]
      exact h (word 0)

/-- Proposition 1 of Zhuravlev and Filippov. For any instrument whose single-use
effects are orthogonal projections, its repeated records fail to identify every
density operator in dimension greater than one. The branch action after the
projective measurement may be any completely positive operation allowed by the
instrument. -/
theorem sharp_not_informationally_complete (I : Instrument O d d) (n : ℕ) (hd : 1 < d)
    (hproj : ∀ j, IsStarProjection (traceDual (I.branch j) 1)) :
    ¬ (∀ A B : Operator d, IsDensityOperator A → IsDensityOperator B →
      (∀ word : Fin n → O,
        (repeatBranch I n word A).trace.re = (repeatBranch I n word B).trace.re) → A = B) := by
  intro hinj
  have hspan := spanning_of_injective_record_probs I n hinj
  have hscalar j := central_projection_zero_or_one hd _ (hproj j)
    (commute_of_record_span I n _ hspan (commute_sharp_record I hproj j n))
  apply matrices_not_commutative hd
  intro A B
  apply commute_of_record_span I n B hspan
  intro word
  rcases recordEffect_zero_or_one I hscalar n word with h | h
  · rw [h]
    exact Commute.zero_left _
  · rw [h]
    exact Commute.one_left _

end QatlibQuantumMeasurement.Papers.SeqTomog20
