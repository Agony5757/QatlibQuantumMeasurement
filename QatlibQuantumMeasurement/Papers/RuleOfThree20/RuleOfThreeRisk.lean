module

public import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalRisk
public import QatlibQuantumMeasurement.Papers.RuleOfThree20.LudersLikelihood

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.RuleOfThree20

open QatlibQuantumMeasurement.Papers.NussCher09
  (CopyIndex copyWeight productOverlap classicalTestRisk classical_risk_isLeast)

/-- Binary outcome law with `p` on outcome zero and `1-p` on outcome one. -/
def binaryMass (p : ℝ) (j : Fin 2) : ℝ := if j = 0 then p else 1 - p

/-- Optimal equal-prior success for the two complementary binary sequence laws. -/
noncomputable def binarySuccess (p : ℝ) (n : ℕ) : ℝ :=
  1 - productOverlap (binaryMass p) (binaryMass (1 - p)) n / 2

/-- The computed success values for one, two, and three outcomes in the
complementary-law model. These are the low-depth instances in Section IV. -/
theorem binary_success_one_two_three (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    binarySuccess p 1 = p ∧ binarySuccess p 2 = p ∧
      binarySuccess p 3 = 3 * p ^ 2 - 2 * p ^ 3 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hp0 : 0 ≤ p := by linarith
  have hqp : 1-p ≤ p := by linarith
  have hquad : (1-p)*(1-p) ≤ p*p := mul_le_mul hqp hqp hq hp0
  have hcubic := mul_le_mul hqp hquad (mul_nonneg hq hq) hp0
  have hc := mul_le_mul_of_nonneg_left hqp (mul_nonneg hp0 hq)
  have hmixed : p - p^2*2 + p^3 ≤ p^2 - p^3 := by nlinarith [hc]
  constructor
  · unfold binarySuccess productOverlap
    simp [CopyIndex, Fintype.sum_prod_type, Fin.sum_univ_two, copyWeight, binaryMass,
      min_eq_right hqp, min_eq_left hqp]
  constructor
  · unfold binarySuccess productOverlap
    simp [CopyIndex, Fintype.sum_prod_type, Fin.sum_univ_two, copyWeight, binaryMass,
      min_eq_right hquad, min_eq_left hquad, mul_comm p (1-p)]
    ring
  · unfold binarySuccess productOverlap
    simp [CopyIndex, Fintype.sum_prod_type, Fin.sum_univ_two, copyWeight, binaryMass,
      min_eq_right hcubic, min_eq_left hcubic]
    ring_nf
    simp only [min_eq_right hmixed, min_eq_left hmixed]
    ring

/-- The third observation strictly improves over the first two except at the
uninformative and perfect endpoints. -/
theorem third_success_strict (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    binarySuccess p 2 < binarySuccess p 3 := by
  rcases binary_success_one_two_three p hp.le hp1.le with ⟨_, h2, h3⟩
  rw [h2, h3]
  have hh := mul_pos (mul_pos (by linarith : 0 < p) (sub_pos.mpr hp1))
    (by linarith : 0 < 2*p-1)
  nlinarith

section Instrument

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.SeqTomog20 (repeatBranch)

variable {d : ℕ}

private noncomputable def recordEquiv : (n : ℕ) →
    (Fin n → Fin 2) ≃ CopyIndex.{0,0} (Fin 2) n
  | 0 => by
      letI : Unique (Fin 0 → Fin 2) := Pi.uniqueOfIsEmpty _
      exact Equiv.ofUnique _ _
  | n + 1 => (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).symm.trans
      ((Equiv.refl (Fin 2)).prodCongr (recordEquiv n))

private theorem copy_eq_prod (a : Fin 2 → ℝ) (n : ℕ) (word : Fin n → Fin 2) :
    copyWeight a n (recordEquiv n word) = ∏ i, a (word i) := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih =>
    change a (word 0) * copyWeight a n (recordEquiv n (Fin.tail word)) = _
    rw [ih, Fin.prod_univ_succ]
    rfl

/-- Equal-prior error for a randomized decision applied to the actual
Lüders record of the same input system. -/
noncomputable def recordRisk (I : Instrument (Fin 2) d d) (X Y : Operator d) (n : ℕ)
    (t : (Fin n → Fin 2) → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ word, ((repeatBranch I n word X).trace.re * t word +
    (repeatBranch I n word Y).trace.re * (1 - t word))

private theorem record_risk_transport
    (I : Instrument (Fin 2) d d) (X Y : Operator d) (n : ℕ) (p q : Fin 2 → ℝ)
    (hx : ∀ word : Fin n → Fin 2, (repeatBranch I n word X).trace.re = ∏ i, p (word i))
    (hy : ∀ word : Fin n → Fin 2, (repeatBranch I n word Y).trace.re = ∏ i, q (word i))
    (t : (Fin n → Fin 2) → ℝ) :
    recordRisk I X Y n t = classicalTestRisk p q n (t ∘ (recordEquiv n).symm) := by
  unfold recordRisk classicalTestRisk
  congr 1
  apply Fintype.sum_equiv (recordEquiv n)
  intro x
  simp only [hx, hy, Function.comp_apply, Equiv.symm_apply_apply, copy_eq_prod]

/-- The optimum over all actual record decisions is the Bayes optimum for the
complementary product laws. The probability model is obtained from the
sequential instrument and the given support equations on density matrices. -/
theorem luders_min_record_error
    (I : Instrument (Fin 2) d d) (E X Y : Operator d)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsX : E * X = (p : ℂ) • X) (hsY : E * Y = ((1 - p : ℝ) : ℂ) • Y)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) (n : ℕ) :
    IsLeast {r | ∃ t : (Fin n → Fin 2) → ℝ, (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧
      recordRisk I X Y n t = r}
      (productOverlap (binaryMass p) (binaryMass (1 - p)) n / 2) := by
  have hx := binary_luders_record_law I E X hE hEc hX p hp0 hp1 hsX h0 h1 n
  have hy := binary_luders_record_law I E Y hE hEc hY (1 - p)
    (sub_nonneg.mpr hp1) (by linarith) hsY h0 h1 n
  have hr t := record_risk_transport I X Y n (binaryMass p) (binaryMass (1 - p)) hx hy t
  let A : Set ℝ := {r | ∃ t : (Fin n → Fin 2) → ℝ,
    (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧ recordRisk I X Y n t = r}
  let B : Set ℝ := {r | ∃ t : CopyIndex.{0,0} (Fin 2) n → ℝ,
    (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧ classicalTestRisk (binaryMass p) (binaryMass (1-p)) n t = r}
  have hab : A = B := by
    ext r
    change (∃ t, (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧ recordRisk I X Y n t = r) ↔
      ∃ t, (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧
        classicalTestRisk (binaryMass p) (binaryMass (1-p)) n t = r
    constructor
    · rintro ⟨t, ht, hEq⟩
      exact ⟨t ∘ (recordEquiv n).symm, fun word => ht ((recordEquiv n).symm word),
        (hr t).symm.trans hEq⟩
    · rintro ⟨t, ht, hEq⟩
      refine ⟨t ∘ recordEquiv n, fun word => ht (recordEquiv n word), ?_⟩
      rw [hr]
      simpa [Function.comp_def] using hEq
  change IsLeast A _
  rw [hab]
  exact classical_risk_isLeast (binaryMass p) (binaryMass (1-p)) n

/-- The success probabilities attainable by randomized decisions on the sequence. -/
def recordSuccessSet (I : Instrument (Fin 2) d d) (X Y : Operator d) (n : ℕ) : Set ℝ :=
  {r | ∃ t : (Fin n → Fin 2) → ℝ, (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧
    1 - recordRisk I X Y n t = r}

private theorem greatest_of_least_record (I : Instrument (Fin 2) d d) (X Y : Operator d)
    (n : ℕ) (r : ℝ)
    (h : IsLeast {q | ∃ t : (Fin n → Fin 2) → ℝ, (∀ word, t word ∈ Set.Icc (0 : ℝ) 1) ∧
      recordRisk I X Y n t = q} r) :
    IsGreatest (recordSuccessSet I X Y n) (1-r) := by
  constructor
  · rcases h.1 with ⟨t, ht, hre⟩
    exact ⟨t, ht, by rw [hre]⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub_left (h.2 ⟨t, ht, rfl⟩) 1

/-- The rule of three for the binary Lüders instrument: equal-prior optimal
success is `p` after either one or two uses and `3p²-2p³` after three uses. -/
theorem rule_of_three (I : Instrument (Fin 2) d d) (E X Y : Operator d)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) (hX : IsDensityOperator X)
    (hY : IsDensityOperator Y) (p : ℝ) (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (hsX : E * X = (p : ℂ) • X) (hsY : E * Y = ((1 - p : ℝ) : ℂ) • Y)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) :
    IsGreatest (recordSuccessSet I X Y 1) p ∧ IsGreatest (recordSuccessSet I X Y 2) p ∧
      IsGreatest (recordSuccessSet I X Y 3) (3*p^2 - 2*p^3) := by
  have hs (n : ℕ) : IsGreatest (recordSuccessSet I X Y n) (binarySuccess p n) :=
    greatest_of_least_record I X Y n _ (luders_min_record_error I E X Y hE hEc hX hY p
      (by linarith) hp1 hsX hsY h0 h1 n)
  rcases binary_success_one_two_three p hp hp1 with ⟨hone, htwo, hthree⟩
  exact ⟨hone ▸ hs 1, htwo ▸ hs 2, hthree ▸ hs 3⟩

end Instrument

end QatlibQuantumMeasurement.Papers.RuleOfThree20
