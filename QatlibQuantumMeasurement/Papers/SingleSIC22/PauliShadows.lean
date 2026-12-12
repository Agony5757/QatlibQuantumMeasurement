module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simultaneous prediction with the Pauli-aligned tetrahedral SIC

[SingleSIC22], arXiv:2206.00019v1, Fig. A10(b), Eqs. (A13)–(A19).
In this orientation the local Pauli shadow scores are signed square roots
of three. This permits a direct bounded-variable proof for full Pauli
words on a chosen K-qubit subsystem. The same shots can serve every word.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SingleSIC22

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

/-- The three Pauli axes in the aligned frame. -/
inductive Axis | x | y | z

/-- The two signs label four tetrahedral outcomes. -/
def signBit (b : Bool) : ℝ := if b then 1 else -1

/-- Coordinate signs of (a,b,ab)/√3 in the rotated tetrahedron. -/
def direction (o : Bool × Bool) (j : Axis) : ℝ :=
  match j with
  | .x => signBit o.1
  | .y => signBit o.2
  | .z => signBit o.1 * signBit o.2

/-- One-qubit tetrahedral Born weight for Bloch coordinates r. -/
def weight (r : Axis → ℝ) (o : Bool × Bool) : ℝ :=
  (1 + (direction o .x * r .x + direction o .y * r .y + direction o .z * r .z) / √3) / 4

/-- Contraction of 3|ψ⟩⟨ψ|−I with the chosen Pauli operator. -/
def localScore (j : Axis) (o : Bool × Bool) : ℝ := √3 * direction o j

/-- The four Born weights sum to one. -/
theorem weight_sum (r : Axis → ℝ) : ∑ o, weight r o = 1 := by
  simp [Fintype.sum_prod_type, weight, direction, signBit]
  ring

/-- The four signed scores return the input Bloch coordinate in expectation. -/
theorem local_mean (r : Axis → ℝ) (j : Axis) :
    ∑ o, weight r o * localScore j o = r j := by
  have h : √(3 : ℝ) ≠ 0 := by positivity
  cases j <;> simp [Fintype.sum_prod_type, weight, localScore, direction, signBit] <;>
    field_simp <;> ring

variable {K L M : ℕ}

/-- A single product-SIC shot on K qubits. -/
abbrev Shot (K : ℕ) := Fin K → Bool × Bool

/-- Trace of the product shadow against a full Pauli word on the subsystem. -/
def score (w : Fin K → Axis) (o : Shot K) : ℝ := ∏ j, localScore (w j) (o j)

/-- For product input Bloch vectors the expected score is the product
of the selected coordinates. -/
theorem product_mean (r : Fin K → Axis → ℝ) (w : Fin K → Axis) :
    ∑ o : Shot K, (∏ j, weight (r j) (o j)) * score w o = ∏ j, r j (w j) := by
  simp only [score, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j o => weight (r j) o * localScore (w j) o)]
  simp_rw [local_mean]

/-- Every sample has the same absolute score, regardless of its outcome
probabilities or correlations across qubits. -/
theorem score_abs (w : Fin K → Axis) (o : Shot K) :
    |score w o| = (√3) ^ K := by
  have h (j : Axis) (b : Bool × Bool) : |localScore j b| = √3 := by
    rcases b with ⟨a, b⟩
    cases j <;> cases a <;> cases b <;> simp [localScore, direction, signBit]
  simp [score, Finset.abs_prod, h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Error of the empirical Pauli prediction relative to the mean of
its one-shot expectations. The trials need not have identical laws. -/
def error (μ : Measure Ω) (Y : Fin M → Ω → Shot K) (w : Fin K → Axis) (ω : Ω) : ℝ :=
  (∑ i, (score w (Y i ω) - ∫ a, score w (Y i a) ∂μ)) / M

/-- When all one-shot means equal v this is precisely the deviation of
the empirical average appearing in Theorem 1. -/
theorem error_eq {Y : Fin M → Ω → Shot K} (hM : 0 < M) (w : Fin K → Axis)
    (v : ℝ) (hv : ∀ i, (∫ a, score w (Y i a) ∂μ) = v) (ω : Ω) :
    error μ Y w ω = (∑ i, score w (Y i ω)) / M - v := by
  have hn : (M : ℝ) ≠ 0 := by positivity
  simp only [error, hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

variable [IsProbabilityMeasure μ]

/-- An independent-shot tail bound for an aligned Pauli word, obtained
directly from the bounded tetrahedral scores. -/
theorem pauli_tail {Y : Fin M → Ω → Shot K} (hM : 0 < M)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ) (w : Fin K → Axis)
    {ε : ℝ} (he : 0 < ε) :
    μ.real {ω | ε ≤ |error μ Y w ω|} ≤ 2 * exp (-(M : ℝ) * ε ^ 2 / (2 * 3 ^ K)) := by
  let X (i : Fin M) (ω : Ω) := score w (Y i ω)
  let Z (i : Fin M) (ω : Ω) := X i ω - ∫ a, X i a ∂μ
  let B : ℝ := (√3) ^ K
  have hb : 0 ≤ B := by unfold B; positivity
  have hz : iIndepFun Z μ :=
    hi.comp (fun i o => score w o - ∫ a, X i a ∂μ) (fun _ => measurable_of_finite _)
  have hg (i : Fin M) : HasSubgaussianMGF (Z i) (3 ^ K) μ := by
    have hx : Measurable (X i) := (measurable_of_finite (score w)).comp (hm i)
    have hr : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-B) B :=
      ae_of_all _ fun ω => abs_le.mp (score_abs w (Y i ω)).le
    have hc : (‖B - -B‖₊ / 2) ^ 2 = (3 : ℝ≥0) ^ K := by
      apply NNReal.eq
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
        Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (add_nonneg hb hb)]
      rw [show (B + B) / 2 = B by ring]
      unfold B
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc hx.aemeasurable hr
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ => (3 : ℝ≥0) ^ K)
    hz (s := Finset.univ) (fun i _ => hg i)
  have hpos : 0 < (M : ℝ) := by positivity
  have hcut : 0 ≤ ε * M := by positivity
  let F (ω : Ω) := ∑ i, Z i ω
  have heq : {ω | ε ≤ |error μ Y w ω|} =
      {ω | ε * M ≤ F ω} ∪ {ω | ε * M ≤ -F ω} := by
    ext ω
    change ε ≤ |F ω / M| ↔ ε * M ≤ F ω ∨ ε * M ≤ -F ω
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, le_abs]
  refine (heq ▸ measureReal_union_le _ _).trans ?_
  refine (add_le_add (hsum.measure_ge_le hcut) (hsum.neg.measure_ge_le hcut)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [← two_mul]
  congr 2
  field_simp

/-- The simultaneous A19 guarantee for L full Pauli words with local
squared Hilbert–Schmidt norm 2^K. This sufficient budget is obtained
without assuming independence between predictions made on the same shots. -/
theorem simultaneous {Y : Fin M → Ω → Shot K} (hM : 0 < M)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ) (W : Fin L → Fin K → Axis)
    (hL : 0 < L) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hd1 : δ < 1)
    (budget : 8 / 3 * 3 ^ K * 2 ^ K * log (2 * L / δ) / ε ^ 2 ≤ (M : ℝ)) :
    μ.real {ω | ∃ l, ε ≤ |error μ Y (W l) ω|} ≤ δ := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ log (2 * L / δ) :=
    log_nonneg ((one_le_div hd).mpr (by linarith))
  have htwo : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have he' : 0 < ε ^ 2 := by positivity
  have hbudget : 2 * 3 ^ K * log (2 * L / δ) ≤ (M : ℝ) * ε ^ 2 := by
    refine le_trans ?_ ((div_le_iff₀ he').mp budget)
    apply mul_le_mul_of_nonneg_right _ hlog
    calc
      _ ≤ 8 / 3 * (3 : ℝ) ^ K := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) htwo
  have htail : exp (-(M : ℝ) * ε ^ 2 / (2 * 3 ^ K)) ≤ δ / (2 * L) := by
    rw [← inv_div (2 * (L : ℝ)) δ, ← exp_log (show 0 < 2 * (L : ℝ) / δ by positivity), ← exp_neg, exp_le_exp]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 3 ^ K)]
    linarith
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L, 2 * (δ / (2 * (L : ℝ))) :=
      Finset.sum_le_sum fun l _ => (pauli_tail hM hm hi (W l) he).trans
        (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ = δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- With the product Born law fixed, the A19 budget controls deviations
from the true Pauli values themselves for the entire observable list. -/
theorem product_prediction {Y : Fin M → Ω → Shot K} (hM : 0 < M)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ) (r : Fin K → Axis → ℝ)
    (law : ∀ i o, (μ.map (Y i)).real {o} = ∏ j, weight (r j) (o j))
    (W : Fin L → Fin K → Axis) (hL : 0 < L) {ε δ : ℝ} (he : 0 < ε)
    (hd : 0 < δ) (hd1 : δ < 1)
    (budget : 8 / 3 * 3 ^ K * 2 ^ K * log (2 * L / δ) / ε ^ 2 ≤ (M : ℝ)) :
    μ.real {ω | ∃ l, ε ≤ |(∑ i, score (W l) (Y i ω)) / M - ∏ j, r j (W l j)|} ≤ δ := by
  have hmean (l : Fin L) (i : Fin M) :
      (∫ a, score (W l) (Y i a) ∂μ) = ∏ j, r j (W l j) := by
    have hf : Integrable (score (W l)) (μ.map (Y i)) := Integrable.of_finite
    rw [← integral_map (hm i).aemeasurable hf.aestronglyMeasurable, integral_fintype hf]
    simp only [law, smul_eq_mul]
    exact product_mean r (W l)
  have h := simultaneous hM hm hi W hL he hd hd1 budget
  simpa only [fun l => error_eq hM (W l) _ (hmean l)] using h

end
end QatlibQuantumMeasurement.Papers.SingleSIC22
