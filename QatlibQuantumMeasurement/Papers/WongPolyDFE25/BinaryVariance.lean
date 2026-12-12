module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WongPolyDFE25

open Matrix
open scoped ComplexOrder ComplexConjugate

/-- A finite complex operator. -/
abbrev Operator (d : Type*) := Matrix d d ℂ

/-- A projective two-outcome measurement, with the given projector labeled +1. -/
structure BinaryMeasurement (d : Type*) [Fintype d] where
  positive : Operator d
  hermitian : positive.IsHermitian
  idempotent : positive * positive = positive

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The spectral projectors of the two signed outcomes. -/
def effect (M : BinaryMeasurement d) (result : Bool) : Operator d :=
  if result then M.positive else 1 - M.positive

private theorem effect_hermitian (M : BinaryMeasurement d) (b : Bool) : (effect M b).IsHermitian := by
  cases b
  · exact Matrix.isHermitian_one.sub M.hermitian
  · exact M.hermitian

private theorem effect_idempotent (M : BinaryMeasurement d) (b : Bool) : effect M b * effect M b = effect M b := by
  cases b <;> simp [effect, sub_mul, mul_sub, M.idempotent]

/-- The observable associated with the outcomes +1 and −1. -/
def observable (M : BinaryMeasurement d) : Operator d := effect M true - effect M false

/-- The observable is Hermitian and squares to the identity. -/
theorem observable_binary (M : BinaryMeasurement d) :
    (observable M).IsHermitian ∧ observable M * observable M = 1 := by
  refine ⟨(effect_hermitian M true).sub (effect_hermitian M false), ?_⟩
  have h₁ : effect M true * effect M false = 0 := by simp [effect, mul_sub, M.idempotent]
  have h₂ : effect M false * effect M true = 0 := by simp [effect, sub_mul, M.idempotent]
  rw [observable, sub_mul, mul_sub, mul_sub, h₁, h₂, effect_idempotent, effect_idempotent]
  simp [effect, sub_eq_add_neg, add_comm]

/-- Real trace expectation of an operator on the state. -/
noncomputable def expectation (A ρ : Operator d) : ℝ := ((A * ρ).trace).re

omit [DecidableEq d] in
/-- For Hermitian operators the trace pairing itself is real. -/
theorem expectation_eq_trace (A ρ : Operator d) (hA : A.IsHermitian) (hρ : ρ.IsHermitian) :
    (expectation A ρ : ℂ) = (A * ρ).trace := by
  have hconj : conj (A * ρ).trace = (A * ρ).trace := by
    change star (A * ρ).trace = (A * ρ).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq, Matrix.trace_mul_comm]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp hconj
  simp [expectation, hx]

/-- The Born probability of the indicated projector outcome. -/
noncomputable def probability (M : BinaryMeasurement d) (ρ : Operator d) (b : Bool) : ℝ :=
  expectation (effect M b) ρ

/-- The two Born weights are genuine probabilities for a density matrix. -/
theorem probability_nonneg (M : BinaryMeasurement d) {ρ : Operator d} (hρ : ρ.PosSemidef)
    (b : Bool) : 0 ≤ probability M ρ b := by
  have ht := (hρ.mul_mul_conjTranspose_same (effect M b)).trace_nonneg
  rw [(effect_hermitian M b).eq, Matrix.trace_mul_cycle, effect_idempotent] at ht
  exact (Complex.nonneg_iff.mp ht).1

/-- The projectors exhaust both outcomes on a trace-one state. -/
theorem probability_sum (M : BinaryMeasurement d) {ρ : Operator d} (hρ : ρ.trace = 1) :
    probability M ρ true + probability M ρ false = 1 := by
  simp [probability, expectation, effect, sub_mul, Matrix.trace_sub, hρ]

private theorem probability_sub (M : BinaryMeasurement d) (ρ : Operator d) :
    probability M ρ true - probability M ρ false = expectation (observable M) ρ := by
  simp [probability, expectation, observable, sub_mul, Matrix.trace_sub]

/-- A raw moment of the actual single-shot law. Sampling setting i has
probability p i and its observed sign is multiplied by w i. -/
noncomputable def moment (M : ι → BinaryMeasurement d) (ρ : Operator d) (p w : ι → ℝ)
    (k : ℕ) : ℝ :=
  ∑ i, p i * (probability (M i) ρ true * (w i) ^ k + probability (M i) ρ false * (-w i) ^ k)

/-- Single-shot sampling variance from the two Born-outcome moments. -/
noncomputable def variance (M : ι → BinaryMeasurement d) (ρ : Operator d) (p w : ι → ℝ) : ℝ :=
  moment M ρ p w 2 - (moment M ρ p w 1) ^ 2

/-- The condition p i · w i = f i makes the weighted shot unbiased for
the centered expectation in Eq. (7). -/
theorem centered_mean (M : ι → BinaryMeasurement d) {ρ O : Operator d} (hρ : ρ.trace = 1)
    (C : ℝ) (f p w : ι → ℝ) (hcoeff : ∀ i, p i * w i = f i)
    (hO : O - (C : ℂ) • (1 : Operator d) = ∑ i, (f i : ℂ) • observable (M i)) :
    moment M ρ p w 1 = expectation O ρ - C := by
  have hcenter : expectation (O - (C : ℂ) • (1 : Operator d)) ρ = expectation O ρ - C := by
    simp [expectation, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul, hρ]
  rw [← hcenter, hO]
  simp only [moment, pow_one, expectation, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show probability (M i) ρ true * w i + probability (M i) ρ false * -w i =
    w i * (probability (M i) ρ true - probability (M i) ρ false) by ring]
  rw [probability_sub, ← mul_assoc, hcoeff]
  rfl

/-- Each physical signed outcome squares to one, giving the second
moment in Eq. (8). -/
theorem second_moment (M : ι → BinaryMeasurement d) {ρ : Operator d} (hρ : ρ.trace = 1)
    (p w : ι → ℝ) : moment M ρ p w 2 = ∑ i, p i * w i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_sq, ← add_mul, probability_sum (M i) hρ, one_mul]

/-- The exact single-shot variance in the first line of Eq. (8). -/
theorem variance_formula (M : ι → BinaryMeasurement d) {ρ O : Operator d} (hρ : ρ.trace = 1)
    (C : ℝ) (f p w : ι → ℝ) (hcoeff : ∀ i, p i * w i = f i)
    (hO : O - (C : ℂ) • (1 : Operator d) = ∑ i, (f i : ℂ) • observable (M i)) :
    variance M ρ p w = (∑ i, p i * w i ^ 2) - (expectation O ρ - C) ^ 2 := by
  rw [variance, second_moment M hρ, centered_mean M hρ C f p w hcoeff hO]

/-- The coefficient mass for a fixed available-observable decomposition. -/
noncomputable def mass (f : ι → ℝ) : ℝ := ∑ i, |f i|

/-- The range scale Z of Eq. (9) for the fixed decomposition. -/
noncomputable def scale (f : ι → ℝ) : ℝ := 2 * mass f

/-- Eq. (9) assigns an index probability proportional to |f i|. -/
noncomputable def optimalProbability (f : ι → ℝ) (i : ι) : ℝ := |f i| / mass f

/-- The signed weight of magnitude Z/2 on the sampled support, as in Eq. (9). -/
noncomputable def optimalWeight (f : ι → ℝ) (i : ι) : ℝ := (SignType.sign (f i) : ℝ) * mass f

/-- The lower bound of Eq. (8) for a fixed operator decomposition. -/
theorem variance_lower (M : ι → BinaryMeasurement d) {ρ O : Operator d} (hρ : ρ.trace = 1)
    (C : ℝ) (f p w : ι → ℝ) (hcoeff : ∀ i, p i * w i = f i)
    (hO : O - (C : ℂ) • (1 : Operator d) = ∑ i, (f i : ℂ) • observable (M i))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    mass f ^ 2 - (expectation O ρ - C) ^ 2 ≤ variance M ρ p w := by
  rw [variance_formula M hρ C f p w hcoeff hO]
  apply sub_le_sub_right
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (r := fun i => |f i|) (f := fun i => p i * w i ^ 2) (g := p)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => hp i)
    (fun i _ => by rw [← hcoeff i, sq_abs]; exact le_of_eq (by ring))
  simpa [mass, hsum] using hcs

/-- Eq. (9) defines a probability distribution and unbiased signed
weights whenever the decomposition has positive coefficient mass. -/
theorem optimal_sampler (f : ι → ℝ) (hf : 0 < mass f) :
    (∀ i, 0 ≤ optimalProbability f i) ∧ (∑ i, optimalProbability f i) = 1 ∧
      ∀ i, optimalProbability f i * optimalWeight f i = f i := by
  refine ⟨fun i => div_nonneg (abs_nonneg _) hf.le, ?_, fun i => ?_⟩
  · simp only [optimalProbability, ← Finset.sum_div]
    change mass f / mass f = 1
    exact div_self hf.ne'
  · rw [optimalProbability, optimalWeight, mul_comm _ ((SignType.sign (f i) : ℝ) * mass f),
      mul_assoc, mul_div_cancel₀, sign_mul_abs]
    exact hf.ne'

/-- The exact minimum variance is attained by the sampler of Eq. (9),
including decompositions with individual zero coefficients. -/
theorem variance_optimal (M : ι → BinaryMeasurement d) {ρ O : Operator d} (hρ : ρ.trace = 1)
    (C : ℝ) (f : ι → ℝ) (hf : 0 < mass f)
    (hO : O - (C : ℂ) • (1 : Operator d) = ∑ i, (f i : ℂ) • observable (M i)) :
    variance M ρ (optimalProbability f) (optimalWeight f) = mass f ^ 2 - (expectation O ρ - C) ^ 2 := by
  rw [variance_formula M hρ C f _ _ (optimal_sampler f hf).2.2 hO]
  congr 1
  calc
    ∑ i, optimalProbability f i * optimalWeight f i ^ 2 =
        ∑ i, optimalProbability f i * mass f ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (f i) 0 with hi | hi | hi
      · simp [optimalWeight, sign_neg hi]
      · simp [optimalProbability, hi]
      · simp [optimalWeight, sign_pos hi]
    _ = mass f ^ 2 := by rw [← Finset.sum_mul, (optimal_sampler f hf).2.1, one_mul]

/-- As a consequence, the attained variance is bounded by Z²/4. -/
theorem variance_scale_bound (M : ι → BinaryMeasurement d) {ρ O : Operator d} (hρ : ρ.trace = 1)
    (C : ℝ) (f : ι → ℝ) (hf : 0 < mass f)
    (hO : O - (C : ℂ) • (1 : Operator d) = ∑ i, (f i : ℂ) • observable (M i)) :
    variance M ρ (optimalProbability f) (optimalWeight f) ≤ scale f ^ 2 / 4 := by
  rw [variance_optimal M hρ C f hf hO]
  have hscale : scale f ^ 2 / 4 = mass f ^ 2 := by unfold scale; ring
  rw [hscale]
  exact sub_le_self _ (sq_nonneg _)

end QatlibQuantumMeasurement.Papers.WongPolyDFE25
