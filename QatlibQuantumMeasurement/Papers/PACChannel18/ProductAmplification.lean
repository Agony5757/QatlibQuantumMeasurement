module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.PACChannel18

open scoped BigOperators ENNReal

variable {A I : Type*}

/-- The real mass of an outcome of a finite probability law. -/
noncomputable def mass (p : PMF A) (a : A) : ℝ := (p a).toReal

private theorem mass_nonneg (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

variable [Fintype A]

private theorem sum_pmf (p : PMF A) : ∑ a, p a = 1 := by
  simpa only [tsum_fintype] using p.tsum_coe

private theorem sum_mass (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), sum_pmf p, ENNReal.toReal_one]

/-- The classical trace distance in the source, one half of the ℓ¹ distance. -/
noncomputable def totalVariation (p q : PMF A) : ℝ :=
  (∑ a, |mass p a - mass q a|) / 2

/-- Root fidelity of the measured distributions in the source convention. -/
noncomputable def fidelity (p q : PMF A) : ℝ :=
  ∑ a, Real.sqrt (mass p a) * Real.sqrt (mass q a)

private theorem fidelity_nonneg (p q : PMF A) : 0 ≤ fidelity p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem min_mass_le_geometric_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt a * Real.sqrt b := by
  by_cases hab : a ≤ b
  · calc
      min a b = a := min_eq_left hab
      _ = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab ha)
      _ = _ := Real.sqrt_mul ha b
  · have hba : b ≤ a := le_of_not_ge hab
    calc
      min a b = b := min_eq_right hba
      _ = Real.sqrt (b * b) := (Real.sqrt_mul_self hb).symm
      _ ≤ Real.sqrt (b * a) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hba hb)
      _ = _ := (Real.sqrt_mul hb a).trans (mul_comm _ _)

/-- Total variation equals one minus the overlap of the two probability laws. -/
theorem totalVariation_eq_one_sub_overlap (p q : PMF A) :
    totalVariation p q = 1 - ∑ a, min (mass p a) (mass q a) := by
  unfold totalVariation
  have hTerm (a : A) :
      |mass p a - mass q a| = mass p a + mass q a - 2 * min (mass p a) (mass q a) := by
    by_cases h : mass p a ≤ mass q a
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h']
      ring
  simp_rw [hTerm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mass, sum_mass]
  ring

/-- The lower trace-distance/fidelity bound used in Eq. (4.6). -/
theorem one_sub_fidelity_le_totalVariation (p q : PMF A) :
    1 - fidelity p q ≤ totalVariation p q := by
  rw [totalVariation_eq_one_sub_overlap]
  apply sub_le_sub_left
  exact Finset.sum_le_sum fun a _ => min_mass_le_geometric_mean (mass_nonneg p a) (mass_nonneg q a)

/-- The squared upper trace-distance/fidelity bound used in Eq. (4.5). -/
theorem totalVariation_sq_add_fidelity_sq_le_one (p q : PMF A) :
    totalVariation p q ^ 2 + fidelity p q ^ 2 ≤ 1 := by
  let r : A → ℝ := fun a => Real.sqrt (mass p a)
  let s : A → ℝ := fun a => Real.sqrt (mass q a)
  have hp (a : A) : r a ^ 2 = mass p a := Real.sq_sqrt (mass_nonneg p a)
  have hq (a : A) : s a ^ 2 = mass q a := Real.sq_sqrt (mass_nonneg q a)
  have hCross (a : A) :
      |r a - s a| * (r a + s a) = |mass p a - mass q a| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) :
      0 ≤ r a + s a), ← abs_mul]
    congr 1
    rw [← hp a, ← hq a]
    ring
  have hMinus :
      (∑ a, |r a - s a| ^ 2) = 2 - 2 * fidelity p q := by
    simp_rw [sq_abs, sub_sq, hp, hq, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mass, sum_mass]
    change 1 - 2 * fidelity p q + 1 = _
    ring
  have hPlus :
      (∑ a, (r a + s a) ^ 2) = 2 + 2 * fidelity p q := by
    simp_rw [add_sq, hp, hq, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mass, sum_mass]
    change 1 + 2 * fidelity p q + 1 = _
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |r a - s a|) (fun a => r a + s a)
  simp_rw [hCross] at hCS
  rw [hMinus, hPlus] at hCS
  unfold totalVariation
  nlinarith only [hCS]

private theorem fidelity_le_exp_neg_half_sq (p q : PMF A) :
    fidelity p q ≤ Real.exp (-(totalVariation p q ^ 2) / 2) := by
  have hSquare : Real.exp (-(totalVariation p q ^ 2) / 2) ^ 2 =
      Real.exp (-(totalVariation p q ^ 2)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hBound := totalVariation_sq_add_fidelity_sq_le_one p q
  have hExp := Real.add_one_le_exp (-(totalVariation p q ^ 2))
  apply (sq_le_sq₀ (fidelity_nonneg p q) (Real.exp_pos _).le).mp
  rw [hSquare]
  linarith only [hBound, hExp]

/-- Probability of selecting the right law when the left law generated the
sample, with likelihood ties assigned to the right. -/
noncomputable def likelihoodErrorLeft (p q : PMF A) : ℝ :=
  ∑ a, if mass p a ≤ mass q a then mass p a else 0

/-- Probability of selecting the left law when the right law generated the
sample, with likelihood ties assigned to the right. -/
noncomputable def likelihoodErrorRight (p q : PMF A) : ℝ :=
  ∑ a, if mass p a ≤ mass q a then 0 else mass q a

/-- For a fixed binary likelihood rule, the two conditional errors sum
to one minus the total variation of the models. -/
theorem likelihood_pair_error_eq (p q : PMF A) :
    likelihoodErrorLeft p q + likelihoodErrorRight p q = 1 - totalVariation p q := by
  have hTerm (a : A) :
      (if mass p a ≤ mass q a then mass p a else 0) +
        (if mass p a ≤ mass q a then 0 else mass q a) = min (mass p a) (mass q a) := by
    by_cases h : mass p a ≤ mass q a
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  rw [likelihoodErrorLeft, likelihoodErrorRight, ← Finset.sum_add_distrib,
    totalVariation_eq_one_sub_overlap]
  simp_rw [hTerm]
  ring

/-- Lemma 6, Eq. (4.7), for the actual probability of the non-strict
likelihood event under the right-hand law. -/
theorem likelihood_event_ge_totalVariation (p q : PMF A) :
    totalVariation p q ≤ ∑ a, if mass p a ≤ mass q a then mass q a else 0 := by
  have hTotal :
      (∑ a, if mass p a ≤ mass q a then mass q a else 0) + likelihoodErrorRight p q = 1 := by
    rw [likelihoodErrorRight, ← Finset.sum_add_distrib]
    have hTerm (a : A) :
        (if mass p a ≤ mass q a then mass q a else 0) +
          (if mass p a ≤ mass q a then 0 else mass q a) = mass q a := by
      by_cases h : mass p a ≤ mass q a <;> simp [h]
    simp_rw [hTerm]
    exact sum_mass q
  have hNonneg : 0 ≤ likelihoodErrorLeft p q := by
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact mass_nonneg p a
    · exact le_rfl
  linarith only [hTotal, hNonneg, likelihood_pair_error_eq p q]

section Product
variable {Out : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (Out i)]

/-- The joint PMF of independent observations, allowing the alphabet and
one-shot distribution to vary with the observation index. -/
noncomputable def independentProduct (p : ∀ i, PMF (Out i)) : PMF (∀ i, Out i) := by
  classical
  refine PMF.ofFintype (fun x => ∏ i, p i (x i)) ?_
  rw [← Fintype.prod_sum]
  calc
    (∏ i, ∑ a, p i a) = ∏ _ : I, (1 : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [tsum_fintype] using (p i).tsum_coe
    _ = 1 := Finset.prod_const_one

/-- The mass of a complete joint observation factors as in the source. -/
theorem independentProduct_mass (p : ∀ i, PMF (Out i)) (x : ∀ i, Out i) :
    mass (independentProduct p) x = ∏ i, mass (p i) (x i) := by
  change (∏ i, p i (x i)).toReal = _
  exact ENNReal.toReal_prod _ _

private theorem sqrt_independentProduct_mass (p : ∀ i, PMF (Out i)) (x : ∀ i, Out i) :
    Real.sqrt (mass (independentProduct p) x) = ∏ i, Real.sqrt (mass (p i) (x i)) := by
  rw [independentProduct_mass, Real.sqrt_prod _ (fun i _ => mass_nonneg (p i) (x i))]

/-- The root fidelity of the actual independent joint laws is the product
of the marginal fidelities, as in Eq. (4.5). -/
theorem independentProduct_fidelity (p q : ∀ i, PMF (Out i)) :
    fidelity (independentProduct p) (independentProduct q) = ∏ i, fidelity (p i) (q i) := by
  classical
  unfold fidelity
  simp_rw [sqrt_independentProduct_mass, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (a : Out i) =>
    Real.sqrt (mass (p i) a) * Real.sqrt (mass (q i) a))).symm

/-- Eq. (4.5) with its explicit constant, prior to averaging the distances. -/
theorem independentProduct_fidelity_le (p q : ∀ i, PMF (Out i)) :
    fidelity (independentProduct p) (independentProduct q) ≤
      Real.exp (-(∑ i, totalVariation (p i) (q i) ^ 2) / 2) := by
  rw [independentProduct_fidelity]
  calc
    (∏ i, fidelity (p i) (q i)) ≤ ∏ i, Real.exp (-(totalVariation (p i) (q i) ^ 2) / 2) :=
      Finset.prod_le_prod₀ (fun i _ => fidelity_nonneg (p i) (q i))
        (fun i _ => fidelity_le_exp_neg_half_sq (p i) (q i))
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Lemma 5, Eqs. (4.2)–(4.6), for independent finite distributions.
The source's exponential lower bound has the explicit constant 1/2. -/
theorem independentProduct_totalVariation_ge (p q : ∀ i, PMF (Out i)) (ε : ℝ)
    (hAverage : (∑ i, totalVariation (p i) (q i)) = (Fintype.card I : ℝ) * ε) :
    1 - Real.exp (-((Fintype.card I : ℝ) * ε ^ 2) / 2) ≤
      totalVariation (independentProduct p) (independentProduct q) := by
  let d : I → ℝ := fun i => totalVariation (p i) (q i)
  have hCentered : 0 ≤ ∑ i, (d i - ε) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSquared : (Fintype.card I : ℝ) * ε ^ 2 ≤ ∑ i, d i ^ 2 := by
    have hTerm (i : I) : (d i - ε) ^ 2 = d i ^ 2 - (2 * ε) * d i + ε ^ 2 := by ring
    simp_rw [hTerm] at hCentered
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hCentered
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCentered
    change ∑ i, d i = _ at hAverage
    rw [hAverage] at hCentered
    linarith only [hCentered]
  apply le_trans _ (one_sub_fidelity_le_totalVariation (independentProduct p) (independentProduct q))
  apply sub_le_sub_left
  apply (independentProduct_fidelity_le p q).trans
  exact Real.exp_le_exp.mpr (by linarith only [hSquared])

/-- The binary likelihood decision on the measured joint outcome has
exponentially small combined conditional error. -/
theorem independentProduct_likelihood_error_le (p q : ∀ i, PMF (Out i)) (ε : ℝ)
    (hAverage : (∑ i, totalVariation (p i) (q i)) = (Fintype.card I : ℝ) * ε) :
    likelihoodErrorLeft (independentProduct p) (independentProduct q) +
      likelihoodErrorRight (independentProduct p) (independentProduct q) ≤
      Real.exp (-((Fintype.card I : ℝ) * ε ^ 2) / 2) := by
  rw [likelihood_pair_error_eq]
  linarith only [independentProduct_totalVariation_ge p q ε hAverage]

end Product

end QatlibQuantumMeasurement.Papers.PACChannel18
