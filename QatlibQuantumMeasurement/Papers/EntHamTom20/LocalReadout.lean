module

public import QatlibQuantumMeasurement.Papers.EntHamTom20.DiagonalGibbs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Local readout and least-squares inversion for the commuting EHT sector -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.EntHamTom20

open scoped Matrix Kronecker

/-- The actual rotated outcome projector in Eq. (A1), using its convention for `U`. -/
def outcomeOperator (U : RegisterMatrix) (s : Configuration) : RegisterMatrix :=
  U * Matrix.single s s 1 * Uᴴ

/-- The Born trace prediction for the prescribed normalized Gibbs ansatz. -/
noncomputable def prediction (c : ℝ) (g : Couplings) (U : RegisterMatrix)
    (s : Configuration) : ℝ := ((gibbsState c g * outcomeOperator U s).trace).re

private theorem prediction_conjugation (c : ℝ) (g : Couplings) (U : RegisterMatrix)
    (s : Configuration) : prediction c g U s = ((Uᴴ * gibbsState c g * U) s s).re := by
  unfold prediction outcomeOperator
  rw [← Matrix.mul_assoc (gibbsState c g), Matrix.trace_mul_comm _ Uᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_single]
  simp

/-- Eq. (A1)'s trace reduces to a weighted sum of transition probabilities in the commuting
sector. The stated identity holds in particular for every product of local unitary matrices. -/
theorem prediction_weighted (c : ℝ) (g : Couplings) (U : RegisterMatrix) (s : Configuration) :
    prediction c g U s = ∑ t, population c g t * Complex.normSq (U t s) := by
  rw [prediction_conjugation, gibbsState_diagonal, Matrix.mul_assoc, Matrix.mul_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.star_def]
  have h : (starRingEnd ℂ) (U t s) * ((population c g t : ℂ) * U t s) =
      (population c g t : ℂ) * ((U t s) * (starRingEnd ℂ) (U t s)) := by ring
  rw [h, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Each of the Eq. (A1) probabilities is nonnegative. -/
theorem prediction_nonneg (c : ℝ) (g : Couplings) (U : RegisterMatrix) (s : Configuration) :
    0 ≤ prediction c g U s := by
  rw [prediction_weighted]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (population_pos c g t).le (Complex.normSq_nonneg _)

/-- The Eq. (A1) record is normalized for every unitary basis. -/
theorem prediction_sum (c : ℝ) (g : Couplings) (U : RegisterMatrix) (hU : U * Uᴴ = 1) :
    ∑ s, prediction c g U s = 1 := by
  have hrow (t : Configuration) : ∑ s, Complex.normSq (U t s) = 1 := by
    calc
      _ = (∑ s, U t s * (starRingEnd ℂ) (U t s)).re := by simp [Complex.re_sum, Complex.mul_conj]
      _ = ((U * Uᴴ) t t).re := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = 1 := by simp [hU]
  simp_rw [prediction_weighted]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact sum_population c g

/-- For the paper's local tensor-product rotations, the transition factor at each occupied
computational label is the product of the two local transition probabilities. -/
theorem prediction_local (c : ℝ) (g : Couplings) (V W : SpinMatrix) (s : Configuration) :
    prediction c g (V ⊗ₖ W) s =
      ∑ t, population c g t * (Complex.normSq (V t.1 s.1) * Complex.normSq (W t.2 s.2)) := by
  rw [prediction_weighted]
  apply Finset.sum_congr rfl
  intro t _
  change population c g t * Complex.normSq (V t.1 s.1 * W t.2 s.2) = _
  rw [Complex.normSq_mul]

/-- Computational-basis readout gives exactly the four Gibbs populations. -/
theorem prediction_computational (c : ℝ) (g : Couplings) (s : Configuration) :
    prediction c g 1 s = population c g s := by
  rw [prediction_weighted]
  classical
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ h
    simp [h]
  · simp

/-- The paper's Eq. (A1) least-squares objective on a finite record of bases and bitstrings. -/
noncomputable def leastSquares {R : Type*} [Fintype R] (c : ℝ) (g : Couplings)
    (basis : R → RegisterMatrix) (observed : R → Configuration → ℝ) : ℝ :=
  ∑ w : R × Configuration, (observed w.1 w.2 - prediction c g (basis w.1) w.2) ^ 2

/-- The exact Eq. (A1) criterion for zero residual on the finite observed record. -/
theorem leastSquares_zero_iff {R : Type*} [Fintype R] (c : ℝ) (g : Couplings)
    (basis : R → RegisterMatrix) (observed : R → Configuration → ℝ) :
    leastSquares c g basis observed = 0 ↔ ∀ u s, observed u s = prediction c g (basis u) s := by
  unfold leastSquares
  rw [Finset.sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Prod.forall, sub_eq_zero]

/-- The logarithmic inversion of the four computational populations, which determines the
three physical couplings while eliminating the common normalization offset. -/
noncomputable def recover (p : Configuration → ℝ) : Couplings :=
  let l₀₀ := Real.log (p (0, 0))
  let l₀₁ := Real.log (p (0, 1))
  let l₁₀ := Real.log (p (1, 0))
  let l₁₁ := Real.log (p (1, 1))
  ⟨(l₁₀ + l₁₁ - l₀₀ - l₀₁) / 4, (l₀₁ + l₁₁ - l₀₀ - l₁₀) / 4,
    (l₀₁ + l₁₀ - l₀₀ - l₁₁) / 4⟩

/-- Exact noiseless computational readout identifies each coupling and discards the gauge. -/
theorem recover_population (c : ℝ) (g : Couplings) : recover (population c g) = g := by
  cases g
  simp only [recover, Couplings.mk.injEq, log_population]
  refine ⟨?_, ?_, ?_⟩ <;> simp [energy, spinSign] <;> ring

private noncomputable def averageLog (p : Configuration → ℝ) : ℝ :=
  (Real.log (p (0, 0)) + Real.log (p (0, 1)) + Real.log (p (1, 0)) + Real.log (p (1, 1))) / 4

/-- Every strictly positive normalized empirical distribution in the computational basis
is fitted exactly by the recovered couplings of this saturated four-population sector. -/
theorem population_recover_of_positive (p : Configuration → ℝ) (hp : ∀ s, 0 < p s)
    (ht : ∑ s, p s = 1) (s : Configuration) : population 0 (recover p) s = p s := by
  have hE (t : Configuration) : -energy 0 (recover p) t = Real.log (p t) - averageLog p := by
    obtain ⟨i, j⟩ := t
    fin_cases i <;> fin_cases j <;> simp [energy, recover, spinSign, averageLog] <;> ring
  have hW (t : Configuration) : weight 0 (recover p) t = Real.exp (-averageLog p) * p t := by
    rw [weight, hE, sub_eq_add_neg, Real.exp_add, Real.exp_log (hp t), mul_comm]
  have hZ : partition 0 (recover p) = Real.exp (-averageLog p) := by
    simp_rw [partition, hW, ← Finset.mul_sum, ht, mul_one]
  rw [population, hW, hZ]
  field_simp [Real.exp_ne_zero]

/-- The actual Eq. (A1) objective attains zero for positive normalized computational counts. -/
theorem computationalLeastSquares_fit (p : Configuration → ℝ) (hp : ∀ s, 0 < p s)
    (ht : ∑ s, p s = 1) :
    leastSquares 0 (recover p) (fun _ : Fin 1 => 1) (fun _ => p) = 0 := by
  apply (leastSquares_zero_iff _ _ _ _).mpr
  intro _ s
  rw [prediction_computational, population_recover_of_positive p hp ht]

/-- On exact data from the same sector, a zero residual requires all three physical
couplings to agree, independently of the two scalar offsets. -/
theorem computationalLeastSquares_identifies (c d : ℝ) (g h : Couplings) :
    leastSquares c g (fun _ : Fin 1 => 1) (fun _ => population d h) = 0 ↔ g = h := by
  rw [leastSquares_zero_iff]
  simp only [prediction_computational]
  constructor
  · intro hz
    have eqp : population d h = population c g := funext (hz 0)
    rw [← recover_population d h, eqp, recover_population]
  · intro hgh
    subst h
    intro _ s
    rw [population_shift d, population_shift c]

/-- The actual Eq. (A2) depolarizing mixture for two spins, whose Hilbert dimension is four. -/
noncomputable def mixedGibbs (c : ℝ) (g : Couplings) (p : ℝ) : RegisterMatrix :=
  ((1 - p : ℝ) : ℂ) • gibbsState c g + ((p / 4 : ℝ) : ℂ) • 1

/-- Computational populations of the coherent part mixed with the uniform noise term. -/
noncomputable def mixedPopulation (c : ℝ) (g : Couplings) (p : ℝ) (s : Configuration) : ℝ :=
  (1 - p) * population c g s + p / 4

/-- The Eq. (A2) operator has precisely the corresponding mixed populations. -/
theorem mixedGibbs_diagonal (c : ℝ) (g : Couplings) (p : ℝ) :
    mixedGibbs c g p = Matrix.diagonal (fun s => (mixedPopulation c g p s : ℂ)) := by
  rw [mixedGibbs, gibbsState_diagonal]
  ext s t
  by_cases h : s = t
  · subst t
    simp [mixedPopulation, Matrix.smul_apply, Matrix.add_apply]
  · simp [Matrix.smul_apply, Matrix.add_apply, h]

/-- In the saturated commuting sector every depolarized Gibbs state also has a coherent-only
Gibbs representation. Thus the state alone cannot distinguish the amount of depolarization
within this sector, even if all outcome probabilities are known. -/
theorem mixedGibbs_eq_coherent (c : ℝ) (g : Couplings) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    mixedGibbs c g p = gibbsState 0 (recover (mixedPopulation c g p)) := by
  have hpos (s : Configuration) : 0 < mixedPopulation c g p s := by
    rcases eq_or_lt_of_le hp₁ with rfl | hp
    · norm_num [mixedPopulation]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp) (population_pos c g s)) (by positivity)
  have hone : (∑ s, mixedPopulation c g p s) = 1 := by
    simp only [mixedPopulation, Finset.sum_add_distrib, ← Finset.mul_sum, sum_population, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
    ring
  rw [mixedGibbs_diagonal, gibbsState_diagonal]
  congr 1
  funext s
  rw [population_recover_of_positive _ hpos hone]

end QatlibQuantumMeasurement.Papers.EntHamTom20
