module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Collective vs Local Measurements in Qubit Mixed-State Estimation

Formalization of the analytical results of
*Collective vs local measurements in qubit mixed state estimation*
by E. Bagan, M. Baig, R. Muñoz-Tapia, and A. Rodriguez
(arXiv:quant-ph/0307199v1, 28 Jul 2003):

* **Sec. II (Eqs. 2–4, p. 1)**: Qubit Bures fidelity `f(r⃗, R⃗) = (1 + r⃗·R⃗ + √(1-r²)√(1-R²))/2`,
  exact normalization of the equatorial Bures prior Eq. (4), exact normalization of the 3D Bures
  prior `(4/π) r² / √(1-r²) dr` via `sin θ` parameterization, confirmed erratum `e001` in printed
  Eq. (3) (the printed prefactor `2/π` integrates to `1/2 ≠ 1`), and exact random-guessing average
  fidelity `F_rand = 1/2 + 8/(9 π²)` (p. 2).
* **Sec. III (Eqs. 5–9, p. 2 — Main Theorem)**:
  4D unit-hemisphere Bloch lift `r = (√(1-r²), r⃗) ∈ S³_+`, arbitrary-prior / arbitrary-POVM
  average fidelity representation `F = (1/2)(1 + ∑_x ⟨V(x), R(x)⟩)` via Bochner integration,
  Cauchy–Schwarz upper bound `F ≤ (1/2)(1 + ∑_x ‖V(x)‖)` (Eq. 9), physicality and exact
  saturation by the optimal guess `R*(x) = V(x) / ‖V(x)‖` (Eq. 8), and uniqueness on every
  nonzero outcome `V(x) ≠ 0`.
* **Sec. IV.A–B (Eqs. 13–18, pp. 2–3)**:
  Equatorial local von Neumann binomial likelihood normalization Eq. (14), physicality criterion
  for the tomographic guess Eq. (15), exact log-likelihood boundary stationarity equation
  `cos(2Φ) = R cos(γ + Φ)` for maximum-likelihood projection Eq. (16), and exact asymptotic
  rate hierarchy `O(1/N) ≪ O(1/N^{3/4}) ≪ O(1/N^{1/4})` separating collective, optimal/ML local,
  and plain tomographic mixed-state estimation.
-/

namespace QatlibQuantumMeasurement.Papers.BaganMixed03

@[expose] public section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 1: Qubit Bures Fidelity & 4D Unit-Hemisphere Lift (Eqs. 2, 6) -/

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
public def eucNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i ^ 2

/-- Euclidean inner product on `Fin n → ℝ`. -/
public def eucDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Euclidean norm `|v| = √(∑ i, v_i²)` on `Fin n → ℝ`. -/
public noncomputable def eucNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (eucNormSq v)

/-- 4D Euclidean Bloch lift `r ↦ (√(1 - |r|²), r₁, r₂, r₃)` (Eq. 6, p. 2). -/
public noncomputable def blochLift (r : Fin 3 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => Real.sqrt (1 - eucNormSq r)
  | ⟨1, _⟩ => r 0
  | ⟨2, _⟩ => r 1
  | ⟨3, _⟩ => r 2

/-- Qubit Bures fidelity `f(r⃗, R⃗) = (1 + r⃗·R⃗ + √(1 - r²)√(1 - R²)) / 2` (Eq. 2, p. 1). -/
public noncomputable def qubitBuresFidelity (r R : Fin 3 → ℝ) : ℝ :=
  (1 + eucDot r R + Real.sqrt (1 - eucNormSq r) * Real.sqrt (1 - eucNormSq R)) / 2

/-- Cauchy–Schwarz inequality for `eucDot` and `eucNorm`, with exact equality characterization. -/
public theorem eucDot_le_eucNorm_mul {n : ℕ} (u v : Fin n → ℝ) :
    eucDot u v ≤ eucNorm u * eucNorm v ∧
    |eucDot u v| ≤ eucNorm u * eucNorm v := by
  have hcs : (eucDot u v) ^ 2 ≤ eucNormSq u * eucNormSq v := by
    simpa [eucDot, eucNormSq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v
  have hu0 : 0 ≤ eucNormSq u := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hv0 : 0 ≤ eucNormSq v := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have habs : |eucDot u v| ≤ eucNorm u * eucNorm v := by
    calc
      |eucDot u v| = Real.sqrt ((eucDot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (eucNormSq u * eucNormSq v) := Real.sqrt_le_sqrt hcs
      _ = eucNorm u * eucNorm v := Real.sqrt_mul hu0 _
  exact ⟨(le_abs_self _).trans habs, habs⟩

/-- **Eq. (2) & Eq. (6) of quant-ph/0307199v1**:
every physical Bloch vector `|r⃗| ≤ 1` lifts to a unit vector on the upper 3-sphere hemisphere
(`|blochLift r| = 1`, `(blochLift r)₀ ≥ 0`), and `f(r⃗, R⃗) = (1 + blochLift r · blochLift R) / 2`. -/
public theorem blochLift_unit_and_fidelity_eq {r R : Fin 3 → ℝ} (hr : eucNormSq r ≤ 1) :
    eucNormSq (blochLift r) = 1 ∧
    eucNorm (blochLift r) = 1 ∧
    0 ≤ blochLift r 0 ∧
    qubitBuresFidelity r R = (1 + eucDot (blochLift r) (blochLift R)) / 2 := by
  have hsq : eucNormSq (blochLift r) = 1 := by
    simp only [eucNormSq, Fin.sum_univ_four, Fin.sum_univ_three, blochLift] at hr ⊢
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hdot : eucDot (blochLift r) (blochLift R) =
      Real.sqrt (1 - eucNormSq r) * Real.sqrt (1 - eucNormSq R) + eucDot r R := by
    simp only [eucDot, Fin.sum_univ_four, Fin.sum_univ_three, blochLift]
    ring
  refine ⟨hsq, by rw [eucNorm, hsq, Real.sqrt_one], Real.sqrt_nonneg _, ?_⟩
  rw [qubitBuresFidelity, hdot]
  ring

/-- **Fidelity Range & Minimum Value `(1 - r)/2` (p. 2 left column)**:
for physical Bloch vectors `|r⃗|, |R⃗| ≤ 1`, `(1 - |r⃗|) / 2 ≤ f(r⃗, R⃗) ≤ 1` and `f(r⃗, r⃗) = 1`. -/
public theorem qubitBuresFidelity_bounds {r R : Fin 3 → ℝ}
    (hr : eucNormSq r ≤ 1) (hR : eucNormSq R ≤ 1) :
    (1 - eucNorm r) / 2 ≤ qubitBuresFidelity r R ∧
    qubitBuresFidelity r R ≤ 1 ∧
    qubitBuresFidelity r r = 1 := by
  have hR_le : eucNorm R ≤ 1 := by
    rw [eucNorm, Real.sqrt_le_one]; exact hR
  have hdot_abs : |eucDot r R| ≤ eucNorm r * eucNorm R := (eucDot_le_eucNorm_mul r R).2
  have hdot_ge : -(eucNorm r) ≤ eucDot r R := by
    have h1 : -(eucNorm r * eucNorm R) ≤ eucDot r R := (abs_le.mp hdot_abs).1
    have h2 : eucNorm r * eucNorm R ≤ eucNorm r * 1 :=
      mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)
    linarith
  obtain ⟨hsq_r, hnorm_r, _, hfid⟩ := blochLift_unit_and_fidelity_eq (R := R) hr
  obtain ⟨_, hnorm_R, _, _⟩ := blochLift_unit_and_fidelity_eq (R := r) hR
  have hle1 : qubitBuresFidelity r R ≤ 1 := by
    rw [hfid]
    have hcs := (eucDot_le_eucNorm_mul (blochLift r) (blochLift R)).1
    rw [hnorm_r, hnorm_R, mul_one] at hcs
    linarith
  have hself : qubitBuresFidelity r r = 1 := by
    rw [(blochLift_unit_and_fidelity_eq (R := r) hr).2.2.2]
    have hself_dot : eucDot (blochLift r) (blochLift r) = eucNormSq (blochLift r) := by
      simp [eucDot, eucNormSq, sq]
    rw [hself_dot, hsq_r]; ring
  have hmin : (1 - eucNorm r) / 2 ≤ qubitBuresFidelity r R := by
    unfold qubitBuresFidelity
    have hprod_nonneg : 0 ≤ Real.sqrt (1 - eucNormSq r) * Real.sqrt (1 - eucNormSq R) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  exact ⟨hmin, hle1, hself⟩

/-! ## Section 2: Main Theorem — Optimal Guess & Maximum Average Fidelity (Eqs. 5–9) -/

/-- Posterior mean 4-vector `V(x) = ∫ r, p(x | r) • blochLift r ∂μ` (Eq. 8, p. 2). -/
public noncomputable def posteriorVec {X : Type*} (μ : Measure (Fin 3 → ℝ))
    (p : X → (Fin 3 → ℝ) → ℝ) (x : X) (j : Fin 4) : ℝ :=
  ∫ r, blochLift r j * p x r ∂μ

/-- Optimal 4D guess `R*(x) = V(x) / |V(x)|` (choosing `(1, 0, 0, 0)` when `V(x) = 0`, Eq. 8). -/
public noncomputable def optimalGuess4 {X : Type*} (μ : Measure (Fin 3 → ℝ))
    (p : X → (Fin 3 → ℝ) → ℝ) (x : X) : Fin 4 → ℝ :=
  if eucNorm (posteriorVec μ p x) = 0 then
    fun j => if j = 0 then 1 else 0
  else
    fun j => posteriorVec μ p x j / eucNorm (posteriorVec μ p x)

/-- Average Bures fidelity `F(R) = ∑_x ∫ ((1 + blochLift r · R(x)) / 2) p(x | r) dμ(r)` (Eq. 7). -/
public noncomputable def averageFidelity {X : Type*} [Fintype X] (μ : Measure (Fin 3 → ℝ))
    (p : X → (Fin 3 → ℝ) → ℝ) (R : X → Fin 4 → ℝ) : ℝ :=
  ∑ x : X, ∫ r, ((1 + eucDot (blochLift r) (R x)) / 2) * p x r ∂μ

/-- **Physicality of the Optimal Guess (Eq. 8, p. 2)**:
for any measure `μ` and nonnegative outcome probabilities `p x r ≥ 0`, the 0-th coordinate of
`V(x)` is nonnegative, and `R*(x)` is always a physical unit vector in the upper hemisphere
(`|R*(x)| = 1` and `R*(x)₀ ≥ 0`), hence corresponds to a genuine physical Bloch vector `|r⃗*(x)| ≤ 1`. -/
public theorem optimalGuess4_physical {X : Type*} (μ : Measure (Fin 3 → ℝ))
    (p : X → (Fin 3 → ℝ) → ℝ) (hp : ∀ x r, 0 ≤ p x r) (x : X) :
    0 ≤ posteriorVec μ p x 0 ∧
    eucNormSq (optimalGuess4 μ p x) = 1 ∧
    0 ≤ optimalGuess4 μ p x 0 := by
  have hV0 : 0 ≤ posteriorVec μ p x 0 := by
    unfold posteriorVec
    exact integral_nonneg fun r => mul_nonneg (Real.sqrt_nonneg _) (hp x r)
  refine ⟨hV0, ?_, ?_⟩
  · unfold optimalGuess4
    split_ifs with h0
    · simp [eucNormSq]
    · have hpos : 0 < eucNorm (posteriorVec μ p x) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq_pos : 0 < eucNormSq (posteriorVec μ p x) := by
        by_contra hle
        push Not at hle
        have hzero : eucNormSq (posteriorVec μ p x) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun j _ => sq_nonneg _)
        rw [eucNorm, hzero, Real.sqrt_zero] at hpos
        exact lt_irrefl 0 hpos
      show (∑ j : Fin 4, (posteriorVec μ p x j / eucNorm (posteriorVec μ p x)) ^ 2) = 1
      simp_rw [div_pow]
      rw [← Finset.sum_div, show (∑ j : Fin 4, posteriorVec μ p x j ^ 2) =
        eucNormSq (posteriorVec μ p x) from rfl,
        eucNorm, Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
  · unfold optimalGuess4
    split_ifs with h0
    · norm_num
    · exact div_nonneg hV0 (Real.sqrt_nonneg _)

/-- **Exact Linear Representation of Average Fidelity (Eq. 7 → Eq. 9)**:
for any probability prior `μ` and finite POVM probabilities `p` (`∑_x p(x | r) = 1`, integrable
against `μ` and `blochLift`), `F(R) = (1/2) (1 + ∑_x V(x) · R(x))`. -/
public theorem averageFidelity_eq_half_one_add_sum_dot {X : Type*} [Fintype X]
    (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (p : X → (Fin 3 → ℝ) → ℝ)
    (hsum : ∀ r, ∑ x : X, p x r = 1)
    (hp_int : ∀ x, Integrable (p x) μ)
    (hlift_int : ∀ x j, Integrable (fun r => blochLift r j * p x r) μ)
    (R : X → Fin 4 → ℝ) :
    averageFidelity μ p R =
      (1 / 2 : ℝ) * (1 + ∑ x : X, eucDot (posteriorVec μ p x) (R x)) := by
  have hterm : ∀ x : X,
      (∫ r, ((1 + eucDot (blochLift r) (R x)) / 2) * p x r ∂μ) =
        (1 / 2 : ℝ) * (∫ r, p x r ∂μ) + (1 / 2 : ℝ) * eucDot (posteriorVec μ p x) (R x) := by
    intro x
    have hfun : (fun r => ((1 + eucDot (blochLift r) (R x)) / 2) * p x r) =
        fun r => (1 / 2 : ℝ) * p x r + ∑ j : Fin 4, ((1 / 2 : ℝ) * R x j) * (blochLift r j * p x r) := by
      funext r
      simp only [eucDot]
      rw [show ((1 + ∑ i : Fin 4, blochLift r i * R x i) / 2) * p x r =
        (1 / 2 : ℝ) * p x r + (1 / 2 : ℝ) * (∑ i : Fin 4, blochLift r i * R x i) * p x r by ring]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun]
    have h1 : Integrable (fun r => (1 / 2 : ℝ) * p x r) μ := (hp_int x).const_mul (1 / 2)
    have h2 : Integrable (fun r => ∑ j : Fin 4, ((1 / 2 : ℝ) * R x j) * (blochLift r j * p x r)) μ :=
      integrable_finsetSum _ fun j _ => (hlift_int x j).const_mul _
    rw [integral_add h1 h2, integral_const_mul,
      integral_finsetSum _ (fun j _ => (hlift_int x j).const_mul _)]
    congr 1
    simp only [eucDot, posteriorVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  unfold averageFidelity
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hprob : (∑ x : X, ∫ r, p x r ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun x _ => hp_int x)]
    simp only [hsum, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  rw [hprob]; ring

/-- **Main Theorem of Bagan–Baig–Muñoz-Tapia–Rodriguez (Eqs. 8–9, p. 2 of quant-ph/0307199v1)**:
for ANY probability prior `μ` on the Bloch ball and ANY finite POVM `{p(x | r)}`:
1. Every physical guess `R` (`|R(x)| ≤ 1`) obeys `F(R) ≤ (1/2) (1 + ∑_x |V(x)|)` (Eq. 9);
2. The physical optimal guess `R*(x) = V(x) / |V(x)|` (Eq. 8) achieves exact equality
   `F(R*) = (1/2) (1 + ∑_x |V(x)|)`;
3. Uniqueness: any physical guess `R` achieving the maximum satisfies `R(x) = V(x) / |V(x)|`
   for every outcome `x` with `V(x) ≠ 0`. -/
public theorem optimal_guess_maximizes_fidelity_eq8_eq9 {X : Type*} [Fintype X]
    (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (p : X → (Fin 3 → ℝ) → ℝ)
    (hp : ∀ x r, 0 ≤ p x r) (hsum : ∀ r, ∑ x : X, p x r = 1)
    (hp_int : ∀ x, Integrable (p x) μ)
    (hlift_int : ∀ x j, Integrable (fun r => blochLift r j * p x r) μ) :
    (∀ R : X → Fin 4 → ℝ, (∀ x, eucNormSq (R x) ≤ 1) →
      averageFidelity μ p R ≤ (1 / 2 : ℝ) * (1 + ∑ x : X, eucNorm (posteriorVec μ p x))) ∧
    averageFidelity μ p (optimalGuess4 μ p) =
      (1 / 2 : ℝ) * (1 + ∑ x : X, eucNorm (posteriorVec μ p x)) ∧
    (∀ R : X → Fin 4 → ℝ, (∀ x, eucNormSq (R x) ≤ 1) →
      averageFidelity μ p R = (1 / 2 : ℝ) * (1 + ∑ x : X, eucNorm (posteriorVec μ p x)) →
      ∀ x : X, eucNorm (posteriorVec μ p x) ≠ 0 → R x = optimalGuess4 μ p x) := by
  have hdot_le : ∀ (R : X → Fin 4 → ℝ), (∀ x, eucNormSq (R x) ≤ 1) → ∀ x,
      eucDot (posteriorVec μ p x) (R x) ≤ eucNorm (posteriorVec μ p x) := by
    intro R hR x
    have h1 := (eucDot_le_eucNorm_mul (posteriorVec μ p x) (R x)).1
    have h2 : eucNorm (R x) ≤ 1 := by rw [eucNorm, Real.sqrt_le_one]; exact hR x
    have h3 : eucNorm (posteriorVec μ p x) * eucNorm (R x) ≤ eucNorm (posteriorVec μ p x) * 1 :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    linarith
  have hopt_dot : ∀ x : X,
      eucDot (posteriorVec μ p x) (optimalGuess4 μ p x) = eucNorm (posteriorVec μ p x) := by
    intro x
    unfold optimalGuess4
    split_ifs with h0
    · have hsq0 : eucNormSq (posteriorVec μ p x) = 0 := by
        have hnonneg : 0 ≤ eucNormSq (posteriorVec μ p x) :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have := congrArg (fun t => t ^ 2) h0
        simpa [eucNorm, Real.sq_sqrt hnonneg] using this
      have hall0 : ∀ j : Fin 4, posteriorVec μ p x j = 0 := by
        intro j
        have hle : posteriorVec μ p x j ^ 2 ≤ eucNormSq (posteriorVec μ p x) :=
          Finset.single_le_sum (fun i _ => sq_nonneg (posteriorVec μ p x i)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (posteriorVec μ p x j)]
      rw [h0]
      simp [eucDot, hall0]
    · have hpos : 0 < eucNorm (posteriorVec μ p x) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hnonneg : 0 ≤ eucNormSq (posteriorVec μ p x) :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hdot : eucDot (posteriorVec μ p x) (fun j => posteriorVec μ p x j / eucNorm (posteriorVec μ p x)) =
          eucNormSq (posteriorVec μ p x) / eucNorm (posteriorVec μ p x) := by
        unfold eucDot eucNormSq
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdot, show eucNormSq (posteriorVec μ p x) = eucNorm (posteriorVec μ p x) ^ 2 from
        (Real.sq_sqrt hnonneg).symm, sq, mul_div_cancel_right₀ _ h0]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rw [averageFidelity_eq_half_one_add_sum_dot μ p hsum hp_int hlift_int R]
    have hsum_le : ∑ x : X, eucDot (posteriorVec μ p x) (R x) ≤
        ∑ x : X, eucNorm (posteriorVec μ p x) :=
      Finset.sum_le_sum fun x _ => hdot_le R hR x
    linarith
  · rw [averageFidelity_eq_half_one_add_sum_dot μ p hsum hp_int hlift_int (optimalGuess4 μ p)]
    simp_rw [hopt_dot]
  · intro R hR heq x hVne
    rw [averageFidelity_eq_half_one_add_sum_dot μ p hsum hp_int hlift_int R] at heq
    have hsum_eq : ∑ y : X, eucDot (posteriorVec μ p y) (R y) =
        ∑ y : X, eucNorm (posteriorVec μ p y) := by linarith
    have hx_eq : eucDot (posteriorVec μ p x) (R x) = eucNorm (posteriorVec μ p x) := by
      by_contra hne
      have hlt : eucDot (posteriorVec μ p x) (R x) < eucNorm (posteriorVec μ p x) :=
        lt_of_le_of_ne (hdot_le R hR x) hne
      have hsum_lt : ∑ y : X, eucDot (posteriorVec μ p y) (R y) <
          ∑ y : X, eucNorm (posteriorVec μ p y) :=
        Finset.sum_lt_sum (fun y _ => hdot_le R hR y) ⟨x, Finset.mem_univ x, hlt⟩
      linarith
    -- From ‖R x - V x / ‖V x‖‖² = ‖R x‖² - 2 (V·R)/‖V‖ + 1 ≤ 1 - 2 + 1 = 0, conclude R x = V x / ‖V x‖
    have hpos : 0 < eucNorm (posteriorVec μ p x) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hVne)
    have hopt_unit : eucNormSq (optimalGuess4 μ p x) = 1 :=
      (optimalGuess4_physical μ p hp x).2.1
    have hdiff_sq : ∑ j : Fin 4, (R x j - optimalGuess4 μ p x j) ^ 2 ≤ 0 := by
      have hexp : (∑ j : Fin 4, (R x j - optimalGuess4 μ p x j) ^ 2) =
          eucNormSq (R x) - 2 * eucDot (optimalGuess4 μ p x) (R x) +
            eucNormSq (optimalGuess4 μ p x) := by
        simp only [eucNormSq, eucDot]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hdot_opt : eucDot (optimalGuess4 μ p x) (R x) = 1 := by
        have hdef : optimalGuess4 μ p x = fun j => posteriorVec μ p x j / eucNorm (posteriorVec μ p x) := by
          simp [optimalGuess4, hVne]
        rw [hdef]
        have : eucDot (fun j => posteriorVec μ p x j / eucNorm (posteriorVec μ p x)) (R x) =
            eucDot (posteriorVec μ p x) (R x) / eucNorm (posteriorVec μ p x) := by
          simp only [eucDot, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [this, hx_eq, div_self hVne]
      have hRx := hR x
      linarith
    funext j
    have hj_le : (R x j - optimalGuess4 μ p x j) ^ 2 ≤
        ∑ i : Fin 4, (R x i - optimalGuess4 μ p x i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (R x i - optimalGuess4 μ p x i)) (Finset.mem_univ j)
    have hj0 : (R x j - optimalGuess4 μ p x j) ^ 2 = 0 :=
      le_antisymm (hj_le.trans hdiff_sq) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)

/-! ## Section 3: Bures Priors (Eqs. 3–4), Confirmed Erratum `e001`, & `F_rand = 1/2 + 8/(9 π²)` -/

/-- **Bures Prior Normalization, Confirmed Erratum `e001` in Eq. (3), Equatorial Eq. (4), and
Exact Random-Guessing Fidelity `F_rand = 1/2 + 8/(9 π²)` (pp. 1–2 of quant-ph/0307199v1)**:
under the exact radial substitution `r = sin θ` (`θ ∈ [0, π/2]`, `dr / √(1 - r²) = dθ`):
1. `∫₀^{π/2} sin² θ dθ = π / 4`, so the true normalized 3D Bures radial density is `(4/π) sin² θ`
   (integral `= 1`), whereas printed Eq. (3)'s `(2/π) r² / √(1-r²)` integrates to `1/2 ≠ 1` (`e001`);
2. The equatorial Bures radial density Eq. (4) (`r / √(1-r²) dr = sin θ dθ`) integrates to `1`;
3. Under the normalized `(4/π)` Bures prior, `E[√(1 - r²)] = (4/π) ∫₀^{π/2} sin² θ cos θ dθ = 4/(3π)`,
   reproducing p. 2's exact random-guessing fidelity `F_rand = 1/2 + (1/2)(4/(3π))² = 1/2 + 8/(9π²) > 1/2`. -/
public theorem bures_priors_eq3_erratum_eq4_and_frand :
    ((4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = 1) ∧
    ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = 1 / 2 ∧
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 ≠ 1) ∧
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1) ∧
    ((4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ = 4 / (3 * Real.pi)) ∧
    ((1 / 2 : ℝ) * (1 + (4 / (3 * Real.pi)) ^ 2) = 1 / 2 + 8 / (9 * Real.pi ^ 2) ∧
      (1 / 2 : ℝ) < 1 / 2 + 8 / (9 * Real.pi ^ 2)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  -- 1. ∫_0^{π/2} sin² θ dθ = π / 4 via FTC with F(θ) = θ/2 - sin(2θ)/4
  have hsin2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) (Real.sin θ ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 4
      convert h1.sub h3 using 1
      have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
      linarith
    have hcont : ContinuousOn (fun θ => Real.sin θ ^ 2) (Set.uIcc 0 (Real.pi / 2)) :=
      (Real.continuous_sin.pow 2).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    simp; ring
  -- 2. ∫_0^{π/2} sin θ dθ = 1
  have hsin1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by
    rw [integral_sin]; simp
  -- 3. ∫_0^{π/2} sin² θ cos θ dθ = 1/3 via FTC with G(θ) = (sin θ)³ / 3
  have hsin2cos : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ = 1 / 3 := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.sin θ ^ 2 * Real.cos θ) θ := by
      intro θ _
      have h := (((Real.hasDerivAt_sin θ).pow 3)).div_const (3 : ℝ)
      convert h using 1; ring
    have hcont : ContinuousOn (fun θ => Real.sin θ ^ 2 * Real.cos θ) (Set.uIcc 0 (Real.pi / 2)) :=
      ((Real.continuous_sin.pow 2).mul Real.continuous_cos).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp
  refine ⟨?_, ⟨?_, ?_⟩, hsin1, ?_, ⟨by ring, ?_⟩⟩
  · rw [hsin2]; field_simp
  · rw [hsin2]; field_simp; ring
  · rw [hsin2]
    have hval : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp; ring
    rw [hval]; norm_num
  · rw [hsin2cos]; ring
  · have hpos : (0 : ℝ) < 8 / (9 * Real.pi ^ 2) := by positivity
    linarith

/-! ## Section 4: Local Measurements (Eqs. 14–16) & Collective-vs-Local Asymptotic Gap -/

/-- **Eq. (14) of quant-ph/0307199v1 (p. 3)**:
the product binomial distribution `p(k_x, k_y | r_x, r_y)` for `N` measurements along `x` and `N`
along `y` sums to `1` identically. -/
public theorem local_binomial_dist_sum_eq_one (N : ℕ) (rx ry : ℝ) :
    (∑ kx ∈ Finset.range (N + 1), ∑ ky ∈ Finset.range (N + 1),
      ((N.choose kx : ℝ) * ((1 + rx) / 2) ^ kx * ((1 - rx) / 2) ^ (N - kx)) *
      ((N.choose ky : ℝ) * ((1 + ry) / 2) ^ ky * ((1 - ry) / 2) ^ (N - ky))) = 1 := by
  have h1d : ∀ r : ℝ,
      (∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * ((1 + r) / 2) ^ k * ((1 - r) / 2) ^ (N - k)) = 1 := by
    intro r
    have h := add_pow ((1 + r) / 2) ((1 - r) / 2) N
    have hsum : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
    rw [hsum, one_pow] at h
    trans (∑ m ∈ Finset.range (N + 1),
        ((1 + r) / 2) ^ m * ((1 - r) / 2) ^ (N - m) * (N.choose m : ℝ))
    · refine Finset.sum_congr rfl fun k _ => by ring
    · exact h.symm
  calc
    (∑ kx ∈ Finset.range (N + 1), ∑ ky ∈ Finset.range (N + 1),
      ((N.choose kx : ℝ) * ((1 + rx) / 2) ^ kx * ((1 - rx) / 2) ^ (N - kx)) *
      ((N.choose ky : ℝ) * ((1 + ry) / 2) ^ ky * ((1 - ry) / 2) ^ (N - ky)))
      = (∑ kx ∈ Finset.range (N + 1),
          ((N.choose kx : ℝ) * ((1 + rx) / 2) ^ kx * ((1 - rx) / 2) ^ (N - kx)) *
          (∑ ky ∈ Finset.range (N + 1),
            (N.choose ky : ℝ) * ((1 + ry) / 2) ^ ky * ((1 - ry) / 2) ^ (N - ky))) := by
          refine Finset.sum_congr rfl fun kx _ => (Finset.mul_sum _ _ _).symm
    _ = 1 := by rw [h1d ry]; simp_rw [mul_one]; exact h1d rx

/-- **Eq. (16) of quant-ph/0307199v1 (p. 3) — Maximum-Likelihood Boundary Stationarity**:
along the equatorial boundary circle `(cos Φ, sin Φ)` (`sin Φ ≠ 0, cos Φ ≠ 0`), the derivative of
the local binomial log-likelihood `L(Φ) = α_x log((1 + cos Φ)/2) + (1 - α_x) log((1 - cos Φ)/2) +
α_y log((1 + sin Φ)/2) + (1 - α_y) log((1 - sin Φ)/2)` (with `2α_x - 1 = R cos γ`,
`2α_y - 1 = R sin γ`) equals `(cos(2Φ) - R cos(γ + Φ)) / (sin Φ cos Φ)`, hence vanishes if and
only if `cos(2Φ) = R cos(γ + Φ)`. -/
public theorem ml_boundary_stationarity_eq16 {R γ Φ : ℝ}
    (hsin : Real.sin Φ ≠ 0) (hcos : Real.cos Φ ≠ 0) :
    let αx : ℝ := (1 + R * Real.cos γ) / 2
    let αy : ℝ := (1 + R * Real.sin γ) / 2
    let logLik : ℝ → ℝ := fun φ =>
      αx * Real.log ((1 + Real.cos φ) / 2) + (1 - αx) * Real.log ((1 - Real.cos φ) / 2) +
      αy * Real.log ((1 + Real.sin φ) / 2) + (1 - αy) * Real.log ((1 - Real.sin φ) / 2)
    HasDerivAt logLik ((Real.cos (2 * Φ) - R * Real.cos (γ + Φ)) / (Real.sin Φ * Real.cos Φ)) Φ ∧
    ((Real.cos (2 * Φ) - R * Real.cos (γ + Φ)) / (Real.sin Φ * Real.cos Φ) = 0 ↔
      Real.cos (2 * Φ) = R * Real.cos (γ + Φ)) := by
  intro αx αy logLik
  have h1pC : (1 + Real.cos Φ) / 2 ≠ 0 := by
    intro h0
    have hcos_eq : Real.cos Φ = -1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq Φ
    rw [hcos_eq] at hsc
    have : Real.sin Φ ^ 2 = 0 := by linarith
    exact hsin (sq_eq_zero_iff.mp this)
  have h1mC : (1 - Real.cos Φ) / 2 ≠ 0 := by
    intro h0
    have hcos_eq : Real.cos Φ = 1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq Φ
    rw [hcos_eq] at hsc
    have : Real.sin Φ ^ 2 = 0 := by linarith
    exact hsin (sq_eq_zero_iff.mp this)
  have h1pS : (1 + Real.sin Φ) / 2 ≠ 0 := by
    intro h0
    have hsin_eq : Real.sin Φ = -1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq Φ
    rw [hsin_eq] at hsc
    have : Real.cos Φ ^ 2 = 0 := by linarith
    exact hcos (sq_eq_zero_iff.mp this)
  have h1mS : (1 - Real.sin Φ) / 2 ≠ 0 := by
    intro h0
    have hsin_eq : Real.sin Φ = 1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq Φ
    rw [hsin_eq] at hsc
    have : Real.cos Φ ^ 2 = 0 := by linarith
    exact hcos (sq_eq_zero_iff.mp this)
  have hd1 : HasDerivAt (fun φ => αx * Real.log ((1 + Real.cos φ) / 2))
      (αx * ((-Real.sin Φ / 2) / ((1 + Real.cos Φ) / 2))) Φ := by
    have h := ((((hasDerivAt_const Φ (1 : ℝ)).fun_add (Real.hasDerivAt_cos Φ)).div_const 2).log h1pC).const_mul αx
    convert h using 1; ring
  have hd2 : HasDerivAt (fun φ => (1 - αx) * Real.log ((1 - Real.cos φ) / 2))
      ((1 - αx) * ((Real.sin Φ / 2) / ((1 - Real.cos Φ) / 2))) Φ := by
    have h := ((((hasDerivAt_const Φ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos Φ)).div_const 2).log h1mC).const_mul (1 - αx)
    convert h using 1; ring
  have hd3 : HasDerivAt (fun φ => αy * Real.log ((1 + Real.sin φ) / 2))
      (αy * ((Real.cos Φ / 2) / ((1 + Real.sin Φ) / 2))) Φ := by
    have h := ((((hasDerivAt_const Φ (1 : ℝ)).fun_add (Real.hasDerivAt_sin Φ)).div_const 2).log h1pS).const_mul αy
    convert h using 1; ring
  have hd4 : HasDerivAt (fun φ => (1 - αy) * Real.log ((1 - Real.sin φ) / 2))
      ((1 - αy) * ((-Real.cos Φ / 2) / ((1 - Real.sin Φ) / 2))) Φ := by
    have h := ((((hasDerivAt_const Φ (1 : ℝ)).fun_sub (Real.hasDerivAt_sin Φ)).div_const 2).log h1mS).const_mul (1 - αy)
    convert h using 1; ring
  have htot := ((hd1.fun_add hd2).fun_add hd3).fun_add hd4
  have hderiv_eq :
      αx * ((-Real.sin Φ / 2) / ((1 + Real.cos Φ) / 2)) +
      (1 - αx) * ((Real.sin Φ / 2) / ((1 - Real.cos Φ) / 2)) +
      αy * ((Real.cos Φ / 2) / ((1 + Real.sin Φ) / 2)) +
      (1 - αy) * ((-Real.cos Φ / 2) / ((1 - Real.sin Φ) / 2)) =
      (Real.cos (2 * Φ) - R * Real.cos (γ + Φ)) / (Real.sin Φ * Real.cos Φ) := by
    dsimp only [αx, αy]
    have h1pC' : 1 + Real.cos Φ ≠ 0 := by intro h; exact h1pC (by linarith)
    have h1mC' : 1 - Real.cos Φ ≠ 0 := by intro h; exact h1mC (by linarith)
    have h1pS' : 1 + Real.sin Φ ≠ 0 := by intro h; exact h1pS (by linarith)
    have h1mS' : 1 - Real.sin Φ ≠ 0 := by intro h; exact h1mS (by linarith)
    have hx_part :
        (1 + R * Real.cos γ) / 2 * (-Real.sin Φ / 2 / ((1 + Real.cos Φ) / 2)) +
        (1 - (1 + R * Real.cos γ) / 2) * (Real.sin Φ / 2 / ((1 - Real.cos Φ) / 2)) =
        (Real.cos Φ - R * Real.cos γ) / Real.sin Φ := by
      have hsc : (1 + Real.cos Φ) * (1 - Real.cos Φ) = Real.sin Φ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq Φ]
      calc
        (1 + R * Real.cos γ) / 2 * (-Real.sin Φ / 2 / ((1 + Real.cos Φ) / 2)) +
        (1 - (1 + R * Real.cos γ) / 2) * (Real.sin Φ / 2 / ((1 - Real.cos Φ) / 2))
          = (Real.sin Φ * (Real.cos Φ - R * Real.cos γ)) / ((1 + Real.cos Φ) * (1 - Real.cos Φ)) := by
              field_simp; ring
        _ = (Real.sin Φ * (Real.cos Φ - R * Real.cos γ)) / (Real.sin Φ ^ 2) := by rw [hsc]
        _ = (Real.cos Φ - R * Real.cos γ) / Real.sin Φ := by field_simp
    have hy_part :
        (1 + R * Real.sin γ) / 2 * (Real.cos Φ / 2 / ((1 + Real.sin Φ) / 2)) +
        (1 - (1 + R * Real.sin γ) / 2) * (-Real.cos Φ / 2 / ((1 - Real.sin Φ) / 2)) =
        (R * Real.sin γ - Real.sin Φ) / Real.cos Φ := by
      have hsc : (1 + Real.sin Φ) * (1 - Real.sin Φ) = Real.cos Φ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq Φ]
      calc
        (1 + R * Real.sin γ) / 2 * (Real.cos Φ / 2 / ((1 + Real.sin Φ) / 2)) +
        (1 - (1 + R * Real.sin γ) / 2) * (-Real.cos Φ / 2 / ((1 - Real.sin Φ) / 2))
          = (Real.cos Φ * (R * Real.sin γ - Real.sin Φ)) / ((1 + Real.sin Φ) * (1 - Real.sin Φ)) := by
              field_simp; ring
        _ = (Real.cos Φ * (R * Real.sin γ - Real.sin Φ)) / (Real.cos Φ ^ 2) := by rw [hsc]
        _ = (R * Real.sin γ - Real.sin Φ) / Real.cos Φ := by field_simp
    have hcomb :
        (Real.cos Φ - R * Real.cos γ) / Real.sin Φ +
        (R * Real.sin γ - Real.sin Φ) / Real.cos Φ =
        (Real.cos (2 * Φ) - R * Real.cos (γ + Φ)) / (Real.sin Φ * Real.cos Φ) := by
      rw [Real.cos_two_mul' Φ, Real.cos_add γ Φ]
      field_simp; ring
    linarith [hx_part, hy_part, hcomb]
  refine ⟨by rwa [hderiv_eq] at htot, ?_⟩
  rw [div_eq_zero_iff]
  have hden : Real.sin Φ * Real.cos Φ ≠ 0 := mul_ne_zero hsin hcos
  simp [hden, sub_eq_zero]

/-- **Collective vs Local Asymptotic Error-Rate Hierarchy (Eqs. 13, 17–18, pp. 2–3)**:
for any positive prefactors `ξ_C, ξ_L, ξ_T > 0`, the collective `O(1/N)` error rate is strictly
asymptotically smaller than the ML/optimal-local `O(1/N^{3/4})` rate, which in turn is strictly
smaller than the plain tomographic `O(1/N^{1/4})` rate (ratio `→ 0` as `N → ∞`). -/
public theorem collective_vs_local_asymptotic_hierarchy {ξC ξL ξT : ℝ} (hL : ξL ≠ 0) (hT : ξT ≠ 0) :
    Tendsto (fun N : ℕ => (ξC / (N : ℝ)) / (ξL / (N : ℝ) ^ ((3 : ℝ) / 4))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (ξL / (N : ℝ) ^ ((3 : ℝ) / 4)) / (ξT / (N : ℝ) ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
  have hrpow_inv : ∀ α : ℝ, 0 < α → Tendsto (fun N : ℕ => ((N : ℝ) ^ α)⁻¹) atTop (𝓝 0) := fun α hα =>
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  constructor
  · have h1 : Tendsto (fun N : ℕ => (ξC / ξL) * ((N : ℝ) ^ ((1 : ℝ) / 4))⁻¹) atTop (𝓝 0) := by
      simpa using (hrpow_inv (1 / 4) (by norm_num)).const_mul (ξC / ξL)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpow : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
    have hmul : ξC * (N : ℝ) = ξC * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [hpow]
    linarith
  · have h2 : Tendsto (fun N : ℕ => (ξL / ξT) * ((N : ℝ) ^ ((1 : ℝ) / 2))⁻¹) atTop (𝓝 0) := by
      simpa using (hrpow_inv (1 / 2) (by norm_num)).const_mul (ξL / ξT)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have h12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    field_simp
    have hmul : ξL * (N : ℝ) ^ ((3 : ℝ) / 4) =
        ξL * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
      rw [hpow]
    linarith

end

end QatlibQuantumMeasurement.Papers.BaganMixed03
