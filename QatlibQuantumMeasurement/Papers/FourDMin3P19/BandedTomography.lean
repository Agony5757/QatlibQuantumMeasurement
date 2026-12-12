module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Papers.FourDMin3P19

@[expose] public section

/-! ## Parameter counting for the `4 d - 3` scheme -/

/-- The fixed-edition accounting of Eqs. (1)-(3): `d` canonical-basis
populations plus `3 (d - 1)` PSI projectors give `4 d - 3` measurement
outcomes. -/
public theorem measurement_budget (d : ℕ) :
    d + 3 * (d - 1) = 4 * d - 3 := by
  omega

/-- A pure qudit state modulo global phase has `2 d - 2` real parameters:
`d` complex amplitudes minus the normalisation and one global phase. -/
public theorem pure_state_parameters (d : ℕ) :
    2 * (d - 1) = 2 * d - 2 := by
  omega

/-- Eq. (2): for each `k = 1, ..., d - 1` the three PSI states supply three
projectors, hence `3 (d - 1)` interference outcomes. -/
public theorem projector_count (d : ℕ) :
    3 * (d - 1) = 3 * d - 3 := by
  omega

/-- The intermediate count after Eq. (3): the reference population `p_0` plus
the `3 (d - 1)` PSI outcomes give `3 d - 2` measurement outcomes. -/
public theorem psi_budget_with_reference (d : ℕ) (hd : 1 ≤ d) :
    1 + 3 * (d - 1) = 3 * d - 2 := by
  omega

/-- The `4 d - 3` outcomes exceed the `2 d - 2` real parameters of a pure
state, so the same data can also support the `d - 1` purity checks of
Eq. (5). -/
public theorem parameters_le_measurements (d : ℕ) :
    2 * (d - 1) ≤ 4 * d - 3 := by
  omega

/-! ## The three-step PSI phase factors and Eq. (3) -/

/-- Eq. (2): the normalisation `sqrt 2` of the PSI states. -/
public noncomputable def sqrtTwo : ℝ := Real.sqrt 2

/-- Eq. (2): `(sqrt 2)^2 = 2`. -/
public theorem sqrtTwo_sq : sqrtTwo * sqrtTwo = 2 := by
  unfold sqrtTwo
  rw [← pow_two, Real.sq_sqrt (by norm_num)]

/-- Eq. (2): `sqrt 2` is nonnegative. -/
public theorem sqrtTwo_nonneg : 0 ≤ sqrtTwo := by
  unfold sqrtTwo
  exact Real.sqrt_nonneg 2

/-- Eq. (2): `sqrt 2` is nonzero. -/
public theorem sqrtTwo_ne_zero : sqrtTwo ≠ 0 := by
  intro h
  have h2 := sqrtTwo_sq
  rw [h] at h2
  norm_num at h2

/-- Eq. (2): `sqrt 2` is positive. -/
public theorem sqrtTwo_pos : 0 < sqrtTwo :=
  lt_of_le_of_ne sqrtTwo_nonneg (Ne.symm sqrtTwo_ne_zero)

/-- Eq. (2), first PSI phase `exp (i pi / 4)`, written in the equivalent
normalisation `(1 + i) * sqrt 2 / 2`. -/
public noncomputable def phaseOne : ℂ := ((1 + Complex.I) * (sqrtTwo : ℂ)) / 2

/-- Eq. (2), second PSI phase `exp (3 i pi / 4)`, written as
`(-1 + i) * sqrt 2 / 2`. -/
public noncomputable def phaseTwo : ℂ := ((-1 + Complex.I) * (sqrtTwo : ℂ)) / 2

/-- Eq. (2), third PSI phase `exp (5 i pi / 4)`, written as
`(-1 - i) * sqrt 2 / 2`. -/
public noncomputable def phaseThree : ℂ := ((-1 - Complex.I) * (sqrtTwo : ℂ)) / 2

/-- Eq. (2)-(3): the first two PSI phase factors differ by `sqrt 2`. -/
public theorem phaseOne_sub_phaseTwo : phaseOne - phaseTwo = (sqrtTwo : ℂ) := by
  unfold phaseOne phaseTwo
  ring

/-- Eq. (2)-(3): the third and second PSI phase factors differ by
`-i sqrt 2`. -/
public theorem phaseThree_sub_phaseTwo :
    phaseThree - phaseTwo = -(Complex.I * (sqrtTwo : ℂ)) := by
  unfold phaseThree phaseTwo
  ring

/-- Eq. (3): outcome probability `p_1` for the coefficient `c_0 = a` real and
`c_k = x + i y`, using `1 / sqrt 2 = sqrt 2 / 2`. -/
public noncomputable def psiProb1 (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 + a * (x + y) * sqrtTwo / 2

/-- Eq. (3): outcome probability `p_2`. -/
public noncomputable def psiProb2 (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 + a * (y - x) * sqrtTwo / 2

/-- Eq. (3): outcome probability `p_3`. -/
public noncomputable def psiProb3 (a x y : ℝ) : ℝ :=
  (a ^ 2 + x ^ 2 + y ^ 2) / 2 - a * (x + y) * sqrtTwo / 2

/-- Eq. (3): `p_1 - p_2 = sqrt 2 * c_0 * Re(c_k)` and
`p_3 - p_2 = - sqrt 2 * c_0 * Im(c_k)` for real `c_0 = a`. -/
public theorem psi_reconstruction (a x y : ℝ) :
    psiProb1 a x y - psiProb2 a x y = sqrtTwo * a * x ∧
    psiProb3 a x y - psiProb2 a x y = -(sqrtTwo * a * y) := by
  constructor
  · simp only [psiProb1, psiProb2]
    ring
  · simp only [psiProb3, psiProb2]
    ring

/-- Eq. (3): the measured combination `(p_1 - p_2) + i (p_3 - p_2)`. -/
public noncomputable def eq3Signal (a x y : ℝ) : ℂ :=
  ((psiProb1 a x y - psiProb2 a x y : ℝ) : ℂ) +
    ((psiProb3 a x y - psiProb2 a x y : ℝ) : ℂ) * Complex.I

/-- Eq. (3): `(p_1 - p_2) + i (p_3 - p_2) = sqrt 2 * c_0 * conj (c_k)` for
real `c_0 = a` and `c_k = x + i y`. -/
public theorem eq3Signal_eq (a x y : ℝ) :
    eq3Signal a x y =
      (sqrtTwo : ℂ) * (a : ℂ) * ((x : ℂ) - (y : ℂ) * Complex.I) := by
  have h1 := (psi_reconstruction a x y).1
  have h3 := (psi_reconstruction a x y).2
  unfold eq3Signal
  rw [h1, h3]
  push_cast
  ring

/-- Eq. (3) solved for the conjugate coefficient:
`conj (c_k) = ((p_1 - p_2) + i (p_3 - p_2)) / (sqrt 2 * c_0)`. -/
public theorem eq3Signal_div (a x y : ℝ) (ha : a ≠ 0) :
    eq3Signal a x y / ((sqrtTwo : ℂ) * (a : ℂ)) =
      (x : ℂ) - (y : ℂ) * Complex.I := by
  rw [eq3Signal_eq]
  have hs : (sqrtTwo : ℂ) ≠ 0 := by
    intro h
    exact sqrtTwo_ne_zero (by exact_mod_cast h)
  have ha' : (a : ℂ) ≠ 0 := by
    intro h
    exact ha (by exact_mod_cast h)
  have hsa : (sqrtTwo : ℂ) * (a : ℂ) ≠ 0 := mul_ne_zero hs ha'
  field_simp

/-- Eq. (3) squared: `|(p_1 - p_2) + i (p_3 - p_2)|^2 = 2 c_0^2 |c_k|^2`,
the squared visibility relation used in Eq. (5). -/
public theorem eq3Signal_normSq (a x y : ℝ) :
    Complex.normSq (eq3Signal a x y) = 2 * a ^ 2 * (x ^ 2 + y ^ 2) := by
  have h1 := (psi_reconstruction a x y).1
  have h3 := (psi_reconstruction a x y).2
  unfold eq3Signal
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [h1, h3]
  have hs : sqrtTwo ^ 2 = 2 := by
    rw [pow_two]
    exact sqrtTwo_sq
  rw [← hs]
  ring

/-- Eq. (3) determines the coefficient: if two real triples `(a, x, y)` and
`(a', x', y')` with positive reference amplitudes have the same
`p_0 = a^2` and the same `p_1, p_2, p_3`, then `a = a'`, `x = x'` and
`y = y'`. -/
public theorem coefficient_uniqueness (a a' x x' y y' : ℝ)
    (ha : 0 < a) (ha' : 0 < a')
    (h0 : a ^ 2 = a' ^ 2)
    (h1 : psiProb1 a x y = psiProb1 a' x' y')
    (h2 : psiProb2 a x y = psiProb2 a' x' y')
    (h3 : psiProb3 a x y = psiProb3 a' x' y') :
    a = a' ∧ x = x' ∧ y = y' := by
  have haeq : a = a' := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq (le_of_lt ha)).symm
      _ = Real.sqrt (a' ^ 2) := by rw [h0]
      _ = a' := Real.sqrt_sq (le_of_lt ha')
  have hx0 : sqrtTwo * a * x = sqrtTwo * a' * x' := by
    calc sqrtTwo * a * x = psiProb1 a x y - psiProb2 a x y :=
          (psi_reconstruction a x y).1.symm
      _ = psiProb1 a' x' y' - psiProb2 a' x' y' := by rw [h1, h2]
      _ = sqrtTwo * a' * x' := (psi_reconstruction a' x' y').1
  have hx : x = x' := by
    rw [← haeq] at hx0
    exact mul_left_cancel₀ (mul_ne_zero sqrtTwo_ne_zero (ne_of_gt ha)) hx0
  have hy0 : sqrtTwo * a * y = sqrtTwo * a' * y' := by
    have e1 := (psi_reconstruction a x y).2
    have e3 := (psi_reconstruction a' x' y').2
    calc sqrtTwo * a * y = -(psiProb3 a x y - psiProb2 a x y) := by
          rw [e1]
          ring
      _ = -(psiProb3 a' x' y' - psiProb2 a' x' y') := by rw [h3, h2]
      _ = sqrtTwo * a' * y' := by
          rw [e3]
          ring
  have hy : y = y' := by
    rw [← haeq] at hy0
    exact mul_left_cancel₀ (mul_ne_zero sqrtTwo_ne_zero (ne_of_gt ha)) hy0
  exact ⟨haeq, hx, hy⟩

/-- The `4 d - 3` outcomes determine the pure state: if two families of
coefficients `x + i y` and `x' + i y'` share the measured reference amplitude
`a > 0` and have the same three PSI probabilities for every `k`, then they
coincide. -/
public theorem pure_state_uniqueness {d : ℕ} (a : ℝ) (ha : 0 < a)
    (x y x' y' : Fin d → ℝ)
    (h1 : ∀ k, psiProb1 a (x k) (y k) = psiProb1 a (x' k) (y' k))
    (h2 : ∀ k, psiProb2 a (x k) (y k) = psiProb2 a (x' k) (y' k))
    (h3 : ∀ k, psiProb3 a (x k) (y k) = psiProb3 a (x' k) (y' k)) :
    x = x' ∧ y = y' := by
  constructor
  · funext k
    have hk := coefficient_uniqueness a a (x k) (x' k) (y k) (y' k)
      ha ha rfl (h1 k) (h2 k) (h3 k)
    exact hk.2.1
  · funext k
    have hk := coefficient_uniqueness a a (x k) (x' k) (y k) (y' k)
      ha ha rfl (h1 k) (h2 k) (h3 k)
    exact hk.2.2

/-! ## Purity and the diagonal-band structure (Eqs. (4)-(5)) -/

/-- Eq. (1): the entries `rho_{k l} = c_k * conj (c_l)` of the rank-one
density matrix of a pure state. -/
public def pureRho {d : ℕ} (c : Fin d → ℂ) (k l : Fin d) : ℂ :=
  c k * star (c l)

/-- Eq. (1): the matrix form of the rank-one density matrix. -/
public def pureDensity {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (pureRho c)

/-- Eq. (1): the diagonal entry `rho_{k k}` is the population `|c_k|^2`. -/
public theorem pureRho_diag {d : ℕ} (c : Fin d → ℂ) (k : Fin d) :
    pureRho c k k = (Complex.normSq (c k) : ℂ) := by
  simpa [pureRho] using Complex.mul_conj (c k)

/-- Eq. (4), forward direction for a pure state:
`|rho_{k l}|^2 = |rho_{k k}| * |rho_{l l}|`. -/
public theorem pureRho_purity {d : ℕ} (c : Fin d → ℂ) (k l : Fin d) :
    Complex.normSq (pureRho c k l) =
      Complex.normSq (c k) * Complex.normSq (c l) := by
  unfold pureRho
  rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]

/-- Eq. (1): the trace of the rank-one density matrix is the total
population. -/
public theorem pureDensity_trace {d : ℕ} (c : Fin d → ℂ) :
    Matrix.trace (pureDensity c) = ∑ k : Fin d, c k * star (c k) := by
  simp [Matrix.trace, pureDensity, pureRho]

/-- Eq. (1): a normalised pure state has unit trace. -/
public theorem pureDensity_trace_one {d : ℕ} (c : Fin d → ℂ)
    (h : ∑ k : Fin d, c k * star (c k) = 1) :
    Matrix.trace (pureDensity c) = 1 := by
  rw [pureDensity_trace, h]

/-- Eqs. (4)-(5): the diagonal-band model
`rho_{k l} = m_k m_l u_k conj (u_l)` with populations `m_k^2` and phases
`u_k`. -/
public def bandRho {d : ℕ} (m : Fin d → ℝ) (u : Fin d → ℂ) (k l : Fin d) : ℂ :=
  ((m k * m l : ℝ) : ℂ) * (u k * star (u l))

/-- Eq. (4) in the diagonal-band model:
`|rho_{k l}|^2 = rho_{k k} rho_{l l}` for unit-modulus phases. -/
public theorem bandRho_purity {d : ℕ} (m : Fin d → ℝ) (u : Fin d → ℂ)
    (hu : ∀ j, Complex.normSq (u j) = 1) (k l : Fin d) :
    Complex.normSq (bandRho m u k l) = ((m k) ^ 2) * ((m l) ^ 2) := by
  unfold bandRho
  rw [Complex.normSq_mul, Complex.normSq_mul]
  rw [Complex.star_def, Complex.normSq_conj]
  rw [Complex.normSq_ofReal, hu k, hu l]
  ring

/-- Eq. (5): the band is fixed by any reference row and column,
`rho_{k k0} rho_{k0 l} = rho_{k0 k0} rho_{k l}`, so the `d - 1` checks with a
fixed `k0` determine all remaining purity equations. -/
public theorem bandRho_band {d : ℕ} (m : Fin d → ℝ) (u : Fin d → ℂ)
    (k0 k l : Fin d) :
    bandRho m u k k0 * bandRho m u k0 l =
      bandRho m u k0 k0 * bandRho m u k l := by
  unfold bandRho
  push_cast
  ring

/-! ## Counting statistics (Eqs. (6)-(7)) -/

/-- Eq. (6): probability of one detected count per pulse,
`1 - exp (-mu * p - lambda_dc)`. -/
public noncomputable def detectionProbability (mu p lam : ℝ) : ℝ :=
  1 - Real.exp (-(mu * p + lam))

/-- Eq. (7): mean number of counts in `N` pulses. -/
public noncomputable def expectedCounts (N mu p lam : ℝ) : ℝ :=
  N * detectionProbability mu p lam

/-- Eq. (6): `1 - exp (-x)` is nonnegative for `x >= 0`. -/
public theorem one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) := by
  have h : Real.exp (-x) ≤ 1 := by
    have h' : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using h'
  linarith

/-- Eq. (7): `1 - exp (-x) <= x`, the linearisation used for small mu. -/
public theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Eq. (6): the detection probability is nonnegative for physical
parameters. -/
public theorem detectionProbability_nonneg {mu p lam : ℝ} (hmu : 0 ≤ mu)
    (hp : 0 ≤ p) (hlam : 0 ≤ lam) : 0 ≤ detectionProbability mu p lam := by
  unfold detectionProbability
  exact one_sub_exp_neg_nonneg (add_nonneg (mul_nonneg hmu hp) hlam)

/-- Eq. (7): the mean count is nonnegative for physical parameters. -/
public theorem expectedCounts_nonneg {N mu p lam : ℝ} (hN : 0 ≤ N)
    (hmu : 0 ≤ mu) (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    0 ≤ expectedCounts N mu p lam := by
  unfold expectedCounts
  exact mul_nonneg hN (detectionProbability_nonneg hmu hp hlam)

/-- Eq. (7), small-mu reduction: `n <= N (mu p + lambda_dc)`. -/
public theorem expectedCounts_le_linear {N mu p lam : ℝ} (hN : 0 ≤ N) :
    expectedCounts N mu p lam ≤ N * (mu * p + lam) := by
  unfold expectedCounts detectionProbability
  exact mul_le_mul_of_nonneg_left (one_sub_exp_neg_le (mu * p + lam)) hN

/-! ## White-noise mixture (Eq. (8)) -/

/-- Eq. (8): purity `Tr (rho_w^2)` of the mixture
`(1 - lambda) |Psi><Psi| + lambda * 1 / d`, using `Tr P^2 = Tr P = 1` and
`Tr 1 = d`. -/
public noncomputable def wernerPurity (d lam : ℝ) : ℝ :=
  (1 - lam) ^ 2 + 2 * lam * (1 - lam) / d + lam ^ 2 / d

/-- Eq. (8): `P(lambda) = ((d - 1) / d) * (lambda - 1)^2 + 1 / d`. -/
public theorem wernerPurity_eq (d lam : ℝ) (hd : d ≠ 0) :
    wernerPurity d lam = ((d - 1) / d) * (lam - 1) ^ 2 + 1 / d := by
  unfold wernerPurity
  field_simp
  ring

end

end QatlibQuantumMeasurement.Papers.FourDMin3P19
