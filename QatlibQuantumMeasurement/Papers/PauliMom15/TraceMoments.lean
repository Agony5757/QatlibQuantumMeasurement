module

public import QatlibQuantumMeasurement.Papers.CSQST10.CompressedSensing

/-!
# Finite spectral contractions for noisy Pauli tomography

Equations (4), (26)–(27), and (30)–(37) of arXiv:1512.06866v1.
The centered Gaussian model enters through its diagonal covariance and its
three Wick pairings. We keep the crossing term at finite size, including
coincident indices. No semicircular law or positivity threshold is assumed.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PauliMom15

open QatlibQuantumMeasurement.Papers.CSQST10

/-- Strings of identity, X, Y and Z labels. -/
public abbrev Word (n : ℕ) := Fin n → Fin 4

variable {n : ℕ}

/-- The n-qubit Pauli product in the computational basis. -/
public noncomputable def P (a : Word n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  pauliW pauli1 a

/-- The local commutation sign is negative precisely for distinct nonidentity axes. -/
public def sign (a b : Fin 4) : ℂ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

/-- The sign accumulated over all sites of a pair of words. -/
public noncomputable def crossing (a b : Word n) : ℂ :=
  ∏ i, sign (a i) (b i)

private theorem axis_square (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    ext x y <;> rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply]

private theorem axis_swap (a b : Fin 4) :
    pauli1 a * pauli1 b = sign a b • (pauli1 b * pauli1 a) := by
  by_cases h : a = 0 ∨ b = 0 ∨ a = b
  · rw [sign, ite_eq_left h, one_smul]
    rcases h with rfl | rfl | rfl <;> simp [pauli1_zero]
  rw [sign, ite_eq_right h, neg_smul, one_smul]
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;> try exact (h (by decide)).elim
  all_goals
    ext x y
    rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;>
      simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

private theorem product_entry (a b : Word n) (x y : Fin n → Fin 2) :
    (P a * P b) x y = ∏ i, (pauli1 (a i) * pauli1 (b i)) (x i) (y i) := by
  rw [Matrix.mul_apply]
  simp only [P, pauliW, Matrix.mul_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- Every tensor Pauli word is an involution. -/
public theorem word_square (a : Word n) : P a * P a = 1 := by
  ext x y
  rw [product_entry, Matrix.one_apply]
  simp only [axis_square, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The actual matrix commutation relation follows by tensoring the single-site signs. -/
public theorem word_swap (a b : Word n) :
    P a * P b = crossing a b • (P b * P a) := by
  ext x y
  rw [product_entry, Matrix.smul_apply, product_entry]
  rw [smul_eq_mul, crossing, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [axis_swap, Matrix.smul_apply, smul_eq_mul]

/-- The alternating order is the single crossing Wick pairing. -/
public theorem crossing_trace (a b : Word n) :
    (P a * P b * P a * P b).trace = crossing a b * (2 : ℂ) ^ n := by
  rw [word_swap a b, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (P b) (P a),
    word_square a, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    ← hsInner_eq_trace, P, pauliW_pauli1_self, Fintype.card_fin]

/-- The contribution of the two noncrossing and one crossing Gaussian pairings
for each ordered pair, before division by the dimension to the fifth power. -/
public theorem wick_trace (a b : Word n) :
    (P a * P a * P b * P b).trace + (P a * P b * P b * P a).trace +
      (P a * P b * P a * P b).trace = (2 + crossing a b) * (2 : ℂ) ^ n := by
  rw [crossing_trace, word_square a, Matrix.one_mul, Matrix.mul_assoc (P a) (P b),
    word_square b, Matrix.mul_one, word_square a]
  simp [Matrix.trace_one]
  ring

/-- A word with j identity sites has variance weight 3⁻ʲ before the count factor. -/
public noncomputable def weight (a : Word n) : ℂ :=
  ∏ i, if a i = 0 then (1 : ℂ) / 3 else 1

/-- Summing the independent per-site variance weights gives the full binomial factor. -/
public theorem all_weights (n : ℕ) :
    (∑ a : Word n, weight a) = (10 / 3 : ℂ) ^ n := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin 4) => if i = 0 then (1 : ℂ) / 3 else 1)]
  have h : (∑ i : Fin 4, if i = 0 then (1 : ℂ) / 3 else 1) = 10 / 3 := by
    norm_num [Fin.sum_univ_four]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Equation (27), excluding the deterministic identity coefficient, for N
shots at each setting. This is the exact finite second moment in the model. -/
public theorem second_moment (n : ℕ) (N : ℝ) (hN : 0 < N) :
    (∑ a ∈ (Finset.univ : Finset (Word n)).erase 0, weight a / N) / 4 ^ n =
      (10 ^ n - 1 : ℂ) / (12 ^ n * N) := by
  have hw : weight (0 : Word n) = (1 / 3 : ℂ) ^ n := by simp [weight]
  rw [← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ _), all_weights, hw,
    div_pow, div_pow, one_pow, ← sub_div]
  have h : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [show (12 : ℂ) = 3 * 4 by norm_num, mul_pow]
  field_simp

/-- Centered independent covariance, with variance v at each Pauli word. -/
public noncomputable def cov (v : Word n → ℂ) (a b : Word n) : ℂ :=
  if b = a then v a else 0

/-- The three pairings of the Gaussian correlation model in SM 2.
If all labels coincide their sum gives three times the squared variance. -/
public noncomputable def wick (v : Word n → ℂ) (a b c d : Word n) : ℂ :=
  cov v a b * cov v c d + cov v a d * cov v b c + cov v a c * cov v b d

/-- Reduction of the trace expansion in Eq. (26) by diagonal covariance. -/
public theorem second_trace (v : Word n → ℂ) :
    (∑ a, ∑ b, cov v a b * (P a * P b).trace) = (∑ a, v a) * 2 ^ n := by
  simp [cov, ite_mul, word_square, Matrix.trace_one, Finset.sum_mul]

/-- Sum all four labels in Eq. (30) with the Wick kernel. Unlike the
large-dimension simplification, the finite answer retains every crossing. -/
public theorem fourth_trace (v : Word n → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, wick v a b c d * (P a * P b * P c * P d).trace) =
      ∑ a, ∑ b, v a * v b * ((2 + crossing a b) * 2 ^ n) := by
  simp only [← wick_trace]
  simp only [mul_add, wick, add_mul, Finset.sum_add_distrib]
  simp [cov, ite_mul, mul_ite, Finset.sum_ite_irrel]

/-- Before removing the constant identity coefficient, the weighted
alternating trace signs factor into a power of a single-site sum. -/
public theorem full_crossing (n : ℕ) :
    (∑ a : Word n, ∑ b : Word n, weight a * weight b * crossing a b) =
      (-8 / 9 : ℂ) ^ n := by
  let w := fun i : Fin 4 => if i = 0 then (1 : ℂ) / 3 else 1
  have h : (∑ i : Fin 4, ∑ j : Fin 4, w i * w j * sign i j) = -8 / 9 := by
    norm_num [Fin.sum_univ_four, w, sign]
  simp only [weight, crossing, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun (_ : Fin n) (i j : Fin 4) => w i * w j * sign i j)]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Excluding the identity word in both sums gives the exact finite
crossing correction before the factors N⁻² and 2⁻⁴ⁿ are applied. -/
public theorem centered_crossing (n : ℕ) :
    (∑ a ∈ (Finset.univ : Finset (Word n)).erase 0,
      ∑ b ∈ (Finset.univ : Finset (Word n)).erase 0, weight a * weight b * crossing a b) =
      (-8 / 9 : ℂ) ^ n - 2 * (10 / 9 : ℂ) ^ n + (1 / 9 : ℂ) ^ n := by
  have hw : weight (0 : Word n) = (1 / 3 : ℂ) ^ n := by simp [weight]
  have hl (a : Word n) : crossing 0 a = 1 := by simp [crossing, sign]
  have hr (a : Word n) : crossing a 0 = 1 := by simp [crossing, sign]
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
    hl, hr, mul_one, full_crossing, ← Finset.sum_mul, ← Finset.mul_sum, all_weights, hw]
  rw [show (10 / 9 : ℂ) = (10 / 3) * (1 / 3) by norm_num,
    show (1 / 9 : ℂ) = (1 / 3) * (1 / 3) by norm_num, mul_pow, mul_pow]
  ring

/-- The normalized fourth moment equals twice the squared second moment
plus a signed correction. Only that last term is discarded in the
semicircle approximation of Eq. (37). -/
public theorem finite_fourth (v : Word n → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, wick v a b c d * (P a * P b * P c * P d).trace) / (2 ^ n) ^ 5 =
      2 * ((∑ a, v a) / (2 ^ n) ^ 2) ^ 2 +
        (∑ a, ∑ b, v a * v b * crossing a b) / (2 ^ n) ^ 4 := by
  rw [fourth_trace]
  have h : (∑ a, ∑ b, v a * v b * ((2 + crossing a b) * 2 ^ n)) =
      (2 * (∑ a, v a) ^ 2 + ∑ a, ∑ b, v a * v b * crossing a b) * 2 ^ n := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [h]
  field_simp

end QatlibQuantumMeasurement.Papers.PauliMom15
