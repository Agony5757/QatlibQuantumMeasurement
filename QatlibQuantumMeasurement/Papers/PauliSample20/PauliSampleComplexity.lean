module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.SchattenBounds

/-!
# Pauli measurements and sample-efficient tomography

Formal skeleton of Nengkun Yu, *Sample efficient tomography via Pauli
Measurements*, arXiv:2009.04610v2 (fixed edition).

The file collects the algebraic core of the paper: one-qubit Pauli matrices
and their Hilbert--Schmidt orthogonality, the Pauli basis expansion, the
weight-count identity behind the variance bound, the rank-`r`
trace-norm/Frobenius-norm inequality, and the sample-complexity arithmetic of
Theorem 1.
-/

namespace QatlibQuantumMeasurement.Papers.PauliSample20

@[expose] public section

/-! ## One-qubit Pauli matrices (Definition 3 display) -/

/-- The identity Pauli matrix `σ_I`. -/
public def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The Pauli matrix `σ_X`. -/
public def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ_Y`. -/
public def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σ_Z`. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The four Pauli matrices indexed by `Fin 4` as `I, X, Y, Z`. -/
public def pauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.val with
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | _ => pauliZ

/-- `σ_I² = I`. -/
public theorem pauliI_mul_self : pauliI * pauliI = 1 := by
  simp [pauliI]

/-- `σ_X² = I`, the involution property of the Pauli matrices of Definition 3. -/
public theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_Y² = I`, the involution property of the Pauli matrices of Definition 3. -/
public theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- `σ_Z² = I`, the involution property of the Pauli matrices of Definition 3. -/
public theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrix `σ_X` is traceless (Definition 3 display). -/
public theorem trace_pauliX : Matrix.trace pauliX = 0 := by
  simp [pauliX, Matrix.trace, Fin.sum_univ_two]

/-- The Pauli matrix `σ_Y` is traceless (Definition 3 display). -/
public theorem trace_pauliY : Matrix.trace pauliY = 0 := by
  simp [pauliY, Matrix.trace, Fin.sum_univ_two]

/-- The Pauli matrix `σ_Z` is traceless (Definition 3 display). -/
public theorem trace_pauliZ : Matrix.trace pauliZ = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

/-- Hilbert--Schmidt orthogonality of the Pauli basis:
`tr(σ_a σ_b) = 2` for `a = b` and `tr(σ_a σ_b) = 0` otherwise (Definition 3 display). -/
public theorem trace_pauli_mul (a b : Fin 4) :
    Matrix.trace (pauli a * pauli b) = if a = b then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.trace,
      Fin.sum_univ_two, Complex.I_mul_I]; try norm_num)

/-- Pauli basis expansion (Hilbert--Schmidt Parseval, one qubit):
`∑_a tr(σ_a A) σ_a = 2 A`, the expansion `ρ = ∑_P α_P P / 2^n` used in the proof
of Theorem 1. -/
public theorem pauli_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ a : Fin 4, Matrix.trace (pauli a * A) • pauli a) = (2 : ℂ) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
      Matrix.smul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Hilbert--Schmidt Parseval identity for two matrices:
`∑_a tr(σ_a A) tr(σ_a B) = 2 tr(A B)`; this is the coefficient-level identity behind
`E tr σ² − tr ρ²` in the proof of Theorem 1. -/
public theorem pauli_parseval (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ a : Fin 4, Matrix.trace (pauli a * A) * Matrix.trace (pauli a * B))
      = 2 * Matrix.trace (A * B) := by
  simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_four]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Purity via the Pauli expansion: `tr(ρ²) = (1/2) ∑_a tr(σ_a ρ)²`, the Parseval
identity used in the estimate of `E tr σ² − tr ρ²` in the proof of Theorem 1. -/
public theorem pauli_purity (rho : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (rho * rho)
      = (1 / 2 : ℂ) * ∑ a : Fin 4,
          Matrix.trace (pauli a * rho) * Matrix.trace (pauli a * rho) := by
  have h := pauli_parseval rho rho
  rw [h]
  ring

/-! ## Pauli weight and the weight-count identity -/

/-- Weight `w_P` of an `n`-qubit Pauli operator: the number of non-identity
factors (Observation 3). -/
public def pauliWeight {n : ℕ} (P : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ 0)).card

/-- The weight of an `n`-qubit Pauli operator is at most `n` (Observation 3). -/
public theorem pauliWeight_le {n : ℕ} (P : Fin n → Fin 4) : pauliWeight P ≤ n := by
  unfold pauliWeight
  calc
    ((Finset.univ : Finset (Fin n)).filter (fun i => P i ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

/-- The weight-count identity behind the variance bound of Theorem 1:
`∑_{w=0}^{n} C(n,w) 3^w (1/3)^{n-w} = (10/3)^n`. -/
public theorem sum_choose_weight_mul (n : ℕ) :
    (∑ w ∈ Finset.range (n + 1),
        (Nat.choose n w : ℝ) * 3 ^ w * (1 / 3) ^ (n - w)) = (10 / 3) ^ n := by
  have h := add_pow (3 : ℝ) (1 / 3) n
  rw [show (3 : ℝ) + 1 / 3 = 10 / 3 by norm_num] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-! ## Frobenius-to-trace-norm low-rank bounds -/

/-- Rank-`r` bound in squared form: for `r` singular values,
`(∑_{i<r} |s_i|)² ≤ r ∑_{i<r} s_i²`; this is the singular-value form of the
trace-norm/Frobenius relation used in the first step of the proof of Theorem 1. -/
public theorem trace_norm_sq_le_rank_mul_frobenius_sq (r : ℕ) (s : Fin r → ℝ) :
    (∑ i : Fin r, |s i|) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, s i ^ 2 := by
  simpa [QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne,
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwoSq, Fintype.card_fin] using
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne_sq_le_card_mul_schattenTwoSq s

/-- Rank-`r` trace-norm/Frobenius bound: `∑_{i<r} |s_i| ≤ √r · √(∑_{i<r} s_i²)`,
i.e. `‖X‖₁ ≤ √r ‖X‖₂` for a rank-`r` matrix; used for the trace-to-Frobenius step
in the proof of Theorem 1. -/
public theorem trace_norm_le_sqrt_rank_mul_frobenius (r : ℕ) (s : Fin r → ℝ) :
    (∑ i : Fin r, |s i|) ≤ Real.sqrt (r : ℝ) * Real.sqrt (∑ i : Fin r, s i ^ 2) := by
  simpa [QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne,
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwo,
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenTwoSq, Fintype.card_fin] using
    QatlibQuantumMeasurement.Concepts.SchattenBounds.schattenOne_le_sqrt_card_mul_schattenTwo s

/-- Full-rank (`d`-dimensional) trace-norm/Frobenius bound:
`∑_{i<d} |s_i| ≤ √d · √(∑_{i<d} s_i²)`, the `d = 2^n` case of the relation
`‖ρ − σ‖₁ ≤ √(2^n) ‖ρ − σ‖₂` in the proof of Theorem 1. -/
public theorem trace_norm_le_sqrt_dim_mul_frobenius (d : ℕ) (s : Fin d → ℝ) :
    (∑ i : Fin d, |s i|) ≤ Real.sqrt (d : ℝ) * Real.sqrt (∑ i : Fin d, s i ^ 2) :=
  trace_norm_le_sqrt_rank_mul_frobenius d s

/-! ## Sample-complexity arithmetic of Theorem 1 -/

/-- The repetition count `m = 16 · 10^n · log(1/δ) / (3^n ε²)` of Theorem 1,
equivalently `16 · (10/3)^n log(1/δ)/ε²`. -/
public noncomputable def pauliCopies (n : ℕ) (eps delta : ℝ) : ℝ :=
  16 * (10 : ℝ) ^ n * Real.log (1 / delta) / ((3 : ℝ) ^ n * eps ^ 2)

/-- The Frobenius error level `ε₀ = ε / √(2^n)` used for the trace-to-Frobenius step
`Pr(‖ρ − σ‖₁ > ε) ≤ Pr(‖ρ − σ‖₂ > ε/√(2^n))` in the proof of Theorem 1. -/
public noncomputable def traceError (n : ℕ) (eps : ℝ) : ℝ :=
  eps / Real.sqrt ((2 : ℝ) ^ n)

/-- `m = 16 · (10/3)^n log(1/δ)/ε²`, the form of the measurement count displayed in
the proof of Theorem 1. -/
public theorem pauliCopies_eq_paper (n : ℕ) (eps delta : ℝ) :
    pauliCopies n eps delta
      = 16 * ((10 : ℝ) / 3) ^ n * Real.log (1 / delta) / eps ^ 2 := by
  unfold pauliCopies
  rw [div_pow]
  ring

/-- Theorem 1 bookkeeping: the total number of copies is
`m · 3^n = 16 · 10^n log(1/δ)/ε² = O(10^n log(1/δ)/ε²)`. -/
public theorem pauliCopies_mul_pauliCount (n : ℕ) (eps delta : ℝ) (heps : eps ≠ 0) :
    pauliCopies n eps delta * 3 ^ n
      = 16 * 10 ^ n * Real.log (1 / delta) / eps ^ 2 := by
  unfold pauliCopies
  field_simp

/-- `(ε/√(2^n))² = ε²/2^n`, the identity used in the McDiarmid exponent of
Theorem 1. -/
public theorem traceError_sq (n : ℕ) (eps : ℝ) :
    traceError n eps ^ 2 = eps ^ 2 / (2 : ℝ) ^ n := by
  unfold traceError
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- The McDiarmid exponent of the proof of Theorem 1 equals `log(1/δ)` at the
prescribed `m`: `m · 3^n · ε₀² / (16 · 5^n) = log(1/δ)`. -/
public theorem mcdiarmid_exponent (n : ℕ) (eps delta : ℝ) (heps : eps ≠ 0) :
    pauliCopies n eps delta * 3 ^ n * traceError n eps ^ 2 / (16 * 5 ^ n)
      = Real.log (1 / delta) := by
  unfold pauliCopies traceError
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have h10 : (10 : ℝ) ^ n = 2 ^ n * 5 ^ n := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
  field_simp
  rw [h10]
  ring

/-- `exp(−log(1/δ)) = δ` for `δ > 0`, the final step of the confidence bound of
Theorem 1. -/
public theorem exp_neg_log_one_div (delta : ℝ) (hdelta : 0 < delta) :
    Real.exp (-(Real.log (1 / delta))) = delta := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hdelta]

/-- Theorem 1 confidence bound: with `m = pauliCopies n ε δ`, the McDiarmid tail is
exactly `δ`. -/
public theorem pauli_tail_bound (n : ℕ) (eps delta : ℝ) (heps : 0 < eps)
    (hdelta : 0 < delta) :
    Real.exp (-(pauliCopies n eps delta * 3 ^ n * traceError n eps ^ 2 /
        (16 * 5 ^ n))) = delta := by
  rw [mcdiarmid_exponent n eps delta heps.ne']
  exact exp_neg_log_one_div delta hdelta

/-! ## Unbiased Pauli estimators and variance -/

/-- Linearity of expectation for a sum of `N` sign samples:
`E[∑_j Z_j] = N α` whenever every single sample has mean `α` (the identity
`E μ_P = m · 3^{n−w_P} α_P` in the proof of Theorem 1). -/
public theorem sum_samples_mean {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (N : ℕ) (Z : Fin N → ι → ℝ) (alpha : ℝ)
    (hZ : ∀ j, (∑ i, p i * Z j i) = alpha) :
    (∑ i, p i * (∑ j, Z j i)) = (N : ℝ) * alpha := by
  calc
    (∑ i, p i * (∑ j, Z j i))
        = ∑ i, ∑ j, p i * Z j i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, p i * Z j i := Finset.sum_comm
    _ = ∑ j : Fin N, alpha := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hZ j]
    _ = (N : ℝ) * alpha := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Unbiasedness of the normalized Pauli estimator: if every single-shot sign has
mean `α`, the sample mean has mean `α` (the identity `E σ = ρ` in the proof of
Theorem 1). -/
public theorem sample_mean_unbiased {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (N : ℕ) (hN : 0 < N) (Z : Fin N → ι → ℝ) (alpha : ℝ)
    (hZ : ∀ j, (∑ i, p i * Z j i) = alpha) :
    (∑ i, p i * ((∑ j, Z j i) / (N : ℝ))) = alpha := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    (∑ i, p i * ((∑ j, Z j i) / (N : ℝ)))
        = ∑ i, (p i * (∑ j, Z j i)) / (N : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_div_assoc]
    _ = (∑ i, p i * (∑ j, Z j i)) / (N : ℝ) := by
          rw [Finset.sum_div]
    _ = ((N : ℝ) * alpha) / (N : ℝ) := by
          rw [sum_samples_mean p N Z alpha hZ]
    _ = alpha := by
          field_simp

/-- Unbiasedness of the single Pauli coefficient estimator `μ_P / N_P` when
`E μ_P = N_P α_P` (the estimate `E σ = ρ` in the proof of Theorem 1). -/
public theorem pauli_estimator_unbiased {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (mu : ι → ℝ) (alpha N : ℝ) (hN : N ≠ 0)
    (hmu : (∑ i, p i * mu i) = N * alpha) :
    (∑ i, p i * (mu i / N)) = alpha := by
  calc
    (∑ i, p i * (mu i / N)) = ∑ i, (p i * mu i) / N := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_div_assoc]
    _ = (∑ i, p i * mu i) / N := by rw [Finset.sum_div]
    _ = (N * alpha) / N := by rw [hmu]
    _ = alpha := by field_simp

/-- Single-shot variance of a `±1` Pauli outcome: `E[Z²] − (E Z)² = 1 − α²`
(the variance display `1 − α_P²` in the proof of Theorem 1). -/
public theorem pauli_sign_variance {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : (∑ i, p i) = 1) (Z : ι → ℝ) (alpha : ℝ)
    (hZ : ∀ i, Z i ^ 2 = 1) :
    (∑ i, p i * Z i ^ 2) - alpha ^ 2 = 1 - alpha ^ 2 := by
  have h1 : (∑ i, p i * Z i ^ 2) = ∑ i, p i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hZ i, mul_one]
  rw [h1, hp]

/-- Variance of the Pauli estimator: with `N` samples whose second moment is
`N(1 − α²) + N²α²`, the normalized second moment minus `α²` is `(1 − α²)/N`,
i.e. `E[μ_P²]/(m²9^{n−w_P}) − α_P² = (1 − α_P²)/(m·3^{n−w_P})` in the proof of
Theorem 1. -/
public theorem pauli_estimator_variance (N alpha secondMoment : ℝ) (hN : N ≠ 0)
    (h2 : secondMoment = N * (1 - alpha ^ 2) + N ^ 2 * alpha ^ 2) :
    secondMoment / N ^ 2 - alpha ^ 2 = (1 - alpha ^ 2) / N := by
  rw [h2]
  field_simp
  ring

/-- The two-outcome Pauli distribution has probabilities `(1 + t)/2` and
`(1 − t)/2`, which sum to one (`Pr(Z = ±1) = (1 ± tr(ρP))/2` in the proof of
Theorem 1). -/
public theorem pauli_sign_probabilities (t : ℝ) :
    (1 + t) / 2 + (1 - t) / 2 = 1 := by
  ring

/-- The mean of the two-outcome Pauli distribution is `t`
(`Pr(Z = ±1) = (1 ± tr(ρP))/2` in the proof of Theorem 1). -/
public theorem pauli_sign_mean (t : ℝ) :
    ((1 + t) / 2) * 1 + ((1 - t) / 2) * (-1) = t := by
  ring

/-- Trace-error from Frobenius-error step of the proof of Theorem 1: if
`a ≤ √d · b` and `b ≤ ε/√d`, then `a ≤ ε`. -/
public theorem trace_error_of_frobenius_error (d : ℕ) (a b eps : ℝ)
    (hd : 0 < d) (ha : a ≤ Real.sqrt (d : ℝ) * b)
    (hb : b ≤ eps / Real.sqrt (d : ℝ)) :
    a ≤ eps := by
  have hdpos : (0 : ℝ) < Real.sqrt (d : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast hd
  calc
    a ≤ Real.sqrt (d : ℝ) * b := ha
    _ ≤ Real.sqrt (d : ℝ) * (eps / Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (le_of_lt hdpos)
    _ = eps := by field_simp

/-! ## Theorem 2 scaling (Pauli-measurement upper bound) -/

/-- Sample count `10^k log(C(n,k)/δ)/ε²` of Theorem 2 for the Pauli-measurement
upper bound on quantum overlapping tomography. -/
public noncomputable def overlappingCopies (n k : ℕ) (eps delta : ℝ) : ℝ :=
  (10 : ℝ) ^ k * Real.log ((Nat.choose n k : ℝ) / delta) / eps ^ 2

end

end QatlibQuantumMeasurement.Papers.PauliSample20
