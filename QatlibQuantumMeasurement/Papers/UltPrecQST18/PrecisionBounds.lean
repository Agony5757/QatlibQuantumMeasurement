module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Attaining the ultimate precision limit in quantum state estimation

Algebraic core of Y. Yang, G. Chiribella and M. Hayashi, *Attaining the ultimate precision
limit in quantum state estimation*, arXiv:1802.07587v1.

The file records the algebraic skeleton of the precision bounds of the paper: the SLD
Fisher information of the `n`-copy model of Eq. (1); the Cauchy–Schwarz step of Eq. (10)
together with the two evaluations Eqs. (14) and (16) that yield Theorem 1, Eq. (8); the
equality case of Theorem 1; the SLD identity `J = tr(ρ L²)` of Eq. (9) for a diagonal qubit
family and for the Bloch sphere; the D-invariant two-parameter Holevo/RLD bound of
Eqs. (36)–(38); the Chebyshev tail bound behind Eq. (6); and the comparison of collective
and adaptive strategies of Section 2.
-/

namespace QatlibQuantumMeasurement.Papers.UltPrecQST18

@[expose] public section

/-- SLD Fisher information of the `n`-copy model of Eq. (1): `n` identically prepared
copies, each carrying Fisher information `J`, carry the total information `n J`. -/
public def totalFisher (J : ℝ) (n : ℕ) : ℝ := (n : ℝ) * J

/-- The Cramér–Rao bound `J⁻¹` of Theorem 1, Eq. (8), for SLD Fisher information `J`. -/
public noncomputable def mseBound (J : ℝ) : ℝ := J⁻¹

/-- Total Fisher information of an adaptive strategy whose `i`-th probe carries Fisher
information `J i`: the round-by-round version of Eq. (1). -/
public def adaptiveFisher (J : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => adaptiveFisher J n + J n

/-- Determinant `a c - b²` of the two-parameter Fisher information matrix
`!![a, b; b, c]` of Eqs. (36)–(38). -/
public def det2 (a b c : ℝ) : ℝ := a * c - b ^ 2

/-- The Holevo bound `tr(Jet₀⁻¹) = (a + c)/(a c - b²)` for a D-invariant two-parameter
model with SLD Fisher information matrix `!![a, b; b, c]`, Eqs. (36)–(38). -/
public noncomputable def holevoBound2 (a b c : ℝ) : ℝ := (a + c) / det2 a b c

/-- SLD Fisher information `tr(ρ L²)` of Eq. (9) for the diagonal qubit family
`ρ = diag(p, 1-p)` with `dρ = diag(dp, -dp)`: the SLD `L = diag(dp/p, -dp/(1-p))` gives
`p (dp/p)² + (1-p) (dp/(1-p))²`. -/
public noncomputable def sldFisherDiag (p dp : ℝ) : ℝ :=
  p * (dp / p) ^ 2 + (1 - p) * (dp / (1 - p)) ^ 2

/-- Quantum Fisher information `|dn/dθ|²` of the pure qubit family
`ρ_θ = (1 + n(θ)·σ)/2` on the Bloch sphere, Eq. (9). -/
public def blochFisher (dx dy dz : ℝ) : ℝ := dx ^ 2 + dy ^ 2 + dz ^ 2

/-- Eq. (1): adding one copy to the model adds the single-copy SLD Fisher information. -/
public theorem totalFisher_succ (J : ℝ) (n : ℕ) :
    totalFisher J (n + 1) = totalFisher J n + J := by
  unfold totalFisher
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- Eq. (1): for `J > 0` and `n > 0` the `n`-copy Fisher information is positive. -/
public theorem totalFisher_pos {J : ℝ} (hJ : 0 < J) {n : ℕ} (hn : 0 < n) :
    0 < totalFisher J n := by
  unfold totalFisher
  exact mul_pos (Nat.cast_pos.mpr hn) hJ

/-- Eq. (8) for `n` copies: the bound is `(n J)⁻¹ = n⁻¹ J⁻¹`, i.e. it scales as `1/n`. -/
public theorem mseBound_totalFisher (J : ℝ) (n : ℕ) :
    mseBound (totalFisher J n) = (n : ℝ)⁻¹ * mseBound J := by
  unfold mseBound totalFisher
  rw [mul_inv]

/-- Eq. (8) with the scaling of Section 1: the product `MSE · n` is the `n`-independent
constant `J⁻¹`. -/
public theorem mul_mseBound_totalFisher (J : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * mseBound (totalFisher J n) = mseBound J := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [mseBound_totalFisher J n, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Eq. (10): the Cauchy–Schwarz inequality for the score function bounds the MSE from
below by `N²/D`, with `N = ∫ x̂ l` and `D = ∫ l²`. -/
public theorem mse_ge_sq_div_of_cauchySchwarz {V D N : ℝ} (hD : 0 < D)
    (h : N ^ 2 ≤ V * D) : N ^ 2 / D ≤ V := by
  rw [div_le_iff₀ hD]
  exact h

/-- Theorem 1, Eq. (8): under local asymptotic covariance the MSE of the limiting
distribution is at least `J⁻¹`, where `J = tr(ρ L²)` is the SLD Fisher information of
Eq. (9). The hypothesis `1 ≤ V * J` is the combination of Eqs. (14) and (16). -/
public theorem mse_ge_inv_fisher {V J : ℝ} (hJ : 0 < J) (h : 1 ≤ V * J) :
    mseBound J ≤ V := by
  unfold mseBound
  rw [inv_eq_one_div, div_le_iff₀ hJ]
  exact h

/-- Theorem 1, equality statement: Eq. (8) is attained exactly when the limiting
distribution has variance `J⁻¹`, equivalently `V * J = 1`; this is the algebraic content
of the statement that the extremal `℘` is normal with zero mean and variance `J⁻¹`. -/
public theorem mseBound_attained_iff {V J : ℝ} (hJ : J ≠ 0) :
    V = mseBound J ↔ V * J = 1 := by
  constructor
  · intro h
    rw [h]
    unfold mseBound
    exact inv_mul_cancel₀ hJ
  · intro h
    calc V = (V * J) * J⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hJ, mul_one]
      _ = 1 * J⁻¹ := by rw [h]
      _ = mseBound J := by simp [mseBound]

/-- Eq. (16): local asymptotic covariance pins the first moment, so the difference
quotient of the mean of `℘_{t₀,x}` with respect to `x` equals `-1` at every `x ≠ 0`. -/
public theorem scoreIntegral_eq_neg_one {m : ℝ → ℝ} (hm : ∀ x, m x = m 0 - x) {x : ℝ}
    (hx : x ≠ 0) : (m x - m 0) / x = -1 := by
  have h1 : m x - m 0 = -x := by
    rw [hm x]
    ring
  rw [h1, neg_div, div_self hx]

/-- Eq. (9) for a diagonal qubit family: `tr(ρ L²)` evaluates to `dp²/p + dp²/(1-p)` for
the SLD `L = diag(dp/p, -dp/(1-p))`. -/
public theorem sldFisherDiag_eq {p dp : ℝ} (hp : p ≠ 0) (h1p : 1 - p ≠ 0) :
    sldFisherDiag p dp = dp ^ 2 / p + dp ^ 2 / (1 - p) := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h1p2 : (1 - p) ^ 2 ≠ 0 := pow_ne_zero 2 h1p
  unfold sldFisherDiag
  rw [div_pow]
  field_simp

/-- Eq. (9) for a diagonal qubit family, closed form: the SLD Fisher information is the
Bernoulli Fisher information `dp²/(p(1-p))`. -/
public theorem sldFisherDiag_eq_div {p dp : ℝ} (hp : p ≠ 0) (h1p : 1 - p ≠ 0) :
    sldFisherDiag p dp = dp ^ 2 / (p * (1 - p)) := by
  have hden : p * (1 - p) ≠ 0 := mul_ne_zero hp h1p
  rw [sldFisherDiag_eq hp h1p]
  field_simp
  ring

/-- Eq. (9) on the Bloch sphere: for `ρ_θ = (1 + n(θ)·σ)/2` the SLD Fisher information is
the squared speed `|dn/dθ|² = dx² + dy² + dz²`, which is nonnegative. -/
public theorem blochFisher_nonneg (dx dy dz : ℝ) : 0 ≤ blochFisher dx dy dz := by
  unfold blochFisher
  positivity

/-- Eqs. (36)–(38): `tr(Jet₀⁻¹) · det Jet₀ = tr Jet₀`, the two-parameter identity behind
the Holevo bound `(a + c)/(a c - b²)`. -/
public theorem holevoBound2_mul_det {a b c : ℝ} (h : det2 a b c ≠ 0) :
    holevoBound2 a b c * det2 a b c = a + c := by
  unfold holevoBound2
  exact div_mul_cancel₀ (a + c) h

/-- Eqs. (36)–(38): the Holevo bound of a positive definite two-parameter Fisher
information matrix is positive. -/
public theorem holevoBound2_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) : 0 < holevoBound2 a b c := by
  have hdet : 0 < det2 a b c := by
    unfold det2
    linarith
  unfold holevoBound2
  exact div_pos (by linarith) hdet

/-- Eqs. (36)–(38): the Holevo bound `tr(Jt₀⁻¹)` dominates the sum `1/a + 1/c` of the two
single-parameter SLD bounds, so multiparameter estimation is strictly harder when
`b ≠ 0`. -/
public theorem singleParameterBounds_le_holevo {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) : 1 / a + 1 / c ≤ holevoBound2 a b c := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hac : 0 < a * c := mul_pos ha hc
  have hac0 : a * c ≠ 0 := ne_of_gt hac
  have hdet : 0 < det2 a b c := by
    unfold det2
    linarith
  have hsum : 1 / a + 1 / c = (a + c) / (a * c) := by
    field_simp
    ring
  have hmain : (a + c) / (a * c) ≤ (a + c) / det2 a b c := by
    rw [div_le_div_iff₀ hac hdet]
    have hle : det2 a b c ≤ a * c := by
      unfold det2
      linarith [sq_nonneg b]
    exact mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ a + c)
  calc 1 / a + 1 / c = (a + c) / (a * c) := hsum
    _ ≤ (a + c) / det2 a b c := hmain
    _ = holevoBound2 a b c := rfl

/-- Eq. (6) and Section 5: a distribution with MSE `V` has tail probability at most
`V/ε²` outside a confidence interval of half-width `ε` (Chebyshev's inequality). -/
public theorem tail_le_mse_div_sq {p V eps : ℝ} (heps : 0 < eps)
    (h : p * eps ^ 2 ≤ V) : p ≤ V / eps ^ 2 := by
  rw [le_div_iff₀ (pow_pos heps 2)]
  exact h

/-- Section 2 with Eq. (1): an adaptive strategy with nonnegative per-round Fisher
information collects nonnegative total information. -/
public theorem adaptiveFisher_nonneg (J : ℕ → ℝ) (hJ : ∀ i, 0 ≤ J i) (n : ℕ) :
    0 ≤ adaptiveFisher J n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
      rw [show adaptiveFisher J (n + 1) = adaptiveFisher J n + J n from rfl]
      linarith [hJ n]

/-- Section 2 with Eq. (1): an adaptive strategy with positive per-round Fisher
information collects positive total information after any positive number of rounds. -/
public theorem adaptiveFisher_pos (J : ℕ → ℝ) (hJ : ∀ i, 0 < J i) (n : ℕ) :
    0 < adaptiveFisher J (n + 1) := by
  have hnonneg : 0 ≤ adaptiveFisher J n :=
    adaptiveFisher_nonneg J (fun i => le_of_lt (hJ i)) n
  rw [show adaptiveFisher J (n + 1) = adaptiveFisher J n + J n from rfl]
  linarith [hJ n]

/-- Section 2, collective versus adaptive: if every round of an adaptive strategy carries
at most the Fisher information `Jmax` of the best collective probe, the total information
after `n` rounds is at most the collective value `n Jmax` of Eq. (1). -/
public theorem adaptiveFisher_le_total (J : ℕ → ℝ) {Jmax : ℝ} (h : ∀ i, J i ≤ Jmax)
    (n : ℕ) : adaptiveFisher J n ≤ (n : ℝ) * Jmax := by
  induction n with
  | zero =>
      rw [show adaptiveFisher J 0 = 0 from rfl]
      simp
  | succ n ih =>
      rw [show adaptiveFisher J (n + 1) = adaptiveFisher J n + J n from rfl,
        Nat.cast_succ, add_mul, one_mul]
      linarith [h n]

/-- The scalar bound comparison in Section 2 and Eq. (8): the `n`-copy bound
`(n Jmax)⁻¹` is at most the reciprocal adaptive information if every round contributes
at most `Jmax`. -/
public theorem mseBound_collective_le_adaptive (J : ℕ → ℝ) {Jmax : ℝ} {n : ℕ}
    (hJ : ∀ i, 0 < J i) (h : ∀ i, J i ≤ Jmax) (hJmax : 0 < Jmax) (hn : 0 < n) :
    mseBound (totalFisher Jmax n) ≤ mseBound (adaptiveFisher J n) := by
  have htot : 0 < totalFisher Jmax n := totalFisher_pos hJmax hn
  have hada : 0 < adaptiveFisher J n := by
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ m => exact adaptiveFisher_pos J hJ m
  have hcmp : adaptiveFisher J n ≤ totalFisher Jmax n := by
    simpa [totalFisher] using adaptiveFisher_le_total J h n
  simpa only [mseBound, inv_eq_one_div, div_le_div_iff₀ htot hada, one_mul] using hcmp

end

end QatlibQuantumMeasurement.Papers.UltPrecQST18
