module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Online quantum state estimation via the matrix-exponentiated gradient rule

Formal companion to *Efficient online quantum state estimation using a
matrix-exponentiated gradient method* (A. Youssry, C. Ferrie and M. Tomamichel,
arXiv:1807.01852v2).

The file records the elementary identities behind Algorithm 1 and the regret
analysis of Section IV A: the squared loss (6) and its gradient (7), the
Bregman/Umegaki divergence of the cost function (8) together with its
nonnegativity and three-point identity, the exponentiated gradient update
(9)-(10), and the telescoping cumulative regret bounds of Section IV A.
-/

namespace QatlibQuantumMeasurement.Papers.OnlineQST18

@[expose] public section

/-! ## Squared loss and its gradient (Eqs. (6) and (7)) -/

/-- Eq. (6) of 1807.01852v2: the loss at time `t` is `L_t(σ) = (tr(σ X_t) − ŷ_t)^2`; the
scalar `a` stands for the Born prediction `tr(σ X_t)` and `y` for the outcome `ŷ_t`. -/
public def sqLoss (y a : ℝ) : ℝ := (a - y) ^ 2

/-- Eq. (7) of 1807.01852v2: the gradient `∇L_t = 2 (tr(σ X_t) − ŷ_t) X_t` of the squared
loss, evaluated on the scalar observable `X_t = 1`. -/
public def sqLossGrad (y a : ℝ) : ℝ := 2 * (a - y)

/-- Eq. (6) of 1807.01852v2: the squared loss is nonnegative. -/
public theorem sqLoss_nonneg (y a : ℝ) : 0 ≤ sqLoss y a := by
  unfold sqLoss
  positivity

/-- Eq. (6) of 1807.01852v2: the squared loss vanishes on its own outcome. -/
public theorem sqLoss_self (y : ℝ) : sqLoss y y = 0 := by
  unfold sqLoss
  ring

/-- Eq. (7) of 1807.01852v2: the gradient identity behind one MEG step,
`L_t(σ) − L_t(σ') = ∇L_t(σ)(σ − σ') − (σ − σ')²` in the scalar case. -/
public theorem sqLoss_grad_identity (y a u : ℝ) :
    sqLoss y a - sqLoss y u = sqLossGrad y a * (a - u) - (a - u) ^ 2 := by
  unfold sqLoss sqLossGrad
  ring

/-- Eq. (7) of 1807.01852v2: for a state (`0 ≤ a ≤ 1`) and a Pauli outcome (`−1 ≤ y ≤ 1`)
the squared-loss gradient `2 (tr(σ X_t) − ŷ_t)` is bounded by `4` in absolute value. -/
public theorem sqLoss_grad_abs_le_four (y a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy0 : -1 ≤ y) (hy1 : y ≤ 1) : |sqLossGrad y a| ≤ 4 := by
  unfold sqLossGrad
  rw [abs_le]
  constructor <;> linarith

/-- Eq. (7) of 1807.01852v2: the squared-loss gradient is bounded by `16` in square, the
form in which the gradient bound enters the cumulative regret inequality. -/
public theorem sqLoss_grad_sq_le_sixteen (y a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy0 : -1 ≤ y) (hy1 : y ≤ 1) : (sqLossGrad y a) ^ 2 ≤ 16 := by
  have h : |sqLossGrad y a| ≤ 4 := sqLoss_grad_abs_le_four y a ha0 ha1 hy0 hy1
  have hsq : (sqLossGrad y a) ^ 2 = |sqLossGrad y a| ^ 2 := by rw [sq_abs]
  rw [hsq]
  nlinarith [abs_nonneg (sqLossGrad y a), h]

/-- Section IV A of 1807.01852v2: telescoping identity for the squared-distance potential,
`(a − u)² − ((a − ηg) − u)² = 2 η (a − u) g − η² g²`, for one gradient step. -/
public theorem sqPotential_telescope (a u eta g : ℝ) :
    (a - u) ^ 2 - ((a - eta * g) - u) ^ 2 = 2 * eta * (a - u) * g - eta ^ 2 * g ^ 2 := by
  ring

/-- Section IV A of 1807.01852v2: one-step regret inequality for the squared loss,
`2 η (L_t(ρ̂_t) − L_t(ρ)) ≤ (ρ̂_t − ρ)² − (ρ̂_{t+1} − ρ)² + η² ‖∇L_t‖²`, obtained from the
gradient identity (7) and the telescoping potential. -/
public theorem sqLoss_step_regret_bound (y a u eta : ℝ) (heta : 0 ≤ eta) :
    2 * eta * (sqLoss y a - sqLoss y u) ≤
      (a - u) ^ 2 - ((a - eta * sqLossGrad y a) - u) ^ 2
        + eta ^ 2 * (sqLossGrad y a) ^ 2 := by
  have hdiff : ((a - u) ^ 2 - ((a - eta * sqLossGrad y a) - u) ^ 2
        + eta ^ 2 * (sqLossGrad y a) ^ 2)
      - 2 * eta * (sqLoss y a - sqLoss y u) = 2 * eta * (a - u) ^ 2 := by
    unfold sqLoss sqLossGrad
    ring
  have hnn : 0 ≤ 2 * eta * (a - u) ^ 2 := by
    have h2 : 0 ≤ 2 * eta := by linarith
    exact mul_nonneg h2 (sq_nonneg (a - u))
  linarith

/-! ## Cumulative regret (Section IV A) -/

/-- Section IV A of 1807.01852v2: the cumulative regret `R_n = ∑_{t<n} (L_t(ρ̂_t) − L_t(ρ))`,
written as a recursive prefix sum. -/
public def regret (L : ℕ → ℝ → ℝ) (w : ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => regret L w u n + (L n (w n) - L n u)

/-- Section IV A of 1807.01852v2: the accumulated squared gradient norms
`∑_{t<n} ‖∇L_t(ρ̂_t)‖²` that appear in the regret bound. -/
public def gradSqSum (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => gradSqSum g n + (g n) ^ 2

/-- Section IV A of 1807.01852v2: the squared-distance potential telescopes along the MEG
trajectory, giving `2 η R_n ≤ (ρ̂_0 − ρ)² − (ρ̂_n − ρ)² + η² ∑_{t<n} ‖∇L_t‖²`. -/
public theorem regret_telescope_bound (y w : ℕ → ℝ) (u eta : ℝ) (heta : 0 ≤ eta)
    (hupd : ∀ t : ℕ, w (t + 1) = w t - eta * sqLossGrad (y t) (w t)) (n : ℕ) :
    2 * eta * regret (fun t a => sqLoss (y t) a) w u n
      ≤ (w 0 - u) ^ 2 - (w n - u) ^ 2
        + eta ^ 2 * gradSqSum (fun t => sqLossGrad (y t) (w t)) n := by
  induction n with
  | zero => simp [regret, gradSqSum]
  | succ n ih =>
      have hstep := sqLoss_step_regret_bound (y n) (w n) u eta heta
      rw [← hupd n] at hstep
      simp only [regret, gradSqSum]
      nlinarith [ih, hstep]

/-- Section IV A of 1807.01852v2: dropping the final squared-distance term gives the
cumulative regret bound `2 η R_n ≤ (ρ̂_0 − ρ)² + η² ∑_{t<n} ‖∇L_t‖²`. -/
public theorem regret_bound (y w : ℕ → ℝ) (u eta : ℝ) (heta : 0 ≤ eta)
    (hupd : ∀ t : ℕ, w (t + 1) = w t - eta * sqLossGrad (y t) (w t)) (n : ℕ) :
    2 * eta * regret (fun t a => sqLoss (y t) a) w u n
      ≤ (w 0 - u) ^ 2 + eta ^ 2 * gradSqSum (fun t => sqLossGrad (y t) (w t)) n := by
  have h := regret_telescope_bound y w u eta heta hupd n
  have hsq : 0 ≤ (w n - u) ^ 2 := sq_nonneg _
  linarith

/-- Section IV A of 1807.01852v2: for states and Pauli outcomes the accumulated squared
gradients grow at most linearly, `∑_{t<n} ‖∇L_t‖² ≤ 16 n`. -/
public theorem gradSqSum_le_sixteen_mul (y w : ℕ → ℝ)
    (ha0 : ∀ t, 0 ≤ w t) (ha1 : ∀ t, w t ≤ 1) (hy0 : ∀ t, -1 ≤ y t) (hy1 : ∀ t, y t ≤ 1)
    (n : ℕ) :
    gradSqSum (fun t => sqLossGrad (y t) (w t)) n ≤ 16 * (n : ℝ) := by
  induction n with
  | zero => simp [gradSqSum]
  | succ n ih =>
      have hstep : (sqLossGrad (y n) (w n)) ^ 2 ≤ 16 :=
        sqLoss_grad_sq_le_sixteen (y n) (w n) (ha0 n) (ha1 n) (hy0 n) (hy1 n)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      simp only [gradSqSum, hcast]
      nlinarith [ih, hstep]

/-- Section IV A of 1807.01852v2: cumulative regret bound with bounded gradients,
`2 η R_n ≤ (ρ̂_0 − ρ)² + 16 η² n`. -/
public theorem regret_bound_of_bounded_grad (y w : ℕ → ℝ) (u eta : ℝ) (heta : 0 ≤ eta)
    (hupd : ∀ t : ℕ, w (t + 1) = w t - eta * sqLossGrad (y t) (w t))
    (ha0 : ∀ t, 0 ≤ w t) (ha1 : ∀ t, w t ≤ 1) (hy0 : ∀ t, -1 ≤ y t) (hy1 : ∀ t, y t ≤ 1)
    (n : ℕ) :
    2 * eta * regret (fun t a => sqLoss (y t) a) w u n
      ≤ (w 0 - u) ^ 2 + eta ^ 2 * (16 * (n : ℝ)) := by
  have h := regret_bound y w u eta heta hupd n
  have hg := gradSqSum_le_sixteen_mul y w ha0 ha1 hy0 hy1 n
  have hmul : eta ^ 2 * gradSqSum (fun t => sqLossGrad (y t) (w t)) n
      ≤ eta ^ 2 * (16 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hg (sq_nonneg eta)
  linarith

/-! ## Bregman divergence and Umegaki relative entropy (Eq. (8)) -/

/-- Eq. (8) of 1807.01852v2: the Bregman divergence
`D_f(x, y) = f(x) − f(y) − f'(y)(x − y)`; for `f(p) = p log p − p` and `f' = log` this is
Umegaki's relative entropy `tr(ρ log ρ − ρ log σ)` in the commuting case. -/
public def bregman (f f' : ℝ → ℝ) (x y : ℝ) : ℝ := f x - f y - f' y * (x - y)

/-- Eq. (8) of 1807.01852v2: the Bregman divergence of a point with itself vanishes. -/
public theorem bregman_self (f f' : ℝ → ℝ) (x : ℝ) : bregman f f' x x = 0 := by
  unfold bregman
  ring

/-- Eq. (8) of 1807.01852v2: nonnegativity of the Bregman divergence, equivalently of the
Umegaki relative entropy `D(ρ‖σ) ≥ 0`, follows from the supporting-hyperplane inequality
for the generating convex function. -/
public theorem bregman_nonneg (f f' : ℝ → ℝ)
    (hconv : ∀ x y : ℝ, f y + f' y * (x - y) ≤ f x) (x y : ℝ) :
    0 ≤ bregman f f' x y := by
  unfold bregman
  linarith [hconv x y]

/-- The three-point identity behind Eq. (9) of 1807.01852v2 (cf. Appendix A of [TRW05]):
`D_f(x, y) = D_f(x, z) + D_f(z, y) + (f'(z) − f'(y))(x − z)`. -/
public theorem bregman_three_point (f f' : ℝ → ℝ) (x y z : ℝ) :
    bregman f f' x y = bregman f f' x z + bregman f f' z y + (f' z - f' y) * (x - z) := by
  unfold bregman
  ring

/-- The negative entropy `f(p) = p log p − p` generating the relative entropy of Eq. (8) of
1807.01852v2, whose gradient is `log`. -/
public noncomputable def negEntropy (p : ℝ) : ℝ := p * Real.log p - p

/-- Eq. (8) of 1807.01852v2: the Bregman divergence of the negative entropy is
`p log(p/q) − (p − q)`, the commuting-case Umegaki relative entropy `D(p‖q)`. -/
public theorem bregman_negEntropy_eq (p q : ℝ) :
    bregman negEntropy Real.log p q = p * (Real.log p - Real.log q) - (p - q) := by
  unfold bregman negEntropy
  ring

/-- Eq. (8) of 1807.01852v2: the diagonal relative entropy `D(p‖q) = p (log p − log q)`,
the restriction of `D(ρ‖σ) = tr(ρ log ρ − ρ log σ)` to commuting states. -/
public noncomputable def relEntropyDiag (p q : ℝ) : ℝ := p * (Real.log p - Real.log q)

/-- Eq. (8) of 1807.01852v2 (Gibbs' inequality): the relative entropy dominates the `L¹`
distance, `D(p‖q) ≥ p − q`, hence is nonnegative. -/
public theorem relEntropyDiag_sub_self_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ relEntropyDiag p q - (p - q) := by
  have hqp : 0 < q / p := div_pos hq hp
  have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos hqp
  have hpq : p * (q / p) = q := by
    rw [← mul_div_assoc, mul_comm p q, mul_div_assoc, div_self hp.ne', mul_one]
  have hmul : p * Real.log (q / p) ≤ q - p := by
    have h := mul_le_mul_of_nonneg_left hlog hp.le
    rw [mul_sub, mul_one, hpq] at h
    linarith
  have hmaineq : p * (Real.log p - Real.log q) = - (p * Real.log (q / p)) := by
    have h2 : Real.log (q / p) = Real.log q - Real.log p := Real.log_div hq.ne' hp.ne'
    rw [h2]
    ring
  unfold relEntropyDiag
  rw [hmaineq]
  linarith

/-- Prefix sums `∑_{i<n} p i`, used to state normalization of the diagonal of a state. -/
public def sumPrefix (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumPrefix p n + p n

/-- Eq. (8) of 1807.01852v2: the commuting-case relative entropy of the first `n` diagonal
entries, `∑_{i<n} p i (log p i − log q i)`. -/
public noncomputable def relEntropyPrefix (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => relEntropyPrefix p q n + p n * (Real.log (p n) - Real.log (q n))

/-- Eq. (8) of 1807.01852v2 (Gibbs' inequality for diagonal states): if two diagonal
distributions have equal total mass on every prefix, then
`∑_{i<n} p i (log p i − log q i) ≥ 0`, the commuting-case form of `D(ρ‖σ) ≥ 0`. -/
public theorem relEntropyPrefix_nonneg (p q : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hnorm : ∀ n, sumPrefix p n = sumPrefix q n) (n : ℕ) :
    0 ≤ relEntropyPrefix p q n := by
  have hmain : ∀ m : ℕ, sumPrefix p m - sumPrefix q m ≤ relEntropyPrefix p q m := by
    intro m
    induction m with
    | zero => simp [sumPrefix, relEntropyPrefix]
    | succ m ih =>
        have hg : p m - q m ≤ p m * (Real.log (p m) - Real.log (q m)) := by
          have h := relEntropyDiag_sub_self_nonneg (p m) (q m) (hp m) (hq m)
          unfold relEntropyDiag at h
          linarith
        simp only [sumPrefix, relEntropyPrefix]
        linarith
  have h := hmain n
  have hz : sumPrefix p n = sumPrefix q n := hnorm n
  linarith

/-! ## The MEG cost function and exponentiated update (Eqs. (8), (9) and (10)) -/

/-- Eq. (8) of 1807.01852v2: the online cost `D(ρ̂_{t+1}‖ρ̂_t) + η_t L_t(ρ̂_{t+1})` balancing
proximity to the previous estimate against the new loss. -/
public def megCost (D : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (eta new old : ℝ) : ℝ :=
  D new old + eta * L new

/-- Eq. (8) of 1807.01852v2: the MEG cost is nonnegative whenever the divergence and the
loss are nonnegative and the learning rate is nonnegative. -/
public theorem megCost_nonneg (D : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (eta new old : ℝ)
    (hD : 0 ≤ D new old) (hL : 0 ≤ L new) (heta : 0 ≤ eta) :
    0 ≤ megCost D L eta new old := by
  unfold megCost
  have h : 0 ≤ eta * L new := mul_nonneg heta hL
  linarith

/-- Eq. (10) of 1807.01852v2: the linearized MEG update
`ρ̂_{t+1} = exp(log ρ̂_t − η ∇L_t(ρ̂_t))` in the scalar commuting case, with `a = ρ̂_t` and
`g = ∇L_t(ρ̂_t)`; the trace normalization of Algorithm 1 is absorbed in the exponential. -/
public noncomputable def megUpdateExp (eta g a : ℝ) : ℝ := Real.exp (Real.log a - eta * g)

/-- Eq. (10) of 1807.01852v2: the exponentiated update is strictly positive, so a positive
definite estimate stays positive definite. -/
public theorem megUpdateExp_pos (eta g a : ℝ) : 0 < megUpdateExp eta g a := by
  unfold megUpdateExp
  exact Real.exp_pos _

/-- Eq. (9) of 1807.01852v2: the exponentiated update reproduces the stationarity
condition `log ρ̂_{t+1} = log ρ̂_t − η ∇L_t(ρ̂_t)` for the negative entropy, whose gradient
is `log`. -/
public theorem megUpdateExp_log (eta g a : ℝ) :
    Real.log (megUpdateExp eta g a) = Real.log a - eta * g := by
  unfold megUpdateExp
  exact Real.log_exp _

/-- Eq. (10) of 1807.01852v2: a vanishing learning rate leaves the estimate fixed. -/
public theorem megUpdateExp_zero_rate (g a : ℝ) (ha : 0 < a) :
    megUpdateExp 0 g a = a := by
  unfold megUpdateExp
  rw [zero_mul, sub_zero, Real.exp_log ha]

/-- Eq. (8) of 1807.01852v2: along the exponentiated update the relative-entropy term of the
cost is `D(ρ̂_{t+1}‖ρ̂_t) = −η g ρ̂_{t+1} − (ρ̂_{t+1} − ρ̂_t)`, the value used to bound the
per-step cost. -/
public theorem bregman_megUpdateExp_eq (eta g a : ℝ) (_ha : 0 < a) :
    bregman negEntropy Real.log (megUpdateExp eta g a) a
      = - eta * g * megUpdateExp eta g a - (megUpdateExp eta g a - a) := by
  have hlog : Real.log (megUpdateExp eta g a) = Real.log a - eta * g :=
    megUpdateExp_log eta g a
  rw [bregman_negEntropy_eq, hlog]
  ring

/-! ## Matrix form of the loss and the Born-rule variance (Eqs. (4)–(7)) -/

/-- Eq. (6) of 1807.01852v2 in matrix form: `L_t(σ) = (tr(σ X_t) − ŷ_t)^2` for real
`d × d` matrices, with `X` the observable and `y` the outcome. -/
public def matLoss {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (y : ℝ)
    (sigma : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Matrix.trace (sigma * X) - y) ^ 2

/-- Eq. (6) of 1807.01852v2: the matrix squared loss is nonnegative. -/
public theorem matLoss_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (y : ℝ)
    (sigma : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matLoss X y sigma := by
  unfold matLoss
  positivity

/-- Eq. (6) of 1807.01852v2: the matrix loss vanishes exactly when the Born-rule prediction
`tr(σ X_t)` matches the outcome `ŷ_t`. -/
public theorem matLoss_eq_zero_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (y : ℝ)
    (sigma : Matrix (Fin d) (Fin d) ℝ) :
    matLoss X y sigma = 0 ↔ Matrix.trace (sigma * X) = y := by
  constructor
  · intro h
    have h1 : (Matrix.trace (sigma * X) - y) * (Matrix.trace (sigma * X) - y) = 0 := by
      simpa [matLoss, pow_two] using h
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h1)
  · intro h
    unfold matLoss
    rw [h]
    ring

/-- Eq. (7) of 1807.01852v2 in matrix form: `∇L_t = 2 (tr(σ X_t) − ŷ_t) X_t`, the gradient
of the matrix squared loss. -/
public def matGrad {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (y : ℝ)
    (sigma : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * (Matrix.trace (sigma * X) - y)) • X

/-- Eq. (7) of 1807.01852v2: the matrix gradient is the squared-loss gradient
`2 (tr(σ X_t) − ŷ_t)` times the observable `X_t`. -/
public theorem matGrad_eq_smul {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (y : ℝ)
    (sigma : Matrix (Fin d) (Fin d) ℝ) :
    matGrad X y sigma = sqLossGrad y (Matrix.trace (sigma * X)) • X := by
  unfold matGrad sqLossGrad
  rfl

/-- Eq. (5) of 1807.01852v2: with `p = (1 + y)/2` the binary variance satisfies
`4 p (1 − p) = 1 − y²`. -/
public theorem bornVariance_identity (y : ℝ) :
    4 * ((1 + y) / 2) * (1 - (1 + y) / 2) = 1 - y ^ 2 := by
  ring

/-- Eq. (5) of 1807.01852v2: the variance of the average outcome over `N` shots is
`4 p (1 − p)/N = (1 − y²)/N`. -/
public theorem bornVariance_div (y N : ℝ) (_hN : N ≠ 0) :
    4 * ((1 + y) / 2) * (1 - (1 + y) / 2) / N = (1 - y ^ 2) / N := by
  rw [bornVariance_identity]

/-! ## Log-loss gradient bound -/

/-- Logarithmic loss `ℓ(y, p) = − y log p` for a single binary outcome, the log-loss
companion of the relative-entropy term of the cost function (8) of 1807.01852v2. -/
public noncomputable def logLoss (y p : ℝ) : ℝ := - y * Real.log p

/-- The gradient of the logarithmic loss with respect to `p`. -/
public noncomputable def logLossGrad (y p : ℝ) : ℝ := - y / p

/-- Log-loss gradient bound: for `0 ≤ y ≤ 1` and `p > 0` the log-loss gradient is bounded by
`1/p`, the log-loss analogue of the squared-loss gradient bound (7) of 1807.01852v2. -/
public theorem logLoss_grad_abs_le (y p : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hp : 0 < p) :
    |logLossGrad y p| ≤ 1 / p := by
  have hnonneg : 0 ≤ y / p := div_nonneg hy0 hp.le
  have hle : y / p ≤ 1 / p := by
    have h1 : 1 / p - y / p = (1 - y) / p := by rw [← sub_div]
    have h2 : 0 ≤ (1 - y) / p := div_nonneg (by linarith) hp.le
    linarith
  have hrepr : logLossGrad y p = - (y / p) := by
    unfold logLossGrad
    rw [neg_div]
  rw [hrepr, abs_neg, abs_of_nonneg hnonneg]
  exact hle

end

end QatlibQuantumMeasurement.Papers.OnlineQST18
