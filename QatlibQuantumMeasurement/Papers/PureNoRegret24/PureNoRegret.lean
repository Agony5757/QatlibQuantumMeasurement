module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

namespace QatlibQuantumMeasurement.Papers.PureNoRegret24

@[expose] public section

/-- Pure-state fidelity `F = |⟨ψ|φ⟩|^2`, represented by the real overlap `ov`. -/
public noncomputable def pureFidelity (ov : ℝ) : ℝ := ov ^ 2

/-- Pure-state infidelity `1 - F`, the loss in the disturbance (2) and regret (8). -/
public noncomputable def pureInfidelity (ov : ℝ) : ℝ := 1 - pureFidelity ov

/-- Pure-state trace distance `sqrt (1 - F)`, the square root of the infidelity. -/
public noncomputable def traceDistance (ov : ℝ) : ℝ := Real.sqrt (pureInfidelity ov)

/-- Per-round regret `lambda_max(rho) - p_t` of Eq. (5). -/
public noncomputable def regretTerm (lamMax p : ℝ) : ℝ := lamMax - p

/-- Per-round disturbance `2 (lambda_max - p) (lambda_max + p - 1)` of Eq. (3). -/
public noncomputable def disturbanceTerm (lamMax p : ℝ) : ℝ :=
  2 * (lamMax - p) * (lamMax + p - 1)

/-- Cumulative regret `Regret(T) = sum_{t=1}^T (lambda_max - p_t)` of Eq. (5),
written as a finite recursion. -/
public noncomputable def cumulativeRegret (lamMax : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | T + 1 => cumulativeRegret lamMax p T + regretTerm lamMax (p T)

/-- Cumulative disturbance of Eq. (3), written as a finite recursion. -/
public noncomputable def cumulativeDisturbance (lamMax : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | T + 1 => cumulativeDisturbance lamMax p T + disturbanceTerm lamMax (p T)

/-- Pure-state regret of Eq. (8), the cumulative infidelity
`sum_t (1 - F(psi, psi_t))`. -/
public noncomputable def pureCumulativeRegret (ov : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | T + 1 => pureCumulativeRegret ov T + pureInfidelity (ov T)

/-- Discrete logarithmic increment `log (t + 2) - log (t + 1)`. -/
public noncomputable def logIncrement (t : ℕ) : ℝ :=
  Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)

/-- Partial sums of `logIncrement`, telescoping to `log (T + 1)`. -/
public noncomputable def cumulativeLogIncrement : ℕ → ℝ
  | 0 => 0
  | T + 1 => cumulativeLogIncrement T + logIncrement T

/-- The `O(log^2 T)` regret envelope of Theorem 1, Eq. (10). -/
public noncomputable def logRegretBound (C : ℝ) (T : ℕ) : ℝ :=
  C * (Real.log ((T : ℝ) + 1)) ^ 2

/-- Instance-dependent regret envelope `C log(T + 1) / delta`. -/
public noncomputable def instanceRegretBound (C delta : ℝ) (T : ℕ) : ℝ :=
  C * Real.log ((T : ℝ) + 1) / delta

/-- Minimax `sqrt T` regret envelope. -/
public noncomputable def minimaxRegretBound (C : ℝ) (T : ℕ) : ℝ :=
  C * Real.sqrt (T : ℝ)

/-- Regret bound (9) for one round of adaptiveness, with exploration fraction `alpha`. -/
public noncomputable def oneRoundRegretBound (alpha T : ℝ) : ℝ :=
  alpha * T + (T - alpha * T) / (alpha * T)

/-- `F = ov^2` is nonnegative. -/
public theorem pureFidelity_nonneg (ov : ℝ) : 0 ≤ pureFidelity ov := by
  unfold pureFidelity
  exact sq_nonneg ov

/-- The infidelity `1 - F` of (2) is nonnegative for normalized overlaps. -/
public theorem pureInfidelity_nonneg {ov : ℝ} (h : ov ^ 2 ≤ 1) :
    0 ≤ pureInfidelity ov := by
  unfold pureInfidelity pureFidelity
  linarith

/-- Fidelity and infidelity sum to one. -/
public theorem pureFidelity_add_infidelity (ov : ℝ) :
    pureFidelity ov + pureInfidelity ov = 1 := by
  unfold pureInfidelity
  unfold pureFidelity
  ring

/-- Trace-distance identity `D^2 = 1 - F` for pure states. -/
public theorem traceDistance_sq_eq_pureInfidelity {ov : ℝ}
    (h : 0 ≤ pureInfidelity ov) :
    traceDistance ov ^ 2 = pureInfidelity ov := by
  unfold traceDistance
  exact Real.sq_sqrt h

/-- Pure-state trace distance is nonnegative. -/
public theorem traceDistance_nonneg (ov : ℝ) : 0 ≤ traceDistance ov := by
  unfold traceDistance
  exact Real.sqrt_nonneg _

/-- Vanishing infidelity is equivalent to full overlap, the zero-loss case of (8). -/
public theorem pureInfidelity_eq_zero_iff {ov : ℝ} (h0 : 0 ≤ ov) (h1 : ov ≤ 1) :
    pureInfidelity ov = 0 ↔ ov = 1 := by
  constructor
  · intro h
    unfold pureInfidelity pureFidelity at h
    have hsq : ov ^ 2 = 1 := by linarith
    have hle : ov * ov ≤ ov * 1 := mul_le_mul_of_nonneg_left h1 h0
    nlinarith
  · intro h
    rw [h]
    unfold pureInfidelity pureFidelity
    norm_num

/-- At zero overlap the infidelity is one. -/
public theorem pureInfidelity_zero : pureInfidelity 0 = 1 := by
  unfold pureInfidelity pureFidelity
  norm_num

/-- At full overlap the infidelity vanishes. -/
public theorem pureInfidelity_one : pureInfidelity 1 = 0 := by
  unfold pureInfidelity pureFidelity
  norm_num

/-- Eq. (3) factored through the per-round regret (5). -/
public theorem disturbanceTerm_eq_two_mul_regret_mul (lam p : ℝ) :
    disturbanceTerm lam p = 2 * regretTerm lam p * (lam + p - 1) := by
  unfold disturbanceTerm regretTerm
  ring

/-- For a pure state (`lambda_max = 1`) the disturbance term is `2 p (1 - p)`. -/
public theorem disturbanceTerm_one_eq_two_mul_p_mul_regret (p : ℝ) :
    disturbanceTerm 1 p = 2 * p * regretTerm 1 p := by
  unfold disturbanceTerm regretTerm
  ring

/-- Eq. (6), upper comparison: `Disturbance <= 2 Regret` round by round. -/
public theorem disturbanceTerm_one_le_two_mul_regret (p : ℝ) :
    disturbanceTerm 1 p ≤ 2 * regretTerm 1 p := by
  unfold disturbanceTerm regretTerm
  nlinarith [sq_nonneg (1 - p)]

/-- Eq. (6), lower comparison: for `1/2 <= p <= 1`, one round of regret is dominated
by the corresponding disturbance. -/
public theorem regretTerm_one_le_disturbanceTerm_one {p : ℝ} (h : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    regretTerm 1 p ≤ disturbanceTerm 1 p := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h2 : (1 / 2) * (1 - p) ≤ p * (1 - p) :=
    mul_le_mul_of_nonneg_right h h1
  unfold regretTerm disturbanceTerm
  nlinarith

/-- Eq. (6) at the cumulative level: `Disturbance(T) <= 2 Regret(T)`. -/
public theorem cumulativeDisturbance_one_le_two_mul_cumulativeRegret
    (p : ℕ → ℝ) (T : ℕ) :
    cumulativeDisturbance 1 p T ≤ 2 * cumulativeRegret 1 p T := by
  induction T with
  | zero => simp [cumulativeDisturbance, cumulativeRegret]
  | succ n ih =>
      change cumulativeDisturbance 1 p n + disturbanceTerm 1 (p n) ≤
        2 * (cumulativeRegret 1 p n + regretTerm 1 (p n))
      linarith [disturbanceTerm_one_le_two_mul_regret (p n)]

/-- Eq. (6) at the cumulative level, lower comparison under `1/2 <= p_t <= 1`. -/
public theorem cumulativeRegret_one_le_cumulativeDisturbance
    (p : ℕ → ℝ) (T : ℕ) (hp : ∀ t, 1 / 2 ≤ p t ∧ p t ≤ 1) :
    cumulativeRegret 1 p T ≤ cumulativeDisturbance 1 p T := by
  induction T with
  | zero => simp [cumulativeRegret, cumulativeDisturbance]
  | succ n ih =>
      change cumulativeRegret 1 p n + regretTerm 1 (p n) ≤
        cumulativeDisturbance 1 p n + disturbanceTerm 1 (p n)
      linarith [regretTerm_one_le_disturbanceTerm_one (hp n).1 (hp n).2]

/-- Eq. (8): the pure-state regret is the cumulative regret (5) at
`lambda_max = 1` with `p_t = |⟨psi|psi_t⟩|^2`. -/
public theorem pureCumulativeRegret_eq_cumulativeRegret_one
    (p : ℕ → ℝ) (T : ℕ) :
    pureCumulativeRegret p T = cumulativeRegret 1 (fun t => (p t) ^ 2) T := by
  induction T with
  | zero => simp [pureCumulativeRegret, cumulativeRegret]
  | succ n ih =>
      change pureCumulativeRegret p n + pureInfidelity (p n) =
        cumulativeRegret 1 (fun t => (p t) ^ 2) n + regretTerm 1 ((p n) ^ 2)
      simp only [ih, pureInfidelity, pureFidelity, regretTerm]

/-- The logarithmic increment is nonnegative. -/
public theorem logIncrement_nonneg (t : ℕ) : 0 ≤ logIncrement t := by
  unfold logIncrement
  have h : Real.log ((t : ℝ) + 1) ≤ Real.log ((t : ℝ) + 2) := by
    apply Real.log_le_log
    · positivity
    · linarith
  linarith

/-- Telescoping sum of the logarithmic increments:
`sum_{t<T} (log(t+2) - log(t+1)) = log(T+1)`. -/
public theorem cumulativeLogIncrement_eq (T : ℕ) :
    cumulativeLogIncrement T = Real.log ((T : ℝ) + 1) := by
  induction T with
  | zero => simp [cumulativeLogIncrement]
  | succ n ih =>
      change cumulativeLogIncrement n + logIncrement n =
        Real.log ((↑(n + 1) : ℝ) + 1)
      rw [ih]
      unfold logIncrement
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hcast]
      ring

/-- Elementary bound `log(x)^2 <= 4 x` for `x >= 1`. -/
public theorem log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have h1 : Real.log x * Real.log x ≤ (2 * Real.sqrt x) * Real.log x :=
    mul_le_mul_of_nonneg_right hlog_le hlog_nonneg
  have h2 : (2 * Real.sqrt x) * Real.log x ≤
      (2 * Real.sqrt x) * (2 * Real.sqrt x) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := by
    rw [← pow_two, Real.sq_sqrt hx0]
  calc
    (Real.log x) ^ 2 = Real.log x * Real.log x := by ring
    _ ≤ (2 * Real.sqrt x) * Real.log x := h1
    _ ≤ (2 * Real.sqrt x) * (2 * Real.sqrt x) := h2
    _ = 4 * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 4 * x := by rw [hsqrt_sq]

/-- The regret envelope (10) is nonnegative for `C >= 0`. -/
public theorem logRegretBound_nonneg {C : ℝ} (hC : 0 ≤ C) (T : ℕ) :
    0 ≤ logRegretBound C T := by
  unfold logRegretBound
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have hx : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith
  have hlog : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg hx
  exact mul_nonneg hC (sq_nonneg _)

/-- The polylogarithmic envelope (10) is bounded by a linear envelope with
constant `4`. -/
public theorem logRegretBound_le_linear {C : ℝ} (hC : 0 ≤ C) (T : ℕ) :
    logRegretBound C T ≤ 4 * C * ((T : ℝ) + 1) := by
  unfold logRegretBound
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have hx : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith
  have h := log_sq_le_four_mul hx
  have hbound : C * (Real.log ((T : ℝ) + 1)) ^ 2 ≤
      C * (4 * ((T : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h hC
  calc
    C * (Real.log ((T : ℝ) + 1)) ^ 2
        ≤ C * (4 * ((T : ℝ) + 1)) := hbound
    _ = 4 * C * ((T : ℝ) + 1) := by ring

/-- First-order logarithmic scaling: a per-round regret budget
`C (log(t+2) - log(t+1))` accumulates to `C log(T+1)`. -/
public theorem cumulativeRegret_le_log_of_budget {C : ℝ} {p : ℕ → ℝ}
    (h : ∀ t, regretTerm 1 (p t) ≤ C * logIncrement t) (T : ℕ) :
    cumulativeRegret 1 p T ≤ C * Real.log ((T : ℝ) + 1) := by
  induction T with
  | zero => simp [cumulativeRegret]
  | succ n ih =>
      change cumulativeRegret 1 p n + regretTerm 1 (p n) ≤
        C * Real.log ((↑(n + 1) : ℝ) + 1)
      have hlog : C * Real.log ((n : ℝ) + 1) + C * logIncrement n =
          C * Real.log ((n : ℝ) + 2) := by
        unfold logIncrement
        ring
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hcast]
      linarith [ih, h n, hlog]

/-- Theorem 1, Eq. (10): a per-round budget
`C log(t+2) (log(t+2) - log(t+1))` accumulates to the `O(log^2 T)` envelope
`logRegretBound C T`. -/
public theorem cumulativeRegret_le_logSq_of_budget {C : ℝ} {p : ℕ → ℝ}
    (hC : 0 ≤ C)
    (h : ∀ t, regretTerm 1 (p t) ≤
      C * Real.log ((t : ℝ) + 2) * logIncrement t) (T : ℕ) :
    cumulativeRegret 1 p T ≤ logRegretBound C T := by
  induction T with
  | zero => simp [cumulativeRegret, logRegretBound]
  | succ n ih =>
      change cumulativeRegret 1 p n + regretTerm 1 (p n) ≤
        logRegretBound C (n + 1)
      have ih' : cumulativeRegret 1 p n ≤
          C * (Real.log ((n : ℝ) + 1)) ^ 2 := by
        simpa [logRegretBound] using ih
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have ha_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := by
        apply Real.log_nonneg
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hab : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hkey : Real.log ((n : ℝ) + 1) ^ 2 +
          Real.log ((n : ℝ) + 2) * logIncrement n ≤
          Real.log ((n : ℝ) + 2) ^ 2 := by
        unfold logIncrement
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha_nonneg (sub_nonpos.mpr hab)]
      have hmain : cumulativeRegret 1 p n + regretTerm 1 (p n) ≤
          C * Real.log ((n : ℝ) + 1) ^ 2 +
            C * (Real.log ((n : ℝ) + 2) * logIncrement n) := by
        linarith [ih', h n]
      have hmul : C * (Real.log ((n : ℝ) + 1) ^ 2 +
          Real.log ((n : ℝ) + 2) * logIncrement n) ≤
          C * Real.log ((n : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hkey hC
      unfold logRegretBound
      rw [hcast]
      nlinarith [hmain, hmul]

/-- Eq. (9) simplifies to `alpha T + (1 - alpha) / alpha`. -/
public theorem oneRoundRegretBound_eq {alpha T : ℝ} (halpha : alpha ≠ 0)
    (hT : T ≠ 0) :
    oneRoundRegretBound alpha T = alpha * T + (1 - alpha) / alpha := by
  have halphaT : alpha * T ≠ 0 := mul_ne_zero halpha hT
  unfold oneRoundRegretBound
  field_simp [halphaT, halpha]

/-- At `alpha = 1 / sqrt T`, the bound (9) evaluates to `2 sqrt T - 1`. -/
public theorem oneRoundRegretBound_inv_sqrt {T : ℝ} (hT : 0 < T) :
    oneRoundRegretBound (1 / Real.sqrt T) T = 2 * Real.sqrt T - 1 := by
  unfold oneRoundRegretBound
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsqrt_ne : Real.sqrt T ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : Real.sqrt T * Real.sqrt T = T := by
    rw [← pow_two, Real.sq_sqrt (le_of_lt hT)]
  have h1 : (1 / Real.sqrt T) * T = Real.sqrt T := by
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  have h2 : (T - Real.sqrt T) / Real.sqrt T = Real.sqrt T - 1 := by
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  rw [h1, h2]
  ring

/-- Minimax-vs-instance comparison: when the gap dominates the noise scale
`log(T+1) / sqrt T`, the instance-dependent bound is no larger than the minimax
`sqrt T` bound. -/
public theorem instanceRegretBound_le_minimax_of_gap {C delta : ℝ} {T : ℕ}
    (hC : 0 ≤ C) (hdelta : 0 < delta)
    (hgap : Real.log ((T : ℝ) + 1) ≤ delta * Real.sqrt (T : ℝ)) :
    instanceRegretBound C delta T ≤ minimaxRegretBound C T := by
  unfold instanceRegretBound minimaxRegretBound
  have h1 : Real.log ((T : ℝ) + 1) / delta ≤ Real.sqrt (T : ℝ) := by
    rw [div_le_iff₀ hdelta]
    linarith
  have h2 : C * (Real.log ((T : ℝ) + 1) / delta) ≤
      C * Real.sqrt (T : ℝ) :=
    mul_le_mul_of_nonneg_left h1 hC
  calc
    C * Real.log ((T : ℝ) + 1) / delta
        = C * (Real.log ((T : ℝ) + 1) / delta) := by ring
    _ ≤ C * Real.sqrt (T : ℝ) := h2

end

end QatlibQuantumMeasurement.Papers.PureNoRegret24
