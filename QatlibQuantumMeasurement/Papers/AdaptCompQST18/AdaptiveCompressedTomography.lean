module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Adaptive compressive tomography with no a priori information

Formalisation of the algebraic and analytic core of arXiv:1812.05289v1
(Ahn, Teo, Jeong, Bouchard, Hufnagel, Karimi, Koutny, Rehacek, Hradil, Leuchs,
Sanchez-Soto).

## Layout

* Rank-adaptive budgets of Appendix A: `paramCount`, `kZero`, `kZero_one`, `kZero_self`,
  `kZero_mono`, together with the continuum benchmark comparison `kICRatio_le_BG` and
  `kICRatio_le_dim`.
* The ICC size functional of Appendix B: `dataWidth`, `sCVX`, `sCVX_nonneg`, `sCVX_le_one`,
  `sCVX_eq_zero_iff`, `sCVX_lt_iff`, `sCVX_antitone`, `sCVX_isSizeMonotone`.
* Stopping criterion and certified estimation: `width_bounds_witness`, `eq_of_width_zero`,
  `unique_estimator_of_sCVX_zero`, `certified_of_sCVX_lt`,
  `estimator_unique_of_separating`.
* Appendix C and the Frobenius certification: `eq_zero_of_left_inverse`,
  `frobenius_cauchy_schwarz`, `abs_trace_le_frobenius`.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptCompQST18

@[expose] public section

/-! ## Rank-adaptive measurement budgets (Appendix A) -/

/-- The `r ^ 2 - r` free parameters of the off-diagonal operator `A` of Eq. (A2), written in the
factorised form `r (r - 1)` that is convenient for monotonicity. -/
public def paramCount (r : ℕ) : ℕ := r * (r - 1)

/-- Ceiling division `⌈a / b⌉`, realised as `(a + b - 1) / b`. -/
public def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Appendix A: `k₀ = ⌈(r² - r)/(d - 1)⌉ + 1` orthonormal bases, one of them the eigenbasis of
`ρ_r`, fix `ρ_r` as the unique positive estimator. -/
public def kZero (d r : ℕ) : ℕ := ceilDiv (paramCount r) (d - 1) + 1

/-- The `k_IC ≈ ⌈4r(d - r)/(d - 1)⌉` count for random orthonormal bases of [23]. -/
public def kICRandom (d r : ℕ) : ℕ := ceilDiv (4 * r * (d - r)) (d - 1)

/-- The `4r + 1` bases of the Baldwin–Goyeneche IC construction [13]. -/
public def kICBG (r : ℕ) : ℕ := 4 * r + 1

/-- Eq. (A1): a pure state (`r = 1`) has no off-diagonal parameters, `r² - r = 0`. -/
public theorem paramCount_one : paramCount 1 = 0 := rfl

/-- Appendix A: for `r = d` the off-diagonal count is `d (d - 1)`. -/
public theorem paramCount_self (d : ℕ) : paramCount d = d * (d - 1) := rfl

/-- Appendix A: the parameter count `r² - r` is monotone in the rank bound `r`. -/
public theorem paramCount_mono {r r' : ℕ} (h : r ≤ r') : paramCount r ≤ paramCount r' := by
  unfold paramCount
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

/-- Appendix A: `d - 1` bases beyond the eigenbasis supply only `(d - 1)² < d (d - 1)`
equations, so for `r = d` the budget is at least `d + 1`. -/
public theorem fullRank_budget_sharp {d : ℕ} (hd : 1 < d) :
    (d - 1) * (d - 1) < paramCount d := by
  have h1 : d - 1 < d := by omega
  have h2 : 0 < d - 1 := by omega
  unfold paramCount
  exact Nat.mul_lt_mul_of_pos_right h1 h2

/-- Appendix A: when `r² - r ≤ d - 1`, one basis other than the eigenbasis already
over-determines `A`, i.e. `k₀ = 2`. -/
public theorem one_extra_basis_suffices {d r : ℕ} (h : paramCount r ≤ d - 1) :
    paramCount r ≤ (2 - 1) * (d - 1) := by
  simpa using h

/-- The ceiling of an exact multiple: `⌈a b / b⌉ = a` for `b > 0`. -/
public theorem ceilDiv_mul_left {a b : ℕ} (hb : 0 < b) : ceilDiv (a * b) b = a := by
  have h1 : a * b + b - 1 = (b - 1) + a * b := by omega
  have h2 : (b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
  unfold ceilDiv
  rw [h1, Nat.add_mul_div_right (b - 1) a hb]
  simp [h2]

/-- Appendix A, `r = 1`: measuring only the eigenbasis, `k₀ = 1`, already fixes a pure state. -/
public theorem kZero_one {d : ℕ} (hd : 1 < d) : kZero d 1 = 1 := by
  have hdiv : ceilDiv 0 (d - 1) = 0 := by
    unfold ceilDiv
    exact Nat.div_eq_of_lt (by omega)
  unfold kZero
  simp [paramCount_one, hdiv]

/-- Appendix A: for a full-rank state (`r = d`) the budget is the familiar `k₀ = d + 1`. -/
public theorem kZero_self {d : ℕ} (hd : 1 < d) : kZero d d = d + 1 := by
  have hb : 0 < d - 1 := by omega
  unfold kZero paramCount
  rw [ceilDiv_mul_left hb]

/-- Appendix A: `k₀` is monotone in the rank bound `r`; this is the rank-adaptive part of the
measurement-budget scaling. -/
public theorem kZero_mono {d r r' : ℕ} (h : r ≤ r') : kZero d r ≤ kZero d r' := by
  have hmul : paramCount r ≤ paramCount r' := paramCount_mono h
  have hnum : paramCount r + (d - 1) - 1 ≤ paramCount r' + (d - 1) - 1 := by omega
  have hdiv : ceilDiv (paramCount r) (d - 1) ≤ ceilDiv (paramCount r') (d - 1) := by
    unfold ceilDiv
    exact Nat.div_le_div_right hnum
  unfold kZero
  omega

/-- Appendix A: at least one basis (the eigenbasis) is always required, `k₀ > 0`. -/
public theorem kZero_pos (d r : ℕ) : 0 < kZero d r := by
  unfold kZero
  omega

/-! ## Continuous benchmark scaling (main text) -/

/-- The random orthonormal-basis scaling `4 r (d - r)/(d - 1)` of [23], before the ceiling. -/
public noncomputable def kICRatio (d r : ℝ) : ℝ := 4 * r * (d - r) / (d - 1)

/-- Main text: the compressive random-basis scaling never exceeds the Baldwin–Goyeneche count
`4 r + 1` of [13]. -/
public theorem kICRatio_le_BG {d r : ℝ} (hd : 1 < d) (hr : 1 ≤ r) (_hrd : r ≤ d) :
    kICRatio d r ≤ 4 * r + 1 := by
  unfold kICRatio
  rw [div_le_iff₀ (by linarith : (0:ℝ) < d - 1)]
  have h1 : 4 * r * (d - r) ≤ 4 * r * (d - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ 4 * r)
    linarith
  have h2 : 4 * r * (d - 1) ≤ (4 * r + 1) * (d - 1) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith : (0:ℝ) ≤ d - 1)
    linarith
  linarith

/-- Main text: in the regime `4 r ≤ d - 1` of small rank the compressive budget stays below the
dimension-dependent `d + 1` count. -/
public theorem kICRatio_le_dim {d r : ℝ} (hd : 1 < d) (hr : 1 ≤ r) (hrd : r ≤ d)
    (hsmall : 4 * r ≤ d - 1) : kICRatio d r ≤ d + 1 := by
  unfold kICRatio
  rw [div_le_iff₀ (sub_pos.mpr hd)]
  calc 4 * r * (d - r) ≤ (d - 1) * (d - r) := by
        exact mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hrd)
    _ ≤ (d - 1) * (d + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ d - 1)
        linarith
    _ = (d + 1) * (d - 1) := by ring

/-- Main text: for rank-1 states the random-basis scaling is exactly `4` bases, the value used to
benchmark the five-bases (`4 r + 1` at `r = 1`) BG construction. -/
public theorem kICRatio_one {d : ℝ} (hd : 1 < d) : kICRatio d 1 = 4 := by
  have hpos : (0:ℝ) < d - 1 := by linarith
  unfold kICRatio
  apply le_antisymm
  · rw [div_le_iff₀ hpos]
    norm_num
  · rw [le_div_iff₀ hpos]
    norm_num

/-! ## The ICC size functional (Appendix B) -/

/-- Width `f_max,k - f_min,k` of the data convex set `C_k` as seen by the witness `Z`
(main text, ICC step 1). -/
public def dataWidth (fmax fmin : ℕ → ℝ) (k : ℕ) : ℝ := fmax k - fmin k

/-- The ICC size functional `s_CVX,k = (f_max,k - f_min,k)/(f_max,1 - f_min,1)` of the main text
and Appendix B. -/
public noncomputable def sCVX (fmax fmin : ℕ → ℝ) (k : ℕ) : ℝ :=
  dataWidth fmax fmin k / dataWidth fmax fmin 1

/-- Appendix B: `s` is a size monotone for the sizes `size k` when a strict decrease of `s`
witnesses a strict decrease of the size. -/
public def IsSizeMonotone (size s : ℕ → ℝ) : Prop :=
  ∀ k, s (k + 1) < s k → size (k + 1) < size k

/-- Appendix B: the ICC normalisation is exact, multiplying `s_CVX,k` by the initial width
returns the width of `C_k`. -/
public theorem dataWidth_div_mul (fmax fmin : ℕ → ℝ) {k : ℕ}
    (hpos : 0 < dataWidth fmax fmin 1) :
    dataWidth fmax fmin k / dataWidth fmax fmin 1 * dataWidth fmax fmin 1
      = dataWidth fmax fmin k := by
  have hb : dataWidth fmax fmin 1 ≠ 0 := ne_of_gt hpos
  field_simp

/-- Main text, ICC step 2: `0 ≤ s_CVX,k` for every nonempty width of `C_k`. -/
public theorem sCVX_nonneg {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hle : fmin k ≤ fmax k) (hpos : 0 < dataWidth fmax fmin 1) :
    0 ≤ sCVX fmax fmin k := by
  have hk : (0:ℝ) ≤ dataWidth fmax fmin k := by
    unfold dataWidth
    linarith
  have h1 : (0:ℝ) ≤ dataWidth fmax fmin 1 := le_of_lt hpos
  unfold sCVX
  exact div_nonneg hk h1

/-- Main text, ICC step 2: `s_CVX,k ≤ 1`, because the data convex sets shrink. -/
public theorem sCVX_le_one {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hle : dataWidth fmax fmin k ≤ dataWidth fmax fmin 1)
    (hpos : 0 < dataWidth fmax fmin 1) : sCVX fmax fmin k ≤ 1 := by
  unfold sCVX
  rw [div_le_iff₀ hpos]
  simpa using hle

/-- Main text and Appendix B: `s_CVX,k = 0` exactly when the width of `C_k` collapses,
`f_max,k = f_min,k`. -/
public theorem sCVX_eq_zero_iff {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hpos : 0 < dataWidth fmax fmin 1) :
    sCVX fmax fmin k = 0 ↔ fmax k = fmin k := by
  have hne : dataWidth fmax fmin 1 ≠ 0 := ne_of_gt hpos
  unfold sCVX
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · unfold dataWidth at h
      linarith
    · exact absurd h hne
  · intro h
    left
    unfold dataWidth
    linarith

/-- Main text, ICC step 3: the stopping test `s_CVX,k < ε` is equivalent to a bound on the width
of `C_k` relative to the initial width. -/
public theorem sCVX_lt_iff {fmax fmin : ℕ → ℝ} {k : ℕ} {eps : ℝ}
    (hpos : 0 < dataWidth fmax fmin 1) :
    sCVX fmax fmin k < eps ↔ dataWidth fmax fmin k < eps * dataWidth fmax fmin 1 := by
  unfold sCVX
  exact div_lt_iff₀ hpos

/-- Main text, Appendix B: as more linearly independent bases are measured,
`s_CVX,k ≥ s_CVX,k+1`. -/
public theorem sCVX_antitone {fmax fmin : ℕ → ℝ} (hpos : 0 < dataWidth fmax fmin 1)
    (hmono : ∀ k, dataWidth fmax fmin (k + 1) ≤ dataWidth fmax fmin k) :
    ∀ k, sCVX fmax fmin (k + 1) ≤ sCVX fmax fmin k := by
  intro k
  unfold sCVX
  rw [div_le_iff₀ hpos, dataWidth_div_mul fmax fmin hpos]
  exact hmono k

/-- Appendix B: `s_CVX,k` is a size monotone; a strict drop of `s_CVX` witnesses a strict drop of
the size `s_k` of the data convex set. -/
public theorem sCVX_isSizeMonotone (fmax fmin : ℕ → ℝ)
    (hpos : 0 < dataWidth fmax fmin 1) :
    IsSizeMonotone (dataWidth fmax fmin) (sCVX fmax fmin) := by
  intro k hlt
  unfold sCVX at hlt
  rw [div_lt_iff₀ hpos, dataWidth_div_mul fmax fmin hpos] at hlt
  exact hlt

/-! ## Stopping criterion and certified estimation -/

/-- Main text, ICC steps 1 and 3: the width of `C_k` bounds the spread of every witness
expectation `f = tr{ρ Z}` over the data convex set. -/
public theorem width_bounds_witness {ι : Type*} {C : ℕ → ι → Prop} {f : ι → ℝ}
    {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hmax : ∀ ρ, C k ρ → f ρ ≤ fmax k) (hmin : ∀ ρ, C k ρ → fmin k ≤ f ρ)
    {ρ σ : ι} (hρ : C k ρ) (hσ : C k σ) : |f ρ - f σ| ≤ dataWidth fmax fmin k := by
  have h1 := hmax ρ hρ
  have h2 := hmin ρ hρ
  have h3 := hmax σ hσ
  have h4 := hmin σ hσ
  rw [abs_sub_le_iff]
  constructor
  · unfold dataWidth
    linarith
  · unfold dataWidth
    linarith

/-- Appendix B: when the ICC width vanishes at step `k`, all estimators agree on every witness
expectation; with `fmax k = fmin k` the data determine all linear functionals. -/
public theorem eq_of_width_zero {ι : Type*} {C : ℕ → ι → Prop} {f : ι → ℝ}
    {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hmax : ∀ ρ, C k ρ → f ρ ≤ fmax k) (hmin : ∀ ρ, C k ρ → fmin k ≤ f ρ)
    (hzero : fmax k = fmin k) {ρ σ : ι} (hρ : C k ρ) (hσ : C k σ) : f ρ = f σ := by
  have hw : dataWidth fmax fmin k = 0 := by
    unfold dataWidth
    linarith
  have h := width_bounds_witness hmax hmin hρ hσ
  rw [hw] at h
  have h' : f ρ - f σ = 0 := abs_nonpos_iff.mp h
  linarith

/-- Main text: `s_CVX,kIC = 0` collapses the data convex set in every witness direction, so the
estimator consistent with the IC data is unique. -/
public theorem unique_estimator_of_sCVX_zero {ι : Type*} {C : ℕ → ι → Prop} {f : ι → ℝ}
    {fmax fmin : ℕ → ℝ} {k : ℕ}
    (hpos : 0 < dataWidth fmax fmin 1)
    (hmax : ∀ ρ, C k ρ → f ρ ≤ fmax k) (hmin : ∀ ρ, C k ρ → fmin k ≤ f ρ)
    (hzero : sCVX fmax fmin k = 0) {ρ σ : ι} (hρ : C k ρ) (hσ : C k σ) : f ρ = f σ := by
  have hfeq : fmax k = fmin k := (sCVX_eq_zero_iff hpos).mp hzero
  exact eq_of_width_zero hmax hmin hfeq hρ hσ

/-- Main text, ICC step 3: terminating with `s_CVX,k < ε` certifies every witness expectation to
accuracy `ε` times the initial width, which is the certification guarantee of ACT. -/
public theorem certified_of_sCVX_lt {ι : Type*} {C : ℕ → ι → Prop} {f : ι → ℝ}
    {fmax fmin : ℕ → ℝ} {k : ℕ} {eps : ℝ}
    (hpos : 0 < dataWidth fmax fmin 1)
    (hmax : ∀ ρ, C k ρ → f ρ ≤ fmax k) (hmin : ∀ ρ, C k ρ → fmin k ≤ f ρ)
    (hstop : sCVX fmax fmin k < eps) :
    ∀ ρ σ, C k ρ → C k σ → |f ρ - f σ| ≤ eps * dataWidth fmax fmin 1 := by
  have hwidth : dataWidth fmax fmin k < eps * dataWidth fmax fmin 1 :=
    (sCVX_lt_iff hpos).mp hstop
  intro ρ σ hρ hσ
  exact le_trans (width_bounds_witness hmax hmin hρ hσ) (le_of_lt hwidth)

/-- Main text, final unique-estimator statement: if a family of witness observables separates
states and all its expectations are pinned by the data, then `C_k` is a single point. -/
public theorem estimator_unique_of_separating {ι W : Type*} {C : ℕ → ι → Prop} {k : ℕ}
    (witness : W → ι → ℝ)
    (hsep : ∀ ρ σ, (∀ Z, witness Z ρ = witness Z σ) → ρ = σ)
    (hpin : ∀ Z ρ σ, C k ρ → C k σ → witness Z ρ = witness Z σ) :
    ∀ ρ σ, C k ρ → C k σ → ρ = σ := by
  intro ρ σ hρ hσ
  exact hsep ρ σ (fun Z => hpin Z ρ σ hρ hσ)

/-! ## Appendix C: invertibility of the probability system -/

/-- Appendix C, Eq. (C2): if the probability system `A x = 0` admits a left inverse, its only
solution is `x = 0`, so two states of `C` sharing an eigenbasis coincide. -/
public theorem eq_zero_of_left_inverse {X Y : Type*} (lin : X → Y) (linv : Y → X)
    (zeroY : Y) (zeroX : X) (hleft : ∀ x, linv (lin x) = x) (h0 : linv zeroY = zeroX)
    {x : X} (hx : lin x = zeroY) : x = zeroX := by
  rw [← hleft x, hx, h0]

/-! ## Hilbert–Schmidt (Frobenius) certification -/

/-- The Hilbert–Schmidt Cauchy–Schwarz inequality in entries for `2 × 2` matrices,
`(∑ᵢⱼ Aᵢⱼ Bᵢⱼ)² ≤ (∑ᵢⱼ Aᵢⱼ²)(∑ᵢⱼ Bᵢⱼ²)`, the Lagrange identity behind the certification
bound `|tr(ρ Z)| ≤ ‖ρ‖_F ‖Z‖_F`. -/
public theorem frobenius_cauchy_schwarz (a b c d e f g h : ℝ) :
    (a * e + b * f + c * g + d * h) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  have key :
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2)
          - (a * e + b * f + c * g + d * h) ^ 2
        = (a * f - b * e) ^ 2 + (a * g - c * e) ^ 2 + (a * h - d * e) ^ 2
          + (b * g - c * f) ^ 2 + (b * h - d * f) ^ 2 + (c * h - d * g) ^ 2 := by
    ring
  have h1 : (0:ℝ) ≤ (a * f - b * e) ^ 2 := sq_nonneg _
  have h2 : (0:ℝ) ≤ (a * g - c * e) ^ 2 := sq_nonneg _
  have h3 : (0:ℝ) ≤ (a * h - d * e) ^ 2 := sq_nonneg _
  have h4 : (0:ℝ) ≤ (b * g - c * f) ^ 2 := sq_nonneg _
  have h5 : (0:ℝ) ≤ (b * h - d * f) ^ 2 := sq_nonneg _
  have h6 : (0:ℝ) ≤ (c * h - d * g) ^ 2 := sq_nonneg _
  linarith

/-- Frobenius (Hilbert–Schmidt) norm form of the certification inequality: for `2 × 2` matrices,
`|tr(ρ Z)| ≤ ‖ρ‖_F ‖Z‖_F`, obtained by taking square roots of the Cauchy–Schwarz bound. -/
public theorem abs_trace_le_frobenius (a b c d e f g h : ℝ) :
    |a * e + b * f + c * g + d * h| ≤
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
        Real.sqrt (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  have hsq := frobenius_cauchy_schwarz a b c d e f g h
  have hA : (0:ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
  have hB : (0:ℝ) ≤ e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 := by positivity
  calc |a * e + b * f + c * g + d * h|
      = Real.sqrt ((a * e + b * f + c * g + d * h) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2)) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
          Real.sqrt (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := Real.sqrt_mul hA _

end
