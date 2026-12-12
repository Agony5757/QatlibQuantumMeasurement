module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace QatlibQuantumMeasurement.Papers.SelectQST19

@[expose] public section

/-! # Selective quantum state tomography

Algebraic and analytic core of Morris and Dakic, *Selective Quantum State
Tomography* (arXiv:1909.05880v1).  Formalized are the direct element-recovery
formula of Eq. (6), the boundedness of the SQST estimator built from one fixed
measurement record (Eq. (7)), the copy-count scaling of the concentration
bound (Eqs. (8), (10), (11)), and the chain of norm inequalities converting a
maximum entrywise error into a trace-norm error (Eqs. (13) to (16)). -/

/-- Data attached to the outcomes of a mutually unbiased basis POVM: a complex
weight `η` and a probability `p` for every outcome. -/
public structure PovmWeights (ι : Type*) where
  /-- The complex phase weights `η_ij^{km}` of Eq. (4). -/
  eta : ι → ℂ
  /-- The outcome probabilities `p_km` of Eq. (6). -/
  p : ι → ℝ

/-- The weight family consists of phases, `|η_ij^{km}| = 1`, as in Eq. (4). -/
public noncomputable def IsPhaseFamily {ι : Type*} (W : PovmWeights ι) : Prop :=
  ∀ i, norm (W.eta i) = 1

/-- The weights `p` form a probability distribution on the POVM outcomes, so
that the POVM is complete and `∑_km p_km = 1`. -/
public noncomputable def IsProbabilityFamily {ι : Type*} [Fintype ι] (W : PovmWeights ι) : Prop :=
  (∀ i, 0 ≤ W.p i) ∧ ∑ i, W.p i = 1

/-- Eq. (6): the element `ρ_ij = ∑_km η_ij^{km} p_km` reconstructed from the
MUB POVM lies in the closed unit disk, being a weighted average of phase
weights. -/
public theorem abs_weighted_sum_le_one {ι : Type*} [Fintype ι] (W : PovmWeights ι)
    (hη : IsPhaseFamily W) (hp : IsProbabilityFamily W) :
    norm (∑ i, W.eta i * (W.p i : ℂ)) ≤ 1 := by
  calc norm (∑ i, W.eta i * (W.p i : ℂ))
      ≤ ∑ i, norm (W.eta i * (W.p i : ℂ)) := norm_sum_le _ _
    _ = ∑ i, W.p i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [norm_mul, hη i, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.1 i), one_mul]
    _ = 1 := hp.2

/-- Eq. (7): the SQST estimator of the element `ρ_ij` is the sample mean of the
phase weights evaluated on the recorded outcomes `record : Fin N → ι`. -/
public noncomputable def estimator {ι : Type*} (N : ℕ) (w : ι → ℂ) (record : Fin N → ι) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ s, w (record s)

/-- Eq. (7): the estimator is a mean of `N` phase weights, each of modulus one,
so its modulus is at most one. -/
public theorem abs_estimator_le_one {ι : Type*} (N : ℕ) (hN : 0 < N) (w : ι → ℂ)
    (record : Fin N → ι) (hw : ∀ i, norm (w i) = 1) :
    norm (estimator N w record) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsum : norm (∑ s : Fin N, w (record s)) ≤ (N : ℝ) := by
    calc norm (∑ s : Fin N, w (record s))
        ≤ ∑ s : Fin N, norm (w (record s)) := norm_sum_le _ _
      _ = ∑ _s : Fin N, (1 : ℝ) := by
          exact Finset.sum_congr rfl fun s _ => hw (record s)
      _ = (N : ℝ) := by simp
  unfold estimator
  rw [norm_mul]
  have hcoef : norm (((N : ℝ)⁻¹ : ℂ)) = (N : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNpos.le]
  rw [hcoef]
  calc (N : ℝ)⁻¹ * norm (∑ s : Fin N, w (record s))
      ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hNpos))
    _ = 1 := by field_simp

/-- Selectivity (Step 5 of the protocol and Fig. 1): one measurement record of
`N` outcomes yields estimates of two different elements `ρ_ij` and `ρ_ab` by
re-weighting the same data, with no additional measurements. -/
public theorem selective_record_reuse {ι : Type*} (N : ℕ) (hN : 0 < N) (record : Fin N → ι)
    (w₁ w₂ : ι → ℂ) (h₁ : ∀ i, norm (w₁ i) = 1) (h₂ : ∀ i, norm (w₂ i) = 1) :
    norm (estimator N w₁ record) ≤ 1 ∧ norm (estimator N w₂ record) ≤ 1 :=
  ⟨abs_estimator_le_one N hN w₁ record h₁, abs_estimator_le_one N hN w₂ record h₂⟩

/-- The union-bound step before Hoeffding's inequality: if `|z| ≥ ε` then the
real or the imaginary part of `z` already reaches `ε/2`, which splits the
complex estimator into two real bounded random variables. -/
public theorem abs_ge_imp_re_or_im_ge (z : ℂ) (eps : ℝ) (h : eps ≤ norm z) :
    eps / 2 ≤ |z.re| ∨ eps / 2 ≤ |z.im| := by
  by_contra hc
  rw [not_or] at hc
  have h1 : |z.re| < eps / 2 := lt_of_not_ge hc.1
  have h2 : |z.im| < eps / 2 := lt_of_not_ge hc.2
  have h3 : norm z ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  linarith

/-- Eq. (9): if each coefficient `a_km` of the decomposition is bounded by `K`,
the sum of squared moduli over the POVM outcomes is at most `K²` times the
number of outcomes. -/
public theorem sum_sq_le_card_mul_sq {ι : Type*} [Fintype ι] (a : ι → ℂ) (K : ℝ)
    (ha : ∀ i, norm (a i) ≤ K) :
    ∑ i, norm (a i) ^ 2 ≤ (Fintype.card ι : ℝ) * K ^ 2 := by
  calc ∑ i, norm (a i) ^ 2
      ≤ ∑ _i : ι, K ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg (a i)) (ha i) 2
    _ = (Fintype.card ι : ℝ) * K ^ 2 := by simp

/-- Eq. (13): every entry of the error matrix is bounded by the Frobenius norm
`‖E‖₂ = sqrt (∑_ij |E_ij|²)`. -/
public theorem abs_entry_le_frobenius {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    norm (E i j) ≤ Real.sqrt (∑ p, ∑ q, norm (E p q) ^ 2) := by
  have hrow : norm (E i j) ^ 2 ≤ ∑ q : Fin d, norm (E i q) ^ 2 :=
    Finset.single_le_sum (f := fun q => norm (E i q) ^ 2)
      (fun q _ => pow_nonneg (norm_nonneg (E i q)) 2) (Finset.mem_univ j)
  have hcol : ∑ q : Fin d, norm (E i q) ^ 2 ≤ ∑ p, ∑ q, norm (E p q) ^ 2 :=
    Finset.single_le_sum (f := fun p => ∑ q : Fin d, norm (E p q) ^ 2)
      (fun p _ => Finset.sum_nonneg fun q _ => pow_nonneg (norm_nonneg (E p q)) 2)
      (Finset.mem_univ i)
  calc norm (E i j)
      = Real.sqrt (norm (E i j) ^ 2) := (Real.sqrt_sq (norm_nonneg (E i j))).symm
    _ ≤ Real.sqrt (∑ p, ∑ q, norm (E p q) ^ 2) :=
        Real.sqrt_le_sqrt (le_trans hrow hcol)

/-- Eq. (14): if every entry of a `d × d` error matrix is bounded by `M ≥ 0`,
the squared Frobenius norm is at most `(d M)²` and the Frobenius norm is at
most `d M`. -/
public theorem frobenius_le_dim_mul (d : ℕ) (E : Matrix (Fin d) (Fin d) ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hE : ∀ p q, norm (E p q) ≤ M) :
    Real.sqrt (∑ p, ∑ q, norm (E p q) ^ 2) ≤ (d : ℝ) * M := by
  have hinner : ∀ p, ∑ q : Fin d, norm (E p q) ^ 2 ≤ (d : ℝ) * M ^ 2 := by
    intro p
    calc ∑ q : Fin d, norm (E p q) ^ 2
        ≤ ∑ _q : Fin d, M ^ 2 :=
          Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg (E p q)) (hE p q) 2
      _ = (d : ℝ) * M ^ 2 := by simp
  have hsq : ∑ p, ∑ q, norm (E p q) ^ 2 ≤ ((d : ℝ) * M) ^ 2 := by
    calc ∑ p, ∑ q, norm (E p q) ^ 2
        ≤ ∑ _p : Fin d, (d : ℝ) * M ^ 2 := Finset.sum_le_sum fun p _ => hinner p
      _ = (d : ℝ) * ((d : ℝ) * M ^ 2) := by simp
      _ = ((d : ℝ) * M) ^ 2 := by ring
  calc Real.sqrt (∑ p, ∑ q, norm (E p q) ^ 2)
      ≤ Real.sqrt (((d : ℝ) * M) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (d : ℝ) * M := Real.sqrt_sq (mul_nonneg (by positivity) hM)

/-- Eq. (16): the two estimates `‖E‖₁ ≤ √d ‖E‖₂` and `‖E‖₂ ≤ d ‖E‖_max`
combine to `‖E‖₁ ≤ √(d³) ‖E‖_max`, so a maximum entrywise error `ε` yields a
trace-norm error `ν ≤ √(d³) ε`. -/
public theorem trace_norm_le_sqrt_cube_mul (d : ℕ) (tr fro mx : ℝ)
    (h1 : tr ≤ Real.sqrt (d : ℝ) * fro) (h2 : fro ≤ (d : ℝ) * mx) :
    tr ≤ Real.sqrt ((d : ℝ) ^ 3) * mx := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have h3 : Real.sqrt ((d : ℝ) ^ 3) = Real.sqrt (d : ℝ) * (d : ℝ) := by
    have hcube : (d : ℝ) ^ 3 = (d : ℝ) * (d : ℝ) ^ 2 := by ring
    rw [hcube, Real.sqrt_mul hd0 ((d : ℝ) ^ 2), Real.sqrt_sq hd0]
  calc tr ≤ Real.sqrt (d : ℝ) * fro := h1
    _ ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * mx) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (d : ℝ))
    _ = Real.sqrt ((d : ℝ) ^ 3) * mx := by
        rw [h3]
        ring

/-- The copy count `N = 4 log(4/δ)/ε²` at which the concentration bound of
Eq. (8) equals the failure probability `δ`. -/
public noncomputable def copiesBound (eps delta : ℝ) : ℝ :=
  4 * Real.log (4 / delta) / eps ^ 2

/-- Eq. (8): the copy count `N = 4 log(4/δ)/ε²` is strictly positive when
`ε > 0` and `0 < δ < 4`. -/
public theorem copiesBound_pos (eps delta : ℝ) (heps : 0 < eps) (hdel : 0 < delta)
    (hdel4 : delta < 4) : 0 < copiesBound eps delta := by
  have hlog : 0 < Real.log (4 / delta) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hdel]
    linarith
  unfold copiesBound
  positivity

/-- Eq. (8): solving `c N = log (4/δ)` for the exponent makes the tail
`4 exp(-c N)` equal to `δ` exactly. -/
public theorem exp_tail_eq (c N delta : ℝ) (hdel : 0 < delta)
    (hN : c * N = Real.log (4 / delta)) : 4 * Real.exp (-(c * N)) = delta := by
  have hexp : Real.exp (Real.log (4 / delta)) = 4 / delta := Real.exp_log (by positivity)
  rw [hN, Real.exp_neg, hexp, inv_div]
  ring

/-- Eq. (8): at `N = 4 log(4/δ)/ε²` the concentration bound `4 exp(-N ε²/4)`
equals `δ` exactly. -/
public theorem tail_bound_copiesBound (eps delta : ℝ) (heps : 0 < eps) (hdel : 0 < delta) :
    4 * Real.exp (-(copiesBound eps delta * eps ^ 2) / 4) = delta := by
  have he2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt heps)
  have hN : eps ^ 2 / 4 * copiesBound eps delta = Real.log (4 / delta) := by
    unfold copiesBound
    field_simp
  have harg : -(copiesBound eps delta * eps ^ 2) / 4
      = -(eps ^ 2 / 4 * copiesBound eps delta) := by ring
  rw [harg]
  exact exp_tail_eq (eps ^ 2 / 4) (copiesBound eps delta) delta hdel hN

/-- Eq. (8), monotone form: every `N ≥ 4 log(4/δ)/ε²` copies suffice, so
`N = O(ε⁻² log δ⁻¹)` copies give failure probability at most `δ`. -/
public theorem tail_le_delta_of_copies_ge (eps delta N : ℝ) (heps : 0 < eps) (hdel : 0 < delta)
    (hN : copiesBound eps delta ≤ N) :
    4 * Real.exp (-(N * eps ^ 2) / 4) ≤ delta := by
  have he2 : 0 ≤ eps ^ 2 := by positivity
  have hmul : copiesBound eps delta * eps ^ 2 ≤ N * eps ^ 2 :=
    mul_le_mul_of_nonneg_right hN he2
  have harg : -(N * eps ^ 2) / 4 ≤ -(copiesBound eps delta * eps ^ 2) / 4 := by linarith
  calc 4 * Real.exp (-(N * eps ^ 2) / 4)
      ≤ 4 * Real.exp (-(copiesBound eps delta * eps ^ 2) / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = delta := tail_bound_copiesBound eps delta heps hdel

/-- The copy count of Eq. (10) for a traceless operator whose coefficients are
bounded by `K` on the `d(d+1)` POVM outcomes: `N = 4 K² (d+1) log(4/δ)/ε²`. -/
public noncomputable def copiesBoundOp (eps K : ℝ) (d : ℕ) (delta : ℝ) : ℝ :=
  4 * K ^ 2 * ((d : ℝ) + 1) * Real.log (4 / delta) / eps ^ 2

/-- Eq. (10): at `N = 4 K² (d+1) log(4/δ)/ε²` the modified Hoeffding bound
`4 exp(-ε² N / (4 K² (d+1)))` equals `δ` exactly. -/
public theorem tail_bound_copiesBoundOp (eps K delta : ℝ) (d : ℕ) (heps : 0 < eps)
    (hK : 0 < K) (hdel : 0 < delta) :
    4 * Real.exp (-(eps ^ 2 * copiesBoundOp eps K d delta) / (4 * K ^ 2 * ((d : ℝ) + 1)))
      = delta := by
  have hden : (0 : ℝ) < 4 * K ^ 2 * ((d : ℝ) + 1) := by positivity
  have hden0 : 4 * K ^ 2 * ((d : ℝ) + 1) ≠ 0 := ne_of_gt hden
  have he2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt heps)
  have hN : eps ^ 2 / (4 * K ^ 2 * ((d : ℝ) + 1)) * copiesBoundOp eps K d delta
      = Real.log (4 / delta) := by
    unfold copiesBoundOp
    field_simp
  have harg : -(eps ^ 2 * copiesBoundOp eps K d delta) / (4 * K ^ 2 * ((d : ℝ) + 1))
      = -(eps ^ 2 / (4 * K ^ 2 * ((d : ℝ) + 1)) * copiesBoundOp eps K d delta) := by ring
  rw [harg]
  exact exp_tail_eq (eps ^ 2 / (4 * K ^ 2 * ((d : ℝ) + 1))) (copiesBoundOp eps K d delta) delta
    hdel hN

/-- Eqs. (11) and (16) combined: with the trace-norm accuracy `ε = ν/√(d³)`
the copy count is `4 d³ log(4/δ)/ν²`, that is `N = O(d³ ν⁻² log δ⁻¹)`, the
optimal scaling for full state tomography with independent measurements. -/
public theorem copies_bound_trace_scaling (d : ℕ) (nu delta : ℝ) (hd : 0 < d) (hnu : 0 < nu)
    (_hdel : 0 < delta) :
    copiesBound (nu / Real.sqrt ((d : ℝ) ^ 3)) delta
      = 4 * Real.log (4 / delta) * (d : ℝ) ^ 3 / nu ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  have hd3ne : (d : ℝ) ^ 3 ≠ 0 := ne_of_gt hd3
  have hsne : Real.sqrt ((d : ℝ) ^ 3) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt ((d : ℝ) ^ 3) := Real.sqrt_pos.mpr hd3
    exact ne_of_gt hpos
  have hnune : nu ≠ 0 := ne_of_gt hnu
  have hnu2 : nu ^ 2 ≠ 0 := pow_ne_zero 2 hnune
  unfold copiesBound
  rw [div_pow, Real.sq_sqrt (le_of_lt hd3)]
  field_simp

/-- Eqs. (4) and (5): the MUB POVM has `d` outcomes in each of its `d+1` bases,
hence `d(d+1)` outcomes in total. -/
public theorem povm_outcome_card (d : ℕ) :
    Fintype.card (Fin d × Fin (d + 1)) = d * (d + 1) := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Eq. (4): omitting the computational basis leaves `d²` weighted projectors
in the reconstruction of an off-diagonal matrix unit. -/
public theorem offdiag_term_card (d : ℕ) : Fintype.card (Fin d × Fin d) = d ^ 2 := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_two]

end

end QatlibQuantumMeasurement.Papers.SelectQST19
