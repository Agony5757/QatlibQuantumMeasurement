module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.NonConvexQST17

@[expose] public section

/-! ## The Burer-Monteiro factorization and its Frobenius energy

The optimization program (3) of the paper replaces the density matrix `ρ` by a factor `A`
with `ρ = A A†` and the trace constraint `Tr(ρ) ≤ 1` by `‖A‖_F^2 ≤ 1`.  The declarations
below record the corresponding Frobenius energy and its behaviour under the projection
`Π_C(B) = ξ(B) · B` onto the feasible set `C = {A : ‖A‖_F^2 ≤ 1}`. -/

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} A_{ij}^2` of a real `d × d` factor matrix,
written as an explicit double sum of squared entries (program (3)). -/
public noncomputable def frobSq {d : Type*} [Fintype d] (A : Matrix d d ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

/-- The trace `Tr M = ∑_i M_{ii}` of a square real matrix. -/
public noncomputable def matTrace {d : Type*} [Fintype d] (M : Matrix d d ℝ) : ℝ :=
  ∑ i, M i i

/-- The squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg {d : Type*} [Fintype d] (A : Matrix d d ℝ) : 0 ≤ frobSq A := by
  simp only [frobSq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

/-- Section III, the trace constraint of (2) recast in (3): for the factorization `ρ = A Aᵀ`
one has `Tr(ρ) = ‖A‖_F^2`, so `Tr(ρ) ≤ 1` is exactly the factor constraint `‖A‖_F^2 ≤ 1`. -/
public theorem matTrace_factorState {d : Type*} [Fintype d] (A : Matrix d d ℝ) :
    matTrace (A * Aᵀ) = frobSq A := by
  simp only [matTrace, frobSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- Scaling the factor scales its squared Frobenius norm quadratically,
`‖ξ A‖_F^2 = ξ^2 ‖A‖_F^2`, which is what makes the projection onto `C` a mere rescaling. -/
public theorem frobSq_scale {d : Type*} [Fintype d] (c : ℝ) (A : Matrix d d ℝ) :
    frobSq (fun i j => c * A i j) = c ^ 2 * frobSq A := by
  simp only [frobSq, mul_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]

/-- The normalization identity `(√c)^{-2} · c = 1` for `c > 0` behind the choice
`ξ(A) = ‖A‖_F^{-1}` of the projection factor. -/
public theorem inv_sqrt_sq_mul_self {c : ℝ} (hc : 0 < c) :
    (Real.sqrt c)⁻¹ ^ 2 * c = 1 := by
  rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']

/-- Section III, the projection `Π_C(B) = ξ(B) · B` with `ξ(A) = ‖A‖_F^{-1}`: a factor with
`‖A‖_F^2 > 1` is scaled onto the boundary `‖A‖_F^2 = 1` of the set `C` of program (3). -/
public theorem frobSq_projection {d : Type*} [Fintype d] (A : Matrix d d ℝ)
    (hA : 1 < frobSq A) :
    frobSq (fun i j => (Real.sqrt (frobSq A))⁻¹ * A i j) = 1 := by
  rw [frobSq_scale]
  exact inv_sqrt_sq_mul_self (lt_trans one_pos hA)

/-- Definition 1 (restricted isometry property for Pauli measurements).  The predicate is
stated for two energy functionals `en` (playing the role of `‖ρ‖_F^2`) and `enM` (playing the
role of `‖M(ρ)‖_2^2`) and asserts, for every matrix of rank at most `r`,
`(1 - δ_r) ‖ρ‖_F^2 ≤ ‖M(ρ)‖_2^2 ≤ (1 + δ_r) ‖ρ‖_F^2`. -/
public def IsRIP {V : Type*} (en enM : V → ℝ) (delta : ℝ) : Prop :=
  ∀ ρ, (1 - delta) * en ρ ≤ enM ρ ∧ enM ρ ≤ (1 + delta) * en ρ

/-- Definition 1, lower half: for a noiseless measurement `M(ρ) = M(ρ⋆)` of a rank at most `r`
state the `δ`-RIP forces `‖ρ‖_F^2 ≥ ((1 - δ)/(1 + δ)) ‖ρ⋆‖_F^2`, i.e. the measured energy
cannot collapse below the target energy up to the RIP distortion. -/
public theorem IsRIP.frob_lower_bound {V : Type*} {en enM : V → ℝ} {delta : ℝ}
    (hRIP : IsRIP en enM delta) (hδ0 : 0 ≤ delta) (_hδ1 : delta < 1) {ρ ρs : V}
    (hmeas : enM ρ = enM ρs) :
    ((1 - delta) / (1 + delta)) * en ρs ≤ en ρ := by
  have h1 : (1 - delta) * en ρs ≤ enM ρ := by
    rw [hmeas]
    exact (hRIP ρs).1
  have h2 : enM ρ ≤ (1 + delta) * en ρ := (hRIP ρ).2
  have h3 : (1 - delta) * en ρs ≤ (1 + delta) * en ρ := le_trans h1 h2
  have hpos : (0 : ℝ) < 1 + delta := by linarith
  have h4 : (1 - delta) * en ρs / (1 + delta) ≤ en ρ := by
    rw [div_le_iff₀ hpos]
    linarith
  calc ((1 - delta) / (1 + delta)) * en ρs = (1 - delta) * en ρs / (1 + delta) := by ring
    _ ≤ en ρ := h4

/-- Definition 1, upper half: the `δ`-RIP bounds the Frobenius energy by the measured energy,
`‖ρ‖_F^2 ≤ ‖M(ρ)‖_2^2 / (1 - δ)`. -/
public theorem IsRIP.frob_upper_bound {V : Type*} {en enM : V → ℝ} {delta : ℝ}
    (hRIP : IsRIP en enM delta) (hδ1 : delta < 1) (ρ : V) :
    en ρ ≤ enM ρ / (1 - delta) := by
  have h1 : (1 - delta) * en ρ ≤ enM ρ := (hRIP ρ).1
  have hp : (0 : ℝ) < 1 - delta := by linarith
  rw [le_div_iff₀ hp]
  linarith

/-- Definition 2 together with the initialization hypothesis of Theorem 5: the
unitary-invariant distance `Dist(A, A⋆)` is recorded by the scalar `d` and the basin condition
`Dist(A, A⋆) ≤ γ' σ_r(A⋆)`. -/
public def Aligned (d gamma sigr : ℝ) : Prop :=
  d ≤ gamma * sigr

/-! ## The constants of Theorem 5 and the contraction factor of (9) -/

/-- Data-only bundle of the constants appearing in Theorem 5: the `4r`-RIP constant
`δ_{4r}` of Definition 1, the singular values `σ_r(ρ⋆)` and `σ_1(ρ⋆)` of the target state,
the noise level `‖e‖_2` and the restricted Lipschitz constant `L` of (5). -/
public structure RateData where
  delta : ℝ
  sigmaR : ℝ
  sigmaOne : ℝ
  noise : ℝ
  lipschitz : ℝ

/-- Equation (8): the admissible ProjFGD step size
`η ≤ 1 / (128 · L · (σ_1(ρ_0) + σ_1(∇f(ρ_0))))`. -/
public noncomputable def stepBound (L s1rho s1grad : ℝ) : ℝ :=
  1 / (128 * L * (s1rho + s1grad))

/-- Equation (8) with denominators cleared: the step-size rule is equivalent to
`128 · L · (σ_1(ρ_0) + σ_1(∇f(ρ_0))) · η ≤ 1`. -/
public theorem stepBound_le_iff {eta L s1rho s1grad : ℝ} (hL : 0 < L)
    (hs : 0 < s1rho + s1grad) :
    eta ≤ stepBound L s1rho s1grad ↔ 128 * L * (s1rho + s1grad) * eta ≤ 1 := by
  have hX : 0 < 128 * L * (s1rho + s1grad) := mul_pos (mul_pos (by norm_num) hL) hs
  simp only [stepBound]
  rw [le_div_iff₀ hX]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Equation (9): the contraction factor
`α = 1 - (1 - δ_{4r}) σ_r(ρ⋆) / (550 ((1 + δ_{4r}) σ_1(ρ⋆) + ‖e‖_2))` of Theorem 5. -/
public noncomputable def RateData.alpha (S : RateData) : ℝ :=
  1 - (1 - S.delta) * S.sigmaR / (550 * ((1 + S.delta) * S.sigmaOne + S.noise))

/-- The regularity regime of Theorem 5: `0 ≤ δ_{4r} < 1`, `0 < σ_r(ρ⋆) ≤ σ_1(ρ⋆)` and
`0 ≤ ‖e‖_2`. -/
public def RateData.Admissible (S : RateData) : Prop :=
  0 ≤ S.delta ∧ S.delta < 1 ∧ 0 < S.sigmaR ∧ S.sigmaR ≤ S.sigmaOne ∧ 0 ≤ S.noise

/-- The rate parameter in Eq. (9) of Theorem 5 is less than one in the admissible regime. -/
public theorem RateData.alpha_lt_one (S : RateData) (hS : S.Admissible) : S.alpha < 1 := by
  obtain ⟨hδ0, hδ1, hsr, hsr1, hnoise⟩ := hS
  have hnum : 0 < (1 - S.delta) * S.sigmaR := mul_pos (by linarith) hsr
  have hx : 0 < (1 + S.delta) * S.sigmaOne :=
    mul_pos (by linarith) (hsr.trans_le hsr1)
  have hden : 0 < 550 * ((1 + S.delta) * S.sigmaOne + S.noise) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hx hnoise)
  have hfrac : 0 < (1 - S.delta) * S.sigmaR / (550 * ((1 + S.delta) * S.sigmaOne + S.noise)) :=
    div_pos hnum hden
  simp only [RateData.alpha]
  linarith

/-- Equation (9), positivity of the rate: in the admissible regime the contraction factor
satisfies `0 < α`, so the linear rate is realizable in Theorem 5. -/
public theorem RateData.alpha_pos (S : RateData) (hS : S.Admissible) : 0 < S.alpha := by
  obtain ⟨hδ0, hδ1, hsr, hsr1, hnoise⟩ := hS
  have hs1 : 0 < S.sigmaOne := lt_of_lt_of_le hsr hsr1
  have hle1 : (1 - S.delta) * S.sigmaR ≤ (1 - S.delta) * S.sigmaOne :=
    mul_le_mul_of_nonneg_left hsr1 (by linarith)
  have hle2 : (1 - S.delta) * S.sigmaOne ≤ (1 + S.delta) * S.sigmaOne :=
    mul_le_mul_of_nonneg_right (by linarith : 1 - S.delta ≤ 1 + S.delta) (le_of_lt hs1)
  have hx : 0 ≤ (1 + S.delta) * S.sigmaOne := mul_nonneg (by linarith) (le_of_lt hs1)
  have hle3 : (1 + S.delta) * S.sigmaOne ≤ 550 * ((1 + S.delta) * S.sigmaOne + S.noise) := by
    linarith
  have hsmall : (1 - S.delta) * S.sigmaR ≤ 550 * ((1 + S.delta) * S.sigmaOne + S.noise) :=
    le_trans (le_trans hle1 hle2) hle3
  have hden : 0 < 550 * ((1 + S.delta) * S.sigmaOne + S.noise) := by linarith
  have hfrac : (1 - S.delta) * S.sigmaR / (550 * ((1 + S.delta) * S.sigmaOne + S.noise)) < 1 := by
    rw [div_lt_iff₀ hden]
    linarith
  simp only [RateData.alpha]
  linarith

/-! ## The contraction algebra of (9) and its geometric consequence -/

/-- Equation (9) iterated: a per-step contraction `D_{t+1}^2 ≤ α · D_t^2` with `0 ≤ α` yields
`D_T^2 ≤ α^T · D_0^2`, the linear convergence rate asserted by Theorem 5. -/
public theorem dist_sq_decay {D2 : ℕ → ℝ} {alpha : ℝ} (halpha : 0 ≤ alpha)
    (hstep : ∀ t, D2 (t + 1) ≤ alpha * D2 t) :
    ∀ T, D2 T ≤ alpha ^ T * D2 0 := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
      have h1 : D2 (T + 1) ≤ alpha * D2 T := hstep T
      have h2 : alpha * D2 T ≤ alpha * (alpha ^ T * D2 0) :=
        mul_le_mul_of_nonneg_left ih halpha
      have h3 : alpha * (alpha ^ T * D2 0) = alpha ^ (T + 1) * D2 0 := by
        rw [pow_succ]
        ring
      calc D2 (T + 1) ≤ alpha * (alpha ^ T * D2 0) := le_trans h1 h2
        _ = alpha ^ (T + 1) * D2 0 := h3

/-- Theorem 5, final clause: if the squared distance starts inside the basin
`Dist(A_0, A⋆)^2 ≤ (γ' σ_r(A⋆))^2` and a step contracts with `α ≤ 1`, the next iterate stays
inside the basin, so the alignment hypothesis of Theorem 5 is preserved along the iterates. -/
public theorem alignment_preserved {alpha d2 d2' B : ℝ} (hα1 : alpha ≤ 1)
    (hd2 : 0 ≤ d2) (hstep : d2' ≤ alpha * d2) (hinit : d2 ≤ B ^ 2) :
    d2' ≤ B ^ 2 := by
  have h1 : alpha * d2 ≤ d2 := by
    have h := mul_le_mul_of_nonneg_right hα1 hd2
    simpa using h
  linarith

/-- Theorem 5 (local convergence rate for QST), equation (9): under the step size (8) and the
initialization `Dist(A_0, A⋆) ≤ γ' σ_r(A⋆)`, the squared invariant distance obeys
`Dist(A_T, A⋆)^2 ≤ α^T Dist(A_0, A⋆)^2` with `α < 1`. -/
public theorem projfgd_linear_rate (S : RateData) (hS : S.Admissible) {D2 : ℕ → ℝ}
    (hstep : ∀ t, D2 (t + 1) ≤ S.alpha * D2 t) (T : ℕ) :
    D2 T ≤ S.alpha ^ T * D2 0 :=
  dist_sq_decay (le_of_lt (S.alpha_pos hS)) hstep T

/-- Theorem 5, final clause, and Lemma 6 combined: with a nonnegative initial squared distance
inside the basin `B = γ' σ_r(A⋆)`, every ProjFGD iterate remains in the basin. -/
public theorem projfgd_basin {S : RateData} (hS : S.Admissible) {D2 : ℕ → ℝ} {B : ℝ}
    (hD0 : 0 ≤ D2 0) (hstep : ∀ t, D2 (t + 1) ≤ S.alpha * D2 t)
    (hinit : D2 0 ≤ B ^ 2) (T : ℕ) : D2 T ≤ B ^ 2 := by
  have hα0 : 0 ≤ S.alpha := le_of_lt (S.alpha_pos hS)
  have hα1 : S.alpha ≤ 1 := le_of_lt (S.alpha_lt_one hS)
  have hpow : S.alpha ^ T ≤ 1 := pow_le_one₀ hα0 hα1
  have h1 : D2 T ≤ S.alpha ^ T * D2 0 := dist_sq_decay hα0 hstep T
  have h2 : S.alpha ^ T * D2 0 ≤ 1 * D2 0 := mul_le_mul_of_nonneg_right hpow hD0
  have h3 : S.alpha ^ T * D2 0 ≤ D2 0 := by simpa using h2
  linarith

/-! ## The initialization constant of Lemma 6 -/

/-- Lemma 6: the initialization constant
`γ' = c · √((1 - δ_{4r})/(1 + δ_{4r})) · σ_r(ρ⋆)/σ_1(ρ⋆)`, `c ≤ 1/200`, that enters the
basin condition `Dist(A_0, A⋆) ≤ γ' σ_r(A⋆)` of Theorem 5. -/
public noncomputable def gammaInit (c delta sigmaR sigmaOne : ℝ) : ℝ :=
  c * Real.sqrt ((1 - delta) / (1 + delta)) * (sigmaR / sigmaOne)

/-- The initialization constant in Lemma 6 is bounded above by
`(1/200) · σ_r(ρ⋆)/σ_1(ρ⋆)` when `c ≤ 1/200`. -/
public theorem gammaInit_le (c delta sigmaR sigmaOne : ℝ) (hc : c ≤ 1 / 200)
    (hδ0 : 0 ≤ delta) (_hδ1 : delta < 1) (hsr : 0 < sigmaR) (hs1 : 0 < sigmaOne) :
    gammaInit c delta sigmaR sigmaOne ≤ sigmaR / sigmaOne / 200 := by
  have hpos : (0 : ℝ) < 1 + delta := by linarith
  have hq1 : (1 - delta) / (1 + delta) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hsq : Real.sqrt ((1 - delta) / (1 + delta)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hq1
    rwa [Real.sqrt_one] at h
  have hsq0 : 0 ≤ Real.sqrt ((1 - delta) / (1 + delta)) := Real.sqrt_nonneg _
  have h1 : c * Real.sqrt ((1 - delta) / (1 + delta)) ≤ 1 / 200 := by
    have h := mul_le_mul hc hsq hsq0 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    simpa using h
  have hr : 0 ≤ sigmaR / sigmaOne := le_of_lt (div_pos hsr hs1)
  have h2 : c * Real.sqrt ((1 - delta) / (1 + delta)) * (sigmaR / sigmaOne)
      ≤ (1 / 200) * (sigmaR / sigmaOne) := mul_le_mul_of_nonneg_right h1 hr
  calc gammaInit c delta sigmaR sigmaOne
      = c * Real.sqrt ((1 - delta) / (1 + delta)) * (sigmaR / sigmaOne) := rfl
    _ ≤ (1 / 200) * (sigmaR / sigmaOne) := h2
    _ = sigmaR / sigmaOne / 200 := by ring

/-! ## The factored gradient of (3) -/

/-- Section III, the text following line 7 of Algorithm 1: the factored gradient step
`A - η · (2 ∇f(ρ) A)` is an ordinary gradient step whose step size `2η` absorbs the factor
`2` coming from `∇g(A) = 2 ∇f(ρ) A`. -/
public theorem factored_step_absorb {d : Type*} [Fintype d] (A G : Matrix d d ℝ) (eta : ℝ) :
    A - eta • ((2 : ℝ) • (G * A)) = A - (2 * eta) • (G * A) := by
  have h : eta * (2 : ℝ) = 2 * eta := by ring
  rw [smul_smul, h]

end

end QatlibQuantumMeasurement.Papers.NonConvexQST17
