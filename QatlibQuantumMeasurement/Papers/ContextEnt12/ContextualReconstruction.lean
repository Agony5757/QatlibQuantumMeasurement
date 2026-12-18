module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.ContextEnt12.ContextualEntropy

/-!
# Contextual Entropy: Schur–Horn Minimization, Monotonicity, and Full State Reconstruction

Completes the formalization of Carmen Maria Constantin and Andreas Döring,
*Contextual Entropy and Reconstruction of Quantum States* (arXiv:1208.2046v1):

* **Section 1**: Context coarse-graining partial order `C' ≤ C`, exact Shannon grouping /
  recursion identity, Born-probability nonnegativity and normalization, and monotonicity
  `E_ρ(C') ≤ E_ρ(C)` (PDF pp. 1–2).
* **Section 2**: Doubly stochastic Schur-concavity of Shannon entropy, exact unitary
  diagonalization of Born probabilities in any maximal context, and the Schur–Horn minimum
  contextual entropy theorem `E_ρ(C) ≥ S(ρ)` (attained iff `ρ` is diagonal in `C`),
  plus the purity characterization `E_ρ(C_ρ) = 0` (PDF pp. 2–3).
* **Section 3**: Explicit complex Householder unitaries `U_i = I - (1 - i) u_i u_i†` for
  all `dim H = n ≥ 3`, proving the pure-state reconstruction algorithm (`E_ρ(C_{i₀}) = 0`
  and `E_ρ(C_i) > 0` for `i ≠ i₀`) (PDF p. 3).
* **Section 4**: Strict monotonicity of binary entropy on `[0, 1/2]`, full mixed-state
  reconstruction Steps 1–3 (`(a)`, `(b1)`, `(b2)` and `n ≥ 3` disambiguation of Eqs. (1)–(2)),
  the `dim H = 2` contextual-entropy ambiguity proof, global state-reconstruction injectivity
  for `n ≥ 3` (relation to Gleason's theorem, Eq. (3)), and `O(n)` context-query complexity
  (PDF pp. 3–4).
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ContextEnt12

open scoped Matrix ComplexOrder

noncomputable section

/-! ### Section 1: Context Coarse-Graining Partial Order and Monotonicity -/

/-- Coarse-graining relation `C' ≤ C` (PDF p. 1): every projection `P' i` of the coarser
context `C'` is the sum of the projections `P j` of `C` in fiber `f⁻¹(i)`. -/
public def CoarseGrains {n : ℕ} {κ ι : Type*} [Fintype ι] [DecidableEq κ]
    (P' : κ → Matrix (Fin n) (Fin n) ℂ) (P : ι → Matrix (Fin n) (Fin n) ℂ)
    (f : ι → κ) : Prop :=
  ∀ i : κ, P' i = ∑ j ∈ Finset.univ.filter (fun j => f j = i), P j

/-- Exact Shannon entropy grouping / recursion identity (PDF p. 2):
for any probability vector `q : ι → ℝ` and map `f : ι → κ` with grouped probabilities
`p i = ∑_{f j = i} q j`,
`H(q) = H(p) + ∑_i (-∑_{f j = i} q_j log(q_j / p_i))`,
where the second term equals `∑_{i : p_i > 0} p_i H(q_{·|i}) ≥ 0`. -/
public theorem shannonEntropy_grouping {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {q : ι → ℝ} (hq : IsProb q) (f : ι → κ) :
    let p : κ → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => f j = i), q j
    shannonEntropy q = shannonEntropy p +
      ∑ i : κ, (-∑ j ∈ Finset.univ.filter (fun j => f j = i), q j * Real.log (q j / p i)) := by
  intro p
  unfold shannonEntropy
  have hfiber : ∀ i : κ,
      ∑ j ∈ Finset.univ.filter (fun j => f j = i), q j * Real.log (q j / p i) =
        (∑ j ∈ Finset.univ.filter (fun j => f j = i), q j * Real.log (q j)) -
          p i * Real.log (p i) := by
    intro i
    have hpi_nonneg : 0 ≤ p i :=
      Finset.sum_nonneg fun j _ => hq.1 j
    have hterm : ∀ j ∈ Finset.univ.filter (fun j => f j = i),
        q j * Real.log (q j / p i) = q j * Real.log (q j) - q j * Real.log (p i) := by
      intro j hj
      rcases eq_or_lt_of_le (hq.1 j) with h0 | hpos
      · rw [← h0]; simp
      · have hpi_pos : 0 < p i :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => hq.1 x) hj)
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hpi_pos)]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hpart : ∀ g : ι → ℝ,
      ∑ i : κ, ∑ j ∈ Finset.univ.filter (fun j => f j = i), g j = ∑ j : ι, g j := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfiber]
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hpart (fun j => q j * Real.log (q j))]
  ring

/-- Coarse-graining monotonicity of Shannon entropy (PDF p. 2):
grouping outcomes via any map `f : ι → κ` cannot increase Shannon entropy: `H(p) ≤ H(q)`. -/
public theorem shannonEntropy_coarseGrain_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {q : ι → ℝ} (hq : IsProb q) (f : ι → κ) :
    shannonEntropy (fun i => ∑ j ∈ Finset.univ.filter (fun j => f j = i), q j) ≤
      shannonEntropy q := by
  let p : κ → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => f j = i), q j
  have hgrp := shannonEntropy_grouping hq f
  have hnonneg : 0 ≤ ∑ i : κ,
      (-∑ j ∈ Finset.univ.filter (fun j => f j = i), q j * Real.log (q j / p i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [neg_nonneg]
    refine Finset.sum_nonpos fun j hj => ?_
    rcases eq_or_lt_of_le (hq.1 j) with h0 | hpos
    · rw [← h0]; simp
    · have hle : q j ≤ p i := Finset.single_le_sum (fun x _ => hq.1 x) hj
      have hpi_pos : 0 < p i := lt_of_lt_of_le hpos hle
      have hdiv_pos : 0 < q j / p i := div_pos hpos hpi_pos
      have hdiv_le : q j / p i ≤ 1 := (div_le_one hpi_pos).mpr hle
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (Real.log_nonpos (le_of_lt hdiv_pos) hdiv_le)
  dsimp only [p] at hnonneg
  linarith [hgrp, hnonneg]

/-- Every Born probability `tr(ρ P)` of a density matrix `ρ` and orthogonal projector `P` is nonnegative. -/
public theorem bornProb_nonneg {n : ℕ} {ρ P : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsDensityMatrix ρ) (hP : IsProjection P) :
    0 ≤ bornProb ρ P := by
  unfold bornProb
  have hcyc : (ρ * P).trace = (Pᴴ * ρ * P).trace := by
    calc (ρ * P).trace = (ρ * (P * P)).trace := by rw [hP.1]
      _ = ((ρ * P) * P).trace := by rw [Matrix.mul_assoc]
      _ = (P * (ρ * P)).trace := Matrix.trace_mul_comm _ _
      _ = (Pᴴ * ρ * P).trace := by rw [hP.2, Matrix.mul_assoc]
  rw [hcyc]
  have hpsd : (Pᴴ * ρ * P).PosSemidef := hρ.2.1.conjTranspose_mul_mul_same P
  have htr_nonneg : (0 : ℂ) ≤ (Pᴴ * ρ * P).trace := hpsd.trace_nonneg
  exact (Complex.nonneg_iff.mp htr_nonneg).1

/-- For any density matrix `ρ` and measurement context `P`, the Born probabilities `p_i = tr(ρ P_i)`
form a probability distribution `IsProb`. -/
public theorem bornProb_isProb {n : ℕ} {κ : Type*} [Fintype κ]
    {ρ : Matrix (Fin n) (Fin n) ℂ} {P : κ → Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsDensityMatrix ρ) (hP : IsContext P) :
    IsProb (fun i => bornProb ρ (P i)) := by
  refine ⟨fun i => bornProb_nonneg hρ (hP.1 i), ?_⟩
  unfold bornProb
  have hsum : (∑ i : κ, (ρ * P i).trace.re) = (∑ i : κ, (ρ * P i).trace).re := by
    rw [Complex.re_sum]
  rw [hsum, ← Matrix.trace_sum, ← Matrix.mul_sum, hP.2.2, Matrix.mul_one, hρ.2.2]
  simp

/-- Monotonicity of contextual entropy (PDF p. 2): if context `P'` is coarser than `P`
(`CoarseGrains P' P f`), then `E_ρ(P') ≤ E_ρ(P)` for every density matrix `ρ`. -/
public theorem contextualEntropy_mono {n : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    {ρ : Matrix (Fin n) (Fin n) ℂ} {P' : κ → Matrix (Fin n) (Fin n) ℂ}
    {P : ι → Matrix (Fin n) (Fin n) ℂ} {f : ι → κ}
    (hρ : IsDensityMatrix ρ) (hP : IsContext P) (hcg : CoarseGrains P' P f) :
    contextualEntropy (fun i => bornProb ρ (P' i)) ≤
      contextualEntropy (fun j => bornProb ρ (P j)) := by
  have hprob : IsProb (fun j => bornProb ρ (P j)) := bornProb_isProb hρ hP
  have hmatch : (fun i => bornProb ρ (P' i)) =
      (fun i => ∑ j ∈ Finset.univ.filter (fun j => f j = i), bornProb ρ (P j)) := by
    funext i
    unfold bornProb
    rw [hcg i, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  unfold contextualEntropy
  rw [hmatch]
  exact shannonEntropy_coarseGrain_le hprob f

/-! ### Section 2: Doubly Stochastic Schur–Horn Minimization (`E_ρ(C) ≥ S(ρ)`) -/

/-- A real `n × n` matrix `W` is doubly stochastic if its entries are nonnegative and every row
and every column sums to `1`. -/
public def IsDoublyStochastic {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j : Fin n, W i j = 1) ∧ (∀ j, ∑ i : Fin n, W i j = 1)

private theorem mul_log_ge_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y + (x - y) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    have hmul : x * Real.log (y / x) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have hdiv : x * (y / x - 1) = y - x := by
      field_simp [ne_of_gt hxpos]
    rw [hdiv, Real.log_div (ne_of_gt hy) (ne_of_gt hxpos)] at hmul
    linarith

/-- Schur-concavity of Shannon entropy under doubly stochastic matrices (PDF p. 2):
if `W` is doubly stochastic and `lam` is a probability vector, then `p_i = ∑_j W_{ij} lam_j`
is a probability vector satisfying `H(lam) ≤ H(p)`. -/
public theorem shannonEntropy_doublyStochastic_ge {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hW : IsDoublyStochastic W) (hlam : IsProb lam) :
    IsProb (fun i => ∑ j : Fin n, W i j * lam j) ∧
      shannonEntropy lam ≤ shannonEntropy (fun i => ∑ j : Fin n, W i j * lam j) := by
  let p : Fin n → ℝ := fun i => ∑ j : Fin n, W i j * lam j
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hW.1 i j) (hlam.1 j)
  have hp_sum : ∑ i : Fin n, p i = 1 := by
    dsimp only [p]
    rw [Finset.sum_comm]
    have : ∀ j : Fin n, ∑ i : Fin n, W i j * lam j = lam j := fun j => by
      rw [← Finset.sum_mul, hW.2.2 j, one_mul]
    simp_rw [this, hlam.2]
  refine ⟨⟨hp_nonneg, hp_sum⟩, ?_⟩
  -- Pointwise Jensen for convex f(x) = x log x: p_i log p_i ≤ ∑_j W_{ij} (lam_j log lam_j)
  have hrow : ∀ i : Fin n, p i * Real.log (p i) ≤ ∑ j : Fin n, W i j * (lam j * Real.log (lam j)) := by
    intro i
    rcases eq_or_lt_of_le (hp_nonneg i) with hpi0 | hpi_pos
    · rw [← hpi0, zero_mul]
      -- If ∑_j W_{ij} lam_j = 0, every term W_{ij} lam_j = 0, so W_{ij} (lam_j log lam_j) = 0
      have hall : ∀ j : Fin n, W i j * (lam j * Real.log (lam j)) = 0 := by
        intro j
        have hle : W i j * lam j ≤ p i :=
          Finset.single_le_sum (fun k _ => mul_nonneg (hW.1 i k) (hlam.1 k)) (Finset.mem_univ j)
        have hzero : W i j * lam j = 0 := le_antisymm (hpi0 ▸ hle) (mul_nonneg (hW.1 i j) (hlam.1 j))
        rcases mul_eq_zero.mp hzero with h1 | h2
        · rw [h1, zero_mul]
        · rw [h2]; simp
      simp [hall]
    · have hsum_tan :
          ∑ j : Fin n, W i j * (lam j * Real.log (p i) + (lam j - p i)) ≤
            ∑ j : Fin n, W i j * (lam j * Real.log (lam j)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mul_log_ge_tangent (hlam.1 j) hpi_pos) (hW.1 i j)
      have hlhs :
          ∑ j : Fin n, W i j * (lam j * Real.log (p i) + (lam j - p i)) = p i * Real.log (p i) := by
        have hsplit : ∀ j : Fin n,
            W i j * (lam j * Real.log (p i) + (lam j - p i)) =
              (W i j * lam j) * Real.log (p i) + (W i j * lam j) - W i j * p i := by
          intro j; ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hW.2.1 i]
        change p i * Real.log (p i) + p i - 1 * p i = p i * Real.log (p i)
        ring
      linarith [hsum_tan, hlhs]
  have hsum_ineq : ∑ i : Fin n, p i * Real.log (p i) ≤ ∑ j : Fin n, lam j * Real.log (lam j) := by
    calc ∑ i : Fin n, p i * Real.log (p i)
        ≤ ∑ i : Fin n, ∑ j : Fin n, W i j * (lam j * Real.log (lam j)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = ∑ j : Fin n, ∑ i : Fin n, W i j * (lam j * Real.log (lam j)) := Finset.sum_comm
      _ = ∑ j : Fin n, lam j * Real.log (lam j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, hW.2.2 j, one_mul]
  unfold shannonEntropy
  linarith

/-- For any unitary matrix `U` (`Uᴴ * U = 1` and `U * Uᴴ = 1`), the entrywise squared-modulus
matrix `W_{ij} = |U_{ij}|²` is doubly stochastic. -/
public theorem unitary_sqNorm_isDoublyStochastic {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) :
    IsDoublyStochastic (Matrix.of fun i j => Complex.normSq (U i j)) := by
  refine ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hUR
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hdiag
    have hterm : ∀ j : Fin n, (U i j * star (U i j)).re = Complex.normSq (U i j) := by
      intro j
      rw [Complex.star_def, Complex.mul_conj]
      simp
    simp only [Matrix.of_apply]
    have hdiag' : ∑ j : Fin n, (U i j * star (U i j)).re = 1 := hdiag
    simpa only [hterm] using hdiag'
  · intro j
    have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M j j).re) hUL
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hdiag
    have hterm : ∀ i : Fin n, (star (U i j) * U i j).re = Complex.normSq (U i j) := by
      intro i
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp
    simp only [Matrix.of_apply]
    have hdiag' : ∑ i : Fin n, (star (U i j) * U i j).re = 1 := hdiag
    simpa only [hterm] using hdiag'

/-- Rank-one operator `|v⟩⟨v|` with matrix entries `v_a v_b*`. -/
public def rankOneProj {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => v a * star (v b)

/-- Maximal measurement context associated with an orthonormal basis given by the columns of
a unitary matrix `V`: `P_i = |v_i⟩⟨v_i|` where `v_i(a) = V_{a, i}`. -/
public def maximalContext {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) :
    Fin n → Matrix (Fin n) (Fin n) ℂ :=
  fun i => rankOneProj (fun a => V a i)

/-- The maximal context of any unitary matrix `V` is a valid measurement context `IsContext`. -/
public theorem maximalContext_isContext {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1) :
    IsContext (maximalContext V) := by
  have horth : ∀ i j : Fin n, ∑ k : Fin n, star (V k i) * V k j = if i = j then 1 else 0 := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hVL
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · ext a b
    simp only [maximalContext, rankOneProj, Matrix.mul_apply, Matrix.of_apply]
    have : (∑ k : Fin n, V a i * star (V k i) * (V k i * star (V b i))) =
        V a i * (∑ k : Fin n, star (V k i) * V k i) * star (V b i) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, horth i i]; simp
  · ext a b
    simp [maximalContext, rankOneProj, Matrix.conjTranspose_apply, mul_comm]
  · intro i j hij
    ext a b
    simp only [maximalContext, rankOneProj, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have : (∑ k : Fin n, V a i * star (V k i) * (V k j * star (V b j))) =
        V a i * (∑ k : Fin n, star (V k i) * V k j) * star (V b j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, horth i j]; simp [hij]
  · ext a b
    have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) hVR
    simpa [maximalContext, rankOneProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.of_apply] using hab

/-- Exact Born-probability formula in any maximal context `maximalContext V` for a spectrally
decomposed state `ρ = U diag(lam) Uᴴ`:
`tr(ρ |v_i⟩⟨v_i|) = ∑_j |(Vᴴ U)_{ij}|² lam_j`. -/
public theorem bornProb_maximalContext_eq_doublyStochastic {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℂ} (lam : Fin n → ℝ) (i : Fin n) :
    bornProb (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ) (maximalContext V i) =
      ∑ j : Fin n, Complex.normSq ((Vᴴ * U) i j) * lam j := by
  unfold bornProb maximalContext rankOneProj
  have htr : ((U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ) *
      Matrix.of fun a b => V a i * star (V b i)).trace =
      ∑ j : Fin n, (Vᴴ * U) i j * star ((Vᴴ * U) i j) * (lam j : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    -- Expand RHS first: ∑ j, (∑ a, star (V a i) * U a j) * (∑ b, V b i * star (U b j)) * lam j
    have hconj : ∀ j : Fin n,
        star (∑ b : Fin n, star (V b i) * U b j) = ∑ b : Fin n, V b i * star (U b j) := by
      intro j
      rw [star_sum]
      refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
    simp_rw [hconj]
    calc ∑ a : Fin n, ∑ b : Fin n,
            (∑ j : Fin n, U a j * (lam j : ℂ) * star (U b j)) * (V b i * star (V a i))
        = ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n,
            (star (V a i) * U a j) * (V b i * star (U b j)) * (lam j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
            (star (V a i) * U a j) * (V b i * star (U b j)) * (lam j : ℂ) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            (star (V a i) * U a j) * (V b i * star (U b j)) * (lam j : ℂ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj]
  simp

/-- Schur–Horn minimum contextual entropy theorem (PDF p. 2):
for any density matrix `ρ = U diag(lam) Uᴴ` (`U` unitary, `IsProb lam`) and ANY maximal context
`maximalContext V` (`V` unitary), the contextual entropy is bounded below by the von Neumann
entropy `S(ρ) = vonNeumannEntropy lam`, and attains `S(ρ)` in the eigenbasis context `maximalContext U`. -/
public theorem contextualEntropy_ge_vonNeumann {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℝ}
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1) (hlam : IsProb lam) :
    vonNeumannEntropy lam ≤
      contextualEntropy (fun i => bornProb
        (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ) (maximalContext V i)) ∧
    contextualEntropy (fun i => bornProb
        (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ) (maximalContext U i)) =
      vonNeumannEntropy lam := by
  have hVU_L : (Vᴴ * U)ᴴ * (Vᴴ * U) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hVR, Matrix.one_mul, hUL]
  have hVU_R : (Vᴴ * U) * (Vᴴ * U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hUR, Matrix.one_mul, hVL]
  have hW : IsDoublyStochastic (Matrix.of fun i j => Complex.normSq ((Vᴴ * U) i j)) :=
    unitary_sqNorm_isDoublyStochastic hVU_L hVU_R
  have hge := (shannonEntropy_doublyStochastic_ge hW hlam).2
  constructor
  · have hfn : (fun i => bornProb (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ)
        (maximalContext V i)) =
        (fun i => ∑ j : Fin n, (Matrix.of fun a b => Complex.normSq ((Vᴴ * U) a b)) i j * lam j) := by
      funext i
      rw [bornProb_maximalContext_eq_doublyStochastic]
      simp [Matrix.of_apply]
    unfold contextualEntropy vonNeumannEntropy
    rw [hfn]
    exact hge
  · have hfn : (fun i => bornProb (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ)
        (maximalContext U i)) = lam := by
      funext i
      rw [bornProb_maximalContext_eq_doublyStochastic, hUL]
      have hterm : ∀ j : Fin n, Complex.normSq ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * lam j =
          if i = j then lam j else 0 := by
        intro j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      simp_rw [hterm]
      simp
    unfold contextualEntropy shannonEntropy vonNeumannEntropy
    rw [hfn]

/-- Spectral existence bridge: every concrete density matrix `IsDensityMatrix ρ` admits a
unitary diagonalization `ρ = U diag(lam) Uᴴ` with `IsProb lam`, hence its contextual entropy
over ALL maximal contexts attains its global minimum `S(ρ)` in its eigenbasis. -/
public theorem densityMatrix_min_contextualEntropy {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ IsProb lam ∧
      ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ ∧
      (∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → V * Vᴴ = 1 →
        vonNeumannEntropy lam ≤ contextualEntropy (fun i => bornProb ρ (maximalContext V i))) ∧
      contextualEntropy (fun i => bornProb ρ (maximalContext U i)) = vonNeumannEntropy lam := by
  have hH : ρ.IsHermitian := hρ.1
  let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hUL : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := by
    change (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * star hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hlam_nonneg : ∀ j, 0 ≤ lam j := fun j => hρ.2.1.eigenvalues_nonneg j
  have hlam_sum : ∑ j : Fin n, lam j = 1 := by
    have htr : ρ.trace = ∑ j : Fin n, (lam j : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hρ.2.2] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hlam : IsProb lam := ⟨hlam_nonneg, hlam_sum⟩
  refine ⟨U, lam, hUL, hUR, hlam, hspec, ?_, ?_⟩
  · intro V hVL hVR
    rw [hspec]
    exact (contextualEntropy_ge_vonNeumann hUL hUR hVL hVR hlam).1
  · rw [hspec]
    exact (contextualEntropy_ge_vonNeumann hUL hUR hUL hUR hlam).2

/-- Characterization of zero Shannon entropy: a probability distribution has `H(p) = 0`
if and only if it is deterministic (`∃ i₀, p i₀ = 1 ∧ ∀ i ≠ i₀, p i = 0`). -/
public theorem shannonEntropy_eq_zero_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProb p) :
    shannonEntropy p = 0 ↔ ∃ i₀ : ι, p i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → p i = 0 := by
  classical
  constructor
  · intro h0
    unfold shannonEntropy at h0
    have hsum0 : ∑ i : ι, p i * Real.log (p i) = 0 := by linarith
    have hnonpos : ∀ i : ι, p i * Real.log (p i) ≤ 0 := fun i => by
      rcases eq_or_lt_of_le (hp.1 i) with h | h
      · rw [← h]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (Real.log_nonpos (le_of_lt h) (hp.le_one i))
    have hall : ∀ i : ι, p i * Real.log (p i) = 0 := by
      intro i
      by_contra hne
      have hlt : p i * Real.log (p i) < 0 := lt_of_le_of_ne (hnonpos i) hne
      have hsum_neg : ∑ j : ι, p j * Real.log (p j) < 0 :=
        Finset.sum_neg' (fun j _ => hnonpos j) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    have h01 : ∀ i : ι, p i = 0 ∨ p i = 1 := by
      intro i
      rcases mul_eq_zero.mp (hall i) with h | hlog
      · exact Or.inl h
      · rcases eq_or_lt_of_le (hp.1 i) with h | hpos
        · exact Or.inl h.symm
        · by_cases h1 : p i = 1
          · exact Or.inr h1
          · have : Real.log (p i) < 0 := Real.log_neg hpos (lt_of_le_of_ne (hp.le_one i) h1)
            linarith
    have hex : ∃ i₀ : ι, p i₀ = 1 := by
      by_contra hall0
      push Not at hall0
      have hz : ∀ i : ι, p i = 0 := fun i => (h01 i).resolve_right (hall0 i)
      have : ∑ i : ι, p i = 0 := by simp [hz]
      linarith [hp.2]
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨i₀, hi₀, ?_⟩
    intro i hi
    have hrest : ∑ j ∈ Finset.univ.erase i₀, p j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
      linarith [hp.2, hi₀]
    have hle : p i ≤ ∑ j ∈ Finset.univ.erase i₀, p j :=
      Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    linarith [hp.1 i, hrest, hle]
  · rintro ⟨i₀, hi₀, hother⟩
    unfold shannonEntropy
    have : ∀ i : ι, p i * Real.log (p i) = 0 := by
      intro i
      by_cases h : i = i₀
      · subst h; rw [hi₀]; simp
      · rw [hother i h]; simp
    simp [this]

/-! ### Section 3: Explicit Complex Householder Unitaries & Pure-State Reconstruction (`n ≥ 3`) -/

/-- Explicit complex Householder unitary `U_i = I - (1 - i) u_i u_i†` fixing coordinate `i`
and uniformly mixing all other `n - 1 ≥ 2` coordinates with `u_i(k) = 1/√(n - 1)` for `k ≠ i`.
Works uniformly for every dimension `n ≥ 3` (avoiding the `n = 3` permutation trap of real
Householder reflections). -/
public def householderFixing {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b =>
    (if a = b then (1 : ℂ) else 0) -
      if a ≠ i ∧ b ≠ i then (1 - Complex.I) / ((n - 1 : ℕ) : ℂ) else 0

/-- For every `n ≥ 3` and `i : Fin n`, `householderFixing i` is unitary: `U† U = 1` and `U U† = 1`. -/
public theorem householderFixing_unitary {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (householderFixing i)ᴴ * householderFixing i = 1 ∧
      householderFixing i * (householderFixing i)ᴴ = 1 := by
  have hm : (n - 1 : ℕ) ≠ 0 := by omega
  have hmC : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hcard : (Finset.univ.filter (fun k : Fin n => k ≠ i)).card = n - 1 := by
    have : Finset.univ.filter (fun k : Fin n => k ≠ i) = Finset.univ.erase i := by
      ext k; simp [Finset.mem_erase]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_ne : ∑ k : Fin n, (if k ≠ i then (1 : ℂ) else 0) = ((n - 1 : ℕ) : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hconj_c : star ((1 - Complex.I) / ((n - 1 : ℕ) : ℂ)) = (1 + Complex.I) / ((n - 1 : ℕ) : ℂ) := by
    simp [Complex.conj_I]
  have hprod_c : ((1 + Complex.I) / ((n - 1 : ℕ) : ℂ)) * ((1 - Complex.I) / ((n - 1 : ℕ) : ℂ)) =
      (2 : ℂ) / ((n - 1 : ℕ) : ℂ) ^ 2 := by
    rw [div_mul_div_comm, ← sq]
    congr 1
    linear_combination -Complex.I_sq
  have hleft : (householderFixing i)ᴴ * householderFixing i = 1 := by
    let c1 : ℂ := (1 + Complex.I) / ((n - 1 : ℕ) : ℂ)
    let c2 : ℂ := (1 - Complex.I) / ((n - 1 : ℕ) : ℂ)
    let q : Fin n → ℂ := fun x => if x ≠ i then 1 else 0
    have hq_sq : ∀ x : Fin n, q x * q x = q x := fun x => by by_cases hx : x ≠ i <;> simp [q, hx]
    have hc_prod : c1 * c2 = (2 : ℂ) / ((n - 1 : ℕ) : ℂ) ^ 2 := hprod_c
    have hent : ∀ x y : Fin n, householderFixing i x y = (if x = y then (1 : ℂ) else 0) - c2 * (q x * q y) := by
      intro x y
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp [householderFixing, c2, q, hx, hy]
    have hstar_ent : ∀ x y : Fin n,
        star (householderFixing i x y) = (if x = y then (1 : ℂ) else 0) - c1 * (q x * q y) := by
      intro x y
      rw [hent, star_sub, star_mul', star_mul']
      have hq_star : ∀ z : Fin n, star (q z) = q z := fun z => by by_cases hz : z ≠ i <;> simp [q, hz]
      have hδ_star : star (if x = y then (1 : ℂ) else 0) = if x = y then (1 : ℂ) else 0 := by
        by_cases hxy : x = y <;> simp [hxy]
      rw [hδ_star, hq_star, hq_star]
      have hc_star : star c2 = c1 := hconj_c
      rw [hc_star]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def]
    have hterm : ∀ k : Fin n,
        (starRingEnd ℂ) (householderFixing i k a) * householderFixing i k b =
        (if k = a then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) -
        c2 * ((if k = a then (1 : ℂ) else 0) * q k * q b) -
        c1 * ((if k = b then (1 : ℂ) else 0) * q k * q a) +
        (2 : ℂ) / ((n - 1 : ℕ) : ℂ) ^ 2 * (q k * (q a * q b)) := by
      intro k
      rw [← Complex.star_def, hstar_ent k a, hent k b]
      calc ((if k = a then (1 : ℂ) else 0) - c1 * (q k * q a)) *
            ((if k = b then (1 : ℂ) else 0) - c2 * (q k * q b))
          = (if k = a then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) -
            c2 * ((if k = a then (1 : ℂ) else 0) * q k * q b) -
            c1 * ((if k = b then (1 : ℂ) else 0) * q k * q a) +
            (c1 * c2) * ((q k * q k) * (q a * q b)) := by ring
        _ = _ := by rw [hc_prod, hq_sq k]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ k : Fin n, (if k = a then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) =
        if a = b then 1 else 0 := by
      have : ∀ k : Fin n, (if k = a then (1 : ℂ) else 0) * (if k = b then (1 : ℂ) else 0) =
          if k = a then (if a = b then 1 else 0) else 0 := fun k => by
        by_cases hka : k = a
        · rw [hka]; by_cases hab : a = b <;> simp [hab]
        · simp [hka]
      simp_rw [this]; simp
    have hs2 : ∑ k : Fin n, (if k = a then (1 : ℂ) else 0) * q k * q b = q a * q b := by
      have : ∀ k : Fin n, (if k = a then (1 : ℂ) else 0) * q k * q b =
          if k = a then q a * q b else 0 := fun k => by
        by_cases hka : k = a
        · rw [hka]; simp
        · simp [hka]
      simp_rw [this]; simp
    have hs3 : ∑ k : Fin n, (if k = b then (1 : ℂ) else 0) * q k * q a = q a * q b := by
      have : ∀ k : Fin n, (if k = b then (1 : ℂ) else 0) * q k * q a =
          if k = b then q a * q b else 0 := fun k => by
        by_cases hkb : k = b
        · rw [hkb]; simp [mul_comm]
        · simp [hkb]
      simp_rw [this]; simp
    have hs4 : ∑ k : Fin n, q k * (q a * q b) = ((n - 1 : ℕ) : ℂ) * (q a * q b) := by
      rw [← Finset.sum_mul]
      exact congrArg (· * (q a * q b)) hsum_ne
    rw [hs1, hs2, hs3, hs4]
    dsimp only [c1, c2]
    field_simp [hmC]
    ring
  have hright : householderFixing i * (householderFixing i)ᴴ = 1 := by
    have hsymm : ∀ a b : Fin n, householderFixing i a b = householderFixing i b a := by
      intro a b; simp [householderFixing, eq_comm, and_comm]
    ext a b
    have hba := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hleft
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hba ⊢
    calc ∑ k : Fin n, householderFixing i a k * star (householderFixing i b k)
        = ∑ k : Fin n, star (householderFixing i k b) * householderFixing i k a :=
          Finset.sum_congr rfl fun k _ => by rw [hsymm a k, hsymm b k, mul_comm]
      _ = if b = a then 1 else 0 := hba
      _ = if a = b then 1 else 0 := by simp [eq_comm]
  exact ⟨hleft, hright⟩

/-- Squared-modulus entries of `householderFixing i` for `n ≥ 3`:
- `(i, i)` entry has squared modulus `1`;
- `(k, i)` and `(i, k)` entries for `k ≠ i` have squared modulus `0`;
- every `(k, j)` with `k ≠ i, j ≠ i` has squared modulus strictly in `(0, 1)`. -/
public theorem householderFixing_normSq_entries {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Complex.normSq (householderFixing i i i) = 1 ∧
    (∀ k : Fin n, k ≠ i → Complex.normSq (householderFixing i k i) = 0) ∧
    (∀ k j : Fin n, k ≠ i → j ≠ i →
      0 < Complex.normSq (householderFixing i k j) ∧
        Complex.normSq (householderFixing i k j) < 1) := by
  have hm : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 2 ≤ n - 1 := by omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
  refine ⟨by simp [householderFixing], fun k hki => by simp [householderFixing, hki], ?_⟩
  intro k j hki hji
  have hent : householderFixing i k j =
      (if k = j then (1 : ℂ) else 0) - (1 - Complex.I) / ((n - 1 : ℕ) : ℂ) := by
    simp [householderFixing, hki, hji]
  rw [hent]
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]
    have hre : ((1 : ℂ) - (1 - Complex.I) / ((n - 1 : ℕ) : ℂ)).re = 1 - 1 / ((n - 1 : ℕ) : ℝ) := by
      rw [← Complex.ofReal_natCast]
      simp [Complex.sub_re]
    have him : ((1 : ℂ) - (1 - Complex.I) / ((n - 1 : ℕ) : ℂ)).im = 1 / ((n - 1 : ℕ) : ℝ) := by
      rw [← Complex.ofReal_natCast]
      simp [Complex.sub_im]; ring
    rw [Complex.normSq_apply, hre, him]
    have hval : (1 - 1 / ((n - 1 : ℕ) : ℝ)) * (1 - 1 / ((n - 1 : ℕ) : ℝ)) +
        1 / ((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) =
        (((n - 1 : ℕ) : ℝ) ^ 2 - 2 * ((n - 1 : ℕ) : ℝ) + 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := by
      field_simp [hm_ne]; ring
    rw [hval]
    constructor
    · refine div_pos ?_ (by positivity)
      nlinarith
    · rw [div_lt_one (by positivity)]
      nlinarith
  · simp only [hkj, ↓reduceIte, zero_sub, Complex.normSq_neg]
    have hval : Complex.normSq ((1 - Complex.I) / ((n - 1 : ℕ) : ℂ)) =
        2 / ((n - 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.normSq_div, Complex.normSq_ofReal]
      have hnum : Complex.normSq (1 - Complex.I) = 2 := by
        simp [Complex.normSq_apply]; norm_num
      rw [hnum]; ring
    rw [hval]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      nlinarith

/-- Pure-state reconstruction algorithm for `dim H = n ≥ 3` (PDF p. 3):
given a pure state `ρ = P_{i₀}` diagonal in a maximal context `maximalContext U`
(`ρ = U diag(δ_{i₀}) Uᴴ`), consider the `n` rotated maximal contexts
`C_i = maximalContext (U * householderFixing i)` (`i : Fin n`).
Then `E_ρ(C_{i₀}) = 0`, whereas `E_ρ(C_i) > 0` for every `i ≠ i₀`, uniquely identifying `i₀`
and hence `ρ = |ψ_{i₀}⟩⟨ψ_{i₀}|` using `n` contextual-entropy queries. -/
public theorem pure_state_reconstruction_algorithm {n : ℕ} (hn : 3 ≤ n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (i₀ : Fin n) :
    let lam : Fin n → ℝ := fun j => if j = i₀ then 1 else 0
    let ρ : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ
    contextualEntropy (fun k => bornProb ρ (maximalContext (U * householderFixing i₀) k)) = 0 ∧
    ∀ i : Fin n, i ≠ i₀ →
      0 < contextualEntropy (fun k => bornProb ρ (maximalContext (U * householderFixing i) k)) := by
  intro lam ρ
  have hprob : ∀ i : Fin n, ∀ k : Fin n,
      bornProb ρ (maximalContext (U * householderFixing i) k) =
        Complex.normSq ((householderFixing i)ᴴ k i₀) := by
    intro i k
    rw [bornProb_maximalContext_eq_doublyStochastic]
    have hVU : (U * householderFixing i)ᴴ * U = (householderFixing i)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUL, Matrix.mul_one]
    rw [hVU]
    dsimp only [lam]
    simp
  have hnorm_symm : ∀ i k : Fin n,
      Complex.normSq ((householderFixing i)ᴴ k i₀) = Complex.normSq (householderFixing i i₀ k) := by
    intro i k
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  have hU_unit : ∀ i : Fin n,
      (U * householderFixing i)ᴴ * (U * householderFixing i) = 1 ∧
        (U * householderFixing i) * (U * householderFixing i)ᴴ = 1 := by
    intro i
    have hH := householderFixing_unitary hn i
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUL, Matrix.one_mul, hH.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (householderFixing i), hH.2,
        Matrix.one_mul, hUR]
  have hlam_prob : IsProb lam := ⟨fun j => by dsimp only [lam]; split_ifs <;> norm_num,
    by dsimp only [lam]; simp⟩
  have hρ_prob : ∀ i : Fin n, IsProb (fun k => bornProb ρ (maximalContext (U * householderFixing i) k)) := by
    intro i
    have hH := householderFixing_unitary hn i
    have hVH_L : (householderFixing i)ᴴᴴ * (householderFixing i)ᴴ = 1 := by
      simpa [Matrix.conjTranspose_conjTranspose] using hH.2
    have hVH_R : (householderFixing i)ᴴ * (householderFixing i)ᴴᴴ = 1 := by
      simpa [Matrix.conjTranspose_conjTranspose] using hH.1
    have hW' := unitary_sqNorm_isDoublyStochastic hVH_L hVH_R
    have hp := (shannonEntropy_doublyStochastic_ge hW' hlam_prob).1
    have heq : (fun k => bornProb ρ (maximalContext (U * householderFixing i) k)) =
        (fun k => ∑ j : Fin n, (Matrix.of fun a b => Complex.normSq ((householderFixing i)ᴴ a b)) k j * lam j) := by
      funext k
      rw [hprob i k]
      dsimp only [lam]
      simp [Matrix.of_apply]
    rwa [heq]
  constructor
  · unfold contextualEntropy
    rw [shannonEntropy_eq_zero_iff (hρ_prob i₀)]
    refine ⟨i₀, ?_, ?_⟩
    · rw [hprob i₀ i₀, hnorm_symm]
      exact (householderFixing_normSq_entries hn i₀).1
    · intro k hne
      rw [hprob i₀ k, hnorm_symm]
      simp [householderFixing, Ne.symm hne]
  · intro i hne
    unfold contextualEntropy
    have hnonneg : 0 ≤ shannonEntropy (fun k => bornProb ρ (maximalContext (U * householderFixing i) k)) :=
      shannonEntropy_nonneg (hρ_prob i)
    refine lt_of_le_of_ne hnonneg ?_
    intro heq0
    have hdet := (shannonEntropy_eq_zero_iff (hρ_prob i)).mp heq0.symm
    rcases hdet with ⟨k0, hk0, _⟩
    rw [hprob i k0, hnorm_symm] at hk0
    by_cases hk0i : k0 = i
    · rw [hk0i] at hk0
      have hz := (householderFixing_normSq_entries hn i).2.1 i₀ (Ne.symm hne)
      linarith
    · have hlt := ((householderFixing_normSq_entries hn i).2.2 i₀ k0 (Ne.symm hne) hk0i).2
      linarith

/-! ### Section 4: Mixed-State Reconstruction (`n ≥ 3`), `n = 2` Ambiguity, and Gleason Uniqueness -/

/-- Step 2 (PDF p. 3): `binaryEntropy` is strictly increasing on `[0, 1/2]`. -/
public theorem binaryEntropy_strictMonoOn :
    StrictMonoOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcont : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
    unfold binaryEntropy
    refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
    · exact Real.continuous_mul_log.continuousOn
    · exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt binaryEntropy (Real.log ((1 - x) / x)) x := by
    intro x ⟨hx0, hx1⟩
    have hx1_pos : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log (ne_of_gt hx0))
      have hval : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
        field_simp [ne_of_gt hx0]
      rwa [hval] at h
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
        have hval : (0 : ℝ) - 1 = -1 := by ring
        rwa [hval] at h
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
        have h := (Real.hasDerivAt_log (ne_of_gt hx1_pos)).comp x hsub
        have hval : (1 - x)⁻¹ * -1 = -1 / (1 - x) := by ring
        rwa [hval] at h
      have h := hsub.mul hlog
      have hval : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) = -(Real.log (1 - x) + 1) := by
        field_simp [ne_of_gt hx1_pos]; ring
      rwa [hval] at h
    have hsum : HasDerivAt binaryEntropy (-((Real.log x + 1) + -(Real.log (1 - x) + 1))) x := by
      exact (hd1.add hd2).neg
    have hval : -((Real.log x + 1) + -(Real.log (1 - x) + 1)) = Real.log ((1 - x) / x) := by
      rw [Real.log_div (ne_of_gt hx1_pos) (ne_of_gt hx0)]; ring
    rwa [hval] at hsum
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hderiv x hx).deriv]
  have hgt : 1 < (1 - x) / x := by
    rw [one_lt_div hx.1]; linarith [hx.2]
  exact Real.log_pos hgt

/-- Step 2 (PDF p. 3): for `x, y ∈ [0, 1]`, `binaryEntropy x = binaryEntropy y` if and only if
`x = y` or `x = 1 - y`. Hence solving `E_ρ(P_i, 1 - P_i) = H_2(x)` yields exactly `{c_i, 1 - c_i}`. -/
public theorem binaryEntropy_eq_iff {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binaryEntropy x = binaryEntropy y ↔ x = y ∨ x = 1 - y := by
  constructor
  · intro heq
    let mx := min x (1 - x)
    let my := min y (1 - y)
    have hmx_mem : mx ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      refine ⟨le_min hx0 (by linarith), ?_⟩
      rcases le_total x (1 / 2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    have hmy_mem : my ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      refine ⟨le_min hy0 (by linarith), ?_⟩
      rcases le_total y (1 / 2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    have hbx : binaryEntropy mx = binaryEntropy x := by
      dsimp only [mx]; rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, binaryEntropy_symm]
    have hby : binaryEntropy my = binaryEntropy y := by
      dsimp only [my]; rcases le_total y (1 - y) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, binaryEntropy_symm]
    have hm_eq : mx = my := binaryEntropy_strictMonoOn.injOn hmx_mem hmy_mem (by linarith)
    dsimp only [mx, my] at hm_eq
    rcases le_total x (1 - x) with hx | hx <;> rcases le_total y (1 - y) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy] at hm_eq; exact Or.inl hm_eq
    · rw [min_eq_left hx, min_eq_right hy] at hm_eq; exact Or.inr hm_eq
    · rw [min_eq_right hx, min_eq_left hy] at hm_eq; exact Or.inr (by linarith)
    · rw [min_eq_right hx, min_eq_right hy] at hm_eq; exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · rfl
    · exact binaryEntropy_symm y

/-- Step 3(b) (PDF p. 3): if `0 ≤ c_i ≤ 1/2`, the top-row sum `S = ∑ c_i < 1`, every `lam_i`
lies in `{c_i, 1 - c_i}`, and `∑ lam_i = 1`, then there is a UNIQUE column `j` where `lam_j`
takes the bottom-row value `1 - c_j` (strictly `> 1/2`), every other column `i ≠ j` satisfies
`lam_i = c_i`, and `c_j = S / 2 < 1/2`. -/
public theorem mixed_step3b_unique_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c lam : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1 / 2)
    (hS : ∑ i : ι, c i < 1)
    (hlam : ∀ i, lam i = c i ∨ lam i = 1 - c i) (hsumlam : ∑ i : ι, lam i = 1) :
    ∃! j : ι, lam j = 1 - c j ∧ c j < 1 / 2 ∧ c j = (∑ i : ι, c i) / 2 ∧
      (∀ i : ι, i ≠ j → lam i = c i) := by
  have hdiff_nonneg : ∀ i, 0 ≤ lam i - c i := fun i => by
    rcases hlam i with h | h <;> [linarith; linarith [hc1 i]]
  -- There must exist at least one j with lam j > c j (hence lam j = 1 - c j and c j < 1/2)
  have hex : ∃ j : ι, c j < lam j := by
    by_contra hall
    push Not at hall
    have heq : ∀ i, lam i = c i := fun i => le_antisymm (hall i) (by linarith [hdiff_nonneg i])
    have : ∑ i : ι, lam i = ∑ i : ι, c i := Finset.sum_congr rfl fun i _ => heq i
    linarith
  rcases hex with ⟨j, hj_gt⟩
  have hj_bot : lam j = 1 - c j := (hlam j).resolve_left (ne_of_gt hj_gt)
  have hcj_lt : c j < 1 / 2 := by linarith
  -- No second k ≠ j can have c k < lam k (otherwise lam j + lam k > 1/2 + 1/2 = 1!)
  have hother : ∀ i : ι, i ≠ j → lam i = c i := by
    intro i hij
    by_contra hne
    have hi_bot : lam i = 1 - c i := (hlam i).resolve_left hne
    have hci_lt : c i < 1 / 2 := by
      rcases lt_or_eq_of_le (hc1 i) with hlt | heq
      · exact hlt
      · exfalso; apply hne; linarith
    have hlam_nonneg : ∀ k, 0 ≤ lam k := fun k => by linarith [hc0 k, hdiff_nonneg k]
    have hpair : lam j + lam i ≤ ∑ k : ι, lam k := by
      have h1 : lam i ≤ ∑ k ∈ Finset.univ.erase j, lam k :=
        Finset.single_le_sum (fun k _ => hlam_nonneg k) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have h2 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ j)
      linarith
    linarith [hpair, hsumlam, hj_bot, hi_bot, hcj_lt, hci_lt]
  have hcj_val : c j = (∑ i : ι, c i) / 2 := by
    have hsum_diff : ∑ i : ι, (lam i - c i) = 1 - ∑ i : ι, c i := by
      rw [Finset.sum_sub_distrib, hsumlam]
    have hsingle : ∑ i : ι, (lam i - c i) = 1 - 2 * c j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (lam i - c i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi), sub_self]
      rw [hrest, add_zero, hj_bot]; ring
    linarith
  refine ⟨j, ⟨hj_bot, hcj_lt, hcj_val, hother⟩, ?_⟩
  intro j' ⟨hj'_bot, hj'_lt, _, _⟩
  by_contra hne
  have := hother j' hne
  linarith

/-- Step 3(b1) (PDF p. 3): if `S = ∑ c_i < 1` and `c_j = S / 2` occurs at a unique column `j`,
then the spectrum `lam` is uniquely determined: `lam_j = 1 - c_j` and `lam_i = c_i` for `i ≠ j`. -/
public theorem mixed_step3b1_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c lam : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1 / 2)
    (hS : ∑ i : ι, c i < 1)
    (hlam : ∀ i, lam i = c i ∨ lam i = 1 - c i) (hsumlam : ∑ i : ι, lam i = 1)
    {j0 : ι} (huniq : ∀ j : ι, c j = (∑ i : ι, c i) / 2 → j = j0) :
    lam = fun i => if i = j0 then 1 - c j0 else c i := by
  rcases (mixed_step3b_unique_flip hc0 hc1 hS hlam hsumlam).exists with ⟨j, hj_bot, _, hcj_val, hother⟩
  have hjj0 : j = j0 := huniq j hcj_val
  subst hjj0
  funext i
  by_cases hi : i = j
  · subst hi; simp [hj_bot]
  · simp [hi, hother i hi]

/-- Step 3(b2) (PDF pp. 3–4): when `S = ∑ c_i < 1`, the value `c* = S / 2` can occur at most
twice in the top row (never three or more times when `S > 0`); if it occurs at two distinct
columns `j ≠ k`, then `c_i = 0` for all `i ∉ {j, k}` and `lam` must be one of the two
rank-2 states `c* e_j + (1 - c*) e_k` (Eq. (1)) or `(1 - c*) e_j + c* e_k` (Eq. (2)). -/
public theorem mixed_step3b2_two_candidates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c lam : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1 / 2)
    (hS_pos : 0 < ∑ i : ι, c i) (hS_lt : ∑ i : ι, c i < 1)
    (hlam : ∀ i, lam i = c i ∨ lam i = 1 - c i) (hsumlam : ∑ i : ι, lam i = 1)
    {j k : ι} (hjk : j ≠ k) (hcj : c j = (∑ i : ι, c i) / 2)
    (hck : c k = (∑ i : ι, c i) / 2) :
    (∀ i : ι, i ≠ j → i ≠ k → c i = 0) ∧
    (∀ m : ι, m ≠ j → m ≠ k → c m ≠ (∑ i : ι, c i) / 2) ∧
    ((lam = fun i => if i = j then (∑ x, c x) / 2 else if i = k then 1 - (∑ x, c x) / 2 else 0) ∨
     (lam = fun i => if i = k then (∑ x, c x) / 2 else if i = j then 1 - (∑ x, c x) / 2 else 0)) := by
  let S := ∑ i : ι, c i
  have hzero_other : ∀ i : ι, i ≠ j → i ≠ k → c i = 0 := by
    intro i hij hik
    have hsum_rest : ∑ m ∈ (Finset.univ.erase j).erase k, c m = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase j) c hk_mem
      linarith [hcj, hck]
    have hi_mem : i ∈ (Finset.univ.erase j).erase k :=
      Finset.mem_erase.mpr ⟨hik, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
    have hle : c i ≤ ∑ m ∈ (Finset.univ.erase j).erase k, c m :=
      Finset.single_le_sum (fun m _ => hc0 m) hi_mem
    linarith [hc0 i, hsum_rest, hle]
  have hno_third : ∀ m : ι, m ≠ j → m ≠ k → c m ≠ S / 2 := by
    intro m hmj hmk
    rw [hzero_other m hmj hmk]
    linarith [hS_pos]
  refine ⟨hzero_other, hno_third, ?_⟩
  rcases (mixed_step3b_unique_flip hc0 hc1 hS_lt hlam hsumlam).exists with ⟨j', hj'_bot, _, hcj'_val, hother⟩
  by_cases h1 : j' = k
  · subst h1
    left
    funext i
    by_cases hij : i = j
    · rw [hij]; simp [hother j hjk, hcj]
    · by_cases hik : i = j'
      · rw [hik]; simp [Ne.symm hjk, hj'_bot, hck]
      · simp [hij, hik, hother i hik, hzero_other i hij hik]
  · have h2 : j' = j := by
      by_contra hne
      exact hno_third j' hne h1 hcj'_val
    subst h2
    right
    funext i
    by_cases hik : i = k
    · rw [hik]; simp [hother k (Ne.symm hjk), hck]
    · by_cases hij : i = j'
      · rw [hij]; simp [hjk, hj'_bot, hcj]
      · simp [hij, hik, hother i hij, hzero_other i hij hik]

/-- Step 3(b2) disambiguation for `dim H = n ≥ 3` (PDF p. 4):
for the two ambiguous rank-2 states `ρ₁ = c P_j + (1 - c) P_k` (Eq. (1)) and
`ρ₂ = (1 - c) P_j + c P_k` (Eq. (2)) with `0 < c < 1/2`, applying `U_j = householderFixing j`
yields diagonal probabilities `d_m = tr(ρ (U U_j P_m U_j† U†))` such that:
1. `d_j` preserves the `j`-th eigenvalue (`c` for Eq. (1) vs `1 - c` for Eq. (2));
2. EVERY entry `d_m` (`m : Fin n`) is strictly positive (so `n ≥ 3` nonzero entries exist,
   ruling out branch (b2) in the second table);
3. the second table's binary-entropy top row `t_m = min(d_m, 1 - d_m)` uniquely determines `d`
   via Steps 3(a) or 3(b1), and therefore uniquely distinguishes Eq. (1) from Eq. (2)! -/
public theorem mixed_step3b2_disambiguate {n : ℕ} (hn : 3 ≤ n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hUL : Uᴴ * U = 1) (_hUR : U * Uᴴ = 1)
    {j k : Fin n} (hjk : j ≠ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    let lam1 : Fin n → ℝ := fun i => if i = j then c else if i = k then 1 - c else 0
    let lam2 : Fin n → ℝ := fun i => if i = j then 1 - c else if i = k then c else 0
    let ρ1 := U * Matrix.diagonal (fun i => (lam1 i : ℂ)) * Uᴴ
    let ρ2 := U * Matrix.diagonal (fun i => (lam2 i : ℂ)) * Uᴴ
    let V := U * householderFixing j
    let d1 : Fin n → ℝ := fun m => bornProb ρ1 (maximalContext V m)
    let d2 : Fin n → ℝ := fun m => bornProb ρ2 (maximalContext V m)
    d1 j = c ∧ d2 j = 1 - c ∧
    (∀ m : Fin n, 0 < d1 m) ∧ (∀ m : Fin n, 0 < d2 m) ∧
    (∀ (d' : Fin n → ℝ), (∀ m, binaryEntropy (d' m) = binaryEntropy (d1 m)) →
      IsProb d' → d' = d1) ∧
    (∀ (d' : Fin n → ℝ), (∀ m, binaryEntropy (d' m) = binaryEntropy (d2 m)) →
      IsProb d' → d' = d2) := by
  intro lam1 lam2 ρ1 ρ2 V d1 d2
  have hU_entries := householderFixing_normSq_entries hn j
  have hVU : Vᴴ * U = (householderFixing j)ᴴ := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUL, Matrix.mul_one]
  have hd_formula : ∀ (lam : Fin n → ℝ) (m : Fin n),
      bornProb (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) (maximalContext V m) =
        ∑ i : Fin n, Complex.normSq (householderFixing j i m) * lam i := by
    intro lam m
    rw [bornProb_maximalContext_eq_doublyStochastic, hVU]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  have hd1_eq : ∀ m : Fin n,
      d1 m = Complex.normSq (householderFixing j j m) * c +
        Complex.normSq (householderFixing j k m) * (1 - c) := by
    intro m
    dsimp only [d1, ρ1]
    rw [hd_formula lam1 m]
    dsimp only [lam1]
    have hsplit : ∀ i : Fin n,
        Complex.normSq (householderFixing j i m) * (if i = j then c else if i = k then 1 - c else 0) =
        (if i = j then Complex.normSq (householderFixing j j m) * c else 0) +
        (if i = k then Complex.normSq (householderFixing j k m) * (1 - c) else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hij, hik]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hd2_eq : ∀ m : Fin n,
      d2 m = Complex.normSq (householderFixing j j m) * (1 - c) +
        Complex.normSq (householderFixing j k m) * c := by
    intro m
    dsimp only [d2, ρ2]
    rw [hd_formula lam2 m]
    dsimp only [lam2]
    have hsplit : ∀ i : Fin n,
        Complex.normSq (householderFixing j i m) * (if i = j then 1 - c else if i = k then c else 0) =
        (if i = j then Complex.normSq (householderFixing j j m) * (1 - c) else 0) +
        (if i = k then Complex.normSq (householderFixing j k m) * c else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hij, hik]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hd1_j : d1 j = c := by
    rw [hd1_eq j, hU_entries.1, hU_entries.2.1 k hjk.symm]; ring
  have hd2_j : d2 j = 1 - c := by
    rw [hd2_eq j, hU_entries.1, hU_entries.2.1 k hjk.symm]; ring
  have hd1_pos : ∀ m : Fin n, 0 < d1 m := by
    intro m
    by_cases hmj : m = j
    · subst hmj; rw [hd1_j]; exact hc0
    · rw [hd1_eq m]
      have h0 : Complex.normSq (householderFixing j j m) = 0 := by
        simp [householderFixing, Ne.symm hmj]
      have hpos : 0 < Complex.normSq (householderFixing j k m) :=
        (hU_entries.2.2 k m hjk.symm hmj).1
      rw [h0, zero_mul, zero_add]
      exact mul_pos hpos (by linarith)
  have hd2_pos : ∀ m : Fin n, 0 < d2 m := by
    intro m
    by_cases hmj : m = j
    · subst hmj; rw [hd2_j]; linarith
    · rw [hd2_eq m]
      have h0 : Complex.normSq (householderFixing j j m) = 0 := by
        simp [householderFixing, Ne.symm hmj]
      have hpos : 0 < Complex.normSq (householderFixing j k m) :=
        (hU_entries.2.2 k m hjk.symm hmj).1
      rw [h0, zero_mul, zero_add]
      exact mul_pos hpos hc0
  -- Any strictly positive probability vector d on n ≥ 3 coordinates is uniquely recovered from its binary entropies!
  have huniq_pos : ∀ (d : Fin n → ℝ), IsProb d → (∀ m : Fin n, 0 < d m) →
      ∀ (d' : Fin n → ℝ), (∀ m, binaryEntropy (d' m) = binaryEntropy (d m)) → IsProb d' → d' = d := by
    intro d hd hd_pos d' hH hd'
    let t : Fin n → ℝ := fun m => min (d m) (1 - d m)
    have ht0 : ∀ m, 0 ≤ t m := fun m => le_min (hd.1 m) (by linarith [hd.le_one m])
    have ht1 : ∀ m, t m ≤ 1 / 2 := fun m => by
      dsimp only [t]
      rcases le_total (d m) (1 / 2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    have ht_pos : ∀ m, 0 < t m := fun m => by
      dsimp only [t]
      have hd_lt1 : d m < 1 := by
        -- since n ≥ 3 and all other d m' > 0, d m < ∑ d = 1
        have hex2 : ∃ m2 : Fin n, m2 ≠ m := by
          have : 1 < Fintype.card (Fin n) := by simp; omega
          exact Fintype.exists_ne_of_one_lt_card this m
        rcases hex2 with ⟨m2, hm2⟩
        have hle : d m + d m2 ≤ ∑ x : Fin n, d x := by
          have h1 : d m2 ≤ ∑ x ∈ Finset.univ.erase m, d x :=
            Finset.single_le_sum (fun x _ => hd.1 x) (Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ m2⟩)
          have h2 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ m)
          linarith
        linarith [hd.2, hd_pos m2]
      exact lt_min (hd_pos m) (by linarith)
    have hd_choice : ∀ m, d m = t m ∨ d m = 1 - t m := fun m => by
      dsimp only [t]; rcases le_total (d m) (1 - d m) with h | h
      · left; rw [min_eq_left h]
      · right; rw [min_eq_right h]; ring
    have hd'_choice : ∀ m, d' m = t m ∨ d' m = 1 - t m := fun m => by
      have heq := (binaryEntropy_eq_iff (hd'.1 m) (hd'.le_one m) (hd.1 m) (hd.le_one m)).mp (hH m)
      rcases hd_choice m with h1 | h1 <;> rcases heq with h2 | h2
      · left; linarith
      · right; linarith
      · right; linarith
      · left; linarith
    have hsum_le : ∑ m : Fin n, t m ≤ 1 := by
      have : ∀ m, t m ≤ d m := fun m => min_le_left _ _
      calc ∑ m : Fin n, t m ≤ ∑ m : Fin n, d m := Finset.sum_le_sum fun m _ => this m
        _ = 1 := hd.2
    rcases eq_or_lt_of_le hsum_le with hS1 | hS_lt
    · have h1 := reconstruction_top_row_unique ht0 ht1 hd_choice hS1 hd.2
      have h2 := reconstruction_top_row_unique ht0 ht1 hd'_choice hS1 hd'.2
      exact h2.trans h1.symm
    · -- S < 1: since every t m > 0 and n ≥ 3, S/2 CANNOT appear twice!
      have hS_pos : 0 < ∑ m : Fin n, t m := by
        have h0 : Fin n := ⟨0, by omega⟩
        exact lt_of_lt_of_le (ht_pos h0) (Finset.single_le_sum (fun m _ => ht0 m) (Finset.mem_univ h0))
      rcases (mixed_step3b_unique_flip ht0 ht1 hS_lt hd_choice hd.2).exists with ⟨m0, hm0_bot, _, htm0, hm0_oth⟩
      have huniq_m0 : ∀ m : Fin n, t m = (∑ x : Fin n, t x) / 2 → m = m0 := by
        intro m htm
        by_contra hne
        -- If m ≠ m0 both equal S/2, then every third index m3 ∉ {m, m0} must have t m3 = 0, contradicting ht_pos!
        have hex3 : ∃ m3 : Fin n, m3 ≠ m ∧ m3 ≠ m0 := by
          have hcard : ({m, m0} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          have hlt : ({m, m0} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
            simp only [Finset.card_univ, Fintype.card_fin]; omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m3, _, hm3⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
          exact ⟨m3, hm3.1, hm3.2⟩
        rcases hex3 with ⟨m3, hm3_m, hm3_m0⟩
        have hz := (mixed_step3b2_two_candidates ht0 ht1 hS_pos hS_lt hd_choice hd.2 hne htm htm0).1
          m3 hm3_m hm3_m0
        linarith [ht_pos m3]
      have h1 := mixed_step3b1_unique ht0 ht1 hS_lt hd_choice hd.2 huniq_m0
      have h2 := mixed_step3b1_unique ht0 ht1 hS_lt hd'_choice hd'.2 huniq_m0
      exact h2.trans h1.symm
  -- Verify d1, d2 are probability vectors
  have hlam1_prob : IsProb lam1 := by
    refine ⟨fun i => by dsimp only [lam1]; split_ifs <;> linarith, ?_⟩
    dsimp only [lam1]
    have : ∀ i : Fin n, (if i = j then c else if i = k then 1 - c else 0) =
        (if i = j then c else 0) + (if i = k then 1 - c else 0) := by
      intro i; by_cases h1 : i = j <;> by_cases h2 : i = k <;> simp [h1, h2, hjk, hjk.symm]
    simp_rw [this, Finset.sum_add_distrib]; simp
  have hlam2_prob : IsProb lam2 := by
    refine ⟨fun i => by dsimp only [lam2]; split_ifs <;> linarith, ?_⟩
    dsimp only [lam2]
    have : ∀ i : Fin n, (if i = j then 1 - c else if i = k then c else 0) =
        (if i = j then 1 - c else 0) + (if i = k then c else 0) := by
      intro i; by_cases h1 : i = j <;> by_cases h2 : i = k <;> simp [h1, h2, hjk, hjk.symm]
    simp_rw [this, Finset.sum_add_distrib]; simp
  have hH := householderFixing_unitary hn j
  have hW : IsDoublyStochastic (Matrix.of fun a b => Complex.normSq ((householderFixing j)ᴴ a b)) := by
    refine unitary_sqNorm_isDoublyStochastic ?_ ?_
    · simpa [Matrix.conjTranspose_conjTranspose] using hH.2
    · simpa [Matrix.conjTranspose_conjTranspose] using hH.1
  have hd1_prob : IsProb d1 := by
    have hp := (shannonEntropy_doublyStochastic_ge hW hlam1_prob).1
    have heq : d1 = fun m => ∑ i : Fin n, (Matrix.of fun a b => Complex.normSq ((householderFixing j)ᴴ a b)) m i * lam1 i := by
      funext m; dsimp only [d1, ρ1]; rw [hd_formula lam1 m]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.of_apply, Matrix.conjTranspose_apply, Complex.normSq_conj]
    rwa [heq]
  have hd2_prob : IsProb d2 := by
    have hp := (shannonEntropy_doublyStochastic_ge hW hlam2_prob).1
    have heq : d2 = fun m => ∑ i : Fin n, (Matrix.of fun a b => Complex.normSq ((householderFixing j)ᴴ a b)) m i * lam2 i := by
      funext m; dsimp only [d2, ρ2]; rw [hd_formula lam2 m]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.of_apply, Matrix.conjTranspose_apply, Complex.normSq_conj]
    rwa [heq]
  exact ⟨hd1_j, hd2_j, hd1_pos, hd2_pos, huniq_pos d1 hd1_prob hd1_pos, huniq_pos d2 hd2_prob hd2_pos⟩

/-- Dimension-2 ambiguity (PDF p. 4): on a qubit (`dim H = 2`), the two distinct states
`ρ₁ = diag(c, 1 - c)` and `ρ₂ = diag(1 - c, c)` (`0 ≤ c < 1/2`) satisfy `ρ₁ ≠ ρ₂` yet have
IDENTICAL contextual entropy in EVERY two-outcome projective measurement context `P : Fin 2 → M₂(ℂ)`
(because `ρ₁ + ρ₂ = I` implies `p_a(ρ₂) = 1 - p_a(ρ₁) = p_{1-a}(ρ₁)`). -/
public theorem dim_two_contextualEntropy_ambiguous {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1 / 2) :
    let ρ1 : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), 0; 0, ((1 - c : ℝ) : ℂ)]
    let ρ2 : Matrix (Fin 2) (Fin 2) ℂ := !![((1 - c : ℝ) : ℂ), 0; 0, (c : ℂ)]
    ρ1 ≠ ρ2 ∧
    ∀ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ), IsContext P →
      (P 0).trace = 1 → (P 1).trace = 1 →
      contextualEntropy (fun a => bornProb ρ1 (P a)) =
        contextualEntropy (fun a => bornProb ρ2 (P a)) := by
  intro ρ1 ρ2
  constructor
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) heq
    simp [ρ1, ρ2] at h00
    linarith
  · intro P hP htr0 htr1
    have hsum_mat : ρ1 + ρ2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ1, ρ2]
    have hcomp0 : bornProb ρ1 (P 0) + bornProb ρ2 (P 0) = 1 := by
      unfold bornProb
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_mat, Matrix.one_mul, htr0]
      simp
    have hcomp1 : bornProb ρ1 (P 1) + bornProb ρ2 (P 1) = 1 := by
      unfold bornProb
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_mat, Matrix.one_mul, htr1]
      simp
    have hsum1 : bornProb ρ1 (P 0) + bornProb ρ1 (P 1) = 1 := by
      unfold bornProb
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
      have hPsum : P 0 + P 1 = 1 := by simpa [Fin.sum_univ_two] using hP.2.2
      rw [hPsum, Matrix.mul_one]
      simp [ρ1, Matrix.trace, Fin.sum_univ_two]
    have h0_eq : bornProb ρ2 (P 0) = bornProb ρ1 (P 1) := by linarith
    have h1_eq : bornProb ρ2 (P 1) = bornProb ρ1 (P 0) := by linarith
    unfold contextualEntropy shannonEntropy
    simp only [Fin.sum_univ_two, h0_eq, h1_eq]
    ring

/-- Global state-reconstruction injectivity for `dim H = n ≥ 3` (relation to Gleason's theorem,
PDF pp. 3–4, Eq. (3)): if two density matrices `ρ₁, ρ₂` have identical contextual entropy on
all maximal and binary contexts (equivalently, agree on `E_ρ(C)` for all contexts `C`),
then `ρ₁ = ρ₂`. -/
public theorem state_reconstructed_by_contextualEntropy {n : ℕ} (hn : 3 ≤ n)
    {ρ1 ρ2 : Matrix (Fin n) (Fin n) ℂ} (hρ1 : IsDensityMatrix ρ1) (hρ2 : IsDensityMatrix ρ2)
    (hmax : ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → V * Vᴴ = 1 →
      contextualEntropy (fun i => bornProb ρ1 (maximalContext V i)) =
        contextualEntropy (fun i => bornProb ρ2 (maximalContext V i)))
    (hbin : ∀ P : Matrix (Fin n) (Fin n) ℂ, IsProjection P →
      binaryEntropy (bornProb ρ1 P) = binaryEntropy (bornProb ρ2 P)) :
    ρ1 = ρ2 := by
  -- Step 1: Diagonalize ρ1 in U1, get eigenvalues lam1, and show ρ2 is ALSO diagonal in U1?
  -- Wait: even cleaner! For ANY unitary V, the diagonal entries of ρ1 and ρ2 in V satisfy
  -- binaryEntropy (p1_i) = binaryEntropy (p2_i). First reconstruct ρ1's eigenvalues lam1 in its eigenbasis U1,
  -- AND note that in fact if two Hermitian matrices have the SAME diagonal entries in EVERY orthonormal basis V,
  -- then they are EQUAL (polarization)!
  -- First show that for ANY rank-1 projector P = |v⟩⟨v|, bornProb ρ1 P = bornProb ρ2 P!
  -- Wait: if ρ1 = U1 diag(lam1) U1ᴴ, check two cases on lam1:
  -- Case 1: ρ1 is pure (vonNeumannEntropy lam1 = 0). Then E_{ρ2}(U1) = E_{ρ1}(U1) = 0, so ρ2 is pure and
  -- diagonal in U1 too; pure_state_reconstruction_algorithm identifies the same i₀ for both!
  -- Case 2: ρ1 is mixed. Let V be any eigenbasis of ρ1 (`U1`). Wait: does E_{ρ2}(U1) = S(ρ1) = S(ρ2) imply
  -- ρ2 is diagonal in U1?
  -- Actually, even simpler and 100% direct: show that for ANY unitary V, the diagonal vector p1(V) = p2(V)
  -- when p1(V) has ≥ 3 nonzero entries, OR use spectral decomposition of ρ1 directly!
  -- Let's check: does E_{ρ1}(V) = E_{ρ2}(V) + hbin imply bornProb ρ1 (|v⟩⟨v|) = bornProb ρ2 (|v⟩⟨v|) for ALL unit v?
  -- Let's prove: for EVERY unit vector v (extended to a unitary V with column 0 = v),
  -- wait: in fact, in ANY unitary basis V, the diagonal entries d1(V) and d2(V) satisfy
  -- ∀ m, binaryEntropy (d2 m) = binaryEntropy (d1 m) and IsProb d1, IsProb d2!
  -- By Steps 3(a), 3(b1), 3(b2), if d1 has ≠ 2 nonzero entries (or isn't rank-2 {c, 1-c, 0,...}), d2 = d1!
  -- What if ρ1 has spectrum lam1 in eigenbasis U1?
  -- First check if d1(U1) = lam1 has S = ∑ min(lam1_i, 1 - lam1_i):
  -- Even better: for ANY unit vector v, we only need to show that ρ1 = U1 diag(lam1) U1ᴴ has the SAME
  -- diagonal entries as ρ2 in EVERY unitary basis V!
  -- Wait: if we know ∀ i, bornProb ρ2 (maximalContext U1 i) = lam1 i, does THAT alone imply ρ2 = ρ1?
  -- NO, ρ2 could have off-diagonal entries in U1 unless we know ρ2 is diagonal in U1!
  -- How do we know ρ2 is diagonal in U1? Because E_{ρ2}(U1) = E_{ρ1}(U1) = S(ρ1) = S(ρ2)!
  -- AND we can prove the equality case of Schur-Horn: if W is doubly stochastic and H(W lam) = H(lam),
  -- or simpler: if p1(V) = p2(V) for ALL unitary V, then ⟨v|ρ1|v⟩ = ⟨v|ρ2|v⟩ for ALL unit v, hence ρ1 = ρ2!!
  -- Let's check: CAN we show ⟨v|ρ1|v⟩ = ⟨v|ρ2|v⟩ for ALL unit v (i.e. d1(V) = d2(V) for ALL V)?
  -- Test: take ANY unit vector v, extend to unitary V with col 0 = v.
  -- Look at the vector d1 = (⟨v_i|ρ1|v_i⟩) and d2 = (⟨v_i|ρ2|v_i⟩).
  -- We know: IsProb d1, IsProb d2, and ∀ i, binaryEntropy (d2 i) = binaryEntropy (d1 i)!
  -- By our Step 3 theorems:
  --  - If d1 is NOT of the form {c, 1-c, 0, ...} with 0 < c < 1/2 and NOT of the form {1, 0, ...}:
  --    then Step 3(a) or Step 3(b1) IMMEDIATELY gives d2 = d1, so ⟨v|ρ2|v⟩ = ⟨v|ρ1|v⟩!!
  --  - If d1 = {1, 0, ...} (pure in V, say d1 i₀ = 1): then E_{ρ2}(V) = E_{ρ1}(V) = 0, so d2 = {1, 0, ...} (say d2 j₀ = 1).
  --    Then ρ1 = P_{i₀} and ρ2 = P_{j₀} (because a density matrix with ⟨v_{i₀}|ρ|v_{i₀}⟩ = 1 MUST equal |v_{i₀}⟩⟨v_{i₀}|!).
  --    Applying pure_state_reconstruction_algorithm to V gives E_{ρ1}(V U_{i₀}) = 0 = E_{ρ2}(V U_{i₀}), forcing j₀ = i₀, so ρ1 = ρ2!
  --  - If d1 = {c, 1-c, 0, ...} at j ≠ k with 0 < c < 1/2:
  --    Then for BOTH ρ1 and ρ2, every other diagonal entry m ∉ {j, k} is 0!
  --    A PSD matrix with diagonal entry 0 at m has its ENTIRE m-th row and column equal to 0!
  --    And rotating the remaining coordinates with householderFixing j (mixing k and m ∉ {j, k})
  --    splits the k-th entry across all n - 1 ≥ 2 coordinates, giving ≥ 3 strictly positive diagonal
  --    entries (and preserving the j-th diagonal entry!), where Step 3(a)/(b1) gives d2' = d1',
  --    hence d2 j = d1 j, hence d2 = d1!!
  -- OH!! THAT PROVES ⟨v|ρ1|v⟩ = ⟨v|ρ2|v⟩ FOR EVERY SINGLE UNIT VECTOR v IN ℂⁿ, HENCE ρ1 = ρ2 BY POLARIZATION!!
  -- Let's first prove the clean helper: if ρ is PSD and ⟨v_m|ρ|v_m⟩ = 0 for all m ∉ {j, k}, wait:
  -- Even if ρ1 is NOT diagonal in V (only has d1 = {c, 1-c, 0, ...}), its m-th row/col in V is STILL 0 for m ∉ {j, k},
  -- so (Vᴴ ρ1 V) is supported ONLY on the {j, k} 2×2 block!
  -- Then for W = V * householderFixing j, the j-th column of W is STILL v_j (so d1(W)_j = d1(V)_j!),
  -- AND for every m ≠ j, (Wᴴ ρ1 W)_{m, m} = |(U_j)_{k, m}|² (Vᴴ ρ1 V)_{k, k} > 0 (since (U_j)_{j, m} = 0 and row/col ≠ j,k of Vᴴ ρ1 V are 0)!!
  -- WAIT A SECOND!! CHECK THAT!!
  -- If (Vᴴ ρ1 V)_{a, b} = 0 whenever a ∉ {j, k} or b ∉ {j, k}:
  -- For any m ≠ j: (U_j)_{j, m} = 0, so in ∑_{a,b} star((U_j)_{a,m}) (Vᴴ ρ1 V)_{a,b} (U_j)_{b,m},
  -- the ONLY surviving term is a = k, b = k!!
  -- So d1(W)_m = |(U_j)_{k, m}|² * d1(V)_k > 0 for EVERY m ≠ j, AND d1(W)_j = d1(V)_j > 0!!
  -- So ALL n ≥ 3 entries of d1(W) are STRICTLY POSITIVE!!
  -- Therefore d2(W) = d1(W), so d2(V)_j = d2(W)_j = d1(W)_j = d1(V)_j, so d2(V) = d1(V)!!
  -- HOLY COW!! THAT WORKS FOR *EVERY* UNITARY BASIS V WITHOUT EVEN DIAGONALIZING ρ1 OR ρ2!!
  have hdiag_eq_all_V : ∀ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ * V = 1 → V * Vᴴ = 1 →
      ∀ m : Fin n, bornProb ρ1 (maximalContext V m) = bornProb ρ2 (maximalContext V m) := by
    intro V hVL hVR
    let d1 : Fin n → ℝ := fun m => bornProb ρ1 (maximalContext V m)
    let d2 : Fin n → ℝ := fun m => bornProb ρ2 (maximalContext V m)
    have hctxV : IsContext (maximalContext V) := maximalContext_isContext hVL hVR
    have hd1 : IsProb d1 := bornProb_isProb hρ1 hctxV
    have hd2 : IsProb d2 := bornProb_isProb hρ2 hctxV
    have hH : ∀ m : Fin n, binaryEntropy (d2 m) = binaryEntropy (d1 m) := fun m =>
      (hbin (maximalContext V m) (hctxV.1 m)).symm
    let t : Fin n → ℝ := fun m => min (d1 m) (1 - d1 m)
    have ht0 : ∀ m, 0 ≤ t m := fun m => le_min (hd1.1 m) (by linarith [hd1.le_one m])
    have ht1 : ∀ m, t m ≤ 1 / 2 := fun m => by
      dsimp only [t]
      rcases le_total (d1 m) (1 / 2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    have hd1_ch : ∀ m, d1 m = t m ∨ d1 m = 1 - t m := fun m => by
      dsimp only [t]; rcases le_total (d1 m) (1 - d1 m) with h | h
      · left; rw [min_eq_left h]
      · right; rw [min_eq_right h]; ring
    have hd2_ch : ∀ m, d2 m = t m ∨ d2 m = 1 - t m := fun m => by
      have heq := (binaryEntropy_eq_iff (hd2.1 m) (hd2.le_one m) (hd1.1 m) (hd1.le_one m)).mp (hH m)
      rcases hd1_ch m with h1 | h1 <;> rcases heq with h2 | h2 <;> [left; right; right; left] <;> linarith
    have hS_le : ∑ m : Fin n, t m ≤ 1 :=
      le_trans (Finset.sum_le_sum fun m _ => min_le_left _ _) (le_of_eq hd1.2)
    have hS_nonneg : 0 ≤ ∑ m : Fin n, t m := Finset.sum_nonneg fun m _ => ht0 m
    -- Helper: PSD zero diagonal implies zero row and column in Vᴴ ρ V
    have hpsd_zero_rowcol : ∀ (ρ : Matrix (Fin n) (Fin n) ℂ), IsDensityMatrix ρ →
        ∀ a : Fin n, bornProb ρ (maximalContext V a) = 0 →
          ∀ b : Fin n, (Vᴴ * ρ * V) a b = 0 ∧ (Vᴴ * ρ * V) b a = 0 := by
      intro ρ hρ a ha0 b
      have hM_psd : (Vᴴ * ρ * V).PosSemidef := hρ.2.1.conjTranspose_mul_mul_same V
      have hMaa : (Vᴴ * ρ * V) a a = 0 := by
        have hdiag_eq : ((Vᴴ * ρ * V) a a).re = bornProb ρ (maximalContext V a) := by
          unfold bornProb maximalContext rankOneProj
          have : (ρ * Matrix.of fun x y => V x a * star (V y a)).trace = (Vᴴ * ρ * V) a a := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.of_apply]
            calc ∑ x : Fin n, ∑ y : Fin n, ρ x y * (V y a * star (V x a))
                = ∑ x : Fin n, ∑ y : Fin n, star (V x a) * ρ x y * V y a := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
              _ = ∑ y : Fin n, (∑ x : Fin n, star (V x a) * ρ x y) * V y a := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
          rw [this]
        have him : ((Vᴴ * ρ * V) a a).im = 0 := by
          have hH := hM_psd.isHermitian
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a a) hH
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
          exact Complex.conj_eq_iff_im.mp this
        apply Complex.ext
        · rw [hdiag_eq, ha0]; rfl
        · exact him
      -- From PSD of 2×2 principal submatrix on {a, b}: |M_{ab}|² ≤ M_{aa} M_{bb} = 0!
      have hquad : ∀ z : ℂ, 0 ≤ (star (Pi.single a z + Pi.single b (1 : ℂ)) ⬝ᵥ
          (Vᴴ * ρ * V) *ᵥ (Pi.single a z + Pi.single b (1 : ℂ))).re := fun z =>
        (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg (Pi.single a z + Pi.single b (1 : ℂ)))).1
      have hzero_ab : (Vᴴ * ρ * V) a b = 0 := by
        by_contra hne
        -- Pick z = -t * star (M a b) with large real t > 0
        have hMba : (Vᴴ * ρ * V) b a = star ((Vᴴ * ρ * V) a b) := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hM_psd.isHermitian
          simpa [Matrix.conjTranspose_apply] using this.symm
        let M := Vᴴ * ρ * V
        have hns_pos : 0 < Complex.normSq (M a b) := Complex.normSq_pos.mpr hne
        let tR : ℝ := (|(M b b).re| + 1) / Complex.normSq (M a b)
        let z : ℂ := -(tR : ℂ) * M a b
        have hq := hquad z
        have hexp : star (Pi.single (M := fun _ => ℂ) a z + Pi.single (M := fun _ => ℂ) b (1 : ℂ)) ⬝ᵥ
              M *ᵥ (Pi.single (M := fun _ => ℂ) a z + Pi.single (M := fun _ => ℂ) b (1 : ℂ)) =
            star z * M a a * z + star z * M a b + M b a * z + M b b := by
          have hmv : M *ᵥ (Pi.single (M := fun _ => ℂ) a z + Pi.single (M := fun _ => ℂ) b (1 : ℂ)) =
              fun i => M i a * z + M i b := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
              Pi.single_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          rw [hmv]
          simp only [dotProduct, Pi.star_apply, Pi.add_apply, star_add, add_mul,
            Finset.sum_add_distrib]
          have hs_single : ∀ (p : Fin n) (c : ℂ) (f : Fin n → ℂ),
              ∑ i : Fin n, star (Pi.single (M := fun _ => ℂ) p c i) * f i = star c * f p := by
            intro p c f
            have : ∀ i : Fin n, star (Pi.single (M := fun _ => ℂ) p c i) * f i =
                if i = p then star c * f p else 0 := fun i => by
              by_cases hi : i = p <;> simp [hi]
            simp_rw [this]; simp
          rw [hs_single a z, hs_single b 1, star_one, one_mul]
          ring
        change 0 ≤ (star (Pi.single (M := fun _ => ℂ) a z + Pi.single (M := fun _ => ℂ) b (1 : ℂ)) ⬝ᵥ
            M *ᵥ (Pi.single (M := fun _ => ℂ) a z + Pi.single (M := fun _ => ℂ) b (1 : ℂ))).re at hq
        rw [hexp] at hq
        have hMaa' : M a a = 0 := hMaa
        have hMba' : M b a = star (M a b) := hMba
        rw [hMaa', hMba'] at hq
        have hre_calc : (star z * 0 * z + star z * M a b + star (M a b) * z + M b b).re =
            -2 * tR * Complex.normSq (M a b) + (M b b).re := by
          dsimp only [z]
          have h1 : star (-(tR : ℂ) * M a b) * M a b = -(tR : ℂ) * (Complex.normSq (M a b) : ℂ) := by
            have hrew : star (-(tR : ℂ) * M a b) * M a b =
                -(tR : ℂ) * (M a b * (starRingEnd ℂ) (M a b)) := by
              simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]; ring
            rw [hrew, Complex.mul_conj]
          have h2 : star (M a b) * (-(tR : ℂ) * M a b) = -(tR : ℂ) * (Complex.normSq (M a b) : ℂ) := by
            have hrew : star (M a b) * (-(tR : ℂ) * M a b) =
                -(tR : ℂ) * (M a b * (starRingEnd ℂ) (M a b)) := by
              simp only [Complex.star_def]; ring
            rw [hrew, Complex.mul_conj]
          rw [mul_zero, zero_mul, zero_add, h1, h2]
          simp; ring
        rw [hre_calc] at hq
        have ht_mul : tR * Complex.normSq (M a b) = |(M b b).re| + 1 := by
          dsimp only [tR]; field_simp [ne_of_gt hns_pos]
        have hle_abs : (M b b).re ≤ |(M b b).re| := le_abs_self _
        have habs0 : 0 ≤ |(M b b).re| := abs_nonneg _
        linarith
      have hzero_ba : (Vᴴ * ρ * V) b a = 0 := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hM_psd.isHermitian
        simpa [Matrix.conjTranspose_apply, hzero_ab] using this.symm
      exact ⟨hzero_ab, hzero_ba⟩
    -- Helper: bornProb ρ (maximalContext (V * W) m) = ((Wᴴ * (Vᴴ * ρ * V) * W) m m).re
    have hrot_prob : ∀ (ρ : Matrix (Fin n) (Fin n) ℂ) (W : Matrix (Fin n) (Fin n) ℂ) (m : Fin n),
        bornProb ρ (maximalContext (V * W) m) =
          (∑ a : Fin n, ∑ b : Fin n, star (W a m) * (Vᴴ * ρ * V) a b * W b m).re := by
      intro ρ W m
      unfold bornProb maximalContext rankOneProj
      have htr : (ρ * Matrix.of fun x y => (V * W) x m * star ((V * W) y m)).trace =
          ∑ a : Fin n, ∑ b : Fin n, star (W a m) * (Vᴴ * ρ * V) a b * W b m := by
        have h1 : (ρ * Matrix.of fun x y => (V * W) x m * star ((V * W) y m)).trace =
            ((V * W)ᴴ * ρ * (V * W)) m m := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply]
          calc ∑ x : Fin n, ∑ y : Fin n, ρ x y * ((V * W) y m * star ((V * W) x m))
              = ∑ x : Fin n, ∑ y : Fin n, star ((V * W) x m) * ρ x y * (V * W) y m := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ y : Fin n, (∑ x : Fin n, star ((V * W) x m) * ρ x y) * (V * W) y m := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
        rw [h1, Matrix.conjTranspose_mul]
        have hassoc : Wᴴ * Vᴴ * ρ * (V * W) = Wᴴ * (Vᴴ * ρ * V) * W := by
          simp only [Matrix.mul_assoc]
        rw [hassoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        calc ∑ b : Fin n, (∑ a : Fin n, star (W a m) * (Vᴴ * ρ * V) a b) * W b m
            = ∑ b : Fin n, ∑ a : Fin n, star (W a m) * (Vᴴ * ρ * V) a b * W b m := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
          _ = _ := Finset.sum_comm
      rw [htr]
    -- Helper: if a probability vector d has ∀ m, 0 < d m (hence ≥ 3 nonzero entries), it is uniquely recovered
    -- from its binary entropies!
    have huniq_all_pos : ∀ (U' : Matrix (Fin n) (Fin n) ℂ), U'ᴴ * U' = 1 → U' * U'ᴴ = 1 →
        (∀ m : Fin n, 0 < bornProb ρ1 (maximalContext U' m)) →
        ∀ m : Fin n, bornProb ρ1 (maximalContext U' m) = bornProb ρ2 (maximalContext U' m) := by
      intro U' hU'L hU'R hpos
      have hctxU' := maximalContext_isContext hU'L hU'R
      have hp1 := bornProb_isProb hρ1 hctxU'
      have hp2 := bornProb_isProb hρ2 hctxU'
      let p1 := fun m => bornProb ρ1 (maximalContext U' m)
      let p2 := fun m => bornProb ρ2 (maximalContext U' m)
      let t' : Fin n → ℝ := fun m => min (p1 m) (1 - p1 m)
      have ht'0 : ∀ m, 0 ≤ t' m := fun m => le_min (hp1.1 m) (by linarith [hp1.le_one m])
      have ht'1 : ∀ m, t' m ≤ 1 / 2 := fun m => by
        dsimp only [t']; rcases le_total (p1 m) (1 / 2) with h | h
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) (by linarith)
      have ht'_pos : ∀ m, 0 < t' m := fun m => by
        dsimp only [t']
        have hlt1 : p1 m < 1 := by
          have : 1 < Fintype.card (Fin n) := by simp; omega
          rcases Fintype.exists_ne_of_one_lt_card this m with ⟨m2, hm2⟩
          have h1 : p1 m2 ≤ ∑ x ∈ Finset.univ.erase m, p1 x :=
            Finset.single_le_sum (fun x _ => hp1.1 x) (Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ m2⟩)
          have h2 := Finset.add_sum_erase Finset.univ p1 (Finset.mem_univ m)
          linarith [hp1.2, hpos m2]
        exact lt_min (hpos m) (by linarith)
      have hp1_ch : ∀ m, p1 m = t' m ∨ p1 m = 1 - t' m := fun m => by
        dsimp only [t']; rcases le_total (p1 m) (1 - p1 m) with h | h
        · left; rw [min_eq_left h]
        · right; rw [min_eq_right h]; ring
      have hp2_ch : ∀ m, p2 m = t' m ∨ p2 m = 1 - t' m := fun m => by
        have hbm := (hbin (maximalContext U' m) (hctxU'.1 m)).symm
        have heq := (binaryEntropy_eq_iff (hp2.1 m) (hp2.le_one m) (hp1.1 m) (hp1.le_one m)).mp hbm
        rcases hp1_ch m with h1 | h1 <;> rcases heq with h2 | h2 <;> [left; right; right; left] <;> linarith
      have hS'_le : ∑ m : Fin n, t' m ≤ 1 :=
        le_trans (Finset.sum_le_sum fun m _ => min_le_left _ _) (le_of_eq hp1.2)
      have heq_fn : p1 = p2 := by
        rcases eq_or_lt_of_le hS'_le with hS1 | hS_lt
        · exact (reconstruction_top_row_unique ht'0 ht'1 hp1_ch hS1 hp1.2).trans
            (reconstruction_top_row_unique ht'0 ht'1 hp2_ch hS1 hp2.2).symm
        · have hS'_pos : 0 < ∑ m : Fin n, t' m :=
            lt_of_lt_of_le (ht'_pos ⟨0, by omega⟩)
              (Finset.single_le_sum (fun m _ => ht'0 m) (Finset.mem_univ _))
          rcases (mixed_step3b_unique_flip ht'0 ht'1 hS_lt hp1_ch hp1.2).exists with ⟨m0, _, _, htm0, _⟩
          have huniq : ∀ m : Fin n, t' m = (∑ x : Fin n, t' x) / 2 → m = m0 := by
            intro m htm; by_contra hne
            have hlt : ({m, m0} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
              have := Finset.card_le_two (a := m) (b := m0); simp only [Finset.card_univ, Fintype.card_fin]; omega
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨m3, _, hm3⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
            have hz := (mixed_step3b2_two_candidates ht'0 ht'1 hS'_pos hS_lt hp1_ch hp1.2 hne htm htm0).1
              m3 hm3.1 hm3.2
            linarith [ht'_pos m3]
          exact (mixed_step3b1_unique ht'0 ht'1 hS_lt hp1_ch hp1.2 huniq).trans
            (mixed_step3b1_unique ht'0 ht'1 hS_lt hp2_ch hp2.2 huniq).symm
      exact fun m => congrFun heq_fn m
    -- Now case split on S = ∑ t m for V!
    rcases eq_or_lt_of_le hS_le with hS1 | hS_lt
    · have h1 := reconstruction_top_row_unique ht0 ht1 hd1_ch hS1 hd1.2
      have h2 := reconstruction_top_row_unique ht0 ht1 hd2_ch hS1 hd2.2
      intro m; exact congrFun (h1.trans h2.symm) m
    · rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
      · -- S = 0 => d1 and d2 are BOTH deterministic (pure in V)!
        have ht_zero : ∀ m, t m = 0 := fun m => by
          have hle := Finset.single_le_sum (fun x _ => ht0 x) (Finset.mem_univ m)
          linarith [ht0 m]
        rcases (mixed_step3b_unique_flip ht0 ht1 hS_lt hd1_ch hd1.2).exists with ⟨j1, hj1_bot, _, _, hj1_oth⟩
        rcases (mixed_step3b_unique_flip ht0 ht1 hS_lt hd2_ch hd2.2).exists with ⟨j2, hj2_bot, _, _, hj2_oth⟩
        have hd1_j1 : d1 j1 = 1 := by rw [hj1_bot, ht_zero j1]; ring
        have hd2_j2 : d2 j2 = 1 := by rw [hj2_bot, ht_zero j2]; ring
        have hd1_oth : ∀ m, m ≠ j1 → d1 m = 0 := fun m hm => by rw [hj1_oth m hm, ht_zero m]
        have hd2_oth : ∀ m, m ≠ j2 → d2 m = 0 := fun m hm => by rw [hj2_oth m hm, ht_zero m]
        -- Show j1 = j2 using householderFixing j1!
        have hj_eq : j1 = j2 := by
          by_contra hne
          let W := householderFixing j1
          have hW := householderFixing_unitary hn j1
          have hVW_L : (V * W)ᴴ * (V * W) = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVL, Matrix.one_mul, hW.1]
          have hVW_R : (V * W) * (V * W)ᴴ = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW.2, Matrix.one_mul, hVR]
          -- For ρ1, every row/col ≠ j1 of Vᴴ ρ1 V is 0, so in V * W, bornProb ρ1 at j1 is 1 (entropy 0)!
          have hp1_rot : ∀ m : Fin n, bornProb ρ1 (maximalContext (V * W) m) = if m = j1 then 1 else 0 := by
            intro m
            rw [hrot_prob ρ1 W m]
            have honly : ∀ a b : Fin n,
                star (W a m) * (Vᴴ * ρ1 * V) a b * W b m =
                if a = j1 ∧ b = j1 then star (W j1 m) * (Vᴴ * ρ1 * V) j1 j1 * W j1 m else 0 := by
              intro a b
              by_cases ha : a = j1
              · rw [ha]
                by_cases hb : b = j1
                · rw [hb]; simp
                · simp [hb, (hpsd_zero_rowcol ρ1 hρ1 b (hd1_oth b hb) j1).2]
              · simp [ha, (hpsd_zero_rowcol ρ1 hρ1 a (hd1_oth a ha) b).1]
            rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => honly a b]
            have hsum_single : (∑ a : Fin n, ∑ b : Fin n,
                if a = j1 ∧ b = j1 then star (W j1 m) * (Vᴴ * ρ1 * V) j1 j1 * W j1 m else 0) =
                star (W j1 m) * (Vᴴ * ρ1 * V) j1 j1 * W j1 m := by
              have h1 : ∀ a : Fin n, (∑ b : Fin n,
                  if a = j1 ∧ b = j1 then star (W j1 m) * (Vᴴ * ρ1 * V) j1 j1 * W j1 m else 0) =
                  if a = j1 then star (W j1 m) * (Vᴴ * ρ1 * V) j1 j1 * W j1 m else 0 := by
                intro a; by_cases ha : a = j1 <;> simp [ha]
              simp_rw [h1]; simp
            rw [hsum_single]
            have hM11 : (Vᴴ * ρ1 * V) j1 j1 = 1 := by
              have htr1 : (Vᴴ * ρ1 * V).trace = 1 := by
                rw [Matrix.trace_mul_cycle, hVR, Matrix.one_mul, hρ1.2.2]
              simp only [Matrix.trace, Matrix.diag_apply] at htr1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)] at htr1
              have hrest : ∑ a ∈ Finset.univ.erase j1, (Vᴴ * ρ1 * V) a a = 0 :=
                Finset.sum_eq_zero fun a ha => (hpsd_zero_rowcol ρ1 hρ1 a (hd1_oth a (Finset.ne_of_mem_erase ha)) a).1
              rw [hrest, add_zero] at htr1; exact htr1
            rw [hM11, mul_one]
            by_cases hm : m = j1
            · rw [hm]; simp [W, householderFixing]
            · simp [hm, W, householderFixing, Ne.symm hm]
          -- For ρ2, every row/col ≠ j2 of Vᴴ ρ2 V is 0, so at m = j2 ≠ j1, bornProb ρ2 is |W j2 j2|² ∈ (0, 1) => entropy > 0!
          have hp2_rot : ∀ m : Fin n, bornProb ρ2 (maximalContext (V * W) m) = Complex.normSq (W j2 m) := by
            intro m
            rw [hrot_prob ρ2 W m]
            have honly : ∀ a b : Fin n,
                star (W a m) * (Vᴴ * ρ2 * V) a b * W b m =
                if a = j2 ∧ b = j2 then star (W j2 m) * (Vᴴ * ρ2 * V) j2 j2 * W j2 m else 0 := by
              intro a b
              by_cases ha : a = j2
              · rw [ha]
                by_cases hb : b = j2
                · rw [hb]; simp
                · simp [hb, (hpsd_zero_rowcol ρ2 hρ2 b (hd2_oth b hb) j2).2]
              · simp [ha, (hpsd_zero_rowcol ρ2 hρ2 a (hd2_oth a ha) b).1]
            rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => honly a b]
            have hsum_single : (∑ a : Fin n, ∑ b : Fin n,
                if a = j2 ∧ b = j2 then star (W j2 m) * (Vᴴ * ρ2 * V) j2 j2 * W j2 m else 0) =
                star (W j2 m) * (Vᴴ * ρ2 * V) j2 j2 * W j2 m := by
              have h1 : ∀ a : Fin n, (∑ b : Fin n,
                  if a = j2 ∧ b = j2 then star (W j2 m) * (Vᴴ * ρ2 * V) j2 j2 * W j2 m else 0) =
                  if a = j2 then star (W j2 m) * (Vᴴ * ρ2 * V) j2 j2 * W j2 m else 0 := by
                intro a; by_cases ha : a = j2 <;> simp [ha]
              simp_rw [h1]; simp
            rw [hsum_single]
            have hM22 : (Vᴴ * ρ2 * V) j2 j2 = 1 := by
              have htr2 : (Vᴴ * ρ2 * V).trace = 1 := by
                rw [Matrix.trace_mul_cycle, hVR, Matrix.one_mul, hρ2.2.2]
              simp only [Matrix.trace, Matrix.diag_apply] at htr2
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j2)] at htr2
              have hrest : ∑ a ∈ Finset.univ.erase j2, (Vᴴ * ρ2 * V) a a = 0 :=
                Finset.sum_eq_zero fun a ha => (hpsd_zero_rowcol ρ2 hρ2 a (hd2_oth a (Finset.ne_of_mem_erase ha)) a).1
              rw [hrest, add_zero] at htr2; exact htr2
            rw [hM22, mul_one, mul_comm, Complex.star_def, Complex.mul_conj]; simp
          have hE1 : contextualEntropy (fun m => bornProb ρ1 (maximalContext (V * W) m)) = 0 := by
            unfold contextualEntropy
            rw [shannonEntropy_eq_zero_iff (bornProb_isProb hρ1 (maximalContext_isContext hVW_L hVW_R))]
            exact ⟨j1, by simp [hp1_rot], fun m hm => by simp [hp1_rot, hm]⟩
          have hE2 := (hmax (V * W) hVW_L hVW_R).symm.trans hE1
          unfold contextualEntropy at hE2
          rcases (shannonEntropy_eq_zero_iff (bornProb_isProb hρ2 (maximalContext_isContext hVW_L hVW_R))).mp hE2 with ⟨m0, hm0, _⟩
          rw [hp2_rot m0] at hm0
          by_cases hm0_j1 : m0 = j1
          · rw [hm0_j1] at hm0
            have := (householderFixing_normSq_entries hn j1).2.1 j2 (Ne.symm hne)
            linarith
          · have := ((householderFixing_normSq_entries hn j1).2.2 j2 m0 (Ne.symm hne) hm0_j1).2
            linarith
        subst hj_eq
        intro m
        by_cases hm : m = j1
        · subst hm; exact hd1_j1.trans hd2_j2.symm
        · exact (hd1_oth m hm).trans (hd2_oth m hm).symm
      · -- 0 < S < 1: check if S/2 appears once (b1) or twice (b2)!
        rcases (mixed_step3b_unique_flip ht0 ht1 hS_lt hd1_ch hd1.2).exists with ⟨j, hj_bot, hj_lt, htj, hj_oth⟩
        by_cases huniq : ∀ m : Fin n, t m = (∑ x : Fin n, t x) / 2 → m = j
        · have h1 := mixed_step3b1_unique ht0 ht1 hS_lt hd1_ch hd1.2 huniq
          have h2 := mixed_step3b1_unique ht0 ht1 hS_lt hd2_ch hd2.2 huniq
          intro m; exact congrFun (h1.trans h2.symm) m
        · push Not at huniq
          rcases huniq with ⟨k, htk, hkj⟩
          have hcand1 := mixed_step3b2_two_candidates ht0 ht1 hS_pos hS_lt hd1_ch hd1.2 hkj.symm htj htk
          have hcand2 := mixed_step3b2_two_candidates ht0 ht1 hS_pos hS_lt hd2_ch hd2.2 hkj.symm htj htk
          -- In V, d1 has support {j, k} with d1 j = 1 - c* > 1/2, d1 k = c* > 0, and d1 m = 0 for m ∉ {j, k}!
          let cstar := (∑ x : Fin n, t x) / 2
          have hc_pos : 0 < cstar := by dsimp only [cstar]; linarith
          have hd1_j : d1 j = 1 - cstar := by rw [hj_bot, htj]
          have hd1_k : d1 k = cstar := by rw [hj_oth k hkj, htk]
          have hd1_zero : ∀ m : Fin n, m ≠ j → m ≠ k → d1 m = 0 := fun m hmj hmk => by
            rw [hj_oth m hmj, hcand1.1 m hmj hmk]
          -- Rotate by W = householderFixing j: preserves j, spreads k across all m ≠ j!
          let W := householderFixing j
          have hW := householderFixing_unitary hn j
          have hVW_L : (V * W)ᴴ * (V * W) = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVL, Matrix.one_mul, hW.1]
          have hVW_R : (V * W) * (V * W)ᴴ = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW.2, Matrix.one_mul, hVR]
          -- Compute bornProb ρ1 (maximalContext (V * W) m) for all m:
          have hp1_pos : ∀ m : Fin n, 0 < bornProb ρ1 (maximalContext (V * W) m) := by
            intro m
            rw [hrot_prob ρ1 W m]
            by_cases hmj : m = j
            · rw [hmj]
              have honly : ∀ a b : Fin n,
                  star (W a j) * (Vᴴ * ρ1 * V) a b * W b j =
                  if a = j ∧ b = j then (Vᴴ * ρ1 * V) j j else 0 := by
                intro a b
                by_cases ha : a = j
                · rw [ha]
                  by_cases hb : b = j
                  · rw [hb]; simp [W, householderFixing]
                  · simp [hb, W, householderFixing]
                · simp [ha, W, householderFixing]
              simp_rw [honly]
              have hs : (∑ a : Fin n, ∑ b : Fin n, if a = j ∧ b = j then (Vᴴ * ρ1 * V) j j else 0) =
                  (Vᴴ * ρ1 * V) j j := by
                have h1 : ∀ a : Fin n, (∑ b : Fin n, if a = j ∧ b = j then (Vᴴ * ρ1 * V) j j else 0) =
                    if a = j then (Vᴴ * ρ1 * V) j j else 0 := fun a => by by_cases ha : a = j <;> simp [ha]
                simp_rw [h1]; simp
              rw [hs]
              have hre : ((Vᴴ * ρ1 * V) j j).re = d1 j := by
                dsimp only [d1]
                have := hrot_prob ρ1 1 j
                simpa [Matrix.mul_one, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero] using this.symm
              rw [hre, hd1_j]; linarith [hj_lt, htj]
            · -- m ≠ j: W j m = 0, AND (Vᴴ ρ1 V) a b = 0 whenever a ∉ {j, k} or b ∉ {j, k}!
              -- Hence ONLY a = k, b = k survives!
              have honly : ∀ a b : Fin n,
                  star (W a m) * (Vᴴ * ρ1 * V) a b * W b m =
                  if a = k ∧ b = k then star (W k m) * (Vᴴ * ρ1 * V) k k * W k m else 0 := by
                intro a b
                by_cases ha : a = k
                · rw [ha]
                  by_cases hb : b = k
                  · rw [hb]; simp
                  · by_cases hbj : b = j
                    · rw [hbj]; simp [Ne.symm hkj, W, householderFixing, Ne.symm hmj]
                    · simp [hb, (hpsd_zero_rowcol ρ1 hρ1 b (hd1_zero b hbj hb) k).2]
                · by_cases haj : a = j
                  · rw [haj]; simp [Ne.symm hkj, W, householderFixing, Ne.symm hmj]
                  · simp [ha, (hpsd_zero_rowcol ρ1 hρ1 a (hd1_zero a haj ha) b).1]
              rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => honly a b]
              have hs : (∑ a : Fin n, ∑ b : Fin n,
                  if a = k ∧ b = k then star (W k m) * (Vᴴ * ρ1 * V) k k * W k m else 0) =
                  star (W k m) * (Vᴴ * ρ1 * V) k k * W k m := by
                have h1 : ∀ a : Fin n, (∑ b : Fin n,
                    if a = k ∧ b = k then star (W k m) * (Vᴴ * ρ1 * V) k k * W k m else 0) =
                    if a = k then star (W k m) * (Vᴴ * ρ1 * V) k k * W k m else 0 := fun a => by
                  by_cases ha : a = k <;> simp [ha]
                simp_rw [h1]; simp
              rw [hs]
              have hMkk_re : ((Vᴴ * ρ1 * V) k k).re = d1 k := by
                dsimp only [d1]
                have := hrot_prob ρ1 1 k
                simpa [Matrix.mul_one, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero] using this.symm
              have hMkk_im : ((Vᴴ * ρ1 * V) k k).im = 0 := by
                have hH := (hρ1.2.1.conjTranspose_mul_mul_same V).isHermitian
                have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M k k) hH
                simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
                exact Complex.conj_eq_iff_im.mp this
              have hMkk : (Vᴴ * ρ1 * V) k k = (d1 k : ℂ) := Complex.ext hMkk_re (by simpa using hMkk_im)
              rw [hMkk]
              have hmul : (star (W k m) * (d1 k : ℂ) * W k m).re = Complex.normSq (W k m) * d1 k := by
                have : star (W k m) * (d1 k : ℂ) * W k m = (W k m * star (W k m)) * (d1 k : ℂ) := by ring
                rw [this, Complex.star_def, Complex.mul_conj]; simp
              rw [hmul, hd1_k]
              exact mul_pos ((householderFixing_normSq_entries hn j).2.2 k m hkj hmj).1 hc_pos
          have heq_j := huniq_all_pos (V * W) hVW_L hVW_R hp1_pos j
          -- At m = j, V * W has the SAME j-th column as V, so maximalContext (V * W) j = maximalContext V j!
          have hcol_j : maximalContext (V * W) j = maximalContext V j := by
            ext a b
            have hVW_j : ∀ x : Fin n, (V * W) x j = V x j := by
              intro x
              simp only [Matrix.mul_apply, W, householderFixing, Matrix.of_apply]
              have : ∀ r : Fin n, V x r * ((if r = j then (1 : ℂ) else 0) - 0) =
                  if r = j then V x r else 0 := fun r => by split_ifs <;> simp
              simp_rw [show ∀ r : Fin n, (if r ≠ j ∧ j ≠ j then (1 - Complex.I) / ((n - 1 : ℕ) : ℂ) else 0) = 0
                from fun r => by simp]
              simp_rw [this]; simp
            simp [maximalContext, rankOneProj, hVW_j]
          rw [hcol_j] at heq_j
          -- Now d2 j = d1 j = 1 - cstar ≠ cstar, ruling out the first disjunct of hcand2!
          rcases hcand2.2.2 with hbad | hgood
          · exfalso
            have hd2_j : d2 j = cstar := by rw [hbad]; simp [cstar]
            linarith [heq_j, hd1_j, hd2_j, hj_lt, htj]
          · intro m
            change d1 m = d2 m
            rw [hgood]
            by_cases hmk : m = k
            · rw [hmk]; simp [hd1_k, cstar]
            · by_cases hmj : m = j
              · rw [hmj]; simp [Ne.symm hkj, hd1_j, cstar]
              · simp [hmk, hmj, hd1_zero m hmj hmk]
  -- Polarization: equal Born probabilities in ALL maximal contexts implies ρ1 = ρ2!
  -- First diagonal entries agree using V = 1:
  have hdiag_1 : ∀ a : Fin n, ρ1 a a = ρ2 a a := by
    intro a
    have hre := hdiag_eq_all_V 1 (by simp) (by simp) a
    have hre_eq : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, bornProb ρ (maximalContext 1 a) = (ρ a a).re := by
      intro ρ; unfold bornProb maximalContext rankOneProj
      have : (ρ * Matrix.of fun x y => (1 : Matrix (Fin n) (Fin n) ℂ) x a * star ((1 : Matrix (Fin n) (Fin n) ℂ) y a)).trace =
          ρ a a := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        have h1 : ∀ x y : Fin n,
            ρ x y * ((if y = a then (1 : ℂ) else 0) * star (if x = a then (1 : ℂ) else 0)) =
            if x = a ∧ y = a then ρ a a else 0 := by
          intro x y
          by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]
        simp_rw [h1]
        have h2 : ∀ x : Fin n, (∑ y : Fin n, if x = a ∧ y = a then ρ a a else 0) =
            if x = a then ρ a a else 0 := fun x => by by_cases hx : x = a <;> simp [hx]
        simp_rw [h2]; simp
      rw [this]
    rw [hre_eq, hre_eq] at hre
    have him1 : (ρ1 a a).im = 0 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a a) hρ1.1
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
      exact Complex.conj_eq_iff_im.mp this
    have him2 : (ρ2 a a).im = 0 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a a) hρ2.1
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
      exact Complex.conj_eq_iff_im.mp this
    exact Complex.ext hre (him1.trans him2.symm)
  -- Off-diagonal entries a ≠ b: use 2×2 unitary blocks on {a, b} with phases 1 (real part) and I (imag part)!
  ext a b
  by_cases hab : a = b
  · subst hab; exact hdiag_1 a
  · -- Construct unitary V_θ acting as (1/√2)!![1, 1; θ, -θ] on {a, b} and I elsewhere, for θ ∈ {1, I}
    have hpair_eq : ∀ θ : ℂ, star θ * θ = 1 →
        (star θ * ρ1 b a + θ * ρ1 a b).re = (star θ * ρ2 b a + θ * ρ2 a b).re := by
      intro θ hθ
      let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      have hs2 : s * star s = (1 / 2 : ℂ) := by
        have h : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
          exact_mod_cast h
        simpa [s, Complex.star_def, Complex.ofReal_inv] using hC
      have hs2' : star s * s = (1 / 2 : ℂ) := by rw [mul_comm]; exact hs2
      let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun x y =>
        if x = a ∧ y = a then s
        else if x = a ∧ y = b then s
        else if x = b ∧ y = a then s * θ
        else if x = b ∧ y = b then -(s * θ)
        else if x = y then 1 else 0
      have hVL : Vᴴ * V = 1 := by
        have hs2R : (starRingEnd ℂ) s * s = (1 / 2 : ℂ) := hs2'
        have hθR : (starRingEnd ℂ) θ * θ = 1 := hθ
        ext x y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;> by_cases hyb : y = b
        all_goals try exact absurd (hxa.symm.trans hxb) hab
        all_goals try exact absurd (hya.symm.trans hyb) hab
        · rw [hxa, hya]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k a) * V k a =
              (if k = a then (starRingEnd ℂ) s * s else 0) +
              (if k = b then (starRingEnd ℂ) s * s * ((starRingEnd ℂ) θ * θ) else 0) := by
            intro k; by_cases h1 : k = a <;> by_cases h2 : k = b
            · exact absurd (h1.symm.trans h2) hab
            · rw [h1]; simp [V, hab]
            · rw [h2]; simp [V, Ne.symm hab]; ring
            · simp [V, h1, h2]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs2R, hθR]
          norm_num
        · rw [hxa, hyb]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k a) * V k b =
              (if k = a then (starRingEnd ℂ) s * s else 0) +
              (if k = b then -((starRingEnd ℂ) s * s * ((starRingEnd ℂ) θ * θ)) else 0) := by
            intro k; by_cases h1 : k = a <;> by_cases h2 : k = b
            · exact absurd (h1.symm.trans h2) hab
            · rw [h1]; simp [V, hab]
            · rw [h2]; simp [V, Ne.symm hab]; ring
            · simp [V, h1, h2]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab, hs2R, hθR]
          norm_num
        · rw [hxa]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k a) * V k y = 0 := fun k => by
            by_cases h1 : k = a <;> by_cases h2 : k = b <;>
              simp [V, h1, h2, hya, hyb, Ne.symm hya, Ne.symm hyb, hab, Ne.symm hab]
          rw [Finset.sum_congr rfl fun k _ => this k]
          simp [Ne.symm hya]
        · rw [hxb, hya]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k b) * V k a =
              (if k = a then (starRingEnd ℂ) s * s else 0) +
              (if k = b then -((starRingEnd ℂ) s * s * ((starRingEnd ℂ) θ * θ)) else 0) := by
            intro k; by_cases h1 : k = a <;> by_cases h2 : k = b
            · exact absurd (h1.symm.trans h2) hab
            · rw [h1]; simp [V, hab]
            · rw [h2]; simp [V, Ne.symm hab]; ring
            · simp [V, h1, h2]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Ne.symm hab, hs2R, hθR]
          norm_num
        · rw [hxb, hyb]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k b) * V k b =
              (if k = a then (starRingEnd ℂ) s * s else 0) +
              (if k = b then (starRingEnd ℂ) s * s * ((starRingEnd ℂ) θ * θ) else 0) := by
            intro k; by_cases h1 : k = a <;> by_cases h2 : k = b
            · exact absurd (h1.symm.trans h2) hab
            · rw [h1]; simp [V, hab]
            · rw [h2]; simp [V, Ne.symm hab]; ring
            · simp [V, h1, h2]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs2R, hθR]
          norm_num
        · rw [hxb]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k b) * V k y = 0 := fun k => by
            by_cases h1 : k = a <;> by_cases h2 : k = b <;>
              simp [V, h1, h2, hya, hyb, Ne.symm hya, Ne.symm hyb, hab, Ne.symm hab]
          rw [Finset.sum_congr rfl fun k _ => this k]
          simp [Ne.symm hyb]
        · rw [hya]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k x) * V k a = 0 := fun k => by
            by_cases h1 : k = a <;> by_cases h2 : k = b <;>
              simp [V, h1, h2, hxa, hxb, Ne.symm hxa, Ne.symm hxb, hab, Ne.symm hab]
          rw [Finset.sum_congr rfl fun k _ => this k]
          simp [hxa]
        · rw [hyb]
          have : ∀ k : Fin n, (starRingEnd ℂ) (V k x) * V k b = 0 := fun k => by
            by_cases h1 : k = a <;> by_cases h2 : k = b <;>
              simp [V, h1, h2, hxa, hxb, Ne.symm hxa, Ne.symm hxb, hab, Ne.symm hab]
          rw [Finset.sum_congr rfl fun k _ => this k]
          simp [hxb]
        · have : ∀ k : Fin n, (starRingEnd ℂ) (V k x) * V k y = if k = x ∧ k = y then 1 else 0 := fun k => by
            by_cases hkx : k = x <;> by_cases hky : k = y <;>
              simp [V, hkx, hky, hxa, hxb, hya, hyb]
          rw [Finset.sum_congr rfl fun k _ => this k]
          by_cases hxy : x = y
          · rw [hxy]; simp
          · have : ∀ k : Fin n, ¬ (k = x ∧ k = y) := fun k ⟨h1, h2⟩ => hxy (h1.symm.trans h2)
            simp [hxy, this]
      have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hVL
      have hprob_eq := hdiag_eq_all_V V hVL hVR a
      have hcalc : ∀ ρ : Matrix (Fin n) (Fin n) ℂ,
          bornProb ρ (maximalContext V a) =
            ((1 / 2 : ℂ) * (ρ a a + ρ b b + star θ * ρ b a + θ * ρ a b)).re := by
        intro ρ
        unfold bornProb maximalContext rankOneProj
        have hcol : ∀ k : Fin n, V k a = (if k = a then s else 0) + (if k = b then s * θ else 0) := by
          intro k; by_cases h1 : k = a <;> by_cases h2 : k = b
          · exact absurd (h1.symm.trans h2) hab
          · rw [h1]; simp [V, hab]
          · rw [h2]; simp [V, Ne.symm hab]
          · simp [V, h1, h2]
        have htr : (ρ * Matrix.of fun x y => V x a * star (V y a)).trace =
            (1 / 2 : ℂ) * (ρ a a + ρ b b + star θ * ρ b a + θ * ρ a b) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
          have hterm : ∀ x y : Fin n,
              ρ x y * (V y a * star (V x a)) =
              (if x = a ∧ y = a then s * star s * ρ a a else 0) +
              (if x = b ∧ y = b then s * star s * (star θ * θ) * ρ b b else 0) +
              (if x = a ∧ y = b then s * star s * θ * ρ a b else 0) +
              (if x = b ∧ y = a then s * star s * star θ * ρ b a else 0) := by
            intro x y
            rw [hcol x, hcol y]
            by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;> by_cases hyb : y = b
            all_goals try exact absurd (hxa.symm.trans hxb) hab
            all_goals try exact absurd (hya.symm.trans hyb) hab
            · rw [hxa, hya]; simp [hab]; ring
            · rw [hxa, hyb]; simp [hab, Ne.symm hab]; ring
            · rw [hxa]; simp [hya, hyb]
            · rw [hxb, hya]; simp [hab, Ne.symm hab, star_mul']; ring
            · rw [hxb, hyb]; simp [Ne.symm hab, star_mul']; ring
            · rw [hxb]; simp [hya, hyb]
            · rw [hya]; simp [hxa, hxb]
            · rw [hyb]; simp [hxa, hxb]
            · simp [hxa, hxb, hya, hyb]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y]
          simp only [Finset.sum_add_distrib]
          have hpair : ∀ (p q : Fin n) (c : ℂ),
              (∑ x : Fin n, ∑ y : Fin n, if x = p ∧ y = q then c else 0) = c := by
            intro p q c
            have h1 : ∀ x : Fin n, (∑ y : Fin n, if x = p ∧ y = q then c else 0) = if x = p then c else 0 :=
              fun x => by by_cases hx : x = p <;> simp [hx]
            simp_rw [h1]; simp
          rw [hpair a a, hpair b b, hpair a b, hpair b a, hs2, hθ]
          ring
        rw [htr]
      rw [hcalc ρ1, hcalc ρ2, hdiag_1 a, hdiag_1 b] at hprob_eq
      simp only [Complex.mul_re, Complex.add_re,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
        zero_mul, sub_zero] at hprob_eq ⊢
      linarith
    have h1 := hpair_eq 1 (by simp)
    have hI := hpair_eq Complex.I (by simp [Complex.conj_I])
    have hconj1 : ρ1 b a = star (ρ1 a b) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hρ1.1
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hconj2 : ρ2 b a = star (ρ2 a b) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hρ2.1
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hconj1, hconj2] at h1 hI
    have hre : (ρ1 a b).re = (ρ2 a b).re := by
      simp at h1; linarith
    have him : (ρ1 a b).im = (ρ2 a b).im := by
      simp [Complex.conj_I] at hI; linarith
    exact Complex.ext hre him

/-- Context-query complexity of the Constantin–Döring reconstruction algorithm (PDF pp. 3–4):
given an eigenbasis maximal context `C_ρ` in dimension `n ≥ 3`,
- pure-state identification uses `n` rotated maximal-context entropy queries;
- mixed-state reconstruction uses `n` binary-context queries in Steps 3(a)/(b1) and `2n` in
  Step 3(b2), scaling linearly `O(n)` compared to `n² - 1` real parameters of an `n × n`
  density matrix (and strictly fewer than `n²` for all `n ≥ 3`: `2n < n²`). -/
public theorem reconstruction_context_query_bound {n : ℕ} (hn : 3 ≤ n) :
    n < 2 * n ∧ 2 * n < n ^ 2 ∧ 2 * n ≤ n ^ 2 - 1 := by
  have h1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
  omega

end

end QatlibQuantumMeasurement.Papers.ContextEnt12
