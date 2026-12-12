module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.CSQST10.CompressedSensing

/-!
# Pauli basis completeness, golfing concentration, noise robustness, purity certification & k-designs

Extension of `QatlibQuantumMeasurement.Papers.CSQST10.CompressedSensing` covering the main text
and full EPAPS Appendix (pp. 5–8) of *Quantum state tomography via compressed sensing* by
D. Gross, Y.-K. Liu, S. T. Flammia, S. Becker, and J. Eisert (arXiv:0909.3304v4, 16 Aug 2010):

* **Sec. 1 (Pauli completeness, Parseval & unbiased sampling, p. 2 & pp. 5–7)**:
  Involution `w(a)^2 = I`, Hermiticity `w(a)† = w(a)`, exact `n`-qubit Pauli completeness
  `M = d⁻¹ ∑_a tr(M w(a)) w(a)` (`d = 2^n`), unbiasedness `E[R(ρ)] = ρ`, and exact Parseval
  identity `∑_a |tr(M w(a))|^2 = d ‖M‖_2^2` (used in Appendix Eq. (15), Observation 1, and
  Observation 2 purity estimation).
* **Sec. 2 (Non-commutative Bernstein & Theorem 1 failure/sample bounds, pp. 2–3 & pp. 5–6)**:
  Scalar exponential bracket `1 + y ≤ e^y ≤ 1 + y + y^2` for `y ∈ [-1, 1]`, optimal `λ`
  reduction Eqs. (7)–(9), Case (i) bound Eq. (2)/(10) (`p₁ = 4dr e^{-κ/32}`), Case (ii) bound
  Eq. (16) (`p₃ = 2d e^{-κ/64}`), total failure probability `p_f ≤ p₁ + p₂ + p₃ ≤ (3/8) e^{-μ} ≤ e^{-μ}`
  under `κ₀ = 64μ(1 + ln(8dl))`, and explicit `O(μ r d log^2 d)` sample-complexity upper bound.
* **Sec. 3 (Deterministic Case (i)/(ii) uniqueness & golfing certificate, p. 2 & p. 6)**:
  Case (i) non-kernel step `R Δ ≠ 0`, Case (ii) approximate-subgradient strict trace-norm increase
  Eq. (11) → Eq. (14), and golfing-scheme construction of an Eq. (3)/(11) certificate.
* **Sec. 4 (Observation 1: noise robustness, Eqs. (6) & (17)–(19), pp. 3 & 6–7)**:
  Feasible `‖Q Δ‖_2 ≤ 2δ` bound, Eq. (17) `‖Δ_T‖_2 ≤ (2/γ)(2δ + ‖Δ_{T⊥}‖_tr)`, crude `‖Y‖_2` bound
  for `d ≥ 16, m ≥ 16, r ≤ d/10`, Eq. (18) `‖Δ_{T⊥}‖_tr < (32/7) δ √d`, exact Eq. (19)
  `‖Δ‖_tr ≤ 6ε√r + 13ε√(rd) + 5ε(κr/√d)`, and full `‖σ⋆ - ρ_t‖_tr = O(ε√(rd))` bound.
* **Sec. 5 (Observation 2: certified tomography, Eqs. (20)–(21), pp. 3 & 7)**:
  Unconditional purity-to-rank-1 distance bound Eq. (20) `‖ρ_t - |ψ⟩⟨ψ|‖_2 ≤ √2 (1 - Tr ρ_t^2)`,
  unbiasedness and variance bound for the Pauli purity estimator `S`, perturbation bound
  `|‖ω‖_2^2 - ‖ρ_t‖_2^2| ≤ 2δ₂ + δ₂^2`, and exact Chernoff factor-of-2 analysis for Eq. (21)
  (`m = 4μd/t^2` yields `2 e^{-μ} > e^{-μ}`; `m > 4(μ + ln 2)d/t^2` restores `< e^{-μ}`).
* **Sec. 6 (Observation 3: k-design incoherence & hybrid sparsity, pp. 3 & 7–8)**:
  Symmetric-subspace dimension bound `dim S = C(d+k-1, k) ≥ d^k / k!`, `k`-th moment bound
  `E[Z^k] ≤ (rk/d)^k` for `k ≥ 2`, Markov + union bound `≤ 1/d`, and exact `d`-sparsity per Pauli
  operator underlying the `|S| d` sparsity count of the hybrid scheme.
-/

namespace QatlibQuantumMeasurement.Papers.CSQST10

@[expose] public section

open scoped BigOperators Matrix

/-! ## Section 1: Multi-qubit Pauli involution, completeness, Parseval & unbiasedness -/

/-- Each single-qubit Pauli matrix squares to the identity: `σ_p^2 = I` (0909.3304v4, p. 2). -/
public theorem pauli1_sq_eq_one (p : Fin 4) :
    pauli1 p * pauli1 p = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    refine Matrix.ext ?_ <;> intro x y <;>
    rcases fin2_cases x with rfl | rfl <;>
    rcases fin2_cases y with rfl | rfl <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- `n`-qubit Pauli operator `w(a) = ⊗_i σ_{a i}` explicitly typed as a `Matrix`
(definitionally equal to `pauliW pauli1 a`). -/
public def pauliWMat {ι : Type*} [Fintype ι] (a : ι → Fin 4) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  pauliW pauli1 a

/-- Every `n`-qubit Pauli operator `w(a) = ⊗_i σ_{a i}` is Hermitian (0909.3304v4, p. 2). -/
public theorem pauliW_hermitian {ι : Type*} [Fintype ι] (a : ι → Fin 4) :
    (pauliWMat a)ᴴ = pauliWMat a := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.conjTranspose_apply]
  simp only [pauliWMat, pauliW, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1_hermitian (a i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

/-- Every `n`-qubit Pauli operator is unitary and involutive: `w(a) * w(a) = 1` (0909.3304v4, p. 2). -/
public theorem pauliW_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Fin 4) :
    pauliWMat a * pauliWMat a = (1 : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [pauliWMat, pauliW]
  have hmul : ∀ z : ι → Fin 2,
      (∏ i, pauli1 (a i) (x i) (z i)) * (∏ i, pauli1 (a i) (z i) (y i)) =
      ∏ i, pauli1 (a i) (x i) (z i) * pauli1 (a i) (z i) (y i) := fun z =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  rw [(Fintype.prod_sum (fun i (z : Fin 2) => pauli1 (a i) (x i) z * pauli1 (a i) z (y i))).symm]
  have hcoord : ∀ i : ι,
      (∑ z : Fin 2, pauli1 (a i) (x i) z * pauli1 (a i) z (y i)) =
      if x i = y i then (1 : ℂ) else 0 := fun i => by
    have h := congrFun (congrFun (pauli1_sq_eq_one (a i)) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j : ι, if x j = y j then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero, hxy]

/-- Single-qubit Pauli resolution of the identity (entrywise completeness):
`∑_{p=0}^3 (σ_p)_{y, x} (σ_p)_{x', y'} = 2 δ_{x, x'} δ_{y, y'}` (0909.3304v4, p. 2 & p. 6). -/
public theorem pauli1_entrywise_completeness (x y x' y' : Fin 2) :
    (∑ p : Fin 4, pauli1 p y x * pauli1 p x' y') =
      if x = x' ∧ y = y' then (2 : ℂ) else 0 := by
  rcases fin2_cases x with rfl | rfl <;>
    rcases fin2_cases y with rfl | rfl <;>
    rcases fin2_cases x' with rfl | rfl <;>
    rcases fin2_cases y' with rfl | rfl <;>
    (simp [Fin.sum_univ_four, pauli1, Complex.I_mul_I]; try norm_num)

/-- Multi-qubit Pauli resolution of the identity (entrywise completeness on `d = 2^n` qubits):
`∑_{a : ι → Fin 4} w(a)_{y, x} w(a)_{x', y'} = 2^n δ_{x, x'} δ_{y, y'}`. -/
public theorem pauliW_entrywise_completeness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y x' y' : ι → Fin 2) :
    (∑ a : ι → Fin 4, pauliW pauli1 a y x * pauliW pauli1 a x' y') =
      if x = x' ∧ y = y' then (2 : ℂ) ^ Fintype.card ι else 0 := by
  have hmul : ∀ a : ι → Fin 4,
      pauliW pauli1 a y x * pauliW pauli1 a x' y' =
      ∏ i, pauli1 (a i) (y i) (x i) * pauli1 (a i) (x' i) (y' i) := fun a => by
    simp only [pauliW, ← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [(Fintype.prod_sum (fun i (p : Fin 4) =>
    pauli1 p (y i) (x i) * pauli1 p (x' i) (y' i))).symm]
  simp_rw [pauli1_entrywise_completeness]
  by_cases hxy : x = x' ∧ y = y'
  · rcases hxy with ⟨rfl, rfl⟩
    simp
  · have hex : ∃ i, ¬(x i = x' i ∧ y i = y' i) := by
      by_contra hc
      push Not at hc
      exact hxy ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j : ι, if x j = x' j ∧ y j = y' j then (2 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero, hxy]

/-- **Multi-qubit Pauli Basis Completeness & Unbiasedness `E[R(ρ)] = ρ`** (0909.3304v4, p. 2):
for any `d × d` matrix `M` (`d = 2^n`), averaging `d • w(a) tr(M w(a))` uniformly over all
`d² = 4^n` Pauli operators recovers `M` identically:
`(1 / 4^n) ∑_a 2^n tr(M w(a)) w(a) = (1 / 2^n) ∑_a tr(M w(a)) w(a) = M`. -/
public theorem pauliW_completeness_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    (((2 : ℂ) ^ Fintype.card ι)⁻¹) •
        (∑ a : ι → Fin 4, hsInner M (pauliWMat a) • pauliWMat a) = M := by
  refine Matrix.ext fun x' y' => ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [hsInner, pauliWMat]
  have hswap :
      (∑ a : ι → Fin 4, (∑ x, ∑ y, M x y * pauliW pauli1 a y x) * pauliW pauli1 a x' y') =
      ∑ x, ∑ y, M x y * (∑ a : ι → Fin 4, pauliW pauli1 a y x * pauliW pauli1 a x' y') := by
    calc
      (∑ a : ι → Fin 4, (∑ x, ∑ y, M x y * pauliW pauli1 a y x) * pauliW pauli1 a x' y')
        = ∑ a : ι → Fin 4, ∑ x, ∑ y, M x y * (pauliW pauli1 a y x * pauliW pauli1 a x' y') := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x, ∑ a : ι → Fin 4, ∑ y, M x y * (pauliW pauli1 a y x * pauliW pauli1 a x' y') :=
            Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ a : ι → Fin 4, M x y * (pauliW pauli1 a y x * pauliW pauli1 a x' y') := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, M x y * (∑ a : ι → Fin 4, pauliW pauli1 a y x * pauliW pauli1 a x' y') := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [pauliW_entrywise_completeness]
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single y']
    · simp only [and_self, ↓reduceIte]
      have hne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [← mul_assoc, mul_comm (((2 : ℂ) ^ Fintype.card ι)⁻¹), mul_assoc,
        inv_mul_cancel₀ hne, mul_one]
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ y')).elim
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [hx]
  · intro h; exact (h (Finset.mem_univ x')).elim

/-- **Parseval Identity for the `n`-qubit Pauli Basis** (0909.3304v4, Appendix Eq. (15) p. 6,
Observation 1 p. 6, and Observation 2 p. 7):
`∑_{a : ι → Fin 4} ‖tr(M w(a))‖^2 = 2^n ∑_{x, y} ‖M_{x, y}‖^2 = d ‖M‖_2^2`. -/
public theorem pauliW_parseval_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    (∑ a : ι → Fin 4, ‖hsInner M (pauliWMat a)‖ ^ 2) =
      (2 : ℝ) ^ Fintype.card ι * ∑ x, ∑ y, ‖M x y‖ ^ 2 := by
  have hC :
      (∑ a : ι → Fin 4, star (hsInner M (pauliWMat a)) * hsInner M (pauliWMat a)) =
      (2 : ℂ) ^ Fintype.card ι * ∑ x, ∑ y, star (M x y) * M x y := by
    have hstar : ∀ a : ι → Fin 4,
        star (hsInner M (pauliWMat a)) = hsInner Mᴴ (pauliWMat a) := fun a => by
      simp only [hsInner, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hw := congrFun (congrFun (pauliW_hermitian a) x) y
      simp only [Matrix.conjTranspose_apply] at hw ⊢
      rw [hw, mul_comm]
    simp_rw [hstar]
    have hcomp := pauliW_completeness_unbiased M
    have htr : Matrix.trace (Mᴴ * M) =
        (((2 : ℂ) ^ Fintype.card ι)⁻¹) *
          ∑ a : ι → Fin 4, hsInner Mᴴ (pauliWMat a) * hsInner M (pauliWMat a) := by
      conv_lhs => arg 1; rhs; rw [← hcomp]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hsInner_eq_trace, mul_comm]
    have htr_entry : Matrix.trace (Mᴴ * M) = ∑ x, ∑ y, star (M x y) * M x y := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [htr_entry] at htr
    have hne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hmul := congrArg (fun z => (2 : ℂ) ^ Fintype.card ι * z) htr
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    exact hmul.symm
  have hre := congrArg Complex.re hC
  have hnorm_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  have hpow_re : (((2 : ℂ) ^ Fintype.card ι * ∑ x, ∑ y, star (M x y) * M x y).re) =
      (2 : ℝ) ^ Fintype.card ι * ∑ x, ∑ y, ‖M x y‖ ^ 2 := by
    have hcast : (2 : ℂ) ^ Fintype.card ι = (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, hnorm_sq]
  rw [Complex.re_sum] at hre
  simp_rw [hnorm_sq] at hre
  rw [hpow_re] at hre
  exact hre

/-- **Exact Unbiasedness & Second-Moment Bound of the Pauli Purity Estimator** (0909.3304v4,
Observation 2, Appendix p. 7):
For `X(a) = d |tr(w(a) ω)|^2` drawn uniformly over the `d² = 4^n` Pauli operators (`d = 2^n`),
`(1/d²) ∑_a X(a) = ‖ω‖_2^2`; if additionally `∀ a, ‖tr(ω w(a))‖ ≤ 1`, then
`(1/d²) ∑_a X(a)^2 ≤ d ‖ω‖_2^2` (so each of the `m` summands `(d/m)|tr(w(A_i)ω)|^2` in `S`
has variance `≤ (d/m²) ‖ω‖_2^2 ≤ d/m²`). -/
public theorem obs2_purity_estimator_mean_and_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    let d : ℝ := (2 : ℝ) ^ Fintype.card ι
    let normSq : ℝ := ∑ x, ∑ y, ‖ω x y‖ ^ 2
    ((1 / d ^ 2) * ∑ a : ι → Fin 4, d * ‖hsInner ω (pauliWMat a)‖ ^ 2 = normSq) ∧
    ((∀ a : ι → Fin 4, ‖hsInner ω (pauliWMat a)‖ ≤ 1) →
      (1 / d ^ 2) * ∑ a : ι → Fin 4, (d * ‖hsInner ω (pauliWMat a)‖ ^ 2) ^ 2 ≤ d * normSq) := by
  intro d normSq
  have hd_pos : 0 < d := by positivity
  have hparseval : (∑ a : ι → Fin 4, ‖hsInner ω (pauliWMat a)‖ ^ 2) = d * normSq :=
    pauliW_parseval_real ω
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum, hparseval]
    field_simp
  · intro hbd
    have hterm : ∀ a : ι → Fin 4,
        (d * ‖hsInner ω (pauliWMat a)‖ ^ 2) ^ 2 ≤ d ^ 2 * ‖hsInner ω (pauliWMat a)‖ ^ 2 := by
      intro a
      have ha0 : 0 ≤ ‖hsInner ω (pauliWMat a)‖ := norm_nonneg _
      have ha1 : ‖hsInner ω (pauliWMat a)‖ ^ 2 ≤ 1 := by nlinarith [hbd a]
      have h4 : ‖hsInner ω (pauliWMat a)‖ ^ 4 ≤ ‖hsInner ω (pauliWMat a)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖hsInner ω (pauliWMat a)‖)]
      calc
        (d * ‖hsInner ω (pauliWMat a)‖ ^ 2) ^ 2 = d ^ 2 * ‖hsInner ω (pauliWMat a)‖ ^ 4 := by ring
        _ ≤ d ^ 2 * ‖hsInner ω (pauliWMat a)‖ ^ 2 := by gcongr
    calc
      (1 / d ^ 2) * ∑ a : ι → Fin 4, (d * ‖hsInner ω (pauliWMat a)‖ ^ 2) ^ 2
        ≤ (1 / d ^ 2) * ∑ a : ι → Fin 4, d ^ 2 * ‖hsInner ω (pauliWMat a)‖ ^ 2 := by
            gcongr with a; exact hterm a
      _ = (1 / d ^ 2) * (d ^ 2 * (d * normSq)) := by rw [← Finset.mul_sum, hparseval]
      _ = d * normSq := by field_simp

/-! ## Section 2: Bernstein Derivation & Theorem 1 Failure / Sample-Complexity Bounds -/

/-- **Scalar Exponential Bracket (Appendix p. 5, used for Eq. (8))**:
for all `y ∈ [-1, 1]`, `1 + y ≤ exp y ≤ 1 + y + y^2`. -/
public theorem exp_bounds_unit_interval {y : ℝ} (hy : |y| ≤ 1) :
    1 + y ≤ Real.exp y ∧ Real.exp y ≤ 1 + y + y ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp y], ?_⟩
  have h := Real.exp_bound hy (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, y ^ m / (m.factorial : ℝ)) = 1 + y := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hsub : Real.exp y - (1 + y) ≤ |y| ^ 2 * ((3 : ℝ) / ((2 : ℝ) * 2)) := by
    have h1 := (abs_sub_le_iff.mp h).1
    simpa [Nat.factorial] using h1
  have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [hsq] at hsub
  nlinarith [sq_nonneg y]

/-- **Optimal `λ` Reduction from Eq. (7)–(8) to Matrix Bernstein Eq. (9) (Appendix p. 5)**:
choosing `λ = t / (2 m σ²)` transforms `2 d exp(-λ t) (exp(λ² σ²))^m` into
`2 d exp(-t² / (4 m σ²))`. -/
public theorem bernstein_optimal_lambda_eq9 {d m : ℝ} {σSq t : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) :
    let lam : ℝ := t / (2 * m * σSq)
    2 * d * Real.exp (-lam * t) * (Real.exp (lam ^ 2 * σSq)) ^ m =
      2 * d * Real.exp (-(t ^ 2) / (4 * m * σSq)) := by
  intro lam
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hσ_ne : σSq ≠ 0 := ne_of_gt hσ
  rw [← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  dsimp only [lam]
  field_simp
  ring

/-- **Case (i) Large-Deviation Exponent Eq. (2) / Eq. (10) (p. 2 & pp. 5–6)**:
with `σ² = 2 d r / m²` and `κ = m / (d r)`, `t² / (4 m σ²) = t² κ / 8`, and at `t = 1/2`
the bound `4 d r exp(-t² κ / 8)` equals `4 d r exp(-κ / 32)`. -/
public theorem case1_deviation_exponent_eq10 {d r m t : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hm : 0 < m) :
    let σSq : ℝ := 2 * d * r / m ^ 2
    let κ : ℝ := m / (d * r)
    4 * d * r * Real.exp (-(t ^ 2) / (4 * m * σSq)) =
      4 * d * r * Real.exp (-(t ^ 2) * κ / 8) ∧
    4 * d * r * Real.exp (-((1 / 2 : ℝ) ^ 2) * κ / 8) =
      4 * d * r * Real.exp (-κ / 32) := by
  intro σSq κ
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hm_ne : m ≠ 0 := ne_of_gt hm
  constructor
  · congr 2; dsimp only [σSq, κ]; field_simp; ring
  · congr 2; ring

/-- **Case (ii) Large-Deviation Exponent Eq. (16) (p. 6)**:
with `σ² = (d / m²) ‖F‖₂²` and `κ = m / (d r)`, `(t ‖F‖₂)² / (4 m σ²) = t² κ r / 4`, and at
`t = 1 / (4 √r)` the bound `2 d exp(-t² κ r / 4)` equals `2 d exp(-κ / 64)`. -/
public theorem case2_deviation_exponent_eq16 {d r m t Fnorm : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hm : 0 < m) (hF : 0 < Fnorm) :
    let σSq : ℝ := d / m ^ 2 * Fnorm ^ 2
    let κ : ℝ := m / (d * r)
    2 * d * Real.exp (-((t * Fnorm) ^ 2) / (4 * m * σSq)) =
      2 * d * Real.exp (-(t ^ 2) * κ * r / 4) ∧
    2 * d * Real.exp (-((1 / (4 * Real.sqrt r)) ^ 2) * κ * r / 4) =
      2 * d * Real.exp (-κ / 64) := by
  intro σSq κ
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hF_ne : Fnorm ≠ 0 := ne_of_gt hF
  have hsr_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  constructor
  · congr 2; dsimp only [σSq, κ]; field_simp
  · congr 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hr)]
    field_simp; ring

/-- **Theorem 1 Total Failure Probability Bound `p_f ≤ e^{-μ}` (p. 3 of 0909.3304v4)**:
with `l ≥ 1` golfing batches, `1 ≤ r ≤ d`, `μ ≥ 1`, `κ₀ = 64 μ (1 + ln(8 d l))`, and `κ = l κ₀`:
`p₁ + p₂ + p₃ = 4dr e^{-κ/32} + l·4dr e^{-κ₀/32} + l·2d e^{-κ₀/64} ≤ (3/8) e^{-μ} ≤ e^{-μ}`. -/
public theorem theorem1_total_failure_prob_le_exp_neg_mu {d r l μ : ℝ}
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrd : r ≤ d) (hl : 1 ≤ l) (hμ : 1 ≤ μ) :
    let κ₀ : ℝ := 64 * μ * (1 + Real.log (8 * d * l))
    let κ : ℝ := l * κ₀
    4 * d * r * Real.exp (-κ / 32) +
      l * (4 * d * r * Real.exp (-κ₀ / 32)) +
      l * (2 * d * Real.exp (-κ₀ / 64)) ≤
      (3 / 8 : ℝ) * Real.exp (-μ) ∧
    (3 / 8 : ℝ) * Real.exp (-μ) ≤ Real.exp (-μ) := by
  intro κ₀ κ
  have hd_pos : 0 < d := by linarith
  have hl_pos : 0 < l := by linarith
  have h8dl_ge1 : (1 : ℝ) ≤ 8 * d * l := by nlinarith
  have hlog_nonneg : 0 ≤ Real.log (8 * d * l) := Real.log_nonneg h8dl_ge1
  have h8dl_pos : 0 < 8 * d * l := by linarith
  -- Key step: exp(-κ₀ / 64) = exp(-μ - μ ln(8dl)) ≤ exp(-μ) / (8dl)
  have hexp64 : Real.exp (-κ₀ / 64) ≤ Real.exp (-μ) / (8 * d * l) := by
    have hsplit : -κ₀ / 64 = -μ + (-(μ * Real.log (8 * d * l))) := by dsimp only [κ₀]; ring
    rw [hsplit, Real.exp_add]
    have hle : -(μ * Real.log (8 * d * l)) ≤ -Real.log (8 * d * l) := by
      nlinarith [hμ, hlog_nonneg]
    calc
      Real.exp (-μ) * Real.exp (-(μ * Real.log (8 * d * l)))
        ≤ Real.exp (-μ) * Real.exp (-Real.log (8 * d * l)) := by gcongr
      _ = Real.exp (-μ) * (Real.exp (Real.log (8 * d * l)))⁻¹ := by
            rw [Real.exp_neg (Real.log (8 * d * l))]
      _ = Real.exp (-μ) / (8 * d * l) := by rw [Real.exp_log h8dl_pos, div_eq_mul_inv]
  have hexp32 : Real.exp (-κ₀ / 32) ≤ Real.exp (-μ) / (8 * d * l) ^ 2 := by
    have hsq : Real.exp (-κ₀ / 32) = (Real.exp (-κ₀ / 64)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hμ_le : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      Real.exp (-κ₀ / 32) = (Real.exp (-κ₀ / 64)) ^ 2 := hsq
      _ ≤ (Real.exp (-μ) / (8 * d * l)) ^ 2 := by
          exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp64 2
      _ = Real.exp (-μ) * Real.exp (-μ) / (8 * d * l) ^ 2 := by rw [div_pow, sq]
      _ ≤ Real.exp (-μ) * 1 / (8 * d * l) ^ 2 := by gcongr
      _ = Real.exp (-μ) / (8 * d * l) ^ 2 := by ring
  have hκ_ge : κ₀ ≤ κ := by
    dsimp only [κ, κ₀]
    have hκ0_nonneg : 0 ≤ 64 * μ * (1 + Real.log (8 * d * l)) := by nlinarith
    nlinarith
  have hexp_k : Real.exp (-κ / 32) ≤ Real.exp (-κ₀ / 32) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp3 : l * (2 * d * Real.exp (-κ₀ / 64)) ≤ (1 / 4 : ℝ) * Real.exp (-μ) := by
    calc
      l * (2 * d * Real.exp (-κ₀ / 64))
        ≤ l * (2 * d * (Real.exp (-μ) / (8 * d * l))) := by gcongr
      _ = (1 / 4 : ℝ) * Real.exp (-μ) := by field_simp; ring
  have hp2 : l * (4 * d * r * Real.exp (-κ₀ / 32)) ≤ (1 / 16 : ℝ) * Real.exp (-μ) := by
    calc
      l * (4 * d * r * Real.exp (-κ₀ / 32))
        ≤ l * (4 * d * r * (Real.exp (-μ) / (8 * d * l) ^ 2)) := by gcongr
      _ = (r / (16 * d * l)) * Real.exp (-μ) := by field_simp; ring
      _ ≤ (1 / 16 : ℝ) * Real.exp (-μ) := by
          have hfrac : r / (16 * d * l) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          exact mul_le_mul_of_nonneg_right hfrac (Real.exp_nonneg _)
  have hp1 : 4 * d * r * Real.exp (-κ / 32) ≤ (1 / 16 : ℝ) * Real.exp (-μ) := by
    calc
      4 * d * r * Real.exp (-κ / 32)
        ≤ l * (4 * d * r * Real.exp (-κ₀ / 32)) := by
            have h1 : 4 * d * r * Real.exp (-κ / 32) ≤ 4 * d * r * Real.exp (-κ₀ / 32) := by gcongr
            have h2 : 0 ≤ 4 * d * r * Real.exp (-κ₀ / 32) := by positivity
            nlinarith
      _ ≤ (1 / 16 : ℝ) * Real.exp (-μ) := hp2
  refine ⟨by linarith, by linarith [Real.exp_pos (-μ)]⟩

/-- **Theorem 1 Explicit `O(r d log² d)` Sample Complexity Bound (p. 2–3 of 0909.3304v4)**:
for `d ≥ 4`, `1 ≤ r ≤ d`, `μ ≥ 1`, choosing `l` golfing batches with `l ≤ 6 * Real.log d`
(which suffices for `2^l ≥ 2 d^2 √r`, since `log₂(2 d^{5/2}) = 1 + (5/2) log₂ d ≤ 6 ln d` for
`d ≥ 4`) and `κ₀ = 64 μ (1 + ln(8 d l))` gives total Pauli measurement count
`m = l * κ₀ * r * d ≤ 3072 * μ * r * d * (Real.log d)^2` (explicit `O(μ r d log² d)` resource
and asymptotic scaling!). -/
public theorem theorem1_sample_complexity_explicit_O_rd_log_sq {d r μ l : ℝ}
    (hd : 4 ≤ d) (_hr1 : 1 ≤ r) (_hrd : r ≤ d) (hμ : 1 ≤ μ)
    (hl1 : 1 ≤ l) (hl_ub : l ≤ 6 * Real.log d) :
    let κ₀ : ℝ := 64 * μ * (1 + Real.log (8 * d * l))
    l * κ₀ * r * d ≤ 3072 * μ * r * d * (Real.log d) ^ 2 := by
  intro κ₀
  have hd_pos : 0 < d := by linarith
  have hlogd_ge1 : (1 : ℝ) ≤ Real.log d := by
    have h4 : Real.exp 1 ≤ d := by
      have he : Real.exp 1 ≤ 3 := by
        have h := (exp_bounds_unit_interval (y := 1) (by norm_num)).2
        linarith
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log d := Real.log_le_log (Real.exp_pos 1) h4
  -- Bound 8 * d * l ≤ 48 * d * ln d ≤ d^7 (since ln d ≤ d and 48 ≤ d^5 for d ≥ 4: 4^5 = 1024)
  have hlog_le_d : Real.log d ≤ d := by
    have h := Real.log_le_sub_one_of_pos hd_pos
    linarith
  have h8dl_le : 8 * d * l ≤ d ^ 7 := by
    have h48 : (48 : ℝ) ≤ d ^ 4 := by
      have : (4 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
      linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
    calc
      8 * d * l ≤ 8 * d * (6 * Real.log d) := by gcongr
      _ = 48 * d * Real.log d := by ring
      _ ≤ 48 * d * d := by gcongr
      _ = 48 * d ^ 2 := by ring
      _ ≤ d ^ 4 * d ^ 2 := by gcongr
      _ = d ^ 6 := by ring
      _ ≤ d ^ 6 * d := by nlinarith [pow_nonneg (le_of_lt hd_pos) 6]
      _ = d ^ 7 := by ring
  have hlog8dl : Real.log (8 * d * l) ≤ 7 * Real.log d := by
    have h1 : Real.log (8 * d * l) ≤ Real.log (d ^ 7) :=
      Real.log_le_log (by positivity) h8dl_le
    rw [Real.log_pow] at h1
    simpa using h1
  have hκ0_le : κ₀ ≤ 512 * μ * Real.log d := by
    dsimp only [κ₀]
    have hinner : 1 + Real.log (8 * d * l) ≤ 8 * Real.log d := by linarith
    nlinarith
  have hl_nonneg : 0 ≤ l := by linarith
  have hκ0_nonneg : 0 ≤ κ₀ := by
    dsimp only [κ₀]
    have : 0 ≤ Real.log (8 * d * l) := Real.log_nonneg (by nlinarith)
    positivity
  calc
    l * κ₀ * r * d ≤ (6 * Real.log d) * (512 * μ * Real.log d) * r * d := by
        have hlk : l * κ₀ ≤ (6 * Real.log d) * (512 * μ * Real.log d) :=
          mul_le_mul hl_ub hκ0_le hκ0_nonneg (by positivity)
        have hrd_nonneg : 0 ≤ r * d := by positivity
        nlinarith
    _ = 3072 * μ * r * d * (Real.log d) ^ 2 := by ring

/-! ## Section 3: Deterministic Case (i) & Case (ii) Uniqueness and Golfing Certificate -/

/-- **Case (i) Uniqueness Step (p. 2 of 0909.3304v4)**:
if `‖Δ_T‖₂ > d² ‖Δ_{T⊥}‖₂`, `A = P_T R P_T` satisfies `‖A Δ_T‖₂ ≥ (1/2) ‖Δ_T‖₂`, and
`‖P_T R Δ_{T⊥}‖₂ ≤ (d² / m) ‖Δ_{T⊥}‖₂` with `m ≥ 2`, then `‖P_T R Δ‖₂ > 0` (hence `R Δ ≠ 0`). -/
public theorem case1_sampling_nonzero {d m normDeltaT normDeltaTperp normAT normRTperp normPTRDelta : ℝ}
    (hd : 0 < d) (hm : 2 ≤ m)
    (hperp_nonneg : 0 ≤ normDeltaTperp)
    (hcase1 : d ^ 2 * normDeltaTperp < normDeltaT)
    (hA : (1 / 2 : ℝ) * normDeltaT ≤ normAT)
    (hRTperp : normRTperp ≤ (d ^ 2 / m) * normDeltaTperp)
    (htri : normAT - normRTperp ≤ normPTRDelta) :
    0 < normPTRDelta := by
  have hm_pos : 0 < m := by linarith
  have hdm : d ^ 2 / m ≤ d ^ 2 / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hm
  have h1 : (d ^ 2 / m) * normDeltaTperp ≤ (d ^ 2 / 2) * normDeltaTperp :=
    mul_le_mul_of_nonneg_right hdm hperp_nonneg
  linarith

/-- **Case (ii) Approximate-Subgradient Uniqueness Step Eq. (11) → Eq. (14) (Appendix p. 6)**:
assuming `‖Δ_T‖₂ ≤ d² ‖Δ_{T⊥}‖₂`, `‖Δ_{T⊥}‖₂ ≤ ‖Δ_{T⊥}‖_tr`, `‖Δ_{T⊥}‖_tr > 0`, the approximate
subgradient bounds Eq. (11) (`‖P_T Y - E‖₂ ≤ 1/(2 d²)`, `‖P_{T⊥} Y‖_op < 1/2`), and the
pinching + Hölder lower bound from Eq. (14), `‖ρ + Δ‖_tr > ‖ρ‖_tr` strictly. -/
public theorem case2_approx_subgradient_strict_increase_eq14
    {d normRho normRhoPlusDelta normDeltaT normDeltaTperp2 normDeltaTperpTr errT normYTperp : ℝ}
    (hd : 0 < d)
    (hT_nonneg : 0 ≤ normDeltaT)
    (hperp_pos : 0 < normDeltaTperpTr)
    (h2_le_tr : normDeltaTperp2 ≤ normDeltaTperpTr)
    (hcase2 : normDeltaT ≤ d ^ 2 * normDeltaTperp2)
    (hEq11_T : errT ≤ 1 / (2 * d ^ 2))
    (hEq11_perp : normYTperp < 1 / 2)
    (hpinch : normRho - errT * normDeltaT + (1 - normYTperp) * normDeltaTperpTr ≤ normRhoPlusDelta) :
    normRho < normRhoPlusDelta := by
  have h1 : errT * normDeltaT ≤ (1 / (2 * d ^ 2)) * (d ^ 2 * normDeltaTperp2) := by
    have h1a : errT * normDeltaT ≤ (1 / (2 * d ^ 2)) * normDeltaT :=
      mul_le_mul_of_nonneg_right hEq11_T hT_nonneg
    have h1b : (1 / (2 * d ^ 2)) * normDeltaT ≤ (1 / (2 * d ^ 2)) * (d ^ 2 * normDeltaTperp2) :=
      mul_le_mul_of_nonneg_left hcase2 (by positivity)
    exact h1a.trans h1b
  have h1_simp : (1 / (2 * d ^ 2)) * (d ^ 2 * normDeltaTperp2) = (1 / 2 : ℝ) * normDeltaTperp2 := by
    have hd_ne : d ≠ 0 := ne_of_gt hd
    field_simp
  have h2 : (1 / 2 : ℝ) * normDeltaTperpTr < (1 - normYTperp) * normDeltaTperpTr := by
    nlinarith
  linarith

/-- **Golfing Scheme Produces an Eq. (3)/(11) Approximate Subgradient (p. 2–3 of 0909.3304v4)**:
combining `geometric_decay`, `golfing_precision`, and `golfing_tail_lt_half`: if `‖X_0‖₂ = √r`,
each golfing step contracts `‖X_{j+1}‖₂ ≤ (1/2) ‖X_j‖₂` and satisfies
`‖P_{T⊥} R_{j+1} X_j‖ ≤ (1/(4√r)) ‖X_j‖₂`, and `2^l ≥ 2 d² √r`, then `Y = Y_l` satisfies BOTH
inequalities of Eq. (3) / Eq. (11): `‖P_T Y - E‖₂ ≤ 1/(2 d²)` and `‖P_{T⊥} Y‖ < 1/2`. -/
public theorem golfing_certificate_satisfies_eq11 {r d l : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hl : 2 * (d : ℝ) ^ 2 * Real.sqrt r ≤ (2 : ℝ) ^ l)
    {x : ℕ → ℝ} (hx0 : x 0 = Real.sqrt r)
    (hstep : ∀ j, x (j + 1) ≤ (1 / 2 : ℝ) * x j)
    {yPerpNorm : ℝ}
    (hyPerp : yPerpNorm ≤ ∑ j ∈ Finset.range l, (1 / (4 * Real.sqrt r)) * x j) :
    x l ≤ 1 / (2 * (d : ℝ) ^ 2) ∧ yPerpNorm < 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hdecay := geometric_decay hstep
  constructor
  · have hxl : x l ≤ (1 / 2 : ℝ) ^ l * Real.sqrt r := by simpa [hx0] using hdecay l
    have hprec : 2 * (d : ℝ) ^ 2 * (Real.sqrt r / (2 : ℝ) ^ l) ≤ 1 := golfing_precision hl
    have hrew : (1 / 2 : ℝ) ^ l * Real.sqrt r = Real.sqrt r / (2 : ℝ) ^ l := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    rw [hrew] at hxl
    have hdiv : Real.sqrt r / (2 : ℝ) ^ l ≤ 1 / (2 * (d : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact hxl.trans hdiv
  · have hsum_le :
        (∑ j ∈ Finset.range l, (1 / (4 * Real.sqrt r)) * x j) ≤
        ∑ j ∈ Finset.range l, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hxj : x j ≤ (1 / 2 : ℝ) ^ j * Real.sqrt r := by simpa [hx0] using hdecay j
      calc
        (1 / (4 * Real.sqrt r)) * x j
          ≤ (1 / (4 * Real.sqrt r)) * ((1 / 2 : ℝ) ^ j * Real.sqrt r) := by gcongr
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by field_simp
    exact lt_of_le_of_lt (hyPerp.trans hsum_le) (golfing_tail_lt_half l)

/-! ## Section 4: Observation 1 — Noise Robustness (Eqs. (6) & (17)–(19), pp. 3 & 6–7) -/

/-- **Observation 1 Upper Bound `‖Q Δ‖₂ ≤ 2 δ` (Appendix p. 6)**:
if `ε ≥ λ (d²/m)^{1/2} ε₁ + ε₂`, `γ = m / d²`, `δ = γ ε`, and the three triangle-inequality
terms obey `‖Q(σ - ω)‖₂ ≤ γ ε`, `‖Q(ω - ρ_t)‖₂ ≤ γ ε₂`, `‖Q(ρ_t - ρ)‖₂ ≤ λ √γ ε₁`, then
`‖Q Δ‖₂ ≤ 2 δ`. -/
public theorem obs1_QDelta_upper_bound {d m lam ε ε₁ ε₂ normQDelta : ℝ}
    (hd : 0 < d) (hm : 0 < m)
    (hε : lam * Real.sqrt (d ^ 2 / m) * ε₁ + ε₂ ≤ ε)
    (hQ : normQDelta ≤ (m / d ^ 2) * ε + (m / d ^ 2) * ε₂ + lam * Real.sqrt (m / d ^ 2) * ε₁) :
    normQDelta ≤ 2 * ((m / d ^ 2) * ε) := by
  have hγ_pos : 0 < m / d ^ 2 := by positivity
  have hsqrt_id : (m / d ^ 2) * Real.sqrt (d ^ 2 / m) = Real.sqrt (m / d ^ 2) := by
    have h1 : Real.sqrt (d ^ 2 / m) = (Real.sqrt (m / d ^ 2))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [h1]
    conv_lhs => lhs; rw [← Real.mul_self_sqrt (le_of_lt hγ_pos)]
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hγ_pos)), mul_one]
  have hmul := mul_le_mul_of_nonneg_left hε (le_of_lt hγ_pos)
  have hlin : lam * Real.sqrt (m / d ^ 2) * ε₁ + (m / d ^ 2) * ε₂ ≤ (m / d ^ 2) * ε := by
    calc
      lam * Real.sqrt (m / d ^ 2) * ε₁ + (m / d ^ 2) * ε₂
        = (m / d ^ 2) * (lam * Real.sqrt (d ^ 2 / m) * ε₁ + ε₂) := by
            rw [mul_add]; congr 1
            rw [← hsqrt_id]; ring
      _ ≤ (m / d ^ 2) * ε := hmul
  linarith

/-- **Observation 1 Eq. (17) (Appendix p. 7)**:
combining `‖Q Δ‖₂ ≤ 2 δ` and `‖Q Δ‖₂ ≥ (1/2) γ ‖Δ_T‖₂ - ‖Δ_{T⊥}‖₂` with `‖Δ_{T⊥}‖₂ ≤ ‖Δ_{T⊥}‖_tr`
gives `‖Δ_T‖₂ ≤ (2 / γ) (2 δ + ‖Δ_{T⊥}‖₂) ≤ (2 / γ) (2 δ + ‖Δ_{T⊥}‖_tr)`. -/
public theorem obs1_deltaT_bound_eq17 {γ δ normQDelta normDeltaT normDeltaTperp2 normDeltaTperpTr : ℝ}
    (hγ : 0 < γ)
    (hupper : normQDelta ≤ 2 * δ)
    (hlower : (1 / 2 : ℝ) * γ * normDeltaT - normDeltaTperp2 ≤ normQDelta)
    (h2_le_tr : normDeltaTperp2 ≤ normDeltaTperpTr) :
    normDeltaT ≤ (2 / γ) * (2 * δ + normDeltaTperp2) ∧
    (2 / γ) * (2 * δ + normDeltaTperp2) ≤ (2 / γ) * (2 * δ + normDeltaTperpTr) := by
  constructor
  · have h1 : γ * normDeltaT ≤ 2 * (2 * δ + normDeltaTperp2) := by linarith
    have h2 : normDeltaT ≤ 2 * (2 * δ + normDeltaTperp2) / γ := (le_div_iff₀' hγ).mpr h1
    simpa [div_mul_eq_mul_div] using h2
  · gcongr

/-- **Observation 1 Crude `‖Y‖₂` Bound & Parameter Thresholds (Appendix p. 7)**:
for `d ≥ 16`, `m ≥ 16`, `0 ≤ r ≤ d / 10`:
`1 / 2 - 1 / m ≥ 7 / 16` and `1 / m + (1 / (2 d²) + √r + (1/2) √d) < √d`. -/
public theorem obs1_crude_Y_norm_bound {d m r : ℝ}
    (hd : 16 ≤ d) (hm : 16 ≤ m) (_hr0 : 0 ≤ r) (hr : r ≤ d / 10) :
    (7 / 16 : ℝ) ≤ 1 / 2 - 1 / m ∧
    1 / m + (1 / (2 * d ^ 2) + Real.sqrt r + (1 / 2 : ℝ) * Real.sqrt d) < Real.sqrt d := by
  have hd_pos : 0 < d := by linarith
  have hsd_ge4 : (4 : ℝ) ≤ Real.sqrt d := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd
  have h1m : 1 / m ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hm
  have h1d2 : 1 / (2 * d ^ 2) ≤ 1 / 512 := by
    have hd2 : (256 : ℝ) ≤ d ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsr : Real.sqrt r ≤ (1 / 3 : ℝ) * Real.sqrt d := by
    have h9 : r ≤ d / 9 := by linarith
    calc
      Real.sqrt r ≤ Real.sqrt (d / 9) := Real.sqrt_le_sqrt h9
      _ = Real.sqrt d / Real.sqrt 9 := Real.sqrt_div (le_of_lt hd_pos) 9
      _ = (1 / 3 : ℝ) * Real.sqrt d := by
          rw [show Real.sqrt 9 = 3 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
  constructor
  · linarith
  · linarith

/-- **Observation 1 Eq. (18) (Appendix p. 7)**:
under `d ≥ 16, m ≥ 16, 0 ≤ r ≤ d / 10, δ > 0`, Eq. (17) + the noisy Eq. (14) lower bound and
optimality `‖ρ + Δ‖_tr ≤ ‖ρ‖_tr` yield `‖Δ_{T⊥}‖_tr < (32 / 7) δ √d`. -/
public theorem obs1_deltaTperp_bound_eq18
    {d m r δ normY2 normDeltaT normDeltaTperpTr normRho normRhoPlusDelta : ℝ}
    (hd : 16 ≤ d) (hm : 16 ≤ m) (hr0 : 0 ≤ r) (hr : r ≤ d / 10) (hδ : 0 < δ)
    (hperp_nonneg : 0 ≤ normDeltaTperpTr)
    (hY2 : normY2 ≤ 1 / (2 * d ^ 2) + Real.sqrt r + (1 / 2 : ℝ) * Real.sqrt d)
    (hEq17 : normDeltaT ≤ (2 / (m / d ^ 2)) * (2 * δ + normDeltaTperpTr))
    (hnoisy14 : -(1 / (2 * d ^ 2)) * normDeltaT + (1 / 2 : ℝ) * normDeltaTperpTr -
        2 * δ * normY2 ≤ normRhoPlusDelta - normRho)
    (hopt : normRhoPlusDelta ≤ normRho) :
    normDeltaTperpTr < (32 / 7 : ℝ) * δ * Real.sqrt d := by
  have hd_pos : 0 < d := by linarith
  have hm_pos : 0 < m := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  obtain ⟨h716, hYlt⟩ := obs1_crude_Y_norm_bound hd hm hr0 hr
  have hsub :
      (1 / 2 - 1 / m) * normDeltaTperpTr - 2 * δ * (1 / m + normY2) ≤
      -(1 / (2 * d ^ 2)) * normDeltaT + (1 / 2 : ℝ) * normDeltaTperpTr - 2 * δ * normY2 := by
    have hcoeff : (1 / (2 * d ^ 2)) * (2 / (m / d ^ 2)) = 1 / m := by field_simp
    have hmul : (1 / (2 * d ^ 2)) * normDeltaT ≤ (1 / m) * (2 * δ + normDeltaTperpTr) := by
      calc
        (1 / (2 * d ^ 2)) * normDeltaT
          ≤ (1 / (2 * d ^ 2)) * ((2 / (m / d ^ 2)) * (2 * δ + normDeltaTperpTr)) := by gcongr
        _ = (1 / m) * (2 * δ + normDeltaTperpTr) := by rw [← mul_assoc, hcoeff]
    linarith
  have hstrict : (7 / 16 : ℝ) * normDeltaTperpTr - 2 * δ * Real.sqrt d < 0 := by
    have h1 : (7 / 16 : ℝ) * normDeltaTperpTr ≤ (1 / 2 - 1 / m) * normDeltaTperpTr :=
      mul_le_mul_of_nonneg_right h716 hperp_nonneg
    have h2 : 1 / m + normY2 < Real.sqrt d := by linarith
    have h3 : 2 * δ * (1 / m + normY2) < 2 * δ * Real.sqrt d := by nlinarith
    linarith
  linarith

/-- **Observation 1 Exact Eq. (19) & Total Noisy Recovery Bound `O(ε √(rd))` (Appendix p. 7)**:
substituting Eqs. (17)–(18) with `γ = m / d²`, `δ = γ ε`, `κ = m / (r d)` into
`‖Δ‖_tr ≤ √(2 r) ‖Δ_T‖₂ + ‖Δ_{T⊥}‖_tr` gives the paper's EXACT constants `(6, 13, 5)`:
`‖Δ‖_tr ≤ 6 ε √r + 13 ε √(r d) + 5 ε (κ r / √d)`, and adding `‖ρ - ρ_t‖_tr ≤ ε √d` gives
`‖σ⋆ - ρ_t‖_tr ≤ 6 ε √r + 14 ε √(r d) + 5 ε (κ r / √d)` (valid for `r ≥ 1`). -/
public theorem obs1_total_error_bound_eq19
    {d m r ε normDeltaT normDeltaTperpTr normDeltaTr normTotalTr : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hEq17 : normDeltaT ≤ (2 / (m / d ^ 2)) * (2 * ((m / d ^ 2) * ε) + normDeltaTperpTr))
    (hEq18 : normDeltaTperpTr ≤ (32 / 7 : ℝ) * ((m / d ^ 2) * ε) * Real.sqrt d)
    (hsplit : normDeltaTr ≤ Real.sqrt (2 * r) * normDeltaT + normDeltaTperpTr)
    (htotal : normTotalTr ≤ normDeltaTr + ε * Real.sqrt d) :
    let κ : ℝ := m / (r * d)
    normDeltaTr ≤ 6 * ε * Real.sqrt r + 13 * ε * Real.sqrt (r * d) +
        5 * ε * (κ * r / Real.sqrt d) ∧
    normTotalTr ≤ 6 * ε * Real.sqrt r + 14 * ε * Real.sqrt (r * d) +
        5 * ε * (κ * r / Real.sqrt d) := by
  intro κ
  have hr_pos : 0 < r := by linarith
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hsd_ne : Real.sqrt d ≠ 0 := ne_of_gt hsd_pos
  have hsq2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2_tight : (64 : ℝ) / 7 * Real.sqrt 2 ≤ 13 := by
    have h1 : Real.sqrt 2 ≤ 91 / 64 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h2r : Real.sqrt (2 * r) = Real.sqrt 2 * Real.sqrt r := Real.sqrt_mul (by norm_num) r
  have hrd : Real.sqrt (r * d) = Real.sqrt r * Real.sqrt d := Real.sqrt_mul (le_of_lt hr_pos) d
  have hT_bound :
      normDeltaT ≤ 4 * ε + (64 / 7 : ℝ) * ε * Real.sqrt d := by
    have hstep : (2 / (m / d ^ 2)) * (2 * ((m / d ^ 2) * ε) + normDeltaTperpTr) ≤
        (2 / (m / d ^ 2)) * (2 * ((m / d ^ 2) * ε) + (32 / 7 : ℝ) * ((m / d ^ 2) * ε) * Real.sqrt d) := by
      gcongr
    have hsimp :
        (2 / (m / d ^ 2)) * (2 * ((m / d ^ 2) * ε) + (32 / 7 : ℝ) * ((m / d ^ 2) * ε) * Real.sqrt d) =
        4 * ε + (64 / 7 : ℝ) * ε * Real.sqrt d := by
      field_simp; ring
    exact hEq17.trans (hstep.trans (le_of_eq hsimp))
  have hperp_bound : normDeltaTperpTr ≤ (32 / 7 : ℝ) * ε * (κ * r / Real.sqrt d) := by
    have hrew : (32 / 7 : ℝ) * ((m / d ^ 2) * ε) * Real.sqrt d =
        (32 / 7 : ℝ) * ε * (κ * r / Real.sqrt d) := by
      dsimp only [κ]
      have hds : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd)
      field_simp
      nlinarith [hds]
    exact hEq18.trans (le_of_eq hrew)
  have hterm1 : Real.sqrt (2 * r) * (4 * ε) ≤ 6 * ε * Real.sqrt r := by
    rw [h2r]
    have : 4 * Real.sqrt 2 ≤ 6 := by linarith
    nlinarith [mul_nonneg hε (le_of_lt hsr_pos)]
  have hterm2 : Real.sqrt (2 * r) * ((64 / 7 : ℝ) * ε * Real.sqrt d) ≤ 13 * ε * Real.sqrt (r * d) := by
    rw [h2r, hrd]
    nlinarith [mul_nonneg hε (mul_nonneg (le_of_lt hsr_pos) (le_of_lt hsd_pos))]
  have hterm3 : (32 / 7 : ℝ) * ε * (κ * r / Real.sqrt d) ≤ 5 * ε * (κ * r / Real.sqrt d) := by
    have hnonneg : 0 ≤ ε * (κ * r / Real.sqrt d) := by dsimp only [κ]; positivity
    nlinarith
  have hΔ : normDeltaTr ≤ 6 * ε * Real.sqrt r + 13 * ε * Real.sqrt (r * d) +
      5 * ε * (κ * r / Real.sqrt d) := by
    have hmul : Real.sqrt (2 * r) * normDeltaT ≤
        Real.sqrt (2 * r) * (4 * ε + (64 / 7 : ℝ) * ε * Real.sqrt d) := by gcongr
    have hdist : Real.sqrt (2 * r) * (4 * ε + (64 / 7 : ℝ) * ε * Real.sqrt d) =
        Real.sqrt (2 * r) * (4 * ε) + Real.sqrt (2 * r) * ((64 / 7 : ℝ) * ε * Real.sqrt d) := by ring
    linarith
  have hsr_ge1 : (1 : ℝ) ≤ Real.sqrt r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr
  have hlast : ε * Real.sqrt d ≤ ε * Real.sqrt (r * d) := by
    rw [hrd]
    nlinarith [mul_nonneg hε (le_of_lt hsd_pos)]
  exact ⟨hΔ, by linarith⟩

/-! ## Section 5: Observation 2 — Certified Tomography (Eqs. (20)–(21), pp. 3 & 7) -/

/-- **Observation 2 Purity Certificate Eq. (20) (Appendix p. 7)**:
for any finite eigenvalue spectrum `p : ι → ℝ` of a density matrix (`p i ≥ 0`, `∑ i, p i = 1`)
with largest eigenvalue `p i₀` (`∀ i, p i ≤ p i₀`), the Frobenius distance to the leading pure
state `|ψ⟩⟨ψ|` satisfies `‖ρ_t - |ψ⟩⟨ψ|‖₂ ≤ √2 (1 - Tr ρ_t²)` unconditionally (strengthening
the paper's `‖ρ_t‖ ≥ 1/2` hypothesis!). -/
public theorem obs2_purity_certifies_pure_approx_eq20 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i₀ : ι)
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hmax : ∀ i, p i ≤ p i₀) :
    Real.sqrt ((1 - p i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, p i ^ 2) ≤
      Real.sqrt 2 * (1 - ∑ i, p i ^ 2) := by
  have htail_sum : ∑ i ∈ Finset.univ.erase i₀, p i = 1 - p i₀ := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
    linarith
  have hp_le1 : p i₀ ≤ 1 := by
    have htail_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, p i :=
      Finset.sum_nonneg fun i _ => hnonneg i
    linarith
  -- ∑_{i ≠ i₀} p_i² ≤ (∑_{i ≠ i₀} p_i)² = (1 - p_{i₀})²
  have htail_sq : ∑ i ∈ Finset.univ.erase i₀, p i ^ 2 ≤ (1 - p i₀) ^ 2 := by
    rw [← htail_sum]
    have hle : ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ p i) → ∑ i ∈ s, p i ^ 2 ≤ (∑ i ∈ s, p i) ^ 2 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha0 : 0 ≤ p a := hs a (Finset.mem_insert_self a s)
        have hs0 : ∀ i ∈ s, 0 ≤ p i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
        have hsum_nonneg : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hs0
        have ih' := ih hs0
        nlinarith [mul_nonneg ha0 hsum_nonneg]
    exact hle (Finset.univ.erase i₀) (fun i _ => hnonneg i)
  -- ∑_i p_i² ≤ p_{i₀} ∑_i p_i = p_{i₀}, hence 1 - p_{i₀} ≤ 1 - ∑_i p_i²
  have hpurity : ∑ i, p i ^ 2 ≤ p i₀ := by
    calc
      ∑ i, p i ^ 2 = ∑ i, p i * p i := by simp [sq]
      _ ≤ ∑ i, p i₀ * p i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hmax i) (hnonneg i)
      _ = p i₀ * ∑ i, p i := (Finset.mul_sum _ _ _).symm
      _ = p i₀ := by rw [hsum, mul_one]
  have hgap : 1 - p i₀ ≤ 1 - ∑ i, p i ^ 2 := by linarith
  have hgap0 : 0 ≤ 1 - p i₀ := by linarith
  calc
    Real.sqrt ((1 - p i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, p i ^ 2)
      ≤ Real.sqrt (2 * (1 - p i₀) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * Real.sqrt ((1 - p i₀) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * (1 - p i₀) := by rw [Real.sqrt_sq hgap0]
    _ ≤ Real.sqrt 2 * (1 - ∑ i, p i ^ 2) := by gcongr

/-- **Observation 2 Purity Perturbation Bound (Appendix p. 7, used in Eq. (21))**:
if `|‖ω‖₂ - ‖ρ_t‖₂| ≤ δ₂` and `0 ≤ ‖ρ_t‖₂ ≤ 1`, then `|‖ω‖₂² - ‖ρ_t‖₂²| ≤ 2 δ₂ + δ₂²`. -/
public theorem obs2_purity_perturbation_bound {normω normρ δ₂ : ℝ}
    (hρ0 : 0 ≤ normρ) (hρ1 : normρ ≤ 1) (hδ0 : 0 ≤ δ₂) (hdiff : |normω - normρ| ≤ δ₂) :
    |normω ^ 2 - normρ ^ 2| ≤ 2 * δ₂ + δ₂ ^ 2 := by
  have hsum_le : |normω + normρ| ≤ 2 * normρ + δ₂ := by
    have h1 : normω + normρ = (normω - normρ) + 2 * normρ := by ring
    rw [h1]
    calc
      |(normω - normρ) + 2 * normρ| ≤ |normω - normρ| + |2 * normρ| := abs_add_le _ _
      _ = |normω - normρ| + 2 * normρ := by rw [abs_of_nonneg (show 0 ≤ 2 * normρ by linarith)]
      _ ≤ δ₂ + 2 * normρ := by linarith
      _ = 2 * normρ + δ₂ := by ring
  calc
    |normω ^ 2 - normρ ^ 2| = |(normω - normρ) * (normω + normρ)| := by congr 1; ring
    _ = |normω - normρ| * |normω + normρ| := abs_mul _ _
    _ ≤ δ₂ * (2 * normρ + δ₂) := mul_le_mul hdiff hsum_le (abs_nonneg _) hδ0
    _ ≤ δ₂ * (2 * 1 + δ₂) := by gcongr
    _ = 2 * δ₂ + δ₂ ^ 2 := by ring

/-- **Erratum / Exact Factor-of-2 Analysis of Eq. (21) (Appendix p. 7 of 0909.3304v4)**:
the Chernoff bound `Pr[|S - ‖ω‖₂²| > t] ≤ 2 e^{-t² m / (4 d)}` at the paper's stated choice
`m = 4 μ d / t²` evaluates to `2 e^{-μ}`, which is strictly greater than `e^{-μ}` for every
`μ ∈ ℝ`; increasing the sample count slightly to `m > 4 (μ + ln 2) d / t²` (still `O(μ d / t²)`)
strictly enforces `2 e^{-t² m / (4 d)} < e^{-μ}`. -/
public theorem obs2_eq21_chernoff_factor_correction {d t μ : ℝ}
    (hd : 0 < d) (ht : 0 < t) :
    let m_paper : ℝ := 4 * μ * d / t ^ 2
    (2 * Real.exp (-(t ^ 2) * m_paper / (4 * d)) = 2 * Real.exp (-μ) ∧
      Real.exp (-μ) < 2 * Real.exp (-(t ^ 2) * m_paper / (4 * d))) ∧
    (∀ m : ℝ, 4 * (μ + Real.log 2) * d / t ^ 2 < m →
      2 * Real.exp (-(t ^ 2) * m / (4 * d)) < Real.exp (-μ)) := by
  intro m_paper
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have heq : 2 * Real.exp (-(t ^ 2) * m_paper / (4 * d)) = 2 * Real.exp (-μ) := by
    congr 2; dsimp only [m_paper]; field_simp
  refine ⟨⟨heq, by rw [heq]; linarith [Real.exp_pos (-μ)]⟩, ?_⟩
  intro m hm
  have hmul : 4 * (μ + Real.log 2) * d < t ^ 2 * m := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < t ^ 2)).mp hm
    linarith
  have hexp_lt : -(t ^ 2) * m / (4 * d) < -(μ + Real.log 2) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * d)]
    linarith
  calc
    2 * Real.exp (-(t ^ 2) * m / (4 * d))
      < 2 * Real.exp (-(μ + Real.log 2)) := by gcongr
    _ = 2 * (Real.exp (-μ) * Real.exp (-Real.log 2)) := by
        rw [neg_add, Real.exp_add]
    _ = 2 * (Real.exp (-μ) * (Real.exp (Real.log 2))⁻¹) := by rw [Real.exp_neg (Real.log 2)]
    _ = Real.exp (-μ) := by rw [Real.exp_log (by norm_num)]; ring

/-! ## Section 6: Observation 3 (`k`-Design Incoherence) & Hybrid Method Sparsity (pp. 7–8) -/

/-- **Symmetric-Subspace Dimension Lower Bound (Appendix p. 8)**:
`dim S = C(d + k - 1, k) ≥ d^k / k!` for all `d ≥ 1` and `k ≥ 0`. -/
public theorem obs3_sym_subspace_dim_lower_bound {d k : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ k / (k.factorial : ℝ) ≤ (((d + k - 1).choose k : ℕ) : ℝ) := by
  have hnat : d ^ k ≤ (d + k - 1).descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : d + (k + 1) - 1 = (d + k - 1) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ, pow_succ]
      have hge : d ≤ (d + k - 1) + 1 := by omega
      calc
        d ^ k * d ≤ (d + k - 1).descFactorial k * ((d + k - 1) + 1) :=
          Nat.mul_le_mul ih hge
        _ = ((d + k - 1) + 1) * (d + k - 1).descFactorial k := Nat.mul_comm _ _
  have hmul : d ^ k ≤ (d + k - 1).choose k * k.factorial := by
    simpa [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] using hnat
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac_pos]
  exact_mod_cast hmul

/-- **Observation 3 `k`-th Moment Bound (Appendix p. 8)**:
for `k ≥ 2`, `r ≥ 1`, `d ≥ 1`, and `ε = 1 / d^k`:
`r^k / dim(S) + ε √(r^k) ≤ r^k k! / d^k + √(r^k) / d^k ≤ (r k / d)^k`. -/
public theorem obs3_kth_moment_bound {d r k : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    let dimS : ℝ := (((d + k - 1).choose k : ℕ) : ℝ)
    let ε : ℝ := 1 / (d : ℝ) ^ k
    (r : ℝ) ^ k / dimS + ε * Real.sqrt ((r : ℝ) ^ k) ≤ ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k := by
  intro dimS ε
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdim_ge : (d : ℝ) ^ k / (k.factorial : ℝ) ≤ dimS := obs3_sym_subspace_dim_lower_bound hd
  have hdim_pos : 0 < dimS := lt_of_lt_of_le (by positivity) hdim_ge
  -- 1. r^k / dimS ≤ r^k * k! / d^k
  have hterm1 : (r : ℝ) ^ k / dimS ≤ (r : ℝ) ^ k * (k.factorial : ℝ) / (d : ℝ) ^ k := by
    rw [div_le_div_iff₀ hdim_pos (by positivity)]
    have h := mul_le_mul_of_nonneg_left hdim_ge (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ k * (k.factorial : ℝ))
    have hsimp : (r : ℝ) ^ k * (k.factorial : ℝ) * ((d : ℝ) ^ k / (k.factorial : ℝ)) =
        (r : ℝ) ^ k * (d : ℝ) ^ k := by field_simp
    linarith
  -- 2. √(r^k) ≤ r^k (since r ≥ 1 ⇒ r^k ≥ 1)
  have hsrk : Real.sqrt ((r : ℝ) ^ k) ≤ (r : ℝ) ^ k := by
    have hrk1 : (1 : ℝ) ≤ (r : ℝ) ^ k := one_le_pow₀ hr_ge1
    calc
      Real.sqrt ((r : ℝ) ^ k) ≤ Real.sqrt (((r : ℝ) ^ k) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = (r : ℝ) ^ k := Real.sqrt_sq (by positivity)
  -- 3. k! + 1 ≤ k^k for all k ≥ 2 (since k! ≤ k^(k-1) and 2 ≤ k)
  have hfac_le_nat : k.factorial + 1 ≤ k ^ k := by
    have hfac_km1 : ∀ n : ℕ, 1 ≤ n → n.factorial ≤ n ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          have hih := ih (by omega)
          have hmono : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
          calc
            (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
            _ ≤ (m + 2) * (m + 1) ^ m := Nat.mul_le_mul_left (m + 2) hih
            _ ≤ (m + 2) * (m + 2) ^ m := Nat.mul_le_mul_left (m + 2) hmono
            _ = (m + 2) ^ (m + 1) := by rw [pow_succ']
    have h1 := hfac_km1 k (by omega)
    have hpos : 1 ≤ k ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    calc
      k.factorial + 1 ≤ k ^ (k - 1) + k ^ (k - 1) := Nat.add_le_add h1 hpos
      _ = 2 * k ^ (k - 1) := by ring
      _ ≤ k * k ^ (k - 1) := Nat.mul_le_mul_right _ hk
      _ = k ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hfac_le : (k.factorial : ℝ) + 1 ≤ (k : ℝ) ^ k := by exact_mod_cast hfac_le_nat
  calc
    (r : ℝ) ^ k / dimS + ε * Real.sqrt ((r : ℝ) ^ k)
      ≤ (r : ℝ) ^ k * (k.factorial : ℝ) / (d : ℝ) ^ k + (1 / (d : ℝ) ^ k) * (r : ℝ) ^ k := by
          gcongr
    _ = (r : ℝ) ^ k * ((k.factorial : ℝ) + 1) / (d : ℝ) ^ k := by ring
    _ ≤ (r : ℝ) ^ k * (k : ℝ) ^ k / (d : ℝ) ^ k := by gcongr
    _ = ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k := by rw [div_pow, mul_pow]

/-- **Observation 3 Markov & Union Bound (Appendix p. 8)**:
setting `t = (r k / d) * d^{2/k}` with `E[Z^k] ≤ (r k / d)^k` gives `E[Z^k] / t^k ≤ 1 / d²`,
and the union bound over all `d` standard basis vectors `|b_1⟩, …, |b_d⟩` gives failure
probability at most `d · (1 / d²) = 1 / d` (success probability `≥ 1 - 1/d`). -/
public theorem obs3_markov_and_union_bound {d r k : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {EZk : ℝ} (hEZk : EZk ≤ ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k) :
    let t : ℝ := ((r : ℝ) * (k : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((2 : ℝ) / (k : ℝ))
    EZk / t ^ k ≤ 1 / (d : ℝ) ^ 2 ∧
    (d : ℝ) * (EZk / t ^ k) ≤ 1 / (d : ℝ) := by
  intro t
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pow : t ^ k = ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k * (d : ℝ) ^ 2 := by
    dsimp only [t]
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((2 : ℝ) / (k : ℝ))) k,
      ← Real.rpow_mul (le_of_lt hd_pos)]
    have hmul : (2 : ℝ) / (k : ℝ) * (k : ℝ) = 2 := div_mul_cancel₀ 2 (ne_of_gt hk_pos)
    rw [hmul, Real.rpow_two]
  have h1 : EZk / t ^ k ≤ 1 / (d : ℝ) ^ 2 := by
    rw [ht_pow]
    have hrk_pos : 0 < ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k := by positivity
    calc
      EZk / (((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k * (d : ℝ) ^ 2)
        ≤ ((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k /
            (((r : ℝ) * (k : ℝ) / (d : ℝ)) ^ k * (d : ℝ) ^ 2) := by gcongr
      _ = 1 / (d : ℝ) ^ 2 := by field_simp
  refine ⟨h1, ?_⟩
  calc
    (d : ℝ) * (EZk / t ^ k) ≤ (d : ℝ) * (1 / (d : ℝ) ^ 2) := by gcongr
    _ = 1 / (d : ℝ) := by field_simp

/-- **Hybrid Method Sparsity: Exact Single-Entry-Per-Row Structure of Pauli Operators (p. 3 & p. 7)**:
for every `n`-qubit Pauli label `a : ι → Fin 4`, define the bit-flip mask
`pauliMask a i = (a i = 1 ∨ a i = 2)` (`σ_x` or `σ_y`). Then `w(a)_{x, y} = 0` whenever
`y ≠ fun i => if a i = 1 ∨ a i = 2 then 1 - x i else x i`; hence each `n`-qubit Pauli matrix
has at most (in fact exactly) `d = 2^n` nonzero entries, and any combination over `|S|` `σ_x`-masks
(all `2^n` `σ_z`-patterns) has at most `|S| * d` nonzero entries. -/
public theorem pauliW_sparse_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → Fin 4) (x y : ι → Fin 2)
    (hy : y ≠ fun i => if a i = 1 ∨ a i = 2 then 1 - x i else x i) :
    pauliW pauli1 a x y = 0 := by
  have hex : ∃ i, y i ≠ (if a i = 1 ∨ a i = 2 then 1 - x i else x i) := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  obtain ⟨i, hi⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases fin4_cases (a i) with h | h | h | h <;> rw [h] at hi ⊢ <;>
    rcases fin2_cases (x i) with hx | hx <;> rw [hx] at hi ⊢ <;>
    rcases fin2_cases (y i) with hy' | hy' <;> rw [hy'] at hi ⊢ <;>
    simp_all [pauli1]

end

end QatlibQuantumMeasurement.Papers.CSQST10
