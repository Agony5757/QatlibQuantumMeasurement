module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error probability analysis in quantum tomography (arXiv:1009.2164v2)

Algebraic and information-theoretic core of T. Sugiyama, P. S. Turner, and M. Murao,
*Error probability analysis in quantum tomography: a tool for evaluating experiments*,
arXiv:1009.2164v2 (3 Dec 2010):

* Loss function hierarchy (loss function, semi-distance, distance, pseudo-distance, Sec. III);
* Finite-sample risk function `D̄^(N)` (Eq. (5)), error probability `P_ε^(N)` (Eqs. (7)–(8)),
  threshold monotonicity, and Markov's risk-to-error-probability inequality;
* Kullback–Leibler divergence `K(q ‖ p)` nonnegativity and zero characterization (pseudo-distance
  property, p. 4);
* Equivalence between statistical identifiability and informational completeness of a linear
  quantum tomographic tester (Lemma 6, Sec. IV.A);
* Parameter-space dimensions for state, process, POVM, and instrument tomography (Sec. IV.A);
* Error-probability rate `1 / σ₁(G_s)` vs. Cramér–Rao risk rate `tr(G_s) = ∑ σ_α(G_s)`
  (Theorem 1, Eqs. (15)–(23)), Euclidean & KL special cases, eigenvalue bounds, and an explicit
  witness showing two testers with identical risk rate can have distinct error-probability rates.
-/

namespace QatlibQuantumMeasurement.Papers.ErrorProb10

/-! ## Loss function hierarchy (Sec. III) -/

/-- A loss function `D : Γ × Γ → ℝ` satisfies (i) `D(a, b) ≥ 0` and (ii) `D(a, a) = 0`
(Sec. III, p. 3). -/
public def IsLossFunction {Γ : Type*} (D : Γ → Γ → ℝ) : Prop :=
  (∀ a b, 0 ≤ D a b) ∧ (∀ a, D a a = 0)

/-- A semi-distance is a loss function satisfying (iii) symmetry and (iv) the triangle inequality
(Sec. III, p. 3). -/
public def IsSemiDistance {Γ : Type*} (D : Γ → Γ → ℝ) : Prop :=
  IsLossFunction D ∧ (∀ a b, D a b = D b a) ∧ (∀ a b c, D a b ≤ D a c + D c b)

/-- A pseudo-distance is a loss function satisfying (v) `D(a, b) = 0 → a = b` (Sec. III, p. 3). -/
public def IsPseudoDistance {Γ : Type*} (D : Γ → Γ → ℝ) : Prop :=
  IsLossFunction D ∧ (∀ a b, D a b = 0 → a = b)

/-- A distance is a semi-distance satisfying (v) separation (Sec. III, p. 3). -/
public def IsDistance {Γ : Type*} (D : Γ → Γ → ℝ) : Prop :=
  IsSemiDistance D ∧ (∀ a b, D a b = 0 → a = b)

/-- Every distance is in particular a pseudo-distance (Sec. III, p. 3). -/
public theorem isPseudoDistance_of_isDistance {Γ : Type*} {D : Γ → Γ → ℝ}
    (h : IsDistance D) : IsPseudoDistance D :=
  ⟨h.1.1, h.2⟩

/-- Pulling back a semi-distance `D` along any map `g : Θ → Γ` produces a semi-distance
`(θ, θ') ↦ D (g θ) (g θ')` (Sec. III, example `|g(θ) - g(θ')|`). -/
public theorem pullback_isSemiDistance {Θ Γ : Type*} {D : Γ → Γ → ℝ}
    (hD : IsSemiDistance D) (g : Θ → Γ) :
    IsSemiDistance (fun a b => D (g a) (g b)) :=
  ⟨⟨fun a b => hD.1.1 (g a) (g b), fun a => hD.1.2 (g a)⟩,
    fun a b => hD.2.1 (g a) (g b),
    fun a b c => hD.2.2 (g a) (g b) (g c)⟩

/-- Pulling back a pseudo-distance along an injective map `g` remains a pseudo-distance
(Sec. III, p. 3–4). -/
public theorem pullback_isPseudoDistance_of_injective {Θ Γ : Type*} {D : Γ → Γ → ℝ}
    (hD : IsPseudoDistance D) {g : Θ → Γ} (hg : Function.Injective g) :
    IsPseudoDistance (fun a b => D (g a) (g b)) :=
  ⟨⟨fun a b => hD.1.1 (g a) (g b), fun a => hD.1.2 (g a)⟩,
    fun _ _ h0 => hg (hD.2 _ _ h0)⟩

/-- The absolute value `|a - b|` is a distance on `ℝ` (Sec. III, p. 3). -/
public theorem abs_sub_isDistance : IsDistance (fun a b : ℝ => |a - b|) := by
  refine ⟨⟨⟨fun a b => abs_nonneg _, fun a => by simp⟩,
    fun a b => abs_sub_comm a b,
    fun a b c => ?_⟩, fun a b h => sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  have h1 := abs_add_le (a - c) (c - b)
  have h2 : a - c + (c - b) = a - b := by ring
  rwa [h2] at h1

/-! ## Risk function and error probability on a finite sample space (Eqs. (5), (7), (8)) -/

/-- A discrete probability distribution on a finite sample space `Ω`. -/
public def IsProbDist {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)

/-- The finite-sample risk function `D̄^(N) = ∑_{x} p(x) D(φ(x), g)` (Eq. (5)). -/
public def riskFunction {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (loss : Ω → ℝ) : ℝ :=
  ∑ x, p x * loss x

/-- The error probability `P_ε^(N) = ∑_{x : loss x > ε} p(x)` with threshold `ε`
(Eqs. (7)–(8)). -/
public noncomputable def errorProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (loss : Ω → ℝ) (eps : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => eps < loss x), p x

/-- Nonnegativity of the risk function for any nonnegative loss function (Eq. (5)). -/
public theorem riskFunction_nonneg {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hloss : ∀ x, 0 ≤ loss x) :
    0 ≤ riskFunction p loss :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hloss x)

/-- Nonnegativity of the error probability `P_ε^(N) ≥ 0` (Eqs. (7)–(8)). -/
public theorem errorProb_nonneg {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (eps : ℝ) :
    0 ≤ errorProb p loss eps := by
  classical
  unfold errorProb
  exact Finset.sum_nonneg fun x _ => hp x

/-- The error probability is bounded above by one for any probability distribution
(Eqs. (7)–(8)). -/
public theorem errorProb_le_one {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : IsProbDist p) (eps : ℝ) :
    errorProb p loss eps ≤ 1 := by
  classical
  unfold errorProb
  calc ∑ x ∈ Finset.univ.filter (fun x => eps < loss x), p x
      ≤ ∑ x ∈ Finset.univ, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hp.1 x
    _ = 1 := hp.2

/-- Monotonicity of error probability in the threshold: larger thresholds `ε₁ ≤ ε₂` yield
smaller error probability `P_{ε₂} ≤ P_{ε₁}` (Eqs. (7)–(8)). -/
public theorem errorProb_antitone_threshold {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) {eps1 eps2 : ℝ} (hle : eps1 ≤ eps2) :
    errorProb p loss eps2 ≤ errorProb p loss eps1 := by
  classical
  unfold errorProb
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hp x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  linarith

/-- Markov's inequality linking risk and error probability: for any threshold `ε > 0` and
nonnegative loss, `ε · P_ε^(N) ≤ D̄^(N)` (Eqs. (5) and (7)–(8)). -/
public theorem mul_errorProb_le_riskFunction {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hloss : ∀ x, 0 ≤ loss x) {eps : ℝ} (_heps : 0 < eps) :
    eps * errorProb p loss eps ≤ riskFunction p loss := by
  classical
  unfold errorProb riskFunction
  rw [Finset.mul_sum]
  calc ∑ x ∈ Finset.univ.filter (fun x => eps < loss x), eps * p x
      ≤ ∑ x ∈ Finset.univ.filter (fun x => eps < loss x), p x * loss x := by
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1 : p x * eps ≤ p x * loss x := mul_le_mul_of_nonneg_left (le_of_lt hx) (hp x)
        linarith
    _ ≤ ∑ x ∈ Finset.univ, p x * loss x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => mul_nonneg (hp x) (hloss x)

/-- Risk-to-error-probability upper bound: `P_ε^(N) ≤ D̄^(N) / ε` for `ε > 0`
(consequence of Eqs. (5) and (7)–(8)). -/
public theorem errorProb_le_riskFunction_div {Ω : Type*} [Fintype Ω] {p loss : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hloss : ∀ x, 0 ≤ loss x) {eps : ℝ} (heps : 0 < eps) :
    errorProb p loss eps ≤ riskFunction p loss / eps := by
  rw [le_div_iff₀ heps]
  have h := mul_errorProb_le_riskFunction hp hloss heps
  linarith

/-! ## Kullback–Leibler divergence as a pseudo-distance (p. 4, Eq. (10)) -/

/-- Kullback–Leibler divergence `K(q ‖ p) = ∑_{x} q(x) log(q(x) / p(x))` entering the
Sanov error exponent `R_ε(θ)` of Eq. (10) (p. 4). -/
public noncomputable def klDiv {Ω : Type*} [Fintype Ω] (q p : Ω → ℝ) : ℝ :=
  ∑ x, q x * Real.log (q x / p x)

/-- `K(p ‖ p) = 0` for any strictly positive distribution `p` (loss condition (ii), p. 4). -/
public theorem klDiv_self {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 < p x) :
    klDiv p p = 0 := by
  unfold klDiv
  apply Finset.sum_eq_zero
  intro x _
  rw [div_self (ne_of_gt (hp x)), Real.log_one, mul_zero]

/-- Gibbs' inequality: `K(q ‖ p) ≥ 0` for probability distributions with `p > 0`
(loss condition (i), p. 4). -/
public theorem klDiv_nonneg {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    0 ≤ klDiv q p := by
  unfold klDiv
  have hterm : ∀ x, q x - p x ≤ q x * Real.log (q x / p x) := by
    intro x
    rcases eq_or_lt_of_le (hq.1 x) with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, zero_sub]
      linarith [hp_pos x]
    · have hratio : 0 < p x / q x := div_pos (hp_pos x) hpos
      have hlog : Real.log (p x / q x) ≤ p x / q x - 1 := Real.log_le_sub_one_of_pos hratio
      have hflip : Real.log (q x / p x) = -Real.log (p x / q x) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (hp_pos x)),
            Real.log_div (ne_of_gt (hp_pos x)) (ne_of_gt hpos)]
        ring
      have hmul : q x * Real.log (p x / q x) ≤ q x * (p x / q x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : q x * (p x / q x - 1) = p x - q x := by
        have hqne : q x ≠ 0 := ne_of_gt hpos
        field_simp
      rw [hsimp] at hmul
      rw [hflip]
      linarith
  have hsum : ∑ x, (q x - p x) ≤ ∑ x, q x * Real.log (q x / p x) :=
    Finset.sum_le_sum fun x _ => hterm x
  have hzero : ∑ x, (q x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
  linarith

/-- Strict separation of KL divergence (`K(q ‖ p) = 0 → q = p`): the Kullback–Leibler
divergence is a pseudo-distance on strictly positive distributions (Sec. III, p. 3–4). -/
public theorem klDiv_eq_zero_imp {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x)
    (hkl : klDiv q p = 0) : q = p := by
  have hterm : ∀ x, 0 ≤ q x * Real.log (q x / p x) - (q x - p x) := by
    intro x
    rcases eq_or_lt_of_le (hq.1 x) with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, zero_sub]
      linarith [hp_pos x]
    · have hratio : 0 < p x / q x := div_pos (hp_pos x) hpos
      have hlog : Real.log (p x / q x) ≤ p x / q x - 1 := Real.log_le_sub_one_of_pos hratio
      have hflip : Real.log (q x / p x) = -Real.log (p x / q x) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (hp_pos x)),
            Real.log_div (ne_of_gt (hp_pos x)) (ne_of_gt hpos)]
        ring
      have hmul : q x * Real.log (p x / q x) ≤ q x * (p x / q x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : q x * (p x / q x - 1) = p x - q x := by
        have hqne : q x ≠ 0 := ne_of_gt hpos
        field_simp
      rw [hsimp] at hmul
      rw [hflip]
      linarith
  have hsum0 : ∑ x, (q x * Real.log (q x / p x) - (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    change klDiv q p - (∑ x, q x - ∑ x, p x) = 0
    rw [hkl, hq.2, hp.2]
    ring
  have heach : ∀ x, q x * Real.log (q x / p x) - (q x - p x) = 0 := by
    intro x
    by_contra hne
    have hpos : 0 < q x * Real.log (q x / p x) - (q x - p x) :=
      lt_of_le_of_ne (hterm x) (Ne.symm hne)
    have hsumpos : 0 < ∑ y, (q y * Real.log (q y / p y) - (q y - p y)) :=
      Finset.sum_pos' (fun y _ => hterm y) ⟨x, Finset.mem_univ x, hpos⟩
    linarith
  funext x
  have hx := heach x
  rcases eq_or_lt_of_le (hq.1 x) with h0 | hpos
  · rw [← h0] at hx
    simp only [zero_mul, zero_sub] at hx
    linarith [hp_pos x]
  · by_contra hne
    have hratio_ne : p x / q x ≠ 1 := by
      intro h1
      have hqne : q x ≠ 0 := ne_of_gt hpos
      have : p x = q x := by
        have := (div_eq_one_iff_eq hqne).mp h1
        exact this
      exact hne this.symm
    have hstrict : Real.log (p x / q x) < p x / q x - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos (hp_pos x) hpos) hratio_ne
    have hflip : Real.log (q x / p x) = -Real.log (p x / q x) := by
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (hp_pos x)),
          Real.log_div (ne_of_gt (hp_pos x)) (ne_of_gt hpos)]
      ring
    have hmul : q x * Real.log (p x / q x) < q x * (p x / q x - 1) :=
      mul_lt_mul_of_pos_left hstrict hpos
    have hsimp : q x * (p x / q x - 1) = p x - q x := by
      have hqne : q x ≠ 0 := ne_of_gt hpos
      field_simp
    rw [hsimp] at hmul
    rw [hflip] at hx
    linarith

/-! ## Identifiability and informational completeness (Lemma 6, Sec. IV.A) -/

/-- A linear tomographic tester on parameter space `Fin k → ℝ` with outcomes `Ω`:
`p_x(s) = c_x + ∑_α A_{x,α} s_α` (Sec. II & Lemma 6). -/
public structure LinearTester (Ω : Type*) (k : ℕ) where
  offset : Ω → ℝ
  coeff : Ω → Fin k → ℝ

/-- Outcome probability predicted by a linear tester at parameter vector `s`. -/
public def LinearTester.prob {Ω : Type*} {k : ℕ} (T : LinearTester Ω k)
    (s : Fin k → ℝ) (x : Ω) : ℝ :=
  T.offset x + ∑ a : Fin k, T.coeff x a * s a

/-- Statistical identifiability on parameter vectors: distinct parameters yield distinct
outcome distributions (Sec. III, p. 3). -/
public def IsIdentifiable {Ω : Type*} {k : ℕ} (T : LinearTester Ω k) : Prop :=
  ∀ s s' : Fin k → ℝ, s ≠ s' → ∃ x : Ω, T.prob s x ≠ T.prob s' x

/-- Informational completeness of the linear tester: the only parameter displacement
orthogonal to every measurement vector `A_x` is zero (Lemma 6, Sec. IV.A). -/
public def IsInfoComplete {Ω : Type*} {k : ℕ} (T : LinearTester Ω k) : Prop :=
  ∀ v : Fin k → ℝ, (∀ x : Ω, ∑ a : Fin k, T.coeff x a * v a = 0) → v = 0

/-- Lemma 6 (Sec. IV.A): in linear quantum tomography, statistical identifiability is
equivalent to informational completeness of the tester. -/
public theorem identifiable_iff_infoComplete {Ω : Type*} {k : ℕ} (T : LinearTester Ω k) :
    IsIdentifiable T ↔ IsInfoComplete T := by
  constructor
  · intro hid v hv
    by_contra hne
    obtain ⟨x, hx⟩ := hid v 0 hne
    apply hx
    unfold LinearTester.prob
    simp [hv x]
  · intro hic s s' hne
    by_contra hall
    have hEq : ∀ x, T.prob s x = T.prob s' x := by
      intro x
      by_contra hneq
      exact hall ⟨x, hneq⟩
    have hv : ∀ x, ∑ a : Fin k, T.coeff x a * (s a - s' a) = 0 := by
      intro x
      have hx := hEq x
      unfold LinearTester.prob at hx
      have hdiff : ∑ a : Fin k, T.coeff x a * (s a - s' a) =
          (∑ a : Fin k, T.coeff x a * s a) - (∑ a : Fin k, T.coeff x a * s' a) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    have hzero := hic (fun a => s a - s' a) hv
    apply hne
    funext a
    have ha : s a - s' a = 0 := congr_fun hzero a
    linarith

/-! ## Parameter-space dimensions across tomography types (Sec. IV.A, p. 5) -/

/-- Parameter dimension of quantum state tomography on `ℂ^d`: `k = d² - 1` (Sec. IV.A, p. 5). -/
public def stateParamDim (d : ℕ) : ℕ := d ^ 2 - 1

/-- Parameter dimension of quantum process tomography on `ℂ^d`: `k = d⁴ - d²` (Sec. IV.A, p. 5). -/
public def processParamDim (d : ℕ) : ℕ := d ^ 4 - d ^ 2

/-- Parameter dimension of `M`-outcome POVM tomography on `ℂ^d`: `k = (M - 1) d²` (Sec. IV.A, p. 5). -/
public def povmParamDim (d M : ℕ) : ℕ := (M - 1) * d ^ 2

/-- Parameter dimension of `M`-outcome instrument tomography on `ℂ^d`: `k = M d⁴ - d²`
(Sec. IV.A, p. 5). -/
public def instrumentParamDim (d M : ℕ) : ℕ := M * d ^ 4 - d ^ 2

/-- Process tomography dimension factors as `d² · (d² - 1)` (Sec. IV.A, p. 5). -/
public theorem processParamDim_eq (d : ℕ) (hd : 1 ≤ d) :
    processParamDim d = d ^ 2 * stateParamDim d := by
  unfold processParamDim stateParamDim
  have h1 : 1 ≤ d ^ 2 := by nlinarith
  have hmul : d ^ 2 * (d ^ 2 - 1) + d ^ 2 = d ^ 4 := by
    zify [h1]
    ring
  omega

/-- For a single-outcome instrument (`M = 1`), instrument tomography reduces to process
tomography: `instrumentParamDim d 1 = processParamDim d` (Sec. IV.A, p. 5). -/
public theorem instrumentParamDim_one (d : ℕ) :
    instrumentParamDim d 1 = processParamDim d := by
  unfold instrumentParamDim processParamDim
  simp

/-! ## Error-probability rate vs. risk-function rate (Theorem 1, Eqs. (15)–(23)) -/

/-- Asymptotic error-probability exponential rate `1 / σ₁(G_s)` from Theorem 1 (Eqs. (15)–(17)),
where `sigmaMax` is the maximal eigenvalue `σ₁(G_s)` of `G_s = √H_s F_s⁻¹ √H_s`. -/
public noncomputable def errorProbRate (sigmaMax : ℝ) : ℝ := 1 / sigmaMax

/-- Asymptotic Cramér–Rao risk-function rate `tr(G_s) = ∑_{α=1}^k σ_α(G_s)` (Eqs. (21)–(23)). -/
public def riskRate {k : ℕ} (eigs : Fin k → ℝ) : ℝ := ∑ a, eigs a

/-- Euclidean loss specialization (Eqs. (18)–(19)): when `H_s = 2 I` and `σ₁(F_s⁻¹) = 1 / σ_k(F_s)`,
`σ₁(G_s) = 2 / σ_k(F_s)` so the error-probability rate equals `σ_k(F_s) / 2`. -/
public theorem euclidean_errorProbRate {sigmaMinF : ℝ} (hpos : 0 < sigmaMinF) :
    errorProbRate (2 / sigmaMinF) = sigmaMinF / 2 := by
  unfold errorProbRate
  have hne : sigmaMinF ≠ 0 := ne_of_gt hpos
  field_simp

/-- Kullback–Leibler loss specialization (Sec. IV.C, p. 5): when `H_s = F_s`, all `k` eigenvalues
of `G_s` equal `1`, giving `errorProbRate 1 = 1` and `riskRate = k`. -/
public theorem kl_loss_rates (k : ℕ) :
    errorProbRate 1 = 1 ∧ riskRate (fun _ : Fin k => (1 : ℝ)) = (k : ℝ) := by
  constructor
  · unfold errorProbRate
    norm_num
  · unfold riskRate
    simp

/-- Comparison between the maximal eigenvalue `σ₁(G_s)` and the trace `∑ σ_α(G_s)` (Eqs. (17)
and (23)): if `eigs ≥ 0` and `eigs 0` is the maximal eigenvalue (`∀ α, eigs α ≤ eigs 0`), then
`eigs 0 ≤ riskRate eigs ≤ k · eigs 0`. -/
public theorem maxEig_bounds_riskRate {k : ℕ} (eigs : Fin (k + 1) → ℝ)
    (hnn : ∀ a, 0 ≤ eigs a) (hmax : ∀ a, eigs a ≤ eigs 0) :
    eigs 0 ≤ riskRate eigs ∧ riskRate eigs ≤ ((k + 1 : ℕ) : ℝ) * eigs 0 := by
  unfold riskRate
  constructor
  · exact Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ 0)
  · calc ∑ a : Fin (k + 1), eigs a
        ≤ ∑ _a : Fin (k + 1), eigs 0 := Finset.sum_le_sum fun a _ => hmax a
      _ = ((k + 1 : ℕ) : ℝ) * eigs 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Reciprocal comparison between error-probability rate and risk rate (Sec. IV.C):
under `0 < eigs 0` and `∀ α, 0 ≤ eigs α ≤ eigs 0`,
`1 / riskRate eigs ≤ errorProbRate (eigs 0) ≤ (k + 1) / riskRate eigs`. -/
public theorem errorProbRate_bounds_via_riskRate {k : ℕ} (eigs : Fin (k + 1) → ℝ)
    (hpos : 0 < eigs 0) (hnn : ∀ a, 0 ≤ eigs a) (hmax : ∀ a, eigs a ≤ eigs 0) :
    1 / riskRate eigs ≤ errorProbRate (eigs 0) ∧
      errorProbRate (eigs 0) ≤ ((k + 1 : ℕ) : ℝ) / riskRate eigs := by
  obtain ⟨hlo, hhi⟩ := maxEig_bounds_riskRate eigs hnn hmax
  have hRpos : 0 < riskRate eigs := lt_of_lt_of_le hpos hlo
  unfold errorProbRate
  constructor
  · rw [div_le_div_iff₀ hRpos hpos]
    linarith
  · rw [div_le_div_iff₀ hpos hRpos]
    linarith

/-- Tester comparison monotonicity (Sec. IV.B): a tester with strictly smaller maximal eigenvalue
`0 < σ₁(G_s') < σ₁(G_s)` achieves a strictly larger error-probability decay rate. -/
public theorem errorProbRate_strict_antitone {s1 s2 : ℝ} (h1 : 0 < s1) (hlt : s1 < s2) :
    errorProbRate s2 < errorProbRate s1 := by
  unfold errorProbRate
  have h2 : 0 < s2 := lt_trans h1 hlt
  rw [div_lt_div_iff₀ h2 h1]
  linarith

/-- Core separation theorem (Abstract & Sec. IV.C): in 1-qubit state tomography (`k = 3`),
two testers can have identical risk-function rate `∑ σ_α(G_s)` yet strictly different
error-probability rates `1 / σ₁(G_s)`. -/
public theorem same_riskRate_different_errorProbRate :
    ∃ (e1 e2 : Fin 3 → ℝ),
      (∀ a, 0 < e1 a) ∧ (∀ a, 0 < e2 a) ∧
      (∀ a, e1 a ≤ e1 0) ∧ (∀ a, e2 a ≤ e2 0) ∧
      riskRate e1 = riskRate e2 ∧
      errorProbRate (e1 0) < errorProbRate (e2 0) := by
  refine ⟨![3, 1, 1], ![2, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a <;> norm_num
  · intro a; fin_cases a <;> norm_num
  · intro a; fin_cases a <;> norm_num
  · intro a; fin_cases a <;> norm_num
  · unfold riskRate
    simp [Fin.sum_univ_three]
    norm_num
  · unfold errorProbRate
    norm_num

end QatlibQuantumMeasurement.Papers.ErrorProb10

end
