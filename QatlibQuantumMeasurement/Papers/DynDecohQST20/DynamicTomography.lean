module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Dynamic state reconstruction under pure decoherence

Algebraic and analytic core of A. Czerwinski, *Dynamic state reconstruction of quantum systems
subject to pure decoherence*, arXiv:2001.08167v1.

The file formalizes the off-diagonal exponential decay factors of the dynamic matrix (Eq. (2),
Eq. (11)); the trace-preservation and contraction properties of a phase-damping channel
(Definition 1, Eq. (1), Eq. (2)); the qutrit dynamic matrix of Eq. (11) and its phase-damping
conditions; the observation matrix of Eq. (6) and Eq. (18) with the invertibility criterion of
Eq. (22); the explicit inversion and stability bound for the two-instant observation map; the
two-node Vandermonde determinant of Eq. (23); and the counting content of Theorem 1 and
Theorem 2.

The representation-theoretic and complete-positivity ingredients that are not formalized here are
recorded as open gaps in the companion file `DynDecohQST20.json`.
-/

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

@[expose] public section

/-! ## Exponential decay factors (Eq. (2), Eq. (11)) -/

/-- The off-diagonal decay factor `d_ij(t) = exp(-γ t)` of the dynamic matrix in Eq. (11). -/
public noncomputable def decayFactor (γ t : ℝ) : ℝ := Real.exp (-(γ * t))

/-- Eq. (2), condition 3 for a single off-diagonal entry: `d_ij(0) = 1`. -/
public theorem decayFactor_zero (γ : ℝ) : decayFactor γ 0 = 1 := by
  simp [decayFactor]

/-- Eq. (2), condition 1 at the level of a single off-diagonal entry: the decay factor is strictly
positive for every rate and every time. -/
public theorem decayFactor_pos (γ t : ℝ) : 0 < decayFactor γ t :=
  Real.exp_pos _

/-- Eq. (2), condition 1 for a single off-diagonal entry: for `γ ≥ 0` and `t ≥ 0` the decay factor
lies in `(0, 1]`, so pure dephasing only shrinks coherences. -/
public theorem decayFactor_bounds (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 < decayFactor γ t ∧ decayFactor γ t ≤ 1 := by
  refine ⟨decayFactor_pos γ t, ?_⟩
  have hprod : 0 ≤ γ * t := mul_nonneg hγ ht
  rw [decayFactor, ← Real.exp_zero]
  exact Real.exp_strictMono.monotone (by linarith)

/-- Eq. (11): strict decay of an off-diagonal entry, `e^{-γ t} < 1` for a positive rate and a
positive time. -/
public theorem decayFactor_lt_one (γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) :
    decayFactor γ t < 1 := by
  have hprod : 0 < γ * t := mul_pos hγ ht
  rw [decayFactor, ← Real.exp_zero]
  exact Real.exp_strictMono (by linarith)

/-- Eq. (11): exponential decay is strictly antitone in time, `t₁ < t₂` implies
`e^{-γ t₂} < e^{-γ t₁}`, so later measurements see smaller coherences. -/
public theorem decayFactor_strictAnti (γ : ℝ) (hγ : 0 < γ) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    decayFactor γ t₂ < decayFactor γ t₁ := by
  have h' : γ * t₁ < γ * t₂ := mul_lt_mul_of_pos_left h hγ
  rw [decayFactor, decayFactor]
  exact Real.exp_strictMono (by linarith)

/-- Eq. (11): the decay factors form a one-parameter semigroup,
`e^{-γ (t₁ + t₂)} = e^{-γ t₁} e^{-γ t₂}`. -/
public theorem decayFactor_add (γ t₁ t₂ : ℝ) :
    decayFactor γ (t₁ + t₂) = decayFactor γ t₁ * decayFactor γ t₂ := by
  rw [decayFactor, decayFactor, decayFactor, ← Real.exp_add]
  congr 1
  ring

/-- Eq. (22): for a nonzero rate the time-to-decay-factor map is injective, so distinct time
instants produce distinct entries of the coefficient matrix `α_k(t_j)`. -/
public theorem decayFactor_injective (γ : ℝ) (hγ : γ ≠ 0) :
    Function.Injective fun t : ℝ => decayFactor γ t := by
  intro t₁ t₂ h
  have h' : -(γ * t₁) = -(γ * t₂) :=
    Real.exp_strictMono.injective (by simpa [decayFactor] using h)
  have h'' : γ * t₁ = γ * t₂ := by linarith
  exact mul_left_cancel₀ hγ h''

/-- Eq. (22) and Eq. (23): distinct instants give distinct decay factors for a nonzero rate, the
nonvanishing input of the determinant condition. -/
public theorem decayFactor_ne_of_ne (γ : ℝ) (hγ : γ ≠ 0) {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    decayFactor γ t₁ ≠ decayFactor γ t₂ := by
  intro heq
  exact h (decayFactor_injective γ hγ heq)

/-! ## Phase-damping channels (Definition 1, Eq. (1), Eq. (2)) -/

/-- The Hadamard (entrywise) product `D ∘ ρ` appearing in the channel definition Eq. (1). -/
public def hadamard {m n : Type*} (D ρ : Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j => D i j * ρ i j

/-- The three conditions of Eq. (2) defining the dynamic matrix of a phase-damping channel:
nonnegative entries, unit diagonal, and the all-ones matrix at `t = 0`. -/
public def IsPhaseDamping {N : ℕ} (D : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ i j, 0 ≤ D t i j) ∧ (∀ t i, D t i i = 1) ∧ (∀ i j, D 0 i j = 1)

/-- Eq. (1) and Eq. (2), condition 2: because `d_ii(t) = 1`, the phase-damping channel preserves
the trace, `Tr ρ(t) = Tr ρ(0)`. -/
public theorem trace_hadamard_of_diag_one {N : ℕ} (D ρ : Matrix (Fin N) (Fin N) ℝ)
    (hD : ∀ i, D i i = 1) : (hadamard D ρ).trace = ρ.trace := by
  simp [Matrix.trace, hadamard, hD]

/-- Eq. (2), condition 3: at `t = 0` the dynamic matrix is the all-ones matrix, so the channel acts
as the identity, `D(0) ∘ ρ(0) = ρ(0)`. -/
public theorem hadamard_at_zero {N : ℕ} (D : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (ρ : Matrix (Fin N) (Fin N) ℝ) (hD : ∀ i j, D 0 i j = 1) : hadamard (D 0) ρ = ρ := by
  ext i j
  simp [hadamard, hD i j]

/-- Eq. (1) and Eq. (2), condition 1: entries of the dynamic matrix are at most one, so the channel
is a contraction on every matrix element, `|(D ∘ ρ)_ij| ≤ |ρ_ij|`. -/
public theorem hadamard_entry_abs_le {N : ℕ} (D ρ : Matrix (Fin N) (Fin N) ℝ)
    (h0 : ∀ i j, 0 ≤ D i j) (h1 : ∀ i j, D i j ≤ 1) (i j : Fin N) :
    |hadamard D ρ i j| ≤ |ρ i j| := by
  have hD : |D i j| ≤ 1 := by
    rw [abs_of_nonneg (h0 i j)]
    exact h1 i j
  calc
    |hadamard D ρ i j| = |D i j| * |ρ i j| := by simp [hadamard, abs_mul]
    _ ≤ |ρ i j| := mul_le_of_le_one_left (abs_nonneg _) hD

/-! ## The qutrit dynamic matrix (Eq. (11)) -/

/-- The qutrit dynamic matrix of Eq. (11): unit diagonal and the exponential decay factors on the
three off-diagonal pairs, with the rate of the pair `(i, j)` supplied by `f i j`. -/
public noncomputable def dynMat3 (f : Fin 3 → Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then 1 else decayFactor (f i j) t

/-- Eq. (2), condition 2 and Eq. (11): all diagonal entries of the qutrit dynamic matrix are one. -/
public theorem dynMat3_diag (f : Fin 3 → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    dynMat3 f t i i = 1 := by
  simp [dynMat3]

/-- Eq. (11): off the diagonal the qutrit dynamic matrix is given by the exponential decay
factors, `d_ij(t) = e^{-γ_ij t}`. -/
public theorem dynMat3_offdiag (f : Fin 3 → Fin 3 → ℝ) (t : ℝ) {i j : Fin 3} (h : i ≠ j) :
    dynMat3 f t i j = decayFactor (f i j) t := by
  simp [dynMat3, h]

/-- Eq. (2), condition 3 and Eq. (11): at `t = 0` the qutrit dynamic matrix is the all-ones
matrix, `d_ij(0) = 1`. -/
public theorem dynMat3_zero (f : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : dynMat3 f 0 i j = 1 := by
  by_cases h : i = j
  · simp [dynMat3, h]
  · rw [dynMat3_offdiag f 0 h]
    exact decayFactor_zero _

/-- Eq. (2), condition 1 and Eq. (11): for nonnegative rates and times all entries of the qutrit
dynamic matrix lie in `(0, 1]`. -/
public theorem dynMat3_entry_bounds (f : Fin 3 → Fin 3 → ℝ) (t : ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (ht : 0 ≤ t) (i j : Fin 3) : 0 < dynMat3 f t i j ∧ dynMat3 f t i j ≤ 1 := by
  by_cases h : i = j
  · simp [dynMat3, h]
  · rw [dynMat3_offdiag f t h]
    exact decayFactor_bounds (f i j) t (hf i j) ht

/-- Eq. (11): the qutrit dynamic matrix is symmetric whenever the rate assignment is symmetric. -/
public theorem dynMat3_transpose (f : Fin 3 → Fin 3 → ℝ) (t : ℝ) (hf : ∀ i j, f i j = f j i) :
    Matrix.transpose (dynMat3 f t) = dynMat3 f t := by
  ext i j
  by_cases h : i = j
  · simp [dynMat3, h]
  · have hji : ¬ j = i := fun h' => h h'.symm
    simp [dynMat3, h, hji, hf j i]

/-- Eq. (1) and Eq. (2), condition 2: the qutrit phase-damping channel preserves the trace of
every matrix. -/
public theorem qutrit_trace_preserved (f : Fin 3 → Fin 3 → ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (hadamard (dynMat3 f t) ρ).trace = ρ.trace :=
  trace_hadamard_of_diag_one (dynMat3 f t) ρ (dynMat3_diag f t)

/-- Eq. (2), condition 3: at `t = 0` the qutrit channel returns the state. -/
public theorem qutrit_channel_at_zero (f : Fin 3 → Fin 3 → ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℝ) : hadamard (dynMat3 f 0) ρ = ρ :=
  hadamard_at_zero (dynMat3 f) ρ (dynMat3_zero f)

/-- Definition 1 and Eq. (11): the qutrit dynamic matrix satisfies all three conditions of
Eq. (2), so the map of Eq. (10) is a legitimate phase-damping channel. -/
public theorem dynMat3_isPhaseDamping (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    IsPhaseDamping (dynMat3 f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht i j
    exact (dynMat3_entry_bounds f t hf ht i j).1.le
  · intro t i
    exact dynMat3_diag f t i
  · intro i j
    exact dynMat3_zero f i j

/-! ## The observation matrix and invertibility (Eq. (6), Eq. (18), Eq. (22)) -/

/-- The coefficient (data) matrix of Eq. (6): entry `(j, k)` is the coefficient `α_k(t_j)` of the
expansion Eq. (4) at the `j`-th measurement instant. -/
public def obsMat {n : ℕ} (α : Fin n → ℝ → ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => α k (t j)

/-- Eq. (6) and Eq. (22): if the coefficient matrix `[α_k(t_j)]` has a left inverse, the map from
the parameter vector `Tr{(Q_i ∘ A_kᵀ)ρ(0)}` to the measurement data is injective, so the data
determine the parameters uniquely. -/
public theorem obsMat_injective_of_leftInverse {n : ℕ} (α : Fin n → ℝ → ℝ) (t : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hBA : B * obsMat α t = 1) :
    Function.Injective fun x : Fin n → ℝ => (obsMat α t).mulVec x := by
  intro x y hxy
  change (obsMat α t).mulVec x = (obsMat α t).mulVec y at hxy
  have hx : B.mulVec ((obsMat α t).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hy : B.mulVec ((obsMat α t).mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  calc
    x = B.mulVec ((obsMat α t).mulVec x) := hx.symm
    _ = B.mulVec ((obsMat α t).mulVec y) := by rw [hxy]
    _ = y := hy

/-- Eq. (6) and Eq. (22): if the coefficient matrix has a right inverse, every data vector is
realized by some parameter vector, so the reconstruction equations are solvable. -/
public theorem obsMat_surjective_of_rightInverse {n : ℕ} (α : Fin n → ℝ → ℝ) (t : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hAB : obsMat α t * B = 1) :
    Function.Surjective fun x : Fin n → ℝ => (obsMat α t).mulVec x := by
  intro m
  refine ⟨B.mulVec m, ?_⟩
  change (obsMat α t).mulVec (B.mulVec m) = m
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

/-- Eq. (22): a two-sided inverse of the coefficient matrix makes the observation map of Eq. (6) a
bijection, so the parameters of the expansion are uniquely determined by the data. -/
public theorem obsMat_bijective_of_inverse {n : ℕ} (α : Fin n → ℝ → ℝ) (t : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hBA : B * obsMat α t = 1) (hAB : obsMat α t * B = 1) :
    Function.Bijective fun x : Fin n → ℝ => (obsMat α t).mulVec x :=
  ⟨obsMat_injective_of_leftInverse α t B hBA, obsMat_surjective_of_rightInverse α t B hAB⟩

/-! ## Explicit inversion and stability of the two-instant observation map -/

/-- The decaying coefficient recovered from two measurements of Eq. (6): for two instants the
solution is `b = (m₁ - m₀) / (ξ₁ - ξ₀)`. -/
public noncomputable def reconDecay (ξ₀ ξ₁ m₀ m₁ : ℝ) : ℝ := (m₁ - m₀) / (ξ₁ - ξ₀)

/-- The identity coefficient recovered from the first of two measurements: `a = m₀ - b ξ₀`. -/
public noncomputable def reconId (ξ₀ ξ₁ m₀ m₁ : ℝ) : ℝ :=
  m₀ - reconDecay ξ₀ ξ₁ m₀ m₁ * ξ₀

/-- Eq. (6) and Eq. (18) with `p = µ = 2`, solved explicitly: when the two decay factors differ,
the recovered pair `(a, b)` reproduces the data `m₀ = a + b ξ₀` and `m₁ = a + b ξ₁`. -/
public theorem recon_spec (ξ₀ ξ₁ m₀ m₁ : ℝ) (h : ξ₀ ≠ ξ₁) :
    reconId ξ₀ ξ₁ m₀ m₁ + reconDecay ξ₀ ξ₁ m₀ m₁ * ξ₀ = m₀ ∧
      reconId ξ₀ ξ₁ m₀ m₁ + reconDecay ξ₀ ξ₁ m₀ m₁ * ξ₁ = m₁ := by
  have h' : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  constructor
  · simp only [reconId]
    rw [sub_add_cancel]
  · simp only [reconId, reconDecay]
    field_simp
    ring

/-- Eq. (6) and Eq. (22), two-instant case: the observation map `(a, b) ↦ (a + b ξ₀, a + b ξ₁)` is
injective whenever the two decay factors differ, so the coefficients are uniquely determined. -/
public theorem obsPair_injective (ξ₀ ξ₁ : ℝ) (h : ξ₀ ≠ ξ₁) :
    Function.Injective fun p : ℝ × ℝ => (p.1 + p.2 * ξ₀, p.1 + p.2 * ξ₁) := by
  intro p q hpq
  have h0 : p.1 + p.2 * ξ₀ = q.1 + q.2 * ξ₀ := congrArg (fun r : ℝ × ℝ => r.1) hpq
  have h1 : p.1 + p.2 * ξ₁ = q.1 + q.2 * ξ₁ := congrArg (fun r : ℝ × ℝ => r.2) hpq
  have hd : (p.2 - q.2) * (ξ₁ - ξ₀) = 0 := by nlinarith
  have hne : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hb : p.2 = q.2 := by
    rcases mul_eq_zero.mp hd with hz | hz
    · linarith
    · exact absurd hz hne
  have ha : p.1 = q.1 := by
    rw [hb] at h0
    linarith
  exact Prod.ext ha hb

/-- Eq. (6) and Eq. (22), two-instant case: every data pair is realized by the coefficients of
`recon_spec`, so the observation map is surjective. -/
public theorem obsPair_surjective (ξ₀ ξ₁ : ℝ) (h : ξ₀ ≠ ξ₁) :
    Function.Surjective fun p : ℝ × ℝ => (p.1 + p.2 * ξ₀, p.1 + p.2 * ξ₁) := by
  rintro ⟨m₀, m₁⟩
  refine ⟨(reconId ξ₀ ξ₁ m₀ m₁, reconDecay ξ₀ ξ₁ m₀ m₁), ?_⟩
  obtain ⟨ha, hb⟩ := recon_spec ξ₀ ξ₁ m₀ m₁ h
  exact Prod.ext ha hb

/-- Eq. (22), two-instant case: the observation map is a bijection, so the two-instant
reconstruction problem is uniquely solvable exactly when the two decay factors differ. -/
public theorem obsPair_bijective (ξ₀ ξ₁ : ℝ) (h : ξ₀ ≠ ξ₁) :
    Function.Bijective fun p : ℝ × ℝ => (p.1 + p.2 * ξ₀, p.1 + p.2 * ξ₁) :=
  ⟨obsPair_injective ξ₀ ξ₁ h, obsPair_surjective ξ₀ ξ₁ h⟩

/-- Eq. (22): if the two decay factors differ, the conditioning factor `|ξ₁ - ξ₀|` of the
two-instant observation map is strictly positive. -/
public theorem condFactor_pos {ξ₀ ξ₁ : ℝ} (h : ξ₀ ≠ ξ₁) : 0 < |ξ₁ - ξ₀| :=
  abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))

/-- Stability bound for the two-instant reconstruction: a data error of size at most `ε` changes
the recovered decay coefficient by at most `2 ε / |ξ₁ - ξ₀|`, the inverse of the conditioning
factor of Eq. (22). -/
public theorem reconDecay_stability (ξ₀ ξ₁ ε m₀ m₁ m₀' m₁' : ℝ) (h : ξ₀ ≠ ξ₁)
    (h₀ : |m₀' - m₀| ≤ ε) (h₁ : |m₁' - m₁| ≤ ε) :
    |reconDecay ξ₀ ξ₁ m₀' m₁' - reconDecay ξ₀ ξ₁ m₀ m₁| ≤ 2 * ε / |ξ₁ - ξ₀| := by
  have h' : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hd : 0 < |ξ₁ - ξ₀| := abs_pos.mpr h'
  have hdiff : reconDecay ξ₀ ξ₁ m₀' m₁' - reconDecay ξ₀ ξ₁ m₀ m₁
      = ((m₁' - m₁) - (m₀' - m₀)) / (ξ₁ - ξ₀) := by
    simp only [reconDecay]
    field_simp
    ring
  rw [hdiff, abs_div]
  have hnum : |(m₁' - m₁) - (m₀' - m₀)| ≤ |m₁' - m₁| + |m₀' - m₀| := by
    calc
      |(m₁' - m₁) - (m₀' - m₀)| = |(m₁' - m₁) + -(m₀' - m₀)| := by
        rw [sub_eq_add_neg (m₁' - m₁)]
      _ ≤ |m₁' - m₁| + |-(m₀' - m₀)| := abs_add_le _ _
      _ = |m₁' - m₁| + |m₀' - m₀| := by rw [abs_neg]
  have hsum : |m₁' - m₁| + |m₀' - m₀| ≤ 2 * ε := by linarith
  exact div_le_div_of_nonneg_right (le_trans hnum hsum) (le_of_lt hd)

/-! ## The measurement model of Eq. (15) and the counting content of Theorems 1 and 2 -/

/-- Eq. (15): the mean-value model of a qutrit observable, with the identity contribution `x₀` and
the three decaying contributions `x₁, x₂, x₃`. -/
public noncomputable def meanValue (γ : Fin 3 → ℝ) (x : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  x 0 + decayFactor (γ 0) t * x 1 + decayFactor (γ 1) t * x 2 + decayFactor (γ 2) t * x 3

/-- Eq. (15) at `t = 0`: by `d_ij(0) = 1` the mean value reduces to the sum of the four
parameters. -/
public theorem meanValue_zero (γ : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    meanValue γ x 0 = x 0 + x 1 + x 2 + x 3 := by
  simp [meanValue, decayFactor_zero]

/-- Theorem 1, counting core: two observables measured at four distinct instants provide
`2 · 4 = 8` real data, matching the `3² - 1 = 8` parameters of the qutrit expansion Eq. (9). -/
public theorem qutrit_data_count : (2 : ℕ) * 4 = 3 ^ 2 - 1 := by
  norm_num

/-- Theorem 2, counting core: two observables at seven instants plus `Λ₃` at `t = 0` provide
`2 · 7 + 1 = 15 = 4² - 1` real data, matching the number of `SU(4)` generators in Eq. (25). -/
public theorem fourLevel_data_count : (2 : ℕ) * 7 + 1 = 4 ^ 2 - 1 := by
  norm_num

/-- Theorem 1: the `(observable, instant)` measurement grid has `2 · 4 = 8` points. -/
public theorem qutrit_grid_card : Fintype.card (Fin 2 × Fin 4) = 8 := by
  simp

/-- Theorem 2: the `(observable, instant)` grid has `2 · 7 = 14` points, and one extra measurement
of `Λ₃` at `t = 0` supplies the fifteenth parameter. -/
public theorem fourLevel_grid_card : Fintype.card (Fin 2 × Fin 7) + 1 = 15 := by
  simp

/-! ## The two-node Vandermonde determinant of Eq. (23) -/

/-- The two-node Vandermonde (collocation) matrix `V_{jk} = ξ_k^j` of Eq. (23). -/
public def vandermonde2 (ξ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k => (ξ k) ^ (j : ℕ)

/-- Eq. (23), two-node case: the collocation determinant is `ξ₁ - ξ₀`. -/
public theorem vandermonde2_det (ξ : Fin 2 → ℝ) : (vandermonde2 ξ).det = ξ 1 - ξ 0 := by
  rw [Matrix.det_fin_two]
  simp [vandermonde2]

/-- Eq. (22) and Eq. (23): the two-node collocation matrix has nonzero determinant exactly when
the two decay factors differ, in which case the linear system of Eq. (6) is uniquely solvable. -/
public theorem vandermonde2_det_ne_zero (ξ : Fin 2 → ℝ) (h : ξ 0 ≠ ξ 1) :
    (vandermonde2 ξ).det ≠ 0 := by
  rw [vandermonde2_det]
  exact sub_ne_zero.mpr (Ne.symm h)

end

end QatlibQuantumMeasurement.Papers.DynDecohQST20
