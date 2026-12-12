module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumMeasurement.Papers.SelfTelep07

/-! ## Schmidt coefficients and the self-teleportation objective (Sec. 2.1) -/

/-- The Schmidt coefficients `p_1 ≥ p_2 ≥ ⋯ ≥ p_d` of a `d × d` bipartite pure state
`|φ⟩_{AB}` (Sec. 2.1). -/
public structure SchmidtData (d : ℕ) where
  p : Fin d → ℝ

/-- A Schmidt vector is nonnegative, nonincreasing, and normalized to one (Sec. 2.1). -/
public def IsSchmidtData {d : ℕ} (S : SchmidtData d) : Prop :=
  (∀ i, 0 ≤ S.p i) ∧ (∀ i j, i ≤ j → S.p j ≤ S.p i) ∧ (∑ i, S.p i = 1)

/-- The largest Schmidt coefficient `p_1^φ` of `|φ⟩` (Sec. 2.1). -/
public def maxSchmidt {d : ℕ} (S : SchmidtData d) (hd : 0 < d) : ℝ :=
  S.p ⟨0, hd⟩

/-- The largest Schmidt coefficient of a normalized Schmidt vector is nonnegative
(Sec. 2.1). -/
public theorem maxSchmidt_nonneg {d : ℕ} (S : SchmidtData d) (hd : 0 < d)
    (hS : IsSchmidtData S) : 0 ≤ maxSchmidt S hd := by
  simpa [maxSchmidt] using hS.1 ⟨0, hd⟩

/-- The largest Schmidt coefficient satisfies `p_1^φ ≤ 1`, the normalization bound used
in the fidelity estimate `⟨φ^{⊗n}|ρ_n^φ|φ^{⊗n}⟩ ≥ 1 - O((p_1^φ)^n)` of Sec. 2.1. -/
public theorem maxSchmidt_le_one {d : ℕ} (S : SchmidtData d) (hd : 0 < d)
    (hS : IsSchmidtData S) : maxSchmidt S hd ≤ 1 := by
  have hsingle : S.p ⟨0, hd⟩ ≤ ∑ i, S.p i :=
    Finset.single_le_sum (fun i _ => hS.1 i) (Finset.mem_univ _)
  simpa [maxSchmidt, hS.2.2] using hsingle

/-- The fidelity `⟨φ^{⊗n}|ρ_n^φ|φ^{⊗n}⟩ = ∑_λ a_λ^2` of the self-teleportation output,
evaluated after Eq. (2) of Sec. 2.3. -/
public def selfTelepFidelity {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  ∑ i, a i ^ 2

/-- The self-teleportation fidelity `∑_λ a_λ^2` is nonnegative (Sec. 2.3, after
Eq. (2)). -/
public theorem selfTelepFidelity_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    0 ≤ selfTelepFidelity a := by
  unfold selfTelepFidelity
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (a i))

/-- If the branch coefficients satisfy `∑_λ a_λ^2 = 1`, the protocol reproduces
`|φ⟩^{⊗n}` with unit fidelity, the equality case of the evaluation after Eq. (2)
(Sec. 2.3). -/
public theorem selfTelepFidelity_eq_one {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h : ∑ i, a i ^ 2 = 1) : selfTelepFidelity a = 1 := by
  simpa [selfTelepFidelity] using h

/-- The fidelity deficit `1 - ∑_λ a_λ^2` of the self-teleportation output (Sec. 2.1). -/
public def selfTelepDeficit {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  1 - selfTelepFidelity a

/-- A normalized decomposition has zero fidelity deficit, the perfect-recovery case of
Eq. (2) (Sec. 2.3). -/
public theorem selfTelepDeficit_eq_zero {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h : ∑ i, a i ^ 2 = 1) : selfTelepDeficit a = 0 := by
  unfold selfTelepDeficit
  rw [selfTelepFidelity_eq_one h]
  simp

/-- The elementary estimate `p^(n+1) ≤ p^n` for `0 ≤ p ≤ 1`, used to control the
exponential fidelity `1 - O((p_1^φ)^n)` of Sec. 2.1. -/
public theorem pow_succ_le_self {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    p ^ (n + 1) ≤ p ^ n := by
  calc
    p ^ (n + 1) = p ^ n * p := pow_succ p n
    _ ≤ p ^ n * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 n)
    _ = p ^ n := mul_one _

/-- The estimate `p^n ≤ p` for `0 ≤ p ≤ 1` and `n ≥ 1`, underlying the fidelity bound
`1 - O((p_1^φ)^n)` of Sec. 2.1. -/
public theorem pow_le_self_of_mem_Icc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → p ^ n ≤ p := by
  intro n
  induction n with
  | zero =>
      intro hn
      exact absurd hn (Nat.not_succ_le_zero 0)
  | succ m ih =>
      intro _
      cases m with
      | zero => simp
      | succ k =>
          have hstep : p ^ (k + 1 + 1) ≤ p ^ (k + 1) := pow_succ_le_self h0 h1 (k + 1)
          have ihk : p ^ (k + 1) ≤ p := ih (Nat.succ_le_succ (Nat.zero_le k))
          exact le_trans hstep ihk

/-- For `0 ≤ p_1^φ ≤ 1` and `n ≥ 1`, the fidelity `1 - (p_1^φ)^n` is at least
`1 - p_1^φ`, the quantitative form of `1 - O((p_1^φ)^n)` in Sec. 2.1. -/
public theorem selfTelep_fidelity_decay {p1 : ℝ} (h0 : 0 ≤ p1) (h1 : p1 ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : 1 - p1 ≤ 1 - p1 ^ n := by
  have h := pow_le_self_of_mem_Icc h0 h1 n hn
  linarith

/-- The fidelity `1 - (p_1^φ)^n` is nondecreasing in the number of copies `n`
(Sec. 2.1, fidelity bound `1 - O((p_1^φ)^n)`). -/
public theorem selfTelep_fidelity_mono {p1 : ℝ} (h0 : 0 ≤ p1) (h1 : p1 ≤ 1) (n : ℕ) :
    1 - p1 ^ n ≤ 1 - p1 ^ (n + 1) := by
  have h := pow_succ_le_self h0 h1 n
  linarith

/-- For a state with positive largest Schmidt coefficient the fidelity `1 - (p_1^φ)^n`
stays strictly below one, so the exponential correction in Sec. 2.1 is nontrivial. -/
public theorem selfTelep_fidelity_lt_one {p1 : ℝ} (h0 : 0 < p1) (n : ℕ) :
    1 - p1 ^ n < 1 := by
  have hp : 0 < p1 ^ n := pow_pos h0 n
  linarith

/-- For a product (separable) state, `p_1^φ = 1`, and the fidelity bound
`1 - (p_1^φ)^n` vanishes, as noted in Sec. 2.1. -/
public theorem selfTelep_fidelity_separable (n : ℕ) :
    1 - (1 : ℝ) ^ n = 0 := by
  simp

/-! ## Success probability of the projection stage (Sec. 2.3) -/

/-- The success probability `∑_{λ ∈ A_n} a_λ^2` of the projection stage of the protocol,
where `A_n = {λ : dim U_λ ≤ d_λ}` (Sec. 2.3). -/
public def successProbability {ι : Type*} [Fintype ι] (A : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ A, a i ^ 2

/-- The success probability `∑_{λ ∈ A_n} a_λ^2` is nonnegative (Sec. 2.3). -/
public theorem successProbability_nonneg {ι : Type*} [Fintype ι] (A : Finset ι) (a : ι → ℝ) :
    0 ≤ successProbability A a := by
  unfold successProbability
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (a i))

/-- The success probability over `A_n` is bounded by the total branch weight
`∑_λ a_λ^2` (Sec. 2.3). -/
public theorem successProbability_le_total {ι : Type*} [Fintype ι] (A : Finset ι)
    (a : ι → ℝ) : successProbability A a ≤ selfTelepFidelity a := by
  unfold successProbability selfTelepFidelity
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun i _ _ => sq_nonneg (a i))

/-- The correction term `C (n+1)^k (p_1^φ)^n` in the success-probability bound of
Sec. 2.3, where for a `d × d` state `C = (d(d+1)/2) ((2d-3)! / ((d-2)! (d-1)!))`
and `k = d(d+1)/2`. -/
public def selfTelepCorrection (C : ℝ) (k : ℕ) (p1 : ℝ) (n : ℕ) : ℝ :=
  C * ((n : ℝ) + 1) ^ k * p1 ^ n

/-- The success-probability bound `∑_{λ ∈ A_n} a_λ^2 ≥ 1 - C (n+1)^k (p_1^φ)^n` of
Sec. 2.3 (displayed after Eq. (2)). -/
public def SuccessProbBound {ι : Type*} [Fintype ι] (A : Finset ι) (a : ι → ℝ)
    (C : ℝ) (k n : ℕ) (p1 : ℝ) : Prop :=
  1 - selfTelepCorrection C k p1 n ≤ successProbability A a

/-- The correction term `C (n+1)^k (p_1^φ)^n` is nonnegative for `C ≥ 0` and
`p_1^φ ≥ 0` (Sec. 2.3). -/
public theorem selfTelepCorrection_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) {p1 : ℝ}
    (h0 : 0 ≤ p1) (n : ℕ) : 0 ≤ selfTelepCorrection C k p1 n := by
  unfold selfTelepCorrection
  have h1 : 0 ≤ ((n : ℝ) + 1) ^ k := pow_nonneg (by positivity) k
  exact mul_nonneg (mul_nonneg hC h1) (pow_nonneg h0 n)

/-- Powers of a number in `[0,1]` are at most one, the elementary estimate behind the
`1 - O((p_1^φ)^n)` fidelity bound of Sec. 2.1. -/
public theorem pow_le_one_of_mem_Icc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    p ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
      calc
        p ^ (m + 1) = p ^ m * p := pow_succ p m
        _ ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
        _ = 1 := mul_one 1

/-- For `0 ≤ p_1^φ ≤ 1` the correction term is bounded by its prefactor, so it is
`O((n+1)^k)` in the success-probability bound of Sec. 2.3. -/
public theorem selfTelepCorrection_le {C : ℝ} (hC : 0 ≤ C) (k : ℕ) {p1 : ℝ}
    (h0 : 0 ≤ p1) (h1 : p1 ≤ 1) (n : ℕ) :
    selfTelepCorrection C k p1 n ≤ C * ((n : ℝ) + 1) ^ k := by
  unfold selfTelepCorrection
  have hp : p1 ^ n ≤ 1 := pow_le_one_of_mem_Icc h0 h1 n
  have hfac : 0 ≤ C * ((n : ℝ) + 1) ^ k :=
    mul_nonneg hC (pow_nonneg (by positivity) k)
  calc
    C * ((n : ℝ) + 1) ^ k * p1 ^ n ≤ C * ((n : ℝ) + 1) ^ k * 1 :=
      mul_le_mul_of_nonneg_left hp hfac
    _ = C * ((n : ℝ) + 1) ^ k := mul_one _

/-! ## LOCC state estimation: error measures and Fisher information (Sec. 3–4) -/

/-- The error measure `E dist(θ, θ̂_n)` of Eq. (3), written as an expectation over a
finite outcome space. -/
public def expectedError {ι : Type*} [Fintype ι] (pr dist : ι → ℝ) : ℝ :=
  ∑ x, pr x * dist x

/-- The expected error of Eq. (3) is nonnegative for nonnegative probabilities and
distances. -/
public theorem expectedError_nonneg {ι : Type*} [Fintype ι] {pr dist : ι → ℝ}
    (hp : ∀ x, 0 ≤ pr x) (hd : ∀ x, 0 ≤ dist x) : 0 ≤ expectedError pr dist := by
  unfold expectedError
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hd x))

/-- The `O(1/n)` leading term `C/n` of the error measure (3) (Sec. 3). -/
public noncomputable def expectedErrorScale (C : ℝ) (n : ℕ) : ℝ :=
  C / (n : ℝ)

/-- The `O(1/n)` leading term of Eq. (3) is positive for `C > 0` and `n > 0`
(Sec. 3). -/
public theorem expectedErrorScale_pos {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) :
    0 < expectedErrorScale C n := by
  unfold expectedErrorScale
  exact div_pos hC (Nat.cast_pos.mpr hn)

/-- The tail probability `β_{ε,θ}^n = Pr{|θ̂_n - θ| > ε}` of Eq. (4), summing the
probabilities of the outcomes in the "bad" event. -/
public def betaTail {ι : Type*} [Fintype ι] (pr : ι → ℝ) (bad : ι → Prop)
    [DecidablePred bad] : ℝ :=
  ∑ x, if bad x then pr x else 0

/-- The tail probability `β_{ε,θ}^n` of Eq. (4) is nonnegative. -/
public theorem betaTail_nonneg {ι : Type*} [Fintype ι] {pr : ι → ℝ} (bad : ι → Prop)
    [DecidablePred bad] (hp : ∀ x, 0 ≤ pr x) : 0 ≤ betaTail pr bad := by
  unfold betaTail
  refine Finset.sum_nonneg (fun x _ => ?_)
  by_cases hx : bad x
  · simpa [hx] using hp x
  · simp [hx]

/-- The tail probability `β_{ε,θ}^n` of Eq. (4) is at most one for a normalized
distribution. -/
public theorem betaTail_le_one {ι : Type*} [Fintype ι] {pr : ι → ℝ} (bad : ι → Prop)
    [DecidablePred bad] (hp : ∀ x, 0 ≤ pr x) (h1 : ∑ x, pr x ≤ 1) :
    betaTail pr bad ≤ 1 := by
  unfold betaTail
  have hle : ∀ x, (if bad x then pr x else 0) ≤ pr x := by
    intro x
    by_cases hx : bad x
    · simp [hx]
    · simpa [hx] using hp x
  calc
    ∑ x, (if bad x then pr x else 0) ≤ ∑ x, pr x :=
      Finset.sum_le_sum (fun x _ => hle x)
    _ ≤ 1 := h1

/-- The exponential tail `e^{-n O(ε)}` of Eq. (4), written as `exp (-(c n))` for a
rate `c > 0`. -/
public noncomputable def betaTailExponent (c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(c * (n : ℝ)))

/-- The exponential tail of Eq. (4) is strictly positive. -/
public theorem betaTailExponent_pos (c : ℝ) (n : ℕ) : 0 < betaTailExponent c n := by
  unfold betaTailExponent
  exact Real.exp_pos _

/-- The Fisher information matrix element `J_{θ,i,j}` of Eq. (6), where `score x i` is
the score `∂_i log p_θ(x)`. -/
public def fisherInformation {ι : Type*} [Fintype ι] {D : ℕ}
    (p : ι → ℝ) (score : ι → Fin D → ℝ) (i j : Fin D) : ℝ :=
  ∑ x, p x * score x i * score x j

/-- The Fisher information matrix of Eq. (6) is symmetric in its parameter indices. -/
public theorem fisherInformation_comm {ι : Type*} [Fintype ι] {D : ℕ}
    (p : ι → ℝ) (score : ι → Fin D → ℝ) (i j : Fin D) :
    fisherInformation p score i j = fisherInformation p score j i := by
  unfold fisherInformation
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- The Fisher information matrix `J_θ` of Eq. (6), as a real matrix indexed by the
parameters `θ^i`. -/
public def fisherMatrix {ι : Type*} [Fintype ι] (D : ℕ) (p : ι → ℝ)
    (score : ι → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => fisherInformation p score i j

/-- For pure-state families the collective Fisher information equals the single-copy
one, `J_θ^n = J_θ^1` (Sec. 4.2, equation following Eq. (6)). -/
public def PureStateFisherEquality {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ n, 1 ≤ n → J n = J 1

/-! ## Berry connection, Kaehler angles, and Lemma 1 (Sec. 5.1) -/

/-- The real and imaginary parts `J^S` and `J̃` of the Berry connection matrix of
Eq. (5). -/
public structure BerryPair (D : ℕ) where
  JS : Matrix (Fin D) (Fin D) ℝ
  JI : Matrix (Fin D) (Fin D) ℝ

/-- `J^S` is symmetric and `J̃` is antisymmetric, as implied by Eq. (5) and the
Hermiticity of `⟨l_{θ,i}|l_{θ,j}⟩`. -/
public def IsBerryPair {D : ℕ} (B : BerryPair D) : Prop :=
  (∀ i j, B.JS i j = B.JS j i) ∧ (∀ i j, B.JI i j = - B.JI j i)

/-- The imaginary part `J̃` of Eq. (5) has zero diagonal. -/
public theorem berryPair_diag_zero {D : ℕ} (B : BerryPair D) (hB : IsBerryPair B)
    (i : Fin D) : B.JI i i = 0 := by
  have h := hB.2 i i
  linarith

/-- The multiple Kaehler angles `β_{θ,j}` of Sec. 5.1 satisfy
`0 ≤ β_{θ,j} ≤ 1`. -/
public def IsKaehlerAngle {D : ℕ} (beta : Fin D → ℝ) : Prop :=
  ∀ j, 0 ≤ beta j ∧ beta j ≤ 1

/-- The eigenvalues of `(J^S)^{-1} J̃` come in pairs `±β_{θ,j}` with
`0 ≤ β_{θ,j} ≤ 1` (Sec. 5.1); this records the range of the Kaehler parameters. -/
public theorem kaehlerAngle_mem_Icc {D : ℕ} {beta : Fin D → ℝ}
    (h : IsKaehlerAngle beta) (j : Fin D) : 0 ≤ beta j ∧ beta j ≤ 1 := h j

/-- Lemma 1 (Sec. 5): the `n`-copy LOCC Fisher-information set consists of the
matrices `J = J^A + J^B` with `J^A` in Alice's local set `J_A^{θ,n}` and `J^B` in
Bob's local set `J_B^{θ,n}`. -/
public def IsLocallyAchievable {D : ℕ} (JA JB : Set (Matrix (Fin D) (Fin D) ℝ))
    (J : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ JA' ∈ JA, ∃ JB' ∈ JB, J = JA' + JB'

/-- The LOCC Fisher-information set `J_θ^{LOCC,n}` of Lemma 1, as a set of matrices. -/
public def loccFisherSet {D : ℕ} (JA JB : Set (Matrix (Fin D) (Fin D) ℝ)) :
    Set (Matrix (Fin D) (Fin D) ℝ) :=
  { J | IsLocallyAchievable JA JB J }

/-- The LOCC Fisher-information set of Lemma 1 is closed under addition whenever the
two local sets are. -/
public theorem isLocallyAchievable_add {D : ℕ}
    {JA JB : Set (Matrix (Fin D) (Fin D) ℝ)}
    (hA : ∀ X ∈ JA, ∀ Y ∈ JA, X + Y ∈ JA)
    (hB : ∀ X ∈ JB, ∀ Y ∈ JB, X + Y ∈ JB)
    {J K : Matrix (Fin D) (Fin D) ℝ}
    (hJ : IsLocallyAchievable JA JB J) (hK : IsLocallyAchievable JA JB K) :
    IsLocallyAchievable JA JB (J + K) := by
  obtain ⟨XA, hXA, XB, hXB, rfl⟩ := hJ
  obtain ⟨YA, hYA, YB, hYB, rfl⟩ := hK
  exact ⟨XA + YA, hA XA hXA YA hYA, XB + YB, hB XB hXB YB hYB, by ac_rfl⟩

/-- The LOCC Fisher-information set of Lemma 1 is closed under scalar multiplication
whenever the two local sets are. -/
public theorem isLocallyAchievable_smul {D : ℕ}
    {JA JB : Set (Matrix (Fin D) (Fin D) ℝ)} (c : ℝ)
    (hA : ∀ X ∈ JA, c • X ∈ JA) (hB : ∀ X ∈ JB, c • X ∈ JB)
    {J : Matrix (Fin D) (Fin D) ℝ} (hJ : IsLocallyAchievable JA JB J) :
    IsLocallyAchievable JA JB (c • J) := by
  obtain ⟨XA, hXA, XB, hXB, rfl⟩ := hJ
  exact ⟨c • XA, hA XA hXA, c • XB, hB XB hXB, smul_add c XA XB⟩

/-! ## Cloning, broadcast, and state detection (Sec. 4) -/

/-- The `1/(rn)` correction to the optimal `n → m = rn` broadcast fidelity of Sec. 4.2
(citing [13, 9]). -/
public noncomputable def broadcastCorrection (r n : ℕ) : ℝ :=
  1 / ((r : ℝ) * (n : ℝ))

/-- The broadcast correction `1/(rn)` of Sec. 4.2 is positive for positive `r` and
`n`. -/
public theorem broadcastCorrection_pos {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    0 < broadcastCorrection r n := by
  unfold broadcastCorrection
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_pos zero_lt_one (mul_pos hr' hn')

/-- The pairwise-overlap condition of Sec. 4.1, a strengthening of
`max_{θ≠θ'} |⟨φ_θ|φ_θ'⟩|^2 ≥ max_θ p_1^{φ_θ}` ensuring that the optimal LOCC state
detection attains the global optimum. -/
public def PairwiseOverlapDominates {ι : Type*} (overlap : ι → ι → ℝ) (p1 : ι → ℝ) : Prop :=
  ∀ a b, a ≠ b → p1 a ≤ overlap a b

/-- Under the state-detection condition of Sec. 4.1 every candidate `|φ_θ⟩` has a
distinct partner `|φ_θ'⟩` whose squared overlap dominates `p_1^{φ_θ}`. -/
public theorem pairwiseOverlapDominates_spec {ι : Type*} [Nontrivial ι]
    {overlap : ι → ι → ℝ} {p1 : ι → ℝ} (h : PairwiseOverlapDominates overlap p1)
    (a : ι) : ∃ b, b ≠ a ∧ p1 a ≤ overlap a b := by
  obtain ⟨b, hb⟩ := exists_ne a
  exact ⟨b, hb, h a b hb.symm⟩

end QatlibQuantumMeasurement.Papers.SelfTelep07
