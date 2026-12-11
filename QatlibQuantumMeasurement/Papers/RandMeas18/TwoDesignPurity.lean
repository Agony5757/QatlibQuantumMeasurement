module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.RandMeas18

open scoped BigOperators

noncomputable section

/-! ## The doubled space, the swap operator, and the purity

This file formalizes the second-moment identities underlying the randomized-measurement
protocol of *Statistical correlations between locally randomized measurements*
(1812.02624v1), Sec. II A and Sec. III A/C. The second-moment (two-fold) twirl `Φ^(2)`
of Eq. (19) is taken as the defining property of a finite unitary 2-design
(Eq. (21) with `k = 2`); the identities Eqs. (3), (4), (5), (6) are then proved from it. -/

/-- The two-fold copy `A^⊗2 = A ⊗ A` of a `d × d` matrix, as a matrix indexed by
`Fin d × Fin d`, i.e. an operator on the doubled space `h^⊗2` of Sec. III A. -/
public def twoCopy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * A p.2 q.2

/-- The swap operator `S = W_(1 2)` of Eq. (16) on `h^⊗2`, characterized by
`S |s⟩|s'⟩ = |s'⟩|s⟩`. -/
public def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if q = (p.2, p.1) then 1 else 0

/-- The purity `Tr(ρ^2)` of Eq. (1). -/
public def purity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  Matrix.trace (ρ * ρ)

/-- The occupation probability `P_U(s) = Tr(U ρ U† |s⟩⟨s|)` of Sec. II A, i.e. the
diagonal matrix element `(U ρ U†)_ss`. -/
public def bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (s : Fin d) : ℂ :=
  (U * ρ * Matrix.conjTranspose U) s s

/-- The product `P_U(s) P_U(s')` of two occupation probabilities belonging to one and the
same random unitary `U`, realized as a matrix element on the doubled space `h^⊗2`. -/
public def pairProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (s s' : Fin d) : ℂ :=
  twoCopy (U * ρ * Matrix.conjTranspose U) (s, s') (s, s')

/-- `P_U(s) P_U(s')` is the product of the two Born probabilities (definitional). -/
public theorem pairProb_eq_bornProb_mul {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (s s' : Fin d) :
    pairProb ρ U s s' = bornProb ρ U s * bornProb ρ U s' := by
  simp [pairProb, bornProb, twoCopy]

/-- The ensemble average `E_U[P_U(s) P_U(s')]` of a second-order cross-correlation over the
finite ensemble `E` (the normalized sum over unitaries of Sec. II A and Eq. (21)). -/
public def pairAvg {d : ℕ} {E : Type} [Fintype E] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (U : E → Matrix (Fin d) (Fin d) ℂ) (s s' : Fin d) : ℂ :=
  (Fintype.card E : ℂ)⁻¹ * ∑ i ∈ Finset.univ, pairProb ρ (U i) s s'

/-- The Hamming distance `D[s,s'] = #{i : s_i ≠ s'_i}` between two basis states of a chain of
`n` qudits, as defined after Eq. (5). -/
public def hamDist {n d : ℕ} (s s' : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter (fun i => s i ≠ s' i)).card

/-- The Hamming weight `(-d)^{-D[s,s']}` of Eq. (5), written as a product of local weights
over the sites. -/
public def hamWeight {n : ℕ} (d : ℕ) (s s' : Fin n → Fin d) : ℂ :=
  ∏ i, (if s i = s' i then 1 else -((d : ℂ))⁻¹)

/-- The local Hamming weight `(-d)^{-D}` of a single `d`-level site. -/
public def wt (d : ℕ) (s s' : Fin d) : ℂ := if s = s' then 1 else -((d : ℂ))⁻¹

/-- On equal arguments the Hamming weight equals one. -/
public theorem hamWeight_self {n d : ℕ} (s : Fin n → Fin d) : hamWeight d s s = 1 := by
  simp [hamWeight]

/-- Eq. (5): the Hamming weight is the exponential `(-d)^{-D[s,s']}` of the Hamming
distance. -/
public theorem hamWeight_eq_pow {n d : ℕ} (s s' : Fin n → Fin d) :
    hamWeight d s s' = (-((d : ℂ))⁻¹) ^ hamDist s s' := by
  have h : ∀ i, (if s i = s' i then (1 : ℂ) else -((d : ℂ))⁻¹)
      = (if s i ≠ s' i then -((d : ℂ))⁻¹ else 1) := by
    intro i
    by_cases hh : s i = s' i
    · simp [hh]
    · simp [hh]
  simp only [hamWeight, h, ← Finset.prod_filter, Finset.prod_const, hamDist]

/-! ## The second Rényi entropy and the entanglement criterion of Eq. (2) -/

/-- Eq. (1): the second Rényi entropy `S₂ = -log₂ Tr(ρ²)` as a function of the purity. -/
public def renyi2 (P : ℝ) : ℝ := -(Real.log P / Real.log 2)

/-- Eq. (2): `S₂` is strictly decreasing in the purity, hence `S₂(ρ_A) > S₂(ρ_A∪B)` is
equivalent to `Tr(ρ_A²) < Tr(ρ_A∪B²)`. -/
public theorem renyi2_gt_iff {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    renyi2 P > renyi2 Q ↔ P < Q := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [gt_iff_lt, renyi2, renyi2, neg_lt_neg_iff, div_lt_div_iff_of_pos_right hlog]
  exact Real.log_lt_log_iff hP hQ

/-! ## Dimension side conditions -/

/-- For `2 ≤ d` the complex cast of the local dimension is nonzero. -/
public theorem two_le_cast_ne_zero {d : ℕ} (hd : 2 ≤ d) : (d : ℂ) ≠ 0 := by
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hd
    norm_num at hd
  exact Nat.cast_ne_zero.mpr hd0

/-- For `2 ≤ d` the twirl denominator `d^2 - 1` is nonzero. -/
public theorem two_le_cast_sq_sub_one_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    (d : ℂ) ^ 2 - 1 ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((d : ℝ) - 2)]
  have hne : ((d : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hpos
  have key : ((((d : ℝ) ^ 2 - 1 : ℝ)) : ℂ) = (d : ℂ) ^ 2 - 1 := by
    push_cast
    ring
  intro hcon
  apply hne
  have hzero : ((((d : ℝ) ^ 2 - 1 : ℝ)) : ℂ) = ((0 : ℝ) : ℂ) := by
    rw [key]
    simpa using hcon
  exact Complex.ofReal_inj.mp hzero

/-! ## Multiplicativity of the two-copy construction -/

/-- The two-copy construction is multiplicative. -/
public theorem twoCopy_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    twoCopy (A * B) = twoCopy A * twoCopy B := by
  ext p q
  simp only [twoCopy, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

/-- The two-copy construction commutes with the adjoint. -/
public theorem twoCopy_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    twoCopy (Matrix.conjTranspose A) = Matrix.conjTranspose (twoCopy A) := by
  ext p q
  simp only [twoCopy, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul]
  ring

/-- `U^⊗2 (ρ^⊗2) (U^⊗2)†` in terms of `U ρ U†`, the form in which the two-copy twirl is
applied in the proof of Eq. (5). -/
public theorem twoCopy_three_mul {d : ℕ} (U ρ : Matrix (Fin d) (Fin d) ℂ) :
    twoCopy (U * ρ * Matrix.conjTranspose U)
      = twoCopy U * twoCopy ρ * Matrix.conjTranspose (twoCopy U) := by
  rw [twoCopy_mul, twoCopy_mul, twoCopy_conjTranspose]

/-! ## Traces on the doubled space -/

/-- The trace of `ρ^⊗2` is the square of the trace of `ρ`. -/
public theorem trace_twoCopy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (twoCopy A) = Matrix.trace A * Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, twoCopy, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Diagonal matrix element of the swap operator of Eq. (16). -/
public theorem swapOp_diag {d : ℕ} (s s' : Fin d) :
    swapOp d (s, s') (s, s') = if s = s' then 1 else 0 := by
  by_cases h : s = s'
  · subst h
    simp [swapOp]
  · have hne : (s, s') ≠ (s', s) := by
      intro hh
      exact h (congrArg Prod.fst hh)
    simp [swapOp, h, hne]

/-- Eq. (3): `Tr(ρ^2) = Tr[S (ρ ⊗ ρ)]`, i.e. the purity is the expectation of the swap
operator on two copies of `ρ`. -/
public theorem trace_swap_twoCopy {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (swapOp d * twoCopy ρ) = purity ρ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, twoCopy, Matrix.of_apply,
    purity]
  have hinner : ∀ p : Fin d × Fin d,
      (∑ q : Fin d × Fin d,
        (if q = (p.2, p.1) then (1 : ℂ) else 0) * (ρ q.1 p.1 * ρ q.2 p.2))
        = ρ p.2 p.1 * ρ p.1 p.2 := by
    intro p
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  exact mul_comm (ρ b a) (ρ a b)

/-! ## The two-fold twirl and unitary 2-designs (Eqs. (15), (19), (21)) -/

/-- The two-fold twirl `Φ^(2)` of Eq. (19), written in the equivalent `1`/`S` coefficient
form: the coefficient of the identity `1 = W_(1)(2)` is `(Tr O - Tr(SO)/d)/(d²-1)` and the
coefficient of the swap `S = W_(12)` is `(Tr(SO) - Tr O/d)/(d²-1)`. -/
public def twirlTwo {d : ℕ} (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / ((d : ℂ) ^ 2 - 1)) •
    ((Matrix.trace O) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      + (Matrix.trace (swapOp d * O)) • swapOp d
      - (((d : ℂ)⁻¹) * Matrix.trace O) • swapOp d
      - (((d : ℂ)⁻¹) * Matrix.trace (swapOp d * O)) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))

/-- Eq. (21) with `k = 2`: a finite ensemble of unitaries is a unitary 2-design when its
second-moment twirl `Φ_E^(2)` coincides with the Haar twirl `Φ^(2)` of Eq. (19). The roles
of `U` and `U†` are interchanged with respect to Eq. (21); for a unitary ensemble the two
conventions define the same average. -/
public def IsUnitaryTwoDesign {d : ℕ} {E : Type} [Fintype E]
    (U : E → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    (Fintype.card E : ℂ)⁻¹ •
        (∑ i ∈ Finset.univ, twoCopy (U i) * O * Matrix.conjTranspose (twoCopy (U i)))
      = twirlTwo O

/-- Eqs. (17), (19) and (21): the exact second-moment (twirl) identity for a finite
unitary 2-design, `E_U[U^⊗2 O (U†)^⊗2] = Φ^(2)(O)`. -/
public theorem twoDesign_twirl {d : ℕ} {E : Type} [Fintype E]
    {U : E → Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitaryTwoDesign U)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (Fintype.card E : ℂ)⁻¹ •
        (∑ i ∈ Finset.univ, twoCopy (U i) * O * Matrix.conjTranspose (twoCopy (U i)))
      = twirlTwo O :=
  hU O

/-- The cross-correlation `E_U[P_U(s) P_U(s')]` is the `((s,s'),(s,s'))` matrix element of
the averaged two-copy state `E_U[U^⊗2 ρ^⊗2 (U†)^⊗2]`. -/
public theorem pairAvg_eq_twirlTwo {d : ℕ} {E : Type} [Fintype E]
    {U : E → Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitaryTwoDesign U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (s s' : Fin d) :
    pairAvg ρ U s s' = twirlTwo (twoCopy ρ) (s, s') (s, s') := by
  have h := congrArg (fun M => M (s, s') (s, s')) (hU (twoCopy ρ))
  simp only [Matrix.smul_apply, Matrix.sum_apply] at h
  have hsum : (∑ i ∈ Finset.univ,
        (twoCopy (U i) * twoCopy ρ * Matrix.conjTranspose (twoCopy (U i))) (s, s') (s, s'))
      = ∑ i ∈ Finset.univ, pairProb ρ (U i) s s' := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← twoCopy_three_mul]
    simp [pairProb]
  rw [hsum] at h
  simpa only [pairAvg, smul_eq_mul] using h

/-! ## Evaluating the twirl on `ρ^⊗2` (Eq. (19) with `O = ρ^⊗2`) -/

/-- Eq. (19) evaluated on `O = ρ^⊗2` at a diagonal pair index `(s,s)` with `s = s'`:
using `Tr(ρ^⊗2) = 1` and Eq. (3), the two coefficients become `1 - Tr(ρ²)/d` and
`Tr(ρ²) - 1/d`. -/
public theorem twirlTwo_pair_diag {d : ℕ} (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (htr : Matrix.trace ρ = 1) {s s' : Fin d} (hs : s = s') :
    twirlTwo (twoCopy ρ) (s, s') (s, s')
      = (1 - purity ρ / (d : ℂ) + (purity ρ - ((d : ℂ))⁻¹)) * ((d : ℂ) ^ 2 - 1)⁻¹ := by
  have hd0 : (d : ℂ) ≠ 0 := two_le_cast_ne_zero hd
  have hD : (d : ℂ) ^ 2 - 1 ≠ 0 := two_le_cast_sq_sub_one_ne_zero hd
  have h1 : Matrix.trace (twoCopy ρ) = 1 := by rw [trace_twoCopy, htr]; ring
  have h2 : Matrix.trace (swapOp d * twoCopy ρ) = purity ρ := trace_swap_twoCopy ρ
  have hone : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (s, s') (s, s') = 1 := by
    simp
  simp only [twirlTwo, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, h1, h2, hone,
    swapOp_diag]
  simp [hs]
  field_simp [hd0, hD]
  ring

/-- Eq. (19) evaluated on `O = ρ^⊗2` at an off-diagonal pair index `(s,s')` with `s ≠ s'`:
the swap term vanishes and only the coefficient `1 - Tr(ρ²)/d` survives. -/
public theorem twirlTwo_pair_off {d : ℕ} (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (htr : Matrix.trace ρ = 1) {s s' : Fin d} (hs : s ≠ s') :
    twirlTwo (twoCopy ρ) (s, s') (s, s')
      = (1 - purity ρ / (d : ℂ)) * ((d : ℂ) ^ 2 - 1)⁻¹ := by
  have hd0 : (d : ℂ) ≠ 0 := two_le_cast_ne_zero hd
  have hD : (d : ℂ) ^ 2 - 1 ≠ 0 := two_le_cast_sq_sub_one_ne_zero hd
  have h1 : Matrix.trace (twoCopy ρ) = 1 := by rw [trace_twoCopy, htr]; ring
  have h2 : Matrix.trace (swapOp d * twoCopy ρ) = purity ρ := trace_swap_twoCopy ρ
  have hone : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (s, s') (s, s') = 1 := by
    simp
  simp only [twirlTwo, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, h1, h2, hone,
    swapOp_diag]
  simp [hs]
  field_simp [hd0, hD]

/-- The diagonal cross-correlations `E_U[P_U(s)^2]` of a unitary 2-design in closed form. -/
public theorem pairAvg_eq_diag {d : ℕ} (hd : 2 ≤ d) {E : Type} [Fintype E]
    {U : E → Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitaryTwoDesign U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : Matrix.trace ρ = 1) (s : Fin d) :
    pairAvg ρ U s s
      = (1 - purity ρ / (d : ℂ) + (purity ρ - ((d : ℂ))⁻¹)) * ((d : ℂ) ^ 2 - 1)⁻¹ := by
  rw [pairAvg_eq_twirlTwo hU ρ s s]
  exact twirlTwo_pair_diag hd ρ htr rfl

/-- The off-diagonal cross-correlations `E_U[P_U(s) P_U(s')]` of a unitary 2-design in
closed form. -/
public theorem pairAvg_eq_off {d : ℕ} (hd : 2 ≤ d) {E : Type} [Fintype E]
    {U : E → Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitaryTwoDesign U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : Matrix.trace ρ = 1) {s s' : Fin d}
    (hs : s ≠ s') :
    pairAvg ρ U s s' = (1 - purity ρ / (d : ℂ)) * ((d : ℂ) ^ 2 - 1)⁻¹ := by
  rw [pairAvg_eq_twirlTwo hU ρ s s']
  simpa using twirlTwo_pair_off hd ρ htr hs

/-- The closed form of a single second-order cross-correlation of a unitary 2-design
(Eq. (19) with `O = ρ^⊗2`), written with an indicator for the diagonal. -/
public theorem pairAvg_eq {d : ℕ} (hd : 2 ≤ d) {E : Type} [Fintype E]
    {U : E → Matrix (Fin d) (Fin d) ℂ} (hU : IsUnitaryTwoDesign U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : Matrix.trace ρ = 1) (s s' : Fin d) :
    pairAvg ρ U s s'
      = (1 - purity ρ / (d : ℂ) + (purity ρ - ((d : ℂ))⁻¹) * (if s = s' then 1 else 0))
        * ((d : ℂ) ^ 2 - 1)⁻¹ := by
  by_cases h : s = s'
  · subst h
    simp only [↓reduceIte, mul_one]
    exact pairAvg_eq_diag hd hU ρ htr s
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    exact pairAvg_eq_off hd hU ρ htr h
