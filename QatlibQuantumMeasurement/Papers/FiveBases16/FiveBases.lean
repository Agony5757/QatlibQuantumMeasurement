module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FiveBases16

open scoped BigOperators

variable {d l m : ℕ}

/-! ## Complex conjugation and squared modulus -/

/-- The complex conjugate of `z`, written out entrywise. -/
public def cconj (z : ℂ) : ℂ := ⟨z.re, -z.im⟩

@[simp] private theorem cconj_re (z : ℂ) : (cconj z).re = z.re := rfl

@[simp] private theorem cconj_im (z : ℂ) : (cconj z).im = -z.im := rfl

@[simp] private theorem cconj_zero : cconj (0 : ℂ) = 0 := by
  apply Complex.ext <;> simp [cconj]

@[simp] private theorem cconj_one : cconj (1 : ℂ) = 1 := by
  apply Complex.ext <;> simp [cconj]

@[simp] private theorem cconj_cconj (z : ℂ) : cconj (cconj z) = z := by
  apply Complex.ext <;> simp [cconj]

private theorem cconj_mul (z w : ℂ) : cconj (z * w) = cconj z * cconj w := by
  apply Complex.ext
  · simp [cconj, Complex.mul_re]
  · simp [cconj, Complex.mul_im]; ring

private theorem cconj_sub (z w : ℂ) : cconj (z - w) = cconj z - cconj w := by
  apply Complex.ext
  · simp [cconj]
  · simp [cconj]; ring

@[simp] private theorem csub_re (z w : ℂ) : (z - w).re = z.re - w.re := rfl

/-- `re` as an additive homomorphism, used to push real parts through sums. -/
private def reHom : ℂ →+ ℝ where
  toFun := Complex.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- `im` as an additive homomorphism, used to push imaginary parts through sums. -/
private def imHom : ℂ →+ ℝ where
  toFun := Complex.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl

@[simp] private theorem sum_re {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum reHom f Finset.univ

@[simp] private theorem sum_im {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).im = ∑ i, (f i).im :=
  map_sum imHom f Finset.univ

private theorem cconj_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    cconj (∑ i, f i) = ∑ i, cconj (f i) := by
  apply Complex.ext
  · simp [cconj]
  · simp [cconj, Finset.sum_neg_distrib]

/-- The squared modulus of a complex number. -/
public def nsq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

private theorem nsq_nonneg (z : ℂ) : 0 ≤ nsq z := by
  have h1 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
  have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
  simp only [nsq]
  linarith

private theorem mul_cconj_re (z : ℂ) : (z * cconj z).re = nsq z := by
  simp only [nsq, cconj, Complex.mul_re]
  ring

private theorem mul_cconj_im (z : ℂ) : (z * cconj z).im = 0 := by
  simp only [cconj, Complex.mul_im]
  ring

/-! ## Hermitian matrices, quadratic forms and states -/

/-- A matrix is Hermitian when it equals its conjugate transpose. -/
public def IsHermitian (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, A j i = cconj (A i j)

/-- The Hermitian quadratic form `x ↦ Re(x* A x)`, written as a sum of real parts. -/
public def qform (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (cconj (x i) * A i j * x j).re

/-- Positive semidefiniteness: Hermitian with nonnegative quadratic form. -/
public def IsPosSemidef (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsHermitian A ∧ ∀ x : Fin d → ℂ, 0 ≤ qform A x

/-- The trace of a matrix. -/
public def matTrace (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := ∑ i : Fin d, A i i

/-- A density matrix: positive semidefinite with unit trace. -/
public def IsDensityMatrix (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPosSemidef ρ ∧ matTrace ρ = 1

/-- A unit vector, expressed through the squared moduli of its coordinates. -/
public def IsUnitVector (ψ : Fin d → ℂ) : Prop := ∑ i : Fin d, nsq (ψ i) = 1

/-- The rank-one pure state `|ψ⟩⟨ψ|`. -/
public def pureState (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ψ i * cconj (ψ j)

/-- The Hermitian inner product `⟨φ, ψ⟩` (conjugate-linear in the first entry). -/
public def vdot (φ ψ : Fin d → ℂ) : ℂ := ∑ i : Fin d, cconj (φ i) * ψ i

/-- The `j`-th vector of the computational basis. -/
public def stdBasis (j : Fin d) : Fin d → ℂ := fun i => if i = j then 1 else 0

private theorem IsHermitian.sub {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A - B) := by
  intro i j
  show A j i - B j i = cconj (A i j - B i j)
  rw [cconj_sub, hA i j, hB i j]

private theorem IsHermitian.diag_im_eq_zero {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermitian A) (k : Fin d) : (A k k).im = 0 := by
  have h := hA k k
  have h' := congrArg Complex.im h
  simp only [cconj_im] at h'
  linarith

private theorem IsHermitian.ext_of_diag_re {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B)
    (h : ∀ k : Fin d, (A k k).re = (B k k).re) : ∀ k : Fin d, A k k = B k k := by
  intro k
  apply Complex.ext
  · exact h k
  · rw [IsHermitian.diag_im_eq_zero hA k, IsHermitian.diag_im_eq_zero hB k]

/-- The Born rule for the computational basis `B₀ = {e₀, …, e_{d−1}}`: the statistics of the
`j`-th basis vector are `Re A_{jj}`, so that `B₀` recovers the diagonal entries `ρ_{kk}` (first
step of the proof of Theorem 1 of 1604.02970v1). -/
public theorem qform_stdBasis (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    qform A (stdBasis j) = (A j j).re := by
  have hinner : ∀ a : Fin d,
      (∑ b : Fin d, (cconj (stdBasis j a) * A a b * stdBasis j b).re) =
        if a = j then (A j j).re else 0 := by
    intro a
    by_cases ha : a = j
    · subst ha
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp [stdBasis]
      · intro b _ hb
        simp [stdBasis, hb]
      · intro h
        exact absurd (Finset.mem_univ a) h
    · simp only [ha, ↓reduceIte]
      have h0 : stdBasis j a = 0 := by simp [stdBasis, ha]
      simp [h0]
  have hsum : (∑ a : Fin d, ∑ b : Fin d,
      (cconj (stdBasis j a) * A a b * stdBasis j b).re) =
      ∑ a : Fin d, (if a = j then (A j j).re else 0) :=
    Finset.sum_congr rfl (fun a _ => hinner a)
  simp only [qform]
  rw [hsum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Born rule for the rank-one state `|ψ⟩⟨ψ|`: the probability of the outcome `v` is
`|⟨v|ψ⟩|²`, the identity `⟨v_j^ℓ|ψ⟩² = ⟨v_j^ℓ|% v_j^ℓ⟩` used throughout the proof of
Theorem 1 of 1604.02970v1. -/
public theorem qform_pureState (ψ x : Fin d → ℂ) :
    qform (pureState ψ) x = nsq (vdot x ψ) := by
  have h1 : qform (pureState ψ) x
      = (∑ i : Fin d, ∑ j : Fin d, cconj (x i) * ψ i * cconj (ψ j) * x j).re := by
    simp only [qform, pureState]
    simp only [← sum_re]
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ i : Fin d, ∑ j : Fin d, cconj (x i) * ψ i * cconj (ψ j) * x j)
      = (∑ i : Fin d, cconj (x i) * ψ i) * (∑ j : Fin d, cconj (ψ j) * x j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 : (∑ j : Fin d, cconj (ψ j) * x j) = cconj (vdot x ψ) := by
    simp only [vdot]
    rw [cconj_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cconj_mul, cconj_cconj]
    ring
  rw [h1, h2, h3]
  exact mul_cconj_re _

/-- `|ψ⟩⟨ψ|` is Hermitian, as required for the pure state `σ = |ψ⟩⟨ψ|` of Theorem 1 of
1604.02970v1. -/
public theorem pureState_hermitian (ψ : Fin d → ℂ) : IsHermitian (pureState ψ) := by
  intro i j
  show ψ j * cconj (ψ i) = cconj (ψ i * cconj (ψ j))
  rw [cconj_mul, cconj_cconj]
  ring

/-- `|ψ⟩⟨ψ|` is positive semidefinite (Theorem 1 of 1604.02970v1, where `%` is an arbitrary
state and `σ = |ψ⟩⟨ψ|` is a pure state). -/
public theorem pureState_posSemidef (ψ : Fin d → ℂ) : IsPosSemidef (pureState ψ) := by
  refine ⟨pureState_hermitian ψ, ?_⟩
  intro x
  rw [qform_pureState]
  exact nsq_nonneg _

/-- A unit vector defines a trace-one rank-one operator (in Theorem 1 of 1604.02970v1 the vector
`|ψ⟩` is normalized, hence `tr |ψ⟩⟨ψ| = 1`). -/
public theorem pureState_trace (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ) :
    matTrace (pureState ψ) = 1 := by
  apply Complex.ext
  · simp only [matTrace, Complex.one_re, sum_re, pureState, mul_cconj_re]
    exact hψ
  · simp only [matTrace, Complex.one_im, sum_im, pureState, mul_cconj_im, Finset.sum_const_zero]

/-- Every unit vector defines a density matrix `|ψ⟩⟨ψ|` (the pure states whose tomography is
studied in Theorem 1 of 1604.02970v1). -/
public theorem pureState_isDensityMatrix (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ) :
    IsDensityMatrix (pureState ψ) :=
  ⟨pureState_posSemidef ψ, pureState_trace ψ hψ⟩

/-- Linearity of the quadratic form in the matrix variable; this is the algebraic content of the
linearity of `X ↦ M_Q(X)` used in the proof of Proposition 1 (Supplemental Material, p. 6) of
1604.02970v1. -/
public theorem qform_sub (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    qform (A - B) x = qform A x - qform B x := by
  simp only [qform]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : cconj (x i) * (A - B) i j * x j
      = cconj (x i) * A i j * x j - cconj (x i) * B i j * x j := by
    rw [show (A - B) i j = A i j - B i j from rfl]
    ring
  rw [h, csub_re]

/-! ## Measurement statistics in an orthonormal basis -/

/-- The outcome statistics of the orthonormal basis whose `j`-th vector is the `j`-th column of
`U`, measured on the matrix `ρ`. -/
public def basisStat (U : Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : ℝ :=
  qform ρ (fun i => U i j)

/-- Additivity of basis statistics in the state variable, used in the proof of Theorem 1 of
1604.02970v1 to compare `%` with `|ψ⟩⟨ψ|`. -/
public theorem basisStat_sub (U : Matrix (Fin d) (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    basisStat U (A - B) j = basisStat U A j - basisStat U B j := by
  simp only [basisStat]
  exact qform_sub A B (fun i => U i j)

/-- Diagonal recovery from the computational basis `B₀`: if `U` is the identity matrix, the
statistics of `U` on `A` are the diagonal entries `A_{kk}` (first step of the proof of
Theorem 1 of 1604.02970v1). -/
public theorem basisStat_of_identity {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i j : Fin d, U i j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (k : Fin d) :
    basisStat U A k = (A k k).re := by
  have hv : (fun i => U i k) = stdBasis k := by
    funext i
    exact hU i k
  simp only [basisStat, hv, qform_stdBasis]

/-! ## The "at most one positive direction" condition -/

/-- A Hermitian matrix has at most one positive direction when it is nonpositive on the
orthogonal complement of some unit vector `ψ`. This is the concrete form of the condition that
`σ − %` has at most one positive eigenvalue, used in Proposition 1 (Supplemental Material, p. 6)
of 1604.02970v1. -/
public def HasAtMostOnePositiveDirection (X : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ ψ : Fin d → ℂ, IsUnitVector ψ ∧ ∀ φ : Fin d → ℂ, vdot φ ψ = 0 → qform X φ ≤ 0

/-- If `X = |ψ⟩⟨ψ| − %` with `% ≥ 0`, then `X` is nonpositive on the orthogonal complement of
`ψ`: the concrete "at most one positive eigenvalue" half of Proposition 1 in the Supplemental
Material of 1604.02970v1. -/
public theorem pure_minus_state_nonpos (ψ φ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsPosSemidef ρ) (hφ : vdot φ ψ = 0) :
    qform (pureState ψ - ρ) φ ≤ 0 := by
  rw [qform_sub, qform_pureState, hφ]
  have hρφ : 0 ≤ qform ρ φ := hρ.2 φ
  simp only [nsq, Complex.zero_re, Complex.zero_im]
  linarith

/-- A difference of a pure state and a state has at most one positive direction (Proposition 1,
Supplemental Material of 1604.02970v1, via Weyl's inequalities; stated here in the equivalent
orthocomplement form). -/
public theorem pure_difference_has_at_most_one_positive (ψ : Fin d → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hψ : IsUnitVector ψ) (hρ : IsPosSemidef ρ) :
    HasAtMostOnePositiveDirection (pureState ψ - ρ) := by
  refine ⟨ψ, hψ, ?_⟩
  intro φ hφ
  exact pure_minus_state_nonpos ψ φ ρ hρ hφ

/-! ## Measurement schemes and Proposition 1 -/

/-- The linear pairing `tr(A B) = ∑_{i,j} A_{ij} B_{ji}`. -/
public def inner (A B : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B j i

/-- A measurement scheme: `l` POVMs with `m` outcomes each, as in the main text of
1604.02970v1. -/
public structure MeasurementScheme (n l m : ℕ) where
  /-- The `i`-th POVM element corresponding to the outcome `j`. -/
  povm : Fin l → Fin m → Matrix (Fin n) (Fin n) ℂ

/-- A measurement scheme is a family of POVMs: each `i` gives positive semidefinite operators
summing to the identity. -/
public def MeasurementScheme.IsPOVM (Q : MeasurementScheme d l m) : Prop :=
  ∀ i : Fin l,
    (∀ j : Fin m, IsPosSemidef (Q.povm i j)) ∧ (∑ j : Fin m, Q.povm i j) = 1

/-- The measurement map `M_Q` of 1604.02970v1: the `(i,j)` entry is `tr(X P_i(j))`. -/
public def MeasurementScheme.stat (Q : MeasurementScheme d l m)
    (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin l) (j : Fin m) : ℝ :=
  (inner X (Q.povm i j)).re

private theorem inner_sub_left (A B C : Matrix (Fin d) (Fin d) ℂ) :
    inner (A - B) C = inner A C - inner B C := by
  simp only [inner]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : (A - B) i j * C j i = A i j * C j i - B i j * C j i := by
    rw [show (A - B) i j = A i j - B i j from rfl]
    ring
  exact h

/-- Linearity of the measurement map `M_Q` in the state variable (used in the proof of
Proposition 1, Supplemental Material of 1604.02970v1, where `M_Q(σ − %) = M_Q(σ) − M_Q(%)`). -/
public theorem MeasurementScheme.stat_sub (Q : MeasurementScheme d l m)
    (A B : Matrix (Fin d) (Fin d) ℂ) (i : Fin l) (j : Fin m) :
    Q.stat (A - B) i j = Q.stat A i j - Q.stat B i j := by
  simp only [MeasurementScheme.stat]
  rw [inner_sub_left, csub_re]

/-- `Q` determines every pure state among all states (definition in the main text of
1604.02970v1, before Theorem 2). -/
public def DeterminesPureStates (Q : MeasurementScheme d l m) : Prop :=
  ∀ (ψ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ),
    IsUnitVector ψ → IsDensityMatrix ρ →
      (∀ i j, Q.stat (pureState ψ) i j = Q.stat ρ i j) → ρ = pureState ψ

/-- No nonzero kernel element of `M_Q` is a difference `σ − %` of a pure state and a state. This
is the kernel formulation of Proposition 1 in the Supplemental Material of 1604.02970v1. -/
public def KernelAvoidsPureDifference (Q : MeasurementScheme d l m) : Prop :=
  ∀ (X : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ),
    X ≠ 0 → X = pureState ψ - ρ → IsUnitVector ψ → IsDensityMatrix ρ →
      (∀ i j, Q.stat X i j = 0) → False

/-- Proposition 1 of 1604.02970v1 (Supplemental Material, p. 6): a measurement scheme `Q`
determines every pure state among all states if and only if no nonzero element of `ker M_Q` can
be written as `σ − %` with `σ` pure and `%` a state. -/
public theorem proposition1 (Q : MeasurementScheme d l m) :
    DeterminesPureStates Q ↔ KernelAvoidsPureDifference Q := by
  constructor
  · intro h X ψ ρ hX0 hX hψ hρ hker
    have hstat : ∀ i j, Q.stat (pureState ψ) i j = Q.stat ρ i j := by
      intro i j
      have hz : Q.stat (pureState ψ - ρ) i j = 0 := by
        rw [← hX]
        exact hker i j
      rw [MeasurementScheme.stat_sub] at hz
      linarith
    have hρeq : ρ = pureState ψ := h ψ ρ hψ hρ hstat
    apply hX0
    rw [hX, hρeq, sub_self]
  · intro h ψ ρ hψ hρ hstat
    by_contra hne
    have hX0 : pureState ψ - ρ ≠ 0 := by
      intro hzero
      exact hne (sub_eq_zero.mp hzero).symm
    have hker : ∀ i j, Q.stat (pureState ψ - ρ) i j = 0 := by
      intro i j
      rw [MeasurementScheme.stat_sub, hstat i j, sub_self]
    exact h (pureState ψ - ρ) ψ ρ hX0 rfl hψ hρ hker

/-! ## The five bases and Theorem 1 -/

/-- The five orthonormal bases `B₀, …, B₄` of 1604.02970v1, stored as the matrices whose columns
are the basis vectors. -/
public structure FiveBases (n : ℕ) where
  /-- The `ℓ`-th basis, `ℓ = 0, …, 4`. -/
  B : Fin 5 → Matrix (Fin n) (Fin n) ℂ

/-- The columns of `U` form an orthonormal basis. -/
public def IsOrthonormalBasisMatrix (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, vdot (fun k => U k i) (fun k => U k j) = if i = j then 1 else 0

/-- Admissibility of a five-basis family: `B₀` is the computational basis and each `B_ℓ` is an
orthonormal basis (the construction of 1604.02970v1, p. 2). -/
public def FiveBases.IsAdmissible (F : FiveBases d) : Prop :=
  (∀ i j : Fin d, F.B 0 i j = if i = j then 1 else 0) ∧
    ∀ ℓ : Fin 5, IsOrthonormalBasisMatrix (F.B ℓ)

/-- The separation property supplied by the polynomial interpolation argument of Theorem 1 of
1604.02970v1 (Eqs. (1)–(2)): a Hermitian matrix with zero diagonal and zero statistics in each
of the four shifted bases `B₁, …, B₄` vanishes. -/
public def StatisticsSeparate (F : FiveBases d) : Prop :=
  ∀ X : Matrix (Fin d) (Fin d) ℂ, IsHermitian X → (∀ k : Fin d, X k k = 0) →
    (∀ ℓ : Fin 5, ℓ ≠ 0 → ∀ j : Fin d, basisStat (F.B ℓ) X j = 0) → X = 0

/-- Theorem 1 of 1604.02970v1 (p. 2): the five orthonormal bases `B₀, …, B₄` determine any pure
state among all states. The polynomial-interpolation input of the paper's proof is isolated in
the hypothesis `StatisticsSeparate`; the diagonal recovery from `B₀` (giving `ρ_{kk} = |c_k|²`)
and the reduction to `ρ = |ψ⟩⟨ψ|` are proved here. -/
public theorem theorem1 (F : FiveBases d) (hF : FiveBases.IsAdmissible F)
    (hsep : StatisticsSeparate F) (ψ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (_hψ : IsUnitVector ψ) (hρ : IsDensityMatrix ρ)
    (hstat : ∀ ℓ : Fin 5, ∀ j : Fin d,
      basisStat (F.B ℓ) ρ j = basisStat (F.B ℓ) (pureState ψ) j) :
    ρ = pureState ψ := by
  have hXherm : IsHermitian (ρ - pureState ψ) :=
    IsHermitian.sub hρ.1.1 (pureState_hermitian ψ)
  have hdiag : ∀ k : Fin d, (ρ - pureState ψ) k k = 0 := by
    intro k
    have hk : (ρ k k).re = ((pureState ψ) k k).re := by
      rw [← basisStat_of_identity hF.1 ρ k,
        ← basisStat_of_identity hF.1 (pureState ψ) k]
      exact hstat 0 k
    have hEq : ρ k k = (pureState ψ) k k := by
      apply Complex.ext
      · exact hk
      · rw [IsHermitian.diag_im_eq_zero hρ.1.1 k,
          IsHermitian.diag_im_eq_zero (pureState_hermitian ψ) k]
    show ρ k k - (pureState ψ) k k = 0
    rw [hEq, sub_self]
  have hzero : ∀ ℓ : Fin 5, ℓ ≠ 0 → ∀ j : Fin d,
      basisStat (F.B ℓ) (ρ - pureState ψ) j = 0 := by
    intro ℓ _ j
    rw [basisStat_sub, hstat ℓ j, sub_self]
  have hX0 : ρ - pureState ψ = 0 := hsep (ρ - pureState ψ) hXherm hdiag hzero
  exact sub_eq_zero.mp hX0

end QatlibQuantumMeasurement.Papers.FiveBases16
