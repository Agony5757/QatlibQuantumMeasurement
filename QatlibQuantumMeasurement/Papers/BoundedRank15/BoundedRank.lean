module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.StrictComplete

/-!
# Informational completeness in bounded-rank quantum-state tomography

Formalization of Definitions 1 and 2, of Proposition 1, and of the rank-one
principal-submatrix completion identities of Eq. (23) in

* C. H. Baldwin, I. H. Deutsch and A. Kalev,
  *Informational completeness in bounded-rank quantum-state tomography*,
  arXiv:1510.02736v1 [quant-ph], 9 Oct 2015.

Density matrices are complex matrices indexed by `Fin d`. An element-probing POVM (EP-POVM)
is modelled by the set `S` of density-matrix entries that its outcome probabilities determine
algebraically.
-/

set_option autoImplicit false

@[expose] public section

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.BoundedRank15

/-! ## Density matrices and bounded-rank states (Sec. II) -/

/-- The set `S = {ρ : ρ ≥ 0, Tr ρ = 1}` of density matrices on a `d`-dimensional system,
1510.02736v1, Sec. II. -/
public def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsHermitian ρ ∧ Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1

/-- Bounded rank: `ρ` factors as `A * B` with `A` of size `d × r` and `B` of size `r × d`,
which over a field is equivalent to `Matrix.rank ρ ≤ r`. This is the condition
`Rank(ρ) ≤ r` defining the set `Sᵣ` of 1510.02736v1, Sec. II. -/
public def HasRankAtMost {d : ℕ} (r : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ A : Matrix (Fin d) (Fin r) ℂ, ∃ B : Matrix (Fin r) (Fin d) ℂ, ρ = A * B

/-- The set `Sᵣ = {ρ : ρ ≥ 0, Tr ρ = 1, Rank ρ ≤ r}` of bounded-rank states,
1510.02736v1, Sec. II. -/
public def BoundedRankState {d : ℕ} (r : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsDensityMatrix ρ ∧ HasRankAtMost r ρ

/-- `Sᵣ ⊆ S`: a bounded-rank state is a density matrix, 1510.02736v1, Sec. II. -/
public theorem isDensityMatrix_of_boundedRankState {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (h : BoundedRankState r ρ) : IsDensityMatrix ρ := h.1

/-! ## Rank-r complete and rank-r strictly-complete POVMs (Definitions 1 and 2) -/

/-- Definition 1 of 1510.02736v1, Eq. (3): a POVM `E` is rank-`r` complete if no two distinct
states `ρ, σ ∈ Sᵣ` produce the same outcome probabilities `Tr(E_μ ρ)`. -/
public def RankRComplete {d : ℕ} {μ : Type*} (E : μ → Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : Prop :=
  ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
    BoundedRankState r ρ → BoundedRankState r σ → ρ ≠ σ →
      ∃ a : μ, Matrix.trace (E a * ρ) ≠ Matrix.trace (E a * σ)

/-- Definition 2 of 1510.02736v1, Eq. (11): a POVM `E` is rank-`r` strictly complete if no
state `ρ ∈ Sᵣ` and density matrix `σ` with `ρ ≠ σ` produce the same outcome probabilities. -/
public def RankRStrictlyComplete {d : ℕ} {μ : Type*}
    (E : μ → Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : Prop :=
  ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
    BoundedRankState r ρ → IsDensityMatrix σ → ρ ≠ σ →
      ∃ a : μ, Matrix.trace (E a * ρ) ≠ Matrix.trace (E a * σ)

/-- Eq. (11) implies Eq. (3): every rank-`r` strictly-complete POVM is rank-`r` complete, as
noted immediately below Definition 2 of 1510.02736v1. -/
public theorem rankRComplete_of_rankRStrictlyComplete {d : ℕ} {μ : Type*}
    {E : μ → Matrix (Fin d) (Fin d) ℂ} {r : ℕ}
    (h : RankRStrictlyComplete E r) : RankRComplete E r := by
  intro ρ σ hρ hσ hne
  exact h ρ σ hρ (isDensityMatrix_of_boundedRankState hσ) hne

/-! ## Element-probing POVMs (Sec. II and Sec. III A) -/

/-- The measurement record of an element-probing POVM: `S` is the set of entries of the
density matrix that the outcome probabilities determine algebraically, and two matrices agree
on the record when they coincide on `S` (1510.02736v1, Sec. II). -/
public def SameOn {d : ℕ} (S : Set (Fin d × Fin d)) (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ p ∈ S, ρ p.1 p.2 = σ p.1 p.2

/-- Definition 1, Eq. (3), for an EP-POVM with measured entries `S`: the record `S`
distinguishes any two distinct states in `Sᵣ` (1510.02736v1, Sec. III A). -/
public def EPRankRComplete {d : ℕ} (S : Set (Fin d × Fin d)) (r : ℕ) : Prop :=
  ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
    BoundedRankState r ρ → BoundedRankState r σ → SameOn S ρ σ → ρ = σ

/-- Definition 2, Eq. (11), for an EP-POVM with measured entries `S`: the record `S`
distinguishes a state in `Sᵣ` from every other density matrix (1510.02736v1, Sec. IV). -/
public def EPRankRStrictlyComplete {d : ℕ} (S : Set (Fin d × Fin d)) (r : ℕ) : Prop :=
  ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
    BoundedRankState r ρ → IsDensityMatrix σ → SameOn S ρ σ → ρ = σ

/-- Eq. (11) implies Eq. (3) for EP-POVMs: strict completeness on a measured set `S` implies
completeness on `S` (1510.02736v1, Sec. IV). -/
public theorem epRankRComplete_of_epRankRStrictlyComplete {d : ℕ} {S : Set (Fin d × Fin d)}
    {r : ℕ} (h : EPRankRStrictlyComplete S r) : EPRankRComplete S r := by
  intro ρ σ hρ hσ hsame
  exact h ρ σ hρ (isDensityMatrix_of_boundedRankState hσ) hsame

/-! ## Rank-one matrix completion: Eq. (23) -/

/-- The vanishing of all `2 × 2` minors of `ρ`, the entry-wise form of `Rank ρ ≤ 1` that
underlies the rank-one completion identities of Eq. (23) in 1510.02736v1. -/
public def RankOneMinors {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j k l : Fin d, ρ i j * ρ k l = ρ i l * ρ k j

/-- Eq. (23) of 1510.02736v1, first identity, in bilinear form: for a rank-one matrix `ρ`,
`ρ_{ij} ρ_{ji} = ρ_{ii} ρ_{jj}`; for Hermitian `ρ`, where `ρ_{ji} = star ρ_{ij}`, this is the
`2 × 2` principal-submatrix identity `|ρ_{ij}|² = ρ_{ii} ρ_{jj}`. -/
public theorem eq23_mul_comm {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : RankOneMinors ρ)
    (i j : Fin d) : ρ i j * ρ j i = ρ i i * ρ j j :=
  h i j j i

/-- Eq. (23) of 1510.02736v1, second identity, in bilinear form: for a rank-one matrix `ρ`,
`ρ_{ik} ρ_{jj} = ρ_{ij} ρ_{jk}`, i.e. `ρ_{ik} = ρ_{ij} ρ_{jk} / ρ_{jj}` when `ρ_{jj} ≠ 0`. -/
public theorem eq23_three_point {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : RankOneMinors ρ)
    (i j k : Fin d) : ρ i k * ρ j j = ρ i j * ρ j k :=
  h i k j j

/-- Eq. (23) of 1510.02736v1, division form: for a rank-one matrix `ρ` with `ρ_{jj} ≠ 0`, the
unmeasured corner `ρ_{ik}` is determined by the measured entries `ρ_{ij}`, `ρ_{jk}` and
`ρ_{jj}`, namely `ρ_{ik} = ρ_{ij} ρ_{jk} / ρ_{jj}`. -/
public theorem eq23_div {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : RankOneMinors ρ)
    {i j k : Fin d} (hjj : ρ j j ≠ 0) : ρ i k = ρ i j * ρ j k / ρ j j := by
  rw [eq_div_iff hjj]
  exact eq23_three_point h i j k

/-- Eq. (23) of 1510.02736v1, modulus form: for a rank-one Hermitian matrix `ρ` whose
diagonal entries are the real numbers `ρ_{ii} = a` and `ρ_{jj} = b` (positive in the
application of the paper), the off-diagonal element satisfies the `2 × 2` principal-submatrix
identity `|ρ_{ij}|² = ρ_{ii} ρ_{jj}`. -/
public theorem eq23_normSq {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : RankOneMinors ρ)
    {i j : Fin d} (hHerm : ρ j i = star (ρ i j)) {a b : ℝ}
    (hii : ρ i i = (a : ℂ)) (hjj : ρ j j = (b : ℂ)) :
    Complex.normSq (ρ i j) = a * b := by
  have h1 : ρ i j * ρ j i = ρ i i * ρ j j := eq23_mul_comm h i j
  rw [hHerm, hii, hjj] at h1
  have h2 : ρ i j * star (ρ i j) = ((Complex.normSq (ρ i j) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [h2] at h1
  have h3 : ((Complex.normSq (ρ i j) : ℝ) : ℂ) = ((a * b : ℝ) : ℂ) := by
    rw [h1, Complex.ofReal_mul]
  exact Complex.ofReal_injective h3

/-- Eq. (23) of 1510.02736v1, uniqueness of the completion: two rank-one matrices that agree
on the measured entries `ρ_{ij}`, `ρ_{jk}` and on the diagonal entry `ρ_{jj} ≠ 0` agree on the
unmeasured corner `ρ_{ik}`, so the unmeasured corner is uniquely determined. -/
public theorem eq23_completion_unique {d : ℕ} {ρ ρ' : Matrix (Fin d) (Fin d) ℂ}
    (h : RankOneMinors ρ) (h' : RankOneMinors ρ') {i j k : Fin d}
    (hjj : ρ j j ≠ 0) (hjj' : ρ' j j ≠ 0)
    (hij : ρ i j = ρ' i j) (hjk : ρ j k = ρ' j k) (hdiag : ρ j j = ρ' j j) :
    ρ i k = ρ' i k := by
  rw [eq23_div h (i := i) (j := j) (k := k) hjj,
    eq23_div h' (i := i) (j := j) (k := k) hjj', hij, hjk, hdiag]

/-- Eq. (23) of 1510.02736v1 in the `3 × 3` principal submatrix spanned by the indices
`0, 1, 2`: for a rank-one matrix the unmeasured corner `ρ_{02}` is determined by the measured
entries `ρ_{01}`, `ρ_{12}` and `ρ_{11}`, namely `ρ_{02} = ρ_{01} ρ_{12} / ρ_{11}`. -/
public theorem eq23_corner_fin3 (ρ : Matrix (Fin 3) (Fin 3) ℂ) (h : RankOneMinors ρ)
    (h11 : ρ 1 1 ≠ 0) : ρ 0 2 = ρ 0 1 * ρ 1 2 / ρ 1 1 :=
  eq23_div h (i := 0) (j := 1) (k := 2) h11

/-- Eqs. (5) and (7) of 1510.02736v1 in the `2 × 2` case: if the `2 × 2` principal submatrix
`![![A, B], ![C, D]]` has nonzero top-left entry `A ≠ 0` and vanishing Schur complement,
i.e. `A * D = B * C` (`Rank M = Rank A = 1`), then the unmeasured corner is fixed by
`D = B * C / A`. -/
public theorem eq23_schur_complement_two {A B C D : ℂ} (hA : A ≠ 0) (hdet : A * D = B * C) :
    D = B * C / A := by
  rw [eq_div_iff hA, ← mul_comm A D]
  exact hdet

/-! ## Proposition 1: rank-r completeness plus diagonal measurements implies strict
completeness -/

/-- The Schur-complement witness of Proposition 1, 1510.02736v1, Eqs. (14)–(17): every
density matrix `σ` that reproduces the measured entries `S` of a rank-`r` state `ρ` differs
from `ρ` by a positive semidefinite matrix `V` supported on the unmeasured entries, namely the
Schur complement `σ/A` of Eq. (15). -/
public def HasSchurWitness {d : ℕ} (S : Set (Fin d × Fin d)) (r : ℕ) : Prop :=
  ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
    BoundedRankState r ρ → IsDensityMatrix σ → SameOn S ρ σ →
      ∃ V : Matrix (Fin d) (Fin d) ℂ,
        Matrix.PosSemidef V ∧ (∀ p ∈ S, V p.1 p.2 = 0) ∧ σ = ρ + V

/-- The Schur/PSD zero-diagonal property used in Eq. (16) of 1510.02736v1: a positive
semidefinite matrix all of whose diagonal entries vanish is the zero matrix, so a traceless
Hermitian witness `V` with `V ⪰ 0` must vanish (equivalently, a nonzero traceless Hermitian
matrix has a negative eigenvalue). -/
public def ZeroDiagonalPSD (d : ℕ) : Prop :=
  ∀ V : Matrix (Fin d) (Fin d) ℂ, Matrix.PosSemidef V → (∀ i : Fin d, V i i = 0) → V = 0

/-- Proposition 1 of 1510.02736v1: an EP-POVM that is rank-`r` complete and that measures all
diagonal elements of the density matrix is rank-`r` strictly-complete. The two analytic
ingredients of the proof are isolated as hypotheses: the Schur-complement witness of
Eqs. (14)–(17) (`hwitness`) and the zero-diagonal property of positive semidefinite matrices
(`hzero`, Eq. (16): a traceless Hermitian `V` has a negative eigenvalue). -/
public theorem proposition1 {d : ℕ} {S : Set (Fin d × Fin d)} {r : ℕ}
    (hcomplete : EPRankRComplete S r)
    (hdiag : ∀ i : Fin d, (i, i) ∈ S)
    (hwitness : HasSchurWitness S r)
    (hzero : ZeroDiagonalPSD d) :
    EPRankRStrictlyComplete S r := by
  classical
  intro ρ σ hρ hσ hsame
  by_cases hrank : HasRankAtMost r σ
  · exact hcomplete ρ σ hρ ⟨hσ, hrank⟩ hsame
  · obtain ⟨V, hVpsd, hVsupp, hσV⟩ := hwitness ρ σ hρ hσ hsame
    have hVdiag : ∀ i : Fin d, V i i = 0 := fun i => hVsupp (i, i) (hdiag i)
    have hVzero : V = 0 := hzero V hVpsd hVdiag
    rw [hσV, hVzero, add_zero]

/-- Bridge to `Concepts.StrictComplete`: if the linear Born map `ρ ↦ (a ↦ Tr(E_a ρ))` of a
finite POVM `E` is strictly complete on the bounded-rank state class `Sᵣ`, then `E` is
rank-`r` strictly complete in the sense of Definition 2 (Eq. (11) of 1510.02736v1). -/
public theorem rankRStrictlyComplete_of_strictlyCompleteOn {d m r : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (hA : ∀ ρ a, A ρ a = Matrix.trace (E a * ρ))
    (hstrict : QatlibQuantumMeasurement.Concepts.StrictComplete.IsStrictlyCompleteOn A
      {ρ | BoundedRankState r ρ}) :
    RankRStrictlyComplete E r := by
  intro ρ σ hρ hσ hne
  by_contra hall
  push Not at hall
  have hEq : A σ = A ρ := by
    ext a
    rw [hA σ a, hA ρ a]
    exact (hall a).symm
  exact hne (hstrict ρ hρ σ hσ.2.1 hEq).symm

end QatlibQuantumMeasurement.Papers.BoundedRank15
