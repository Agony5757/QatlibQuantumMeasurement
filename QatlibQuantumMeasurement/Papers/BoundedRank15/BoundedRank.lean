module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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

open scoped ComplexOrder Matrix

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

/-! ## Constructive Zero-Diagonal PSD and Schur-Complement Proof of Proposition 1 (Secs. II–IV) -/

/-- Constructive proof of `ZeroDiagonalPSD d` (Eq. (16) of `1510.02736v1`), discharging the
analytic hypothesis `hzero` of `proposition1`: any complex positive semidefinite matrix all of
whose diagonal entries vanish is identically zero. -/
public theorem zeroDiagonalPSD_proved (d : ℕ) : ZeroDiagonalPSD d := by
  intro V hV hdiag
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · set b : ℂ := -star (V i j)
    set v : Fin d → ℂ := Pi.single i (1 : ℂ) + Pi.single j b
    have h0 := hV.dotProduct_mulVec_nonneg v
    have hre := (Complex.nonneg_iff.mp h0).1
    have hji : V j i = star (V i j) := by
      have hH := congr_fun (congr_fun hV.1.eq j) i
      simpa [Matrix.conjTranspose_apply] using hH.symm
    have hquad : star v ⬝ᵥ (V *ᵥ v) = -((2 * Complex.normSq (V i j) : ℝ) : ℂ) := by
      have hVv : ∀ k : Fin d, (V *ᵥ v) k = V k i + V k j * b := by
        intro k
        simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have hdot : star v ⬝ᵥ (V *ᵥ v) = (V *ᵥ v) i + star b * (V *ᵥ v) j := by
        simp only [dotProduct, Pi.star_apply, v, Pi.add_apply, star_add, add_mul,
          Finset.sum_add_distrib, Pi.single_apply, apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdot, hVv i, hVv j, hdiag i, hdiag j, zero_add, zero_mul, add_zero, hji]
      have h1 : V i j * b = -((Complex.normSq (V i j) : ℝ) : ℂ) := by
        simp only [b, mul_neg, RCLike.star_def, Complex.mul_conj]
      have h2 : star b * star (V i j) = -((Complex.normSq (V i j) : ℝ) : ℂ) := by
        have hsb : star b = -(V i j) := by simp [b]
        rw [hsb, neg_mul, RCLike.star_def, Complex.mul_conj]
      rw [h1, h2]
      push_cast
      ring
    rw [hquad, Complex.neg_re, Complex.ofReal_re] at hre
    have hnsq : Complex.normSq (V i j) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hnsq

/-- Eq. (6) of `1510.02736v1`: exact block congruence factorization of a Hermitian block matrix
`[[A, B], [B†, C]]` with invertible top-left block `A` (`A * Ainv = 1`, `Ainvᴴ = Ainv`) in terms
of its Schur complement `S = C - B† A⁻¹ B`. -/
public theorem block_schur_congruence {r m : ℕ}
    (A Ainv : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hAA : A * Ainv = 1) (hAinvH : Ainv.IsHermitian) :
    Matrix.fromBlocks A B Bᴴ C =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (Bᴴ * Ainv) (1 : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) *
        (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (Bᴴ * Ainv)
          (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
  have hL_adj : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (Bᴴ * Ainv)
      (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) (Ainv * B) 0
        (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAinvH.eq]
  rw [hL_adj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hAA' : Ainv * A = 1 := mul_eq_one_comm.1 hAA
  have h1 : Bᴴ * Ainv * A = Bᴴ := by rw [Matrix.mul_assoc, hAA', Matrix.mul_one]
  have h2 : A * (Ainv * B) = B := by rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    h1, h2]
  congr 1
  simp only [Matrix.mul_assoc, add_sub_cancel]

/-- Repaired Eq. (9) of `1510.02736v1` (Haynsworth Schur-complement positivity criterion):
for strictly positive definite `A` (`A > 0`) with Hermitian inverse `Ainv` (`A * Ainv = 1`,
`Ainvᴴ = Ainv`) and Hermitian `C`, the block matrix `[[A, B], [B†, C]]` is positive semidefinite
if and only if its Schur complement `C - B† A⁻¹ B` is positive semidefinite. -/
public theorem block_posSemidef_iff_schur {r m : ℕ}
    {A Ainv : Matrix (Fin r) (Fin r) ℂ} {B : Matrix (Fin r) (Fin m) ℂ}
    {C : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hC : C.IsHermitian)
    (hAA : A * Ainv = 1) (hAinvH : Ainv.IsHermitian) :
    (Matrix.fromBlocks A B Bᴴ C).PosSemidef ↔ (C - Bᴴ * Ainv * B).PosSemidef := by
  have hfac := block_schur_congruence A Ainv B C hAA hAinvH
  set L : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (Bᴴ * Ainv) (1 : Matrix (Fin m) (Fin m) ℂ)
  set Linv : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 (-(Bᴴ * Ainv)) (1 : Matrix (Fin m) (Fin m) ℂ)
  have hLL : Linv * L = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hD_eq : Linv * Matrix.fromBlocks A B Bᴴ C * Linvᴴ =
      Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) := by
    rw [hfac]
    have h1 : Linv * (L * Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) * Lᴴ) * Linvᴴ =
        (Linv * L) * Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) * (Linv * L)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hLL, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have helim : ∀ (a c : Fin r → ℂ) (b d : Fin m → ℂ),
      Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
    intro a c b d; simp [dotProduct, Fintype.sum_sum_type]
  constructor
  · intro hM
    have hD : (Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B)).PosSemidef := by
      rw [← hD_eq]
      exact hM.mul_mul_conjTranspose_same Linv
    have hSchurH : (C - Bᴴ * Ainv * B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC.eq, hAinvH.eq,
        Matrix.mul_assoc]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hSchurH, fun v => ?_⟩
    have h0 := hD.dotProduct_mulVec_nonneg (Sum.elim (0 : Fin r → ℂ) v)
    have hmul : Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) *ᵥ Sum.elim (0 : Fin r → ℂ) v =
        Sum.elim (0 : Fin r → ℂ) ((C - Bᴴ * Ainv * B) *ᵥ v) := by
      ext x; cases x <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct]
    have hst : star (Sum.elim (0 : Fin r → ℂ) v) = Sum.elim (0 : Fin r → ℂ) (star v) := by
      funext x; cases x <;> simp
    rw [hmul, hst, helim] at h0
    simpa using h0
  · intro hS
    have hD : (Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.1.eq, hS.1.eq,
          Matrix.conjTranspose_zero], fun x => ?_⟩
      rcases (show ∃ u v, x = Sum.elim u v from
        ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j), by funext y; cases y <;> rfl⟩)
        with ⟨u, v, rfl⟩
      have hmul : Matrix.fromBlocks A 0 0 (C - Bᴴ * Ainv * B) *ᵥ Sum.elim u v =
          Sum.elim (A *ᵥ u) ((C - Bᴴ * Ainv * B) *ᵥ v) := by
        ext y; cases y <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct]
      have hst : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
        funext y; cases y <;> rfl
      rw [hmul, hst, helim]
      exact add_nonneg (hA.posSemidef.dotProduct_mulVec_nonneg u)
        (hS.dotProduct_mulVec_nonneg v)
    rw [hfac]
    exact hD.mul_mul_conjTranspose_same L

/-- Eqs. (5)–(8) of `1510.02736v1` (rank-additivity completion): when the `r × r` top-left block
`A` of a block matrix `M = [[A, B], [B†, C]]` is invertible (`A * Ainv = 1`), `M` has rank at
most `r` (factors as `U * V` through `Fin r`) if and only if the Schur complement vanishes,
`C = B† A⁻¹ B`. -/
public theorem block_rank_le_iff_schur_eq_zero {r m : ℕ}
    {A Ainv : Matrix (Fin r) (Fin r) ℂ} {B : Matrix (Fin r) (Fin m) ℂ}
    {C : Matrix (Fin m) (Fin m) ℂ}
    (hAA : A * Ainv = 1) :
    (∃ (U : Matrix (Fin r ⊕ Fin m) (Fin r) ℂ) (V : Matrix (Fin r) (Fin r ⊕ Fin m) ℂ),
        Matrix.fromBlocks A B Bᴴ C = U * V) ↔
      C = Bᴴ * Ainv * B := by
  constructor
  · rintro ⟨U, V, hUV⟩
    set U₁ : Matrix (Fin r) (Fin r) ℂ := fun i k => U (Sum.inl i) k
    set U₂ : Matrix (Fin m) (Fin r) ℂ := fun i k => U (Sum.inr i) k
    set V₁ : Matrix (Fin r) (Fin r) ℂ := fun k j => V k (Sum.inl j)
    set V₂ : Matrix (Fin r) (Fin m) ℂ := fun k j => V k (Sum.inr j)
    have hA_eq : A = U₁ * V₁ := by
      ext i j; exact congr_fun (congr_fun hUV (Sum.inl i)) (Sum.inl j)
    have hB_eq : B = U₁ * V₂ := by
      ext i j; exact congr_fun (congr_fun hUV (Sum.inl i)) (Sum.inr j)
    have hBh_eq : Bᴴ = U₂ * V₁ := by
      ext i j; exact congr_fun (congr_fun hUV (Sum.inr i)) (Sum.inl j)
    have hC_eq : C = U₂ * V₂ := by
      ext i j; exact congr_fun (congr_fun hUV (Sum.inr i)) (Sum.inr j)
    have hVAU : V₁ * Ainv * U₁ = 1 := by
      have h1 : U₁ * (V₁ * Ainv) = 1 := by
        rw [← Matrix.mul_assoc, ← hA_eq, hAA]
      exact mul_eq_one_comm.1 h1
    rw [hC_eq, hBh_eq, hB_eq]
    calc
      U₂ * V₂ = U₂ * (1 : Matrix (Fin r) (Fin r) ℂ) * V₂ := by rw [Matrix.mul_one]
      _ = U₂ * (V₁ * Ainv * U₁) * V₂ := by rw [hVAU]
      _ = U₂ * V₁ * Ainv * (U₁ * V₂) := by simp only [Matrix.mul_assoc]
  · intro hC
    refine ⟨Matrix.of fun i k => Sum.elim (fun r' => A r' k) (fun m' => Bᴴ m' k) i,
      Matrix.of fun k j => Sum.elim (fun r' => (1 : Matrix (Fin r) (Fin r) ℂ) k r')
        (fun m' => (Ainv * B) k m') j, ?_⟩
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change A i j = (A * (1 : Matrix (Fin r) (Fin r) ℂ)) i j
        rw [Matrix.mul_one]
      | inr j =>
        change B i j = (A * (Ainv * B)) i j
        rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
    | inr i =>
      cases j with
      | inl j =>
        change Bᴴ i j = (Bᴴ * (1 : Matrix (Fin r) (Fin r) ℂ)) i j
        rw [Matrix.mul_one]
      | inr j =>
        change C i j = (Bᴴ * (Ainv * B)) i j
        rw [hC, Matrix.mul_assoc]

/-- Constructive Proposition 1 and Example 1 (Eqs. (14)–(17), (19) of `1510.02736v1`) without
axiomatized Schur-witness or zero-diagonal hypotheses: if a rank-`≤ r` block matrix
`ρ = [[A, B], [B†, C_ρ]]` has strictly positive definite `r × r` block `A` (`A * Ainv = 1`,
`Ainvᴴ = Ainv`), and a positive semidefinite block matrix `σ = [[A, B], [B†, C_σ]]` agrees with
`ρ` on `A`, `B`, `B†` and on all diagonal entries of `C`, then the Schur witness
`V = [[0, 0], [0, C_σ - B† A⁻¹ B]]` satisfies `V ≥ 0`, `σ = ρ + V`, and `V = 0`, whence `σ = ρ`. -/
public theorem proposition1_block_constructive {r m : ℕ}
    {A Ainv : Matrix (Fin r) (Fin r) ℂ} {B : Matrix (Fin r) (Fin m) ℂ}
    {Cρ Cσ : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hAA : A * Ainv = 1) (hAinvH : Ainv.IsHermitian)
    (hρ_rank : ∃ (U : Matrix (Fin r ⊕ Fin m) (Fin r) ℂ) (V : Matrix (Fin r) (Fin r ⊕ Fin m) ℂ),
      Matrix.fromBlocks A B Bᴴ Cρ = U * V)
    (hσ_psd : (Matrix.fromBlocks A B Bᴴ Cσ).PosSemidef)
    (hdiag : ∀ j : Fin m, Cσ j j = Cρ j j) :
    Matrix.fromBlocks A B Bᴴ Cσ = Matrix.fromBlocks A B Bᴴ Cρ := by
  have hCρ : Cρ = Bᴴ * Ainv * B := (block_rank_le_iff_schur_eq_zero hAA).mp hρ_rank
  have hCσH : Cσ.IsHermitian := by
    ext i j
    have := congr_fun (congr_fun hσ_psd.1.eq (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply] using this
  have hSchur : (Cσ - Bᴴ * Ainv * B).PosSemidef :=
    (block_posSemidef_iff_schur hA hCσH hAA hAinvH).mp hσ_psd
  have hSchur_diag : ∀ j : Fin m, (Cσ - Bᴴ * Ainv * B) j j = 0 := by
    intro j
    rw [Matrix.sub_apply, ← hCρ, hdiag j, sub_self]
  have hSchur_zero : Cσ - Bᴴ * Ainv * B = 0 :=
    zeroDiagonalPSD_proved m (Cσ - Bᴴ * Ainv * B) hSchur hSchur_diag
  have hC_eq : Cσ = Cρ := by
    rw [hCρ]
    exact sub_eq_zero.mp hSchur_zero
  rw [hC_eq]

/-- Every rank-`≤ 1` matrix (`HasRankAtMost 1 ρ`) satisfies the `2 × 2` minor equations
`RankOneMinors ρ` used in Eq. (23) of `1510.02736v1`. -/
public theorem rankOneMinors_of_hasRankAtMost_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (h : HasRankAtMost 1 ρ) : RankOneMinors ρ := by
  obtain ⟨A, B, rfl⟩ := h
  intro i j k l
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Constructive rank-1 strict completeness of Flammia's PSI-complete EP-POVM (Sec. IV.A Example 1
at `r = 1`, `1510.02736v1`): if `ρ` is a rank-1 density matrix outside the failure set
(`ρ 0 0 ≠ 0`) and `σ` is any density matrix agreeing with `ρ` on the first row, first column,
and all diagonal entries, then `σ = ρ` without any axiomatized Schur-witness hypothesis. -/
public theorem rankOne_firstRow_strictlyComplete {d : ℕ} [NeZero d]
    {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : BoundedRankState 1 ρ) (hσ : IsDensityMatrix σ)
    (h00 : ρ 0 0 ≠ 0)
    (hrow : ∀ j : Fin d, σ 0 j = ρ 0 j)
    (hcol : ∀ i : Fin d, σ i 0 = ρ i 0)
    (hdiag : ∀ i : Fin d, σ i i = ρ i i) :
    σ = ρ := by
  have hmin : RankOneMinors ρ := rankOneMinors_of_hasRankAtMost_one hρ.2
  have hV_herm : (σ - ρ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hσ.1.eq, hρ.1.1.eq]
  have hV_psd : (σ - ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hV_herm, fun x => ?_⟩
    set c : ℂ := (∑ j : Fin d, ρ 0 j * x j) / ρ 0 0
    set y : Fin d → ℂ := x - Pi.single 0 c
    have hV0_col : ∀ i : Fin d, (σ - ρ) i 0 = 0 := fun i => by
      simp [Matrix.sub_apply, hcol i]
    have hV0_row : ∀ j : Fin d, (σ - ρ) 0 j = 0 := fun j => by
      simp [Matrix.sub_apply, hrow j]
    have hVy : (σ - ρ) *ᵥ y = (σ - ρ) *ᵥ x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, y, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hV0_col i, zero_mul, sub_zero]
    have hquad_V : star x ⬝ᵥ ((σ - ρ) *ᵥ x) = star y ⬝ᵥ ((σ - ρ) *ᵥ y) := by
      rw [hVy]
      have h0 : ((σ - ρ) *ᵥ x) 0 = 0 := by
        simp only [Matrix.mulVec, dotProduct, hV0_row, zero_mul, Finset.sum_const_zero]
      simp only [dotProduct, y, Pi.star_apply, Pi.sub_apply, star_sub, sub_mul,
        Finset.sum_sub_distrib, Pi.single_apply, apply_ite star, star_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, mul_zero, sub_zero]
    have hρy : ρ *ᵥ y = 0 := by
      ext i
      have hsum0 : ∑ j : Fin d, ρ 0 j * y j = 0 := by
        simp only [y, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c]
        rw [mul_div_cancel₀ _ h00, sub_self]
      have hentry : ∀ j : Fin d, ρ i j * y j = (ρ i 0 / ρ 0 0) * (ρ 0 j * y j) := by
        intro j
        rw [eq23_div hmin (i := i) (j := 0) (k := j) h00]
        ring
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      calc
        ∑ j : Fin d, ρ i j * y j = ∑ j : Fin d, (ρ i 0 / ρ 0 0) * (ρ 0 j * y j) :=
          Finset.sum_congr rfl fun j _ => hentry j
        _ = (ρ i 0 / ρ 0 0) * ∑ j : Fin d, ρ 0 j * y j := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsum0, mul_zero]
    rw [hquad_V, Matrix.sub_mulVec, hρy, sub_zero]
    exact hσ.2.1.dotProduct_mulVec_nonneg y
  have hV_diag : ∀ i : Fin d, (σ - ρ) i i = 0 := fun i => by
    simp [Matrix.sub_apply, hdiag i]
  have hV_zero : σ - ρ = 0 := zeroDiagonalPSD_proved d (σ - ρ) hV_psd hV_diag
  exact sub_eq_zero.mp hV_zero

/-! ## Resource Counts, EP-POVM Recovery Identities, and Repaired Indexing (Secs. IV.A–IV.B) -/

/-- Sec. IV.A of `1510.02736v1`: a rank-`r` unit-trace `d × d` density matrix has
`(2 d - r) r - 1` real degrees of freedom (coming from `r²` parameters in the `r × r` diagonal
block `A` and `2 r (d - r)` real parameters in the `r × (d - r)` off-diagonal block `B`, minus
the unit-trace constraint). -/
public theorem boundedRank_free_params (d r : ℕ) (hr : r ≤ d) :
    r ^ 2 + 2 * r * (d - r) = (2 * d - r) * r := by
  zify [hr, show r ≤ 2 * d by omega]
  ring

/-- Repaired Eq. (18) of `1510.02736v1` (Example 1 EP-POVM outcome count): measuring the `r`
diagonal elements `E_k` (`k = 0, …, r - 1`), the `2 ∑_{k=0}^{r-1} (d - 1 - k)` off-diagonal
elements `E_{k,n}, Ẽ_{k,n}` (`k < n < d`), and the completion element `E_last` gives exactly
`(2 d - r) r + 1` POVM outcomes (generalizing Flammia's `2 d` outcomes at `r = 1`). -/
public theorem example1_ep_povm_outcome_count (d r : ℕ) (hr : r ≤ d) :
    r + 2 * (∑ k ∈ Finset.range r, (d - 1 - k)) + 1 = (2 * d - r) * r + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ d := Nat.le_of_succ_le hr
    rw [Finset.sum_range_succ]
    have hstep := ih hr'
    have hsub : d - 1 - r + r + 1 = d := by omega
    zify [hr, hr', show r ≤ 2 * d by omega, show r + 1 ≤ 2 * d by omega] at hstep ⊢
    have hd_sub : ((d - 1 - r : ℕ) : ℤ) = (d : ℤ) - 1 - (r : ℤ) := by omega
    rw [hd_sub]
    linarith

/-- Eq. (18) of `1510.02736v1`: exact algebraic recovery of the diagonal entry `ρ_{k,k}` and the
off-diagonal entries `ρ_{n,k}`, `ρ_{k,n}` from the Example 1 EP-POVM elements
`E_k = a_k |k⟩⟨k|`, `E_{k,n} = b_k (I + |k⟩⟨n| + |n⟩⟨k|)`, and
`Ẽ_{k,n} = b_k (I - i|k⟩⟨n| + i|n⟩⟨k|)` for any unit-trace matrix `ρ`. -/
public theorem example1_ep_povm_recovery {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (htr : ρ.trace = 1) (k n : Fin d) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let Ek : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j => if i = k ∧ j = k then a else 0
    let Ekn : Matrix (Fin d) (Fin d) ℂ :=
      b • ((1 : Matrix (Fin d) (Fin d) ℂ) +
        Matrix.of (fun i j => if i = k ∧ j = n then 1 else 0) +
        Matrix.of (fun i j => if i = n ∧ j = k then 1 else 0))
    let EknTilde : Matrix (Fin d) (Fin d) ℂ :=
      b • ((1 : Matrix (Fin d) (Fin d) ℂ) -
        Complex.I • Matrix.of (fun i j => if i = k ∧ j = n then 1 else 0) +
        Complex.I • Matrix.of (fun i j => if i = n ∧ j = k then 1 else 0))
    (Ek * ρ).trace / a = ρ k k ∧
    (((Ekn * ρ).trace - b) + Complex.I * ((EknTilde * ρ).trace - b)) / (2 * b) = ρ n k := by
  intro Ek Ekn EknTilde
  have htr_e : ∀ p q : Fin d,
      (Matrix.of (fun i j => if i = p ∧ j = q then (1 : ℂ) else 0) * ρ).trace = ρ q p := by
    intro p q
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, ite_and]
  have hEk : (Ek * ρ).trace = a * ρ k k := by
    have hEk_smul : Ek = a • Matrix.of (fun i j => if i = k ∧ j = k then (1 : ℂ) else 0) := by
      ext i j; simp [Ek]
    rw [hEk_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_e k k]
  have hEkn : (Ekn * ρ).trace = b * (1 + ρ n k + ρ k n) := by
    simp only [Ekn, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul, htr, htr_e k n, htr_e n k]
  have hEknT : (EknTilde * ρ).trace = b * (1 - Complex.I * ρ n k + Complex.I * ρ k n) := by
    simp only [EknTilde, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, htr, htr_e k n, htr_e n k]
  constructor
  · rw [hEk, mul_div_cancel_left₀ _ ha]
  · rw [hEkn, hEknT]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h2b : (2 : ℂ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
    rw [div_eq_iff h2b]
    linear_combination -b * ρ n k * hI2 + b * ρ k n * hI2

/-- Sec. IV.B & Algorithm 1 of `1510.02736v1` (Example 2 basis/outcome counts and repaired
principal-submatrix indexing of Eqs. (23)–(25)):
(1) `4 r + 1` orthonormal bases (`5` bases for `r = 1`) yield `d (4 r + 1)` projective outcomes
and `(4 r + 1)(d - 1)` independent probabilities;
(2) `(r + 2) × (r + 2)` contiguous principal submatrices `M_i` (`i, …, i + r + 1`) stay within
`0, …, d - 1` if and only if `i ≤ d - r - 2` (for `r + 2 ≤ d`), giving `d - r - 1` valid windows
(and `d - 2` windows `i = 0, …, d - 3` in Eq. (23) at `r = 1`), with every interior `r × r`
submatrix `A_i` spanning indices `i + 1, …, i + r < d`. -/
public theorem example2_bases_and_repaired_indexing (d r i : ℕ) (hdr : r + 2 ≤ d) :
    (4 * 1 + 1 = 5) ∧
    (d * (4 * r + 1) - (4 * r + 1) = (4 * r + 1) * (d - 1)) ∧
    ((i + r + 1 < d) ↔ i ≤ d - r - 2) ∧
    (i ≤ d - r - 2 → i + 1 < d ∧ i + r < d) := by
  refine ⟨by norm_num, ?_, by omega, fun hi => by omega⟩
  have hd1 : 1 ≤ d := by omega
  zify [hd1, show 4 * r + 1 ≤ d * (4 * r + 1) by nlinarith]
  ring

/-! ## Source Errata Witnesses (`e001` p. 4 Eq. (9); `e002` pp. 6–8 Eqs. (18), (20), (23)–(25)) -/

/-- Witness for confirmed source erratum `e001` on p. 4 Eq. (9) of `1510.02736v1`, which asserts
`ρ ≥ 0 ⟺ A > 0 ∧ ρ / A ≥ 0 ⟺ Tr(B A⁻¹ B†) ≤ Tr(C)`:
(1) `A = [1] > 0`, `B = [0, 0]`, `C = diag(2, -1)` satisfies `Tr(B† A⁻¹ B) = 0 ≤ 1 = Tr(C)` yet
`ρ = [[A, B], [B†, C]]` is NOT positive semidefinite (quadratic form `-1 < 0` on `e_{inr 1}`);
(2) `A = [0]`, `B = [0]`, `C = [1]` yields a positive semidefinite matrix `ρ = diag(0, 1) ≥ 0`
even though `A` is singular (`¬ A.PosDef`). -/
public theorem erratum_e001_p4_eq9_schur_trace_iff :
    (let A : Matrix (Fin 1) (Fin 1) ℂ := ![![1]]
     let B : Matrix (Fin 1) (Fin 2) ℂ := ![![0, 0]]
     let C : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 0], ![0, -1]]
     A.PosDef ∧ (Bᴴ * A * B).trace.re ≤ C.trace.re ∧
       ¬ (Matrix.fromBlocks A B Bᴴ C).PosSemidef) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℂ := ![![0]]
     let B : Matrix (Fin 1) (Fin 1) ℂ := ![![0]]
     let C : Matrix (Fin 1) (Fin 1) ℂ := ![![1]]
     (Matrix.fromBlocks A B Bᴴ C).PosSemidef ∧ ¬ A.PosDef) := by
  constructor
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · have hA1 : A = 1 := by ext i j; fin_cases i; fin_cases j; simp [A]
      rw [hA1]
      exact Matrix.PosDef.one
    · have hB0 : B = 0 := by ext i j; fin_cases i; fin_cases j <;> simp [B]
      rw [hB0, Matrix.mul_zero, Matrix.trace_zero]
      simp [C, Matrix.trace, Matrix.diag]
    · intro hpsd
      have h0 := hpsd.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 => (0 : ℂ)) ![0, 1])
      have hre := (Complex.nonneg_iff.mp h0).1
      have hval : (star (Sum.elim (fun _ : Fin 1 => (0 : ℂ)) ![0, 1]) ⬝ᵥ
          (Matrix.fromBlocks A B Bᴴ C *ᵥ Sum.elim (fun _ : Fin 1 => (0 : ℂ)) ![0, 1])).re = -1 := by
        have hmul : Matrix.fromBlocks A B Bᴴ C *ᵥ Sum.elim (fun _ : Fin 1 => (0 : ℂ)) ![(0 : ℂ), 1] =
            Sum.elim (A *ᵥ (0 : Fin 1 → ℂ) + B *ᵥ ![(0 : ℂ), 1])
              (Bᴴ *ᵥ (0 : Fin 1 → ℂ) + C *ᵥ ![(0 : ℂ), 1]) := by
          ext x; cases x <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct]
        rw [hmul]
        have hst : star (Sum.elim (fun _ : Fin 1 => (0 : ℂ)) ![(0 : ℂ), 1]) =
            Sum.elim (0 : Fin 1 → ℂ) (star ![(0 : ℂ), 1]) := by
          funext x; cases x <;> simp
        have helim : ∀ (a c : Fin 1 → ℂ) (b d : Fin 2 → ℂ),
            Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
          intro a c b d; simp [dotProduct, Fintype.sum_sum_type]
        rw [hst, helim]
        simp [B, C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      linarith
  · intro A B C
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · have hA0 : A = 0 := by ext i j; fin_cases i; fin_cases j; simp [A]
        have hB0 : B = 0 := by ext i j; fin_cases i; fin_cases j; simp [B]
        have hC1 : C = 1 := by ext i j; fin_cases i; fin_cases j; simp [C]
        simp only [hA0, hB0, hC1, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
          Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
      · rcases (show ∃ u v, x = Sum.elim u v from
          ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j), by funext y; cases y <;> rfl⟩)
          with ⟨u, v, rfl⟩
        have hmul : Matrix.fromBlocks A B Bᴴ C *ᵥ Sum.elim u v =
            Sum.elim (A *ᵥ u + B *ᵥ v) (Bᴴ *ᵥ u + C *ᵥ v) := by
          ext y; cases y <;> simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct]
        rw [hmul]
        have hst : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
          funext y; cases y <;> rfl
        have helim : ∀ (a c b d : Fin 1 → ℂ),
            Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
          intro a c b d; simp [dotProduct, Fintype.sum_sum_type]
        rw [hst, helim]
        have hval : star u ⬝ᵥ (A *ᵥ u + B *ᵥ v) + star v ⬝ᵥ (Bᴴ *ᵥ u + C *ᵥ v) =
            ((Complex.normSq (v 0) : ℝ) : ℂ) := by
          have hA0 : A = 0 := by ext i j; fin_cases i; fin_cases j; simp [A]
          have hB0 : B = 0 := by ext i j; fin_cases i; fin_cases j; simp [B]
          have hC1 : C = 1 := by ext i j; fin_cases i; fin_cases j; simp [C]
          simp only [hA0, hB0, hC1, Matrix.conjTranspose_zero, Matrix.zero_mulVec,
            Matrix.one_mulVec, add_zero, zero_add, dotProduct_zero]
          simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Pi.star_apply]
          rw [mul_comm, RCLike.star_def, Complex.mul_conj]
        rw [hval]
        exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    · intro hpos
      have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 (x := fun _ : Fin 1 => (1 : ℂ))
        (by intro h; have := congr_fun h 0; simp at this)
      have hval : star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ (A *ᵥ fun _ => 1) = 0 := by
        simp [A, dotProduct, Matrix.mulVec]
      rw [hval] at h0
      exact lt_irrefl _ h0

/-- Witness for confirmed source erratum `e002` on pp. 6–8 of `1510.02736v1` (index-bound defects
in Eqs. (18), (20), (23), (24), and (25)):
(1) Eq. (18) sums `k = 0, …, r` (`r + 1` terms) and `n = 1, …, d - 1`, giving
`(r + 1) + 2 (r + 1)(d - 1) ≠ (2 d - r) r` (at `d = 3, r = 1`, `10 ≠ 5`) and overlapping `n = k`
at `k = 1, n = 1`;
(2) Eq. (20) counts `k = 0, …, r - 1` as `r - 1` POVMs instead of `r` (at `r = 1`, `r - 1 = 0 < 1`);
(3) Eq. (23) at `i = d - 2` (`d ≥ 2`) accesses index `i + 2 = d` (out of bounds for `0..d-1`),
and Eq. (24) at `i = d - r - 1` (`d ≥ r + 1`) accesses `i + r + 1 = d` (out of bounds);
(4) Eq. (25) prints top-right index `(i, i + r)` in an `r × r` submatrix whose diagonal starts at
`(i + 1, i + 1)` (`i ≠ i + 1`). -/
public theorem erratum_e002_p6_p8_eq18_eq20_eq23_eq24_eq25_indexing :
    ((1 + 1) + 2 * (1 + 1) * (3 - 1) ≠ (2 * 3 - 1) * 1) ∧
    (Finset.range 1).card ≠ 1 - 1 ∧
    (∀ d : ℕ, 2 ≤ d → ¬ ((d - 2) + 2 < d)) ∧
    (∀ d r : ℕ, r + 1 ≤ d → ¬ ((d - r - 1) + r + 1 < d)) ∧
    (∀ i : ℕ, i ≠ i + 1) := by
  refine ⟨by norm_num, by simp, fun d hd => by omega, fun d r hdr => by omega, fun i => by omega⟩

end QatlibQuantumMeasurement.Papers.BoundedRank15
