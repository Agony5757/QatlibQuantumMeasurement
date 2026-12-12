module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Displaced photon-number distributions: algebraic reconstruction identities

Formal counterpart of the algebraic core of J. Kiukas, J.-P. Pellonpää and J. Schultz,
*Density matrix reconstruction from displaced photon number distributions*,
arXiv:0910.3571v1 [quant-ph] (fixed edition 0910.3571v1).

Recorded here are

* the Fock-basis parity eigenvalues `(-1)^n`, the truncated parity operator `(-1)^N` and the
  parity geometric sum (parity content of the displaced photon-number distributions, eq. (1)),
* the finite cut-off forms of the matrix inversion results of Section 3 (Lemma 2 and
  Corollary 1), including nilpotency of strictly upper triangular matrices,
* the Toeplitz symbol bookkeeping of Lemma 3, and
* trace cyclicity as used in Section 2, together with Definition 1 (informational
  completeness) in finite dimension.

Analytic statements about infinite matrices, normalised positive operator measures and
Wigner functions are outside the scope of this file.
-/

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

@[expose] public section

/-! ## Fock parity -/

/-- The Fock-basis parity eigenvalue `(-1)^n`: the eigenvalue of `(-1)^N` on the number state
`|n⟩`, i.e. the sign carried by the displaced photon-number distributions of eq. (1). -/
public def fockParity (n : ℕ) : ℂ := (-1 : ℂ) ^ n

/-- Parity eigenvalues are involutions: `(-1)^n · (-1)^n = 1`. -/
public theorem fockParity_mul_self (n : ℕ) : fockParity n * fockParity n = 1 := by
  unfold fockParity
  rw [← pow_add, ← two_mul, pow_mul]
  have h : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [h, one_pow]

/-- Every parity eigenvalue equals `1` or `-1`, so that the parity spectrum of the number
operator is `{+1, -1}` as used in the displaced parity formula. -/
public theorem fockParity_eq_one_or_neg_one (n : ℕ) :
    fockParity n = 1 ∨ fockParity n = -1 := by
  induction n with
  | zero => exact Or.inl (by simp [fockParity])
  | succ n ih =>
      unfold fockParity at *
      rw [pow_succ]
      rcases ih with h | h
      · right
        rw [h]
        ring
      · left
        rw [h]
        ring

/-- Parity geometric sum: the truncated parity trace `∑_{n<N} (-1)^n` obeys
`(1 - (-1)) · ∑_{n<N} (-1)^n = 1 - (-1)^N`, the eigenvalue sum behind the parity
(Wigner-function) expectation formula. -/
public theorem parity_geometric_sum (N : ℕ) :
    (1 - (-1 : ℂ)) * (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n) = 1 - (-1 : ℂ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-! ## The truncated parity operator -/

/-- The truncated Fock-space parity operator `(-1)^N`, diagonal with entries `(-1)^n`. -/
public def parityOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => if i = j then fockParity i else 0)

/-- The parity operator is an involution, `P · P = 1`; it is thus both Hermitian and unitary,
as required of the parity observable entering the displaced parity expectation. -/
public theorem parityOp_mul_self (N : ℕ) : parityOp N * parityOp N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsingle :
      ∑ k : Fin N, parityOp N i k * parityOp N k j = parityOp N i j * parityOp N j j :=
    Finset.sum_eq_single j
      (by
        intro k _ hk
        simp [parityOp, hk])
      (by
        intro hj
        exact absurd (Finset.mem_univ j) hj)
  rw [hsingle]
  by_cases hij : i = j
  · subst hij
    simp [parityOp, fockParity_mul_self]
  · simp [parityOp, hij]

/-! ## Upper triangular matrices and nilpotency -/

/-- A matrix is upper triangular when every entry strictly below the diagonal vanishes. -/
public def IsUpperTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j : Fin N, (j : ℕ) < (i : ℕ) → A i j = 0

/-- A matrix is strictly upper triangular when every entry on or below the diagonal vanishes. -/
public def IsStrictlyUpperTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j : Fin N, (j : ℕ) ≤ (i : ℕ) → A i j = 0

/-- The unit-diagonal hypothesis of Lemma 2 of the fixed edition. -/
public def HasUnitDiagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i : Fin N, A i i = 1

/-- Powers of a strictly upper triangular matrix move strictly upwards:
`(C^k)_{ij} = 0` whenever `j < i + k`. This is the entrywise band statement used in
Section 3 of the fixed edition to justify that finite products of upper triangular matrices
are well defined. -/
public theorem pow_apply_eq_zero_of_strictlyUpper {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : IsStrictlyUpperTriangular C) :
    ∀ (k : ℕ) (i j : Fin N), (j : ℕ) < (i : ℕ) + k → (C ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j h
      have hne : i ≠ j := by
        intro h'
        rw [h'] at h
        exact absurd h (by simp)
      rw [pow_zero, Matrix.one_apply]
      simp [hne]
  | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : (x : ℕ) < (i : ℕ) + k
      · rw [ih i x h1, zero_mul]
      · have h1' : (i : ℕ) + k ≤ (x : ℕ) := Nat.le_of_not_lt h1
        have h2 : (j : ℕ) ≤ (x : ℕ) := by
          have hh : (j : ℕ) < (i : ℕ) + (k + 1) := h
          rw [Nat.add_succ] at hh
          exact Nat.le_trans (Nat.lt_succ_iff.mp hh) h1'
        rw [hC x j h2, mul_zero]

/-- A strictly upper triangular `N × N` matrix is nilpotent of order `N`, `C^N = 0`; this is
the finite-cut-off form of the observation in Section 3 of the fixed edition that the series
`∑_k (I - A)^k` reduces to a finite sum. -/
public theorem pow_eq_zero_of_strictlyUpper {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : IsStrictlyUpperTriangular C) : C ^ N = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  exact pow_apply_eq_zero_of_strictlyUpper hC N i j
    (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left N (i : ℕ)))

/-! ## Lemma 2: inversion of a unit-diagonal upper triangular matrix -/

private theorem one_sub_mul_geom_sum_aux {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (M : ℕ) :
    (1 - C) * (∑ k ∈ Finset.range M, C ^ k) = 1 - C ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h : (1 - C) * C ^ m = C ^ m - C ^ (m + 1) := by
        rw [sub_mul, one_mul, pow_succ']
      rw [h]
      exact sub_add_sub_cancel 1 (C ^ m) (C ^ (m + 1))

/-- Telescoping identity for the Neumann series: `(1 - C) · ∑_{k<N} C^k = 1 - C^N`. This is
the finite computation `(A B)_{m,m+l} = δ_{m,m+l}` carried out in the proof of Lemma 2 of
the fixed edition. -/
public theorem one_sub_mul_geom_sum {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    (1 - C) * (∑ k ∈ Finset.range N, C ^ k) = 1 - C ^ N :=
  one_sub_mul_geom_sum_aux C N

/-- Lemma 2 of the fixed edition, in the finite cut-off used in its proof: if `A` is upper
triangular with unit diagonal, then `B = ∑_{k<N} (1 - A)^k` is a formal inverse of `A`, i.e.
`A · B = 1`. -/
public theorem mul_neumann_eq_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUpperTriangular A) (hd : HasUnitDiagonal A) :
    A * (∑ k ∈ Finset.range N, (1 - A) ^ k) = 1 := by
  have hC : IsStrictlyUpperTriangular (1 - A) := by
    intro i j h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hne : i ≠ j := ne_of_gt hlt
      rw [Matrix.sub_apply, Matrix.one_apply, hA i j hlt]
      simp [hne]
    · have hij : j = i := Fin.ext heq
      subst hij
      rw [Matrix.sub_apply, Matrix.one_apply, hd j]
      simp
  have hpow : (1 - A) ^ N = 0 := pow_eq_zero_of_strictlyUpper hC
  have h := one_sub_mul_geom_sum (N := N) (1 - A)
  have hsub : (1 : Matrix (Fin N) (Fin N) ℂ) - (1 - A) = A := sub_sub_cancel 1 A
  rw [hsub] at h
  rw [hpow, sub_zero] at h
  exact h

/-! ## Corollary 1: nonzero diagonal entries -/

/-- The diagonal rescaling `U` of Corollary 1 of the fixed edition: `U mm = a_mm⁻¹` and
`U mn = 0` for `m ≠ n`. -/
public noncomputable def diagRescale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => if i = j then (A i i)⁻¹ else 0)

/-- Right multiplication by the rescaling matrix keeps only the diagonal symbol:
`(A · U) i j = A i j · (A j j)⁻¹`. -/
public theorem mul_diagRescale_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * diagRescale A) i j = A i j * (A j j)⁻¹ := by
  rw [Matrix.mul_apply]
  have hsingle : ∑ k : Fin N, A i k * diagRescale A k j = A i j * diagRescale A j j :=
    Finset.sum_eq_single j
      (by
        intro k _ hk
        simp [diagRescale, hk])
      (by
        intro hj
        exact absurd (Finset.mem_univ j) hj)
  rw [hsingle]
  simp [diagRescale]

/-- Corollary 1 of the fixed edition, in finite cut-off form: if `A` is upper triangular and
all diagonal entries `a_mm` are nonzero, then `A` has the formal inverse
`U · ∑_k (1 - A U)^k` with `U = diag(a_mm⁻¹)`, because `A U` has unit diagonal. -/
public theorem upperTriangular_diag_neumann {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUpperTriangular A) (hdiag : ∀ i : Fin N, A i i ≠ 0) :
    A * (diagRescale A * (∑ k ∈ Finset.range N, (1 - A * diagRescale A) ^ k)) = 1 := by
  have htri : IsUpperTriangular (A * diagRescale A) := by
    intro i j h
    rw [mul_diagRescale_apply, hA i j h, zero_mul]
  have hunit : HasUnitDiagonal (A * diagRescale A) := by
    intro i
    rw [mul_diagRescale_apply, mul_inv_cancel₀ (hdiag i)]
  rw [← mul_assoc]
  exact mul_neumann_eq_one htri hunit

/-! ## Trace cyclicity, density matrices and informational completeness -/

/-- Cyclicity of the matrix trace, `tr(X Y) = tr(Y X)`; iterating this gives the identity
`tr[ρ D K D*] = tr[K D* ρ D]` used in Section 2 of the fixed edition to move the truncated
kernel next to the state. -/
public theorem trace_mul_cyclic {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (X * Y) = Matrix.trace (Y * X) :=
  Matrix.trace_mul_comm X Y

/-- Density matrices on the truncated Fock space: positive semidefinite operators of unit
trace, the finite-dimensional counterpart of the states considered in Section 2. -/
public def IsDensityMatrix {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Definition 1 of the fixed edition, in finite dimension: a family of observables is
informationally complete when the totality of its outcome distributions determines the state,
i.e. two density matrices with equal expectations against every observable of the family
coincide. -/
public def InformationalComplete {N : ℕ} {ι : Type*} (E : ι → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ ρ ρ' : Matrix (Fin N) (Fin N) ℂ, IsDensityMatrix ρ → IsDensityMatrix ρ' →
    (∀ i : ι, Matrix.trace (ρ * E i) = Matrix.trace (ρ' * E i)) → ρ = ρ'

/-- A single observable is informationally complete as soon as its expectation functional is
injective on density matrices; this is Definition 1 of the fixed edition for the case of a
one-element family, the case relevant to the single-observable reconstruction formulas. -/
public theorem informationalComplete_single {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ ρ ρ' : Matrix (Fin N) (Fin N) ℂ, IsDensityMatrix ρ → IsDensityMatrix ρ' →
      Matrix.trace (ρ * E) = Matrix.trace (ρ' * E) → ρ = ρ') :
    InformationalComplete (ι := PUnit) (fun _ => E) := by
  intro ρ ρ' hρ hρ' hE
  exact h ρ ρ' hρ hρ' (hE PUnit.unit)

/-! ## Toeplitz symbols (Lemma 3) -/

/-- The upper triangular Toeplitz matrix of Lemma 3 of the fixed edition built from the
symbols `a 0, …, a l`: `A s n = a (n - s)` when `s ≤ n ≤ s + l`, and `A s n = 0`
otherwise. -/
public def toeplitz {N : ℕ} (l : ℕ) (a : ℕ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun s n =>
    if (s : ℕ) ≤ (n : ℕ) ∧ (n : ℕ) ≤ (s : ℕ) + l then a ((n : ℕ) - (s : ℕ)) else 0)

/-- Toeplitz entries depend only on the lag `n - s`, the defining property of the matrices
`A = (a_{n-s})` of Lemma 3 of the fixed edition. -/
public theorem toeplitz_apply {N : ℕ} (l : ℕ) (a : ℕ → ℂ) (s n : Fin N)
    (h : (s : ℕ) ≤ (n : ℕ)) :
    toeplitz (N := N) l a s n =
      if (n : ℕ) ≤ (s : ℕ) + l then a ((n : ℕ) - (s : ℕ)) else 0 := by
  have hs : s ≤ n := Fin.le_iff_val_le_val.mpr h
  simp [toeplitz, hs]

/-- The diagonal Toeplitz entry is the symbol `a 0`; this is the entry required to be nonzero
by the hypothesis `a 0 ≠ 0` of Lemma 3 of the fixed edition. -/
public theorem toeplitz_diagonal {N : ℕ} (l : ℕ) (a : ℕ → ℂ) (s : Fin N) :
    toeplitz (N := N) l a s s = a 0 := by
  simp [toeplitz]

/-- The Toeplitz symbol of a product at lag `l`: the convolution `∑_{i≤l} a_i b_{l-i}` of the
two symbol sequences, i.e. the `l`-th diagonal of the product matrix of Lemma 3. -/
public def toeplitzSymbolMul (a b : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (l + 1), a i * b (l - i)

/-- The zeroth Toeplitz symbol of a product is the product of the zeroth symbols, so the
inverse symbol of Lemma 3(a) has `b 0 = (a 0)⁻¹`. -/
public theorem toeplitzSymbolMul_zero (a b : ℕ → ℂ) :
    toeplitzSymbolMul a b 0 = a 0 * b 0 := by
  simp [toeplitzSymbolMul]

/-- The Toeplitz symbol product is commutative, `a * b = b * a` at every lag; this is the
symbol-level form of the assertion in Lemma 3(a) of the fixed edition that the formal inverse
of a Toeplitz matrix is again Toeplitz and is determined by a unique sequence `(b_u)`. -/
public theorem toeplitzSymbolMul_comm (a b : ℕ → ℂ) (l : ℕ) :
    toeplitzSymbolMul a b l = toeplitzSymbolMul b a l := by
  unfold toeplitzSymbolMul
  rw [← Finset.sum_range_reflect (fun i => a i * b (l - i)) (l + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : (l + 1) - 1 - i = l - i := by rw [Nat.add_sub_cancel]
  have h2 : l - (l - i) = i := Nat.sub_sub_self (Nat.lt_succ_iff.mp hi)
  rw [h1, h2]
  ring

end

end QatlibQuantumMeasurement.Papers.DispPhoton09
