module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Local-projection reconstruction of finite-dimensional bipartite states

Algebraic core of

  F. E. S. Steinhoff and M. C. de Oliveira,
  *State reconstruction of finite dimensional compound systems via local projective
  measurements and one-way classical communication*, arXiv:0903.3249v1.

A bipartite state is a matrix `ρ : Matrix (ι × κ) (ι × κ) ℂ`, where `ι` indexes Alice's
computational basis and `κ` indexes Bob's; `block ρ i j` is the `κ × κ` submatrix `A i j`
of Eq. (1).  `mtrace M = ∑ i, M i i` is the matrix trace `Tr` (`mtrace_eq_trace` shows
that it agrees with Mathlib's `Matrix.trace`).

Main results:

* `partialTraceB_apply` (Lemma 1, Eq. (2)): the `(i, j)` entry of Alice's reduced state
  `ρA` is the trace of the submatrix `A i j`.
* `trace_partialTraceB` (Lemma 1): `Tr ρA = Tr ρ`.
* `partialTraceA_projApply` (Proposition 1, Eq. (4)): the unnormalized Bob state after
  Alice projects onto `|ψ⟩ = ∑ m, α m • |m⟩` is `∑ m n, α m α n* A n m`.
* `trace_postStateNum` (Proposition 1, Eq. (3)): its normalization scalar is
  `∑ m n, α m α n* (ρA) n m`.
* `hsPair_tensorOp` (Eq. (6)): the Hilbert–Schmidt coefficient of `A ⊗ B` factorizes
  through the partial contraction of `ρ` with `B`.
* `reconstruct_of_dualFrames` (Sec. II-III, Eq. (6)): dual local frames produce a
  complete tomographic tensor-product frame,
  `ρ = ∑ i j, Tr((A i ⊗ B j) ρ) • (A' i ⊗ B' j)`.
-/

namespace QatlibQuantumMeasurement.Papers.LocalProj09

@[expose] public section

open scoped Matrix

/-! ## Elementary reindexings of finite sums -/

/-- Reindexing step used in the proof of Eq. (6) of 0903.3249v1: in a fourfold finite
sum the two middle indices can be exchanged. -/
public theorem sum_sum_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_comm

/-- Reindexing step used in the proof of Eq. (3) of 0903.3249v1: a threefold finite sum
can be rotated cyclically. -/
public theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (g : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, g a b c) = ∑ b, ∑ c, ∑ a, g a b c := by
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

/-! ## Trace, submatrices and Lemma 1 (Eqs. (1)-(2)) -/

/-- The matrix trace `Tr M = ∑ i, M i i`, used for the bipartite-state equations
(2)-(4) of 0903.3249v1. -/
public def mtrace {m : Type*} [Fintype m] (M : Matrix m m ℂ) : ℂ :=
  ∑ i, M i i

/-- The formal trace `mtrace` is Mathlib's `Matrix.trace` (Eq. (2) of 0903.3249v1). -/
public theorem mtrace_eq_trace {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    mtrace M = M.trace := by
  simp [mtrace, Matrix.trace]

/-- The `κ × κ` submatrix `A i j` of a bipartite state `ρ` in the computational basis of
Eq. (1) of 0903.3249v1. -/
public def block {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    Matrix κ κ ℂ :=
  fun a b => ρ (i, a) (j, b)

/-- Alice's reduced density matrix `ρA = Tr_B ρ` of Eq. (2) of 0903.3249v1: the `(i, j)`
entry is the trace of the submatrix `A i j`. -/
public def partialTraceB {ι κ : Type*} [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun i j => mtrace (block ρ i j)

/-- Lemma 1 of 0903.3249v1, Eq. (2): the `(i, j)` entry of Alice's reduced state is
`∑ ν, ρ (i, ν) (j, ν)`, i.e. the trace of the submatrix `A i j`. -/
public theorem partialTraceB_apply {ι κ : Type*} [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    partialTraceB ρ i j = ∑ ν : κ, ρ (i, ν) (j, ν) := by
  simp [partialTraceB, block, mtrace]

/-- Lemma 1 of 0903.3249v1: the partial trace over Bob preserves the trace,
`Tr ρA = Tr ρ`. -/
public theorem trace_partialTraceB {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    mtrace (partialTraceB ρ) = mtrace ρ := by
  simp only [mtrace]
  rw [Fintype.sum_prod_type]
  simp [partialTraceB_apply]

/-! ## Proposition 1: post-selection on Alice's subsystem (Eqs. (3)-(5)) -/

/-- The rank-one projector `|ψ⟩⟨ψ|`, with `|ψ⟩ = ∑ m, α m • |m⟩`, on Alice's subsystem
(Proposition 1 of 0903.3249v1). -/
public def proj {ι : Type*} (α : ι → ℂ) : Matrix ι ι ℂ :=
  fun m n => α m * star (α n)

/-- The action of `P_|ψ⟩ ⊗ I_B` on the bipartite matrix `ρ`, written out in the
computational basis: `((P ⊗ I) ρ) (μ, b) (ν, c) = ∑ ν', P μ ν' * ρ (ν', b) (ν, c)`
(Proposition 1 of 0903.3249v1). -/
public def projApply {ι κ : Type*} [Fintype ι]
    (α : ι → ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun x y => ∑ ν : ι, proj α x.1 ν * ρ (ν, x.2) y

/-- Partial trace over Alice: `(Tr_A M) a b = ∑ ν, M (ν, a) (ν, b)`
(Proposition 1 of 0903.3249v1). -/
public def partialTraceA {ι κ : Type*} [Fintype ι]
    (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  fun a b => ∑ ν : ι, M (ν, a) (ν, b)

/-- The numerator `∑ m n, α m α n* A n m` of Bob's post-selected state in Proposition 1,
Eq. (3)-(4) of 0903.3249v1. -/
public def postStateNum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (α : ι → ℂ) : Matrix κ κ ℂ :=
  ∑ m : ι, ∑ n : ι, (α m * star (α n)) • block ρ n m

/-- The denominator `∑ m n, α m α n* (ρA) n m` of Bob's post-selected state in
Proposition 1, Eq. (3)-(5) of 0903.3249v1. -/
public def postStateDen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (α : ι → ℂ) : ℂ :=
  ∑ m : ι, ∑ n : ι, α m * star (α n) * partialTraceB ρ n m

/-- Proposition 1 of 0903.3249v1, Eq. (4): the partial trace over Alice of
`(P_|ψ⟩ ⊗ I) ρ` is `∑ m n, α m α n* A n m`. -/
public theorem partialTraceA_projApply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (α : ι → ℂ) :
    partialTraceA (projApply α ρ) = postStateNum ρ α := by
  ext a b
  simp [partialTraceA, projApply, postStateNum, proj, block, Matrix.sum_apply,
    Matrix.smul_apply, mul_assoc]

/-- Proposition 1 of 0903.3249v1, Eq. (3): the trace of the numerator
`∑ m n, α m α n* A n m` of the post-selected state equals the scalar
`∑ m n, α m α n* (ρA) n m`. -/
public theorem trace_postStateNum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (α : ι → ℂ) :
    mtrace (postStateNum ρ α) = postStateDen ρ α := by
  simp only [mtrace, postStateNum, postStateDen, block, partialTraceB_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [sum_rotate]
  simp only [Finset.mul_sum, mul_assoc]

/-- Proposition 1 of 0903.3249v1, Eq. (3): Bob's normalized post-selected state
`ρB = D⁻¹ • N`, where `N = ∑ m n, α m α n* A n m` and `D = ∑ m n, α m α n* (ρA) n m`,
satisfies `D • ρB = N`. -/
public theorem postStateDen_smul_normalized {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (α : ι → ℂ) (h : postStateDen ρ α ≠ 0) :
    postStateDen ρ α • ((postStateDen ρ α)⁻¹ • postStateNum ρ α) = postStateNum ρ α := by
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-! ## Hilbert–Schmidt pairing, tensor products and Eq. (6) -/

/-- The Hilbert–Schmidt pairing `⟨M, N⟩ = Tr(M† N) = ∑ x y, M y x* * N y x`; it is the
coefficient of the tomographic expansion of Eq. (6) of 0903.3249v1. -/
public def hsPair {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) : ℂ :=
  ∑ x, ∑ y, star (M y x) * N y x

/-- Entry form of the Hilbert–Schmidt pairing used for the coefficients of Eq. (6) of
0903.3249v1. -/
public theorem hsPair_apply {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) : hsPair M N = ∑ x, ∑ y, star (M y x) * N y x := rfl

/-- The Hilbert–Schmidt pairing is `Tr(M† N)`, Eq. (6) of 0903.3249v1. -/
public theorem hsPair_eq_mtrace {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) : hsPair M N = mtrace (Mᴴ * N) := by
  simp [hsPair, mtrace, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The Hilbert–Schmidt pairing is `Tr(M† N)` for Mathlib's matrix trace, Eq. (6) of
0903.3249v1. -/
public theorem hsPair_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) : hsPair M N = (Mᴴ * N).trace := by
  rw [hsPair_eq_mtrace, mtrace_eq_trace]

/-- The Kronecker product `A ⊗ B` of single-party operators in the computational basis
ordering of Eq. (1) of 0903.3249v1. -/
public def tensorOp {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  fun x y => A x.1 y.1 * B x.2 y.2

/-- Entry form of the Kronecker product, Eq. (1) of 0903.3249v1. -/
public theorem tensorOp_apply {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (i j : ι) (a b : κ) :
    tensorOp A B (i, a) (j, b) = A i j * B a b := by
  simp [tensorOp]

/-- The Kronecker product of Hermitian operators is Hermitian; this passes from the
Hilbert–Schmidt form to the trace form of Eq. (6) of 0903.3249v1. -/
public theorem tensorOp_conjTranspose {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (tensorOp A B)ᴴ = tensorOp Aᴴ Bᴴ := by
  ext x y
  simp [tensorOp, Matrix.conjTranspose_apply]

/-- Partial contraction of a bipartite state with a single-party operator `B`:
`(X B ρ) u v = ∑ r s, B s r* * ρ (u, s) (v, r)`.  It is the single-party matrix whose
Hilbert–Schmidt coefficient with `A` gives the bipartite coefficient `Tr((A ⊗ B) ρ)` of
Eq. (6) of 0903.3249v1. -/
public def partialContract {ι κ : Type*} [Fintype κ]
    (B : Matrix κ κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun u v => ∑ r : κ, ∑ s : κ, star (B s r) * ρ (u, s) (v, r)

/-- Eq. (6) of 0903.3249v1: the tomographic coefficient `Tr((A ⊗ B) ρ)` factorizes as the
single-party coefficient of `A` with the partial contraction `X B ρ`. -/
public theorem hsPair_tensorOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    hsPair (tensorOp A B) ρ = hsPair A (partialContract B ρ) := by
  simp only [hsPair, tensorOp, partialContract, star_mul]
  simp only [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_sum_swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Eq. (6) of 0903.3249v1: the trace form of the tensor factorization,
`Tr((A ⊗ B) ρ) = Tr(A (X B ρ))` for Hermitian `A`. -/
public theorem hsPair_eq_mtrace_of_hermitian {m : Type*} [Fintype m]
    (M N : Matrix m m ℂ) (hM : Mᴴ = M) : hsPair M N = mtrace (M * N) := by
  rw [hsPair_eq_mtrace, hM]

/-! ## Dual frames and the local-projection reconstruction theorem -/

/-- The family `{A i}` with dual family `{A' i}` is a dual frame for the single-party
operator space, Eq. (6) of 0903.3249v1: every operator `X` satisfies
`X = ∑ i, Tr((A i)† X) • A' i`. -/
public def IsDualFrame {ι σ : Type*} [Fintype ι] [Fintype σ]
    (A A' : σ → Matrix ι ι ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, ∑ i : σ, hsPair (A i) X • A' i = X

/-- Entry form of the dual-frame reconstruction identity, Eq. (6) of 0903.3249v1. -/
public theorem dualFrame_apply {ι σ : Type*} [Fintype ι] [Fintype σ]
    {A A' : σ → Matrix ι ι ℂ} (h : IsDualFrame A A') (X : Matrix ι ι ℂ) (m n : ι) :
    ∑ i : σ, hsPair (A i) X * A' i m n = X m n := by
  have h' := congrFun (congrFun (h X) m) n
  simpa [Matrix.sum_apply, Matrix.smul_apply] using h'

/-- The dual-frame identity of Eq. (6) of 0903.3249v1 with an extra scalar factor, used
to multiply through the reconstruction sum. -/
public theorem dualFrame_entry_mul {ι σ : Type*} [Fintype ι] [Fintype σ]
    {A A' : σ → Matrix ι ι ℂ} (h : IsDualFrame A A') (X : Matrix ι ι ℂ) (m n : ι)
    (c : ℂ) :
    ∑ i : σ, hsPair (A i) X * (A' i m n * c) = X m n * c := by
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, dualFrame_apply h X m n]

/-- The local-projection reconstruction theorem of 0903.3249v1 (Sec. II-III, Eq. (6)):
if `{A i}` and `{A' i}` are dual frames of Alice's operator space and `{B j}`, `{B' j}`
are dual frames of Bob's, then the tensor products `{A i ⊗ B j}` form a complete
tomographic frame with dual frame `{A' i ⊗ B' j}`, and every bipartite state `ρ` is
reconstructed from the local statistics `Tr((A i ⊗ B j) ρ)` as
`ρ = ∑ i j, Tr((A i ⊗ B j) ρ) • (A' i ⊗ B' j)`. -/
public theorem reconstruct_of_dualFrames {ι κ σ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    (A A' : σ → Matrix ι ι ℂ) (B B' : τ → Matrix κ κ ℂ)
    (hA : IsDualFrame A A') (hB : IsDualFrame B B')
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ∑ p : σ × τ, hsPair (tensorOp (A p.1) (B p.2)) ρ • tensorOp (A' p.1) (B' p.2) = ρ := by
  funext m
  funext n
  obtain ⟨mA, mB⟩ := m
  obtain ⟨nA, nB⟩ := n
  have h1 : (∑ p : σ × τ, hsPair (tensorOp (A p.1) (B p.2)) ρ •
          tensorOp (A' p.1) (B' p.2)) (mA, mB) (nA, nB)
      = ∑ p : σ × τ, hsPair (tensorOp (A p.1) (B p.2)) ρ *
          (A' p.1 mA nA * B' p.2 mB nB) := by
    simp [tensorOp_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  have h2 : ∀ j : τ,
      ∑ i : σ, hsPair (A i) (partialContract (B j) ρ) * (A' i mA nA * B' j mB nB)
        = partialContract (B j) ρ mA nA * B' j mB nB :=
    fun j => dualFrame_entry_mul hA (partialContract (B j) ρ) mA nA (B' j mB nB)
  simp only [hsPair_tensorOp, h2]
  have h3 : ∀ j : τ, partialContract (B j) ρ mA nA
      = hsPair (B j) (fun u v => ρ (mA, u) (nA, v)) := fun _ => rfl
  simp only [h3]
  exact dualFrame_apply hB (fun u v => ρ (mA, u) (nA, v)) mB nB

/-- The local-projection reconstruction theorem of 0903.3249v1 in the trace form stated
in the paper, `ρ = ∑ i j, Tr((A i ⊗ B j) ρ) • (A' i ⊗ B' j)`, for Hermitian local
families. -/
public theorem reconstruct_of_dualFrames_trace {ι κ σ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    (A A' : σ → Matrix ι ι ℂ) (B B' : τ → Matrix κ κ ℂ)
    (hA : IsDualFrame A A') (hB : IsDualFrame B B')
    (hAh : ∀ i, (A i)ᴴ = A i) (hBh : ∀ j, (B j)ᴴ = B j)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ∑ p : σ × τ, mtrace (tensorOp (A p.1) (B p.2) * ρ) • tensorOp (A' p.1) (B' p.2) = ρ := by
  conv_rhs => rw [← reconstruct_of_dualFrames A A' B B' hA hB ρ]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hHerm : (tensorOp (A p.1) (B p.2))ᴴ = tensorOp (A p.1) (B p.2) := by
    rw [tensorOp_conjTranspose, hAh p.1, hBh p.2]
  rw [hsPair_eq_mtrace_of_hermitian (tensorOp (A p.1) (B p.2)) ρ hHerm]

/-- Completeness of the local tomographic frame of 0903.3249v1 (Sec. II-III): if all the
local statistics `Tr((A i ⊗ B j) ρ)` of a bipartite operator vanish, then `ρ = 0`, so
the tensor-product frame is a complete set of tomographic observables. -/
public theorem eq_zero_of_forall_hsPair_eq_zero {ι κ σ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    (A A' : σ → Matrix ι ι ℂ) (B B' : τ → Matrix κ κ ℂ)
    (hA : IsDualFrame A A') (hB : IsDualFrame B B')
    (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (hρ : ∀ p : σ × τ, hsPair (tensorOp (A p.1) (B p.2)) ρ = 0) : ρ = 0 := by
  rw [← reconstruct_of_dualFrames A A' B B' hA hB ρ]
  simp [hρ]

end

end QatlibQuantumMeasurement.Papers.LocalProj09
