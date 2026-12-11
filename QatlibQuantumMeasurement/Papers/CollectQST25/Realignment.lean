module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Positivity

/-!
# Perfect-shuffle realignment for generalized collective quantum tomography

Formalization of Eq. (35) on p. 7 of *Generalized collective quantum
tomography: algorithm design, optimization, and validation*
(arXiv:2510.25466v1), the key step of Problem 1.2 in the closed-form solution of
D-QST.
-/

open scoped BigOperators

namespace QatlibQuantumMeasurement.Papers.CollectQST25

@[expose] public section

/-- The perfect-shuffle realignment `R` of 2510.25466v1, p. 7 (Problem 1.2,
immediately above Eq. (35)): a bipartite matrix `M` on `(A × B) × (A × B)` is
sent to the matrix on `(A × A) × (B × B)` with entries
`R M (a₁, a₂) (b₁, b₂) = M (a₁, b₁) (a₂, b₂)`. -/
public def realign {α β : Type*} (M : Matrix (α × β) (α × β) ℂ) : Matrix (α × α) (β × β) ℂ :=
  fun a b => M (a.1, b.1) (a.2, b.2)

/-- The inverse permutation of `realign`, sending a matrix on `(A × A) × (B × B)`
back to a matrix on `(A × B) × (A × B)` (2510.25466v1, p. 7, Eq. (35)). -/
public def realignInv {α β : Type*} (N : Matrix (α × α) (β × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun i j => N (i.1, j.1) (i.2, j.2)

/-- The perfect shuffle as an equivalence of index types; it is the permutation
of entries underlying the realignment `R` of 2510.25466v1, p. 7, Eq. (35). -/
public def shuffleEquiv (α β : Type*) : ((α × β) × (α × β)) ≃ ((α × α) × (β × β)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv p := by
    rcases p with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rfl
  right_inv q := by
    rcases q with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    rfl

/-- `realign` followed by `realignInv` is the identity. -/
public theorem realignInv_realign {α β : Type*} (M : Matrix (α × β) (α × β) ℂ) :
    realignInv (realign M) = M := by
  ext i j
  simp [realignInv, realign]

/-- `realignInv` followed by `realign` is the identity. -/
public theorem realign_realignInv {α β : Type*} (N : Matrix (α × α) (β × β) ℂ) :
    realign (realignInv N) = N := by
  ext a b
  simp [realign, realignInv]

/-- The Kronecker product `ρ₁ ⊗ ρ₂` of two square matrices, with entries
`(ρ₁ ⊗ ρ₂) (a₁, b₁) (a₂, b₂) = ρ₁ a₁ a₂ * ρ₂ b₁ b₂`. -/
public def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- Vectorization `vec` of a square matrix on the product index type. -/
public def vec {α : Type*} (A : Matrix α α ℂ) : α × α → ℂ := fun i => A i.1 i.2

/-- The outer product `u vᵀ` of two vectors. -/
public def outer {α β : Type*} (u : α → ℂ) (v : β → ℂ) : Matrix α β ℂ := fun i j => u i * v j

/-- The squared Frobenius norm `∑ᵢⱼ ‖Mᵢⱼ‖²` of a complex matrix. -/
public noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ p : m × n, ‖M p.1 p.2‖ ^ 2

/-- The Frobenius norm `‖M‖_F = √(∑ᵢⱼ ‖Mᵢⱼ‖²)` of a complex matrix. -/
public noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobSq M)

/-- Eq. (35) of 2510.25466v1, p. 7, first half: the perfect-shuffle realignment
sends a Kronecker product to the outer product of the vectorizations,
`R (ρ₁ ⊗ ρ₂) = vec ρ₁ (vec ρ₂)ᵀ`. -/
public theorem realign_kron {α β : Type*} (ρ₁ : Matrix α α ℂ) (ρ₂ : Matrix β β ℂ) :
    realign (kron ρ₁ ρ₂) = outer (vec ρ₁) (vec ρ₂) := by
  ext a b
  simp [realign, kron, outer, vec]

/-- The squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobSq M := by
  refine Finset.sum_nonneg (fun p _ => ?_)
  positivity

/-- The realignment preserves the squared Frobenius norm: `‖R M‖_F² = ‖M‖_F²`. -/
public theorem frobSq_realign {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : frobSq (realign M) = frobSq M := by
  have hterm : ∀ p : (α × β) × (α × β),
      ‖realign M (shuffleEquiv α β p).1 (shuffleEquiv α β p).2‖ ^ 2 = ‖M p.1 p.2‖ ^ 2 := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rfl
  calc
    frobSq (realign M)
        = ∑ q : (α × α) × (β × β), ‖realign M q.1 q.2‖ ^ 2 := rfl
    _ = ∑ p : (α × β) × (α × β),
          ‖realign M (shuffleEquiv α β p).1 (shuffleEquiv α β p).2‖ ^ 2 :=
        (Equiv.sum_comp (shuffleEquiv α β)
          (fun q : (α × α) × (β × β) => ‖realign M q.1 q.2‖ ^ 2)).symm
    _ = ∑ p : (α × β) × (α × β), ‖M p.1 p.2‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        exact hterm p
    _ = frobSq M := rfl

/-- Eq. (35) of 2510.25466v1, p. 7, squared form:
`‖M - ρ₁ ⊗ ρ₂‖_F² = ‖R M - vec ρ₁ (vec ρ₂)ᵀ‖_F²`. -/
public theorem frobSq_sub_kron {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) (ρ₁ : Matrix α α ℂ) (ρ₂ : Matrix β β ℂ) :
    frobSq (M - kron ρ₁ ρ₂) = frobSq (realign M - outer (vec ρ₁) (vec ρ₂)) := by
  have hterm : ∀ p : (α × β) × (α × β),
      ‖(M - kron ρ₁ ρ₂) p.1 p.2‖ ^ 2
        = ‖(realign M - outer (vec ρ₁) (vec ρ₂)) (shuffleEquiv α β p).1
            (shuffleEquiv α β p).2‖ ^ 2 := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rfl
  calc
    frobSq (M - kron ρ₁ ρ₂)
        = ∑ p : (α × β) × (α × β), ‖(M - kron ρ₁ ρ₂) p.1 p.2‖ ^ 2 := rfl
    _ = ∑ p : (α × β) × (α × β),
          ‖(realign M - outer (vec ρ₁) (vec ρ₂)) (shuffleEquiv α β p).1
            (shuffleEquiv α β p).2‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        exact hterm p
    _ = ∑ q : (α × α) × (β × β),
          ‖(realign M - outer (vec ρ₁) (vec ρ₂)) q.1 q.2‖ ^ 2 :=
        Equiv.sum_comp (shuffleEquiv α β)
          (fun q : (α × α) × (β × β) =>
            ‖(realign M - outer (vec ρ₁) (vec ρ₂)) q.1 q.2‖ ^ 2)
    _ = frobSq (realign M - outer (vec ρ₁) (vec ρ₂)) := rfl

/-- Eq. (35) of 2510.25466v1, p. 7, unsquared Frobenius norm form:
`‖M - ρ₁ ⊗ ρ₂‖_F = ‖R M - vec ρ₁ (vec ρ₂)ᵀ‖_F`. -/
public theorem frobNorm_sub_kron {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) (ρ₁ : Matrix α α ℂ) (ρ₂ : Matrix β β ℂ) :
    frobNorm (M - kron ρ₁ ρ₂) = frobNorm (realign M - outer (vec ρ₁) (vec ρ₂)) := by
  unfold frobNorm
  exact congrArg Real.sqrt (frobSq_sub_kron M ρ₁ ρ₂)

end

end QatlibQuantumMeasurement.Papers.CollectQST25
