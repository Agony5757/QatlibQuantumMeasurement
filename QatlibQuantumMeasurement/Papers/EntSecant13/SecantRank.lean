module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Neighborhoods

@[expose] public section

/-!
# Secant rank and projection reduction (`EntSecant13`)

Finite-decomposition rank bounds relative to a set of affine-cone generators, topological
border-rank bounds, and a general projection form of Lemma 7.3 from Sawicki–Tsanov,
arXiv:1302.4459v1. The projection theorem identifies the algebraic step shared by the
Segre, Veronese and Plücker reductions; it does not assert the missing sphericity theorem.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Topology
open Filter Set

universe u v w

variable {𝕜 : Type u} {V : Type v} {W : Type w}
variable [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]

/-- `RankAtMost X r ψ` means that `ψ` is a sum of `r` elements of the generating set `X`.
For an affine cone `X`, the least such `r` is the secant rank of `ψ`. -/
public def RankAtMost (X : Set V) (r : ℕ) (ψ : V) : Prop :=
  ∃ f : Fin r → V, (∀ i, f i ∈ X) ∧ ∑ i, f i = ψ

/-- The generators fixed by a linear projection, representing the coherent states of the
projected subsystem. -/
public def FixedGenerators (X : Set V) (p : V →ₗ[𝕜] V) : Set V :=
  {x | x ∈ X ∧ p x = x}

/-- A zero-term decomposition represents exactly the zero vector. -/
public theorem rankAtMost_zero_iff (X : Set V) (ψ : V) :
    RankAtMost X 0 ψ ↔ ψ = 0 := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hzero : (0 : V) = ψ := by simpa using hsum
    exact hzero.symm
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

/-- Every genuine decomposition also gives a one-term decomposition after collecting its sum. -/
public theorem rankAtMost_one_of_mem {X : Set V} {ψ : V} (hψ : ψ ∈ X) :
    RankAtMost X 1 ψ := by
  refine ⟨fun _ => ψ, ?_, by simp⟩
  intro i
  exact hψ

/-- A linear map preserves rank bounds when it sends the ambient generators into the target
generating set. -/
public theorem rankAtMost_map [AddCommMonoid W] [Module 𝕜 W]
    {X : Set V} {Y : Set W} (f : V →ₗ[𝕜] W) (hXY : ∀ x ∈ X, f x ∈ Y)
    {r : ℕ} {ψ : V} (h : RankAtMost X r ψ) : RankAtMost Y r (f ψ) := by
  rcases h with ⟨g, hg, hsum⟩
  refine ⟨fun i => f (g i), fun i => hXY (g i) (hg i), ?_⟩
  rw [← hsum, map_sum]

/-- **Projection form of Lemma 7.3.** If `p` fixes `ψ`, maps `X` into itself and is idempotent
on `X`, then an `r`-term decomposition relative to `X` is equivalent to one relative to the
fixed generators. Projecting each summand proves the nontrivial direction. -/
public theorem rankAtMost_fixedGenerators_iff {X : Set V} {p : V →ₗ[𝕜] V}
    {r : ℕ} {ψ : V} (hpψ : p ψ = ψ) (hpX : ∀ x ∈ X, p x ∈ X)
    (hpp : ∀ x ∈ X, p (p x) = p x) :
    RankAtMost X r ψ ↔ RankAtMost (FixedGenerators X p) r ψ := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    refine ⟨fun i => p (f i), ?_, ?_⟩
    · intro i
      exact ⟨hpX (f i) (hf i), hpp (f i) (hf i)⟩
    · rw [← hsum, ← map_sum, hsum, hpψ]
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i => (hf i).1, hsum⟩

/-- `BorderRankAtMost X r ψ` places `ψ` in the topological closure of the vectors having an
`r`-term `X`-decomposition. This is the vector-space form of the second secant condition. -/
public def BorderRankAtMost [TopologicalSpace V] (X : Set V) (r : ℕ) (ψ : V) : Prop :=
  ψ ∈ closure {v | RankAtMost X r v}

/-- A rank bound implies the corresponding border-rank bound. -/
public theorem borderRankAtMost_of_rankAtMost [TopologicalSpace V]
    {X : Set V} {r : ℕ} {ψ : V} (h : RankAtMost X r ψ) : BorderRankAtMost X r ψ :=
  subset_closure h

/-- A convergent sequence of `r`-term decompositions witnesses a topological border-rank bound. -/
public theorem borderRankAtMost_of_tendsto [TopologicalSpace V]
    {X : Set V} {r : ℕ} {ψ : V} {s : ℕ → V}
    (hs : ∀ n, RankAtMost X r (s n)) (hlim : Tendsto s atTop (𝓝 ψ)) :
    BorderRankAtMost X r ψ :=
  mem_closure_of_tendsto hlim (Eventually.of_forall hs)

/-- `ExceptionalAt X r ψ` records the strict rank gap used in Definition 3.1: `ψ` lies in the
closure of the rank-`r` locus but has no `r`-term decomposition itself. -/
public def ExceptionalAt [TopologicalSpace V] (X : Set V) (r : ℕ) (ψ : V) : Prop :=
  BorderRankAtMost X r ψ ∧ ¬ RankAtMost X r ψ

end QatlibQuantumMeasurement.Papers.EntSecant13
