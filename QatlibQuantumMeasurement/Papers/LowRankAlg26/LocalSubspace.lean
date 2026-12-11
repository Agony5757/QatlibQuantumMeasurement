module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Global subspace from local constraints

Formalization of Section III-B ("Global Subspace from Local Constraints", p. 3, before
Eq. (3)) of *Tomography by Design: An Algebraic Approach to Low-Rank Quantum States*
(arXiv:2602.15202v1).

The state is represented by a `ℂ`-linear endomorphism `ρ` of a finite-dimensional vector
space `V`; only its linear structure is used. A local observation pattern is a family of
coordinate restrictions `S l : V →ₗ[ℂ] U l` (the paper's selection matrices `Sᵀ_{r_l}`)
together with the observed principal submatrices `A l : U l →ₗ[ℂ] U l` (the paper's
`ρ_obs^(l)`, acting on the selected coordinates). For each block the lifted constraint
subspace is

  `liftedConstraint (S l) (A l) = Submodule.comap (S l) (LinearMap.range (A l))`,

which is the paper's `Q_l = {v | S_lᵀ v ∈ range ρ_obs^(l)}`.

Main results:

* `range_le_liftedConstraint_iff`: for a single block, `col ρ ⊆ Q_l` is equivalent to the
  isorank condition `range (S_lᵀ ρ) ⊆ range ρ_obs^(l)`;
* `range_le_iInf_liftedConstraint`: if every block is isorank with the restricted
  operator, then `col ρ ⊆ ⋂ l, Q l` (the display `col ρ ⊆ ⋂_l Q_l`);
* `range_eq_iInf_of_finrank_le`: if moreover `dim (⋂ l, Q l) ≤ dim (col ρ)`, then
  `col ρ = ⋂ l, Q l`, so the global column space is recovered uniquely.

All results hold for an arbitrary index type `ι`; the paper uses the finite index set
`{1, ..., L}`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LowRankAlg26

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The lifted constraint subspace `Q_l = {v | S_lᵀ v ∈ range ρ_obs^(l)}` attached to a
single local block, as defined in Section III-B, p. 3, of arXiv:2602.15202v1: the
preimage under the restriction `S` of the range of the observed block `A`. -/
public def liftedConstraint {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : V →ₗ[ℂ] W) (A : W →ₗ[ℂ] W) : Submodule ℂ V :=
  Submodule.comap S (LinearMap.range A)

omit [FiniteDimensional ℂ V] in
/-- Membership in the lifted constraint subspace: `v ∈ Q_l` if and only if the projected
vector `S_lᵀ v` lies in `range ρ_obs^(l)`. This is the defining property of the subspaces
`Q_l` in Section III-B, p. 3, of arXiv:2602.15202v1. -/
public theorem mem_liftedConstraint {W : Type*} [AddCommGroup W] [Module ℂ W]
    {S : V →ₗ[ℂ] W} {A : W →ₗ[ℂ] W} {v : V} :
    v ∈ liftedConstraint S A ↔ S v ∈ LinearMap.range A :=
  Iff.rfl

/-- The isorank condition of Section III-B, p. 3, of arXiv:2602.15202v1: the observed
block `A` is isorank with the restricted operator `B` when `range B ⊆ range A`, i.e.
`range (S_lᵀ ρ) ⊆ range ρ_obs^(l)`. -/
public def IsIsorankWith {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : W →ₗ[ℂ] W) (B : V →ₗ[ℂ] W) : Prop :=
  LinearMap.range B ≤ LinearMap.range A

omit [FiniteDimensional ℂ V] in
/-- Section III-B, p. 3, of arXiv:2602.15202v1: if the observed principal submatrix
`ρ_obs^(l)` is isorank with the restriction `S_lᵀ ρ`, i.e.
`range (S_lᵀ ρ) ⊆ range ρ_obs^(l)`, then the global column space `col ρ = range ρ` is
contained in the lifted constraint subspace `Q_l`. -/
public theorem range_le_liftedConstraint {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : V →ₗ[ℂ] W) (A : W →ₗ[ℂ] W) (ρ : V →ₗ[ℂ] V)
    (h : IsIsorankWith A (S ∘ₗ ρ)) :
    LinearMap.range ρ ≤ liftedConstraint S A := by
  intro v hv
  rw [mem_liftedConstraint]
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hv
  have hx : (S ∘ₗ ρ) x ∈ LinearMap.range (S ∘ₗ ρ) :=
    LinearMap.mem_range.mpr ⟨x, rfl⟩
  have h' : LinearMap.range (S ∘ₗ ρ) ≤ LinearMap.range A := h
  exact h' hx

omit [FiniteDimensional ℂ V] in
/-- Section III-B, p. 3, of arXiv:2602.15202v1: for a single block, the containment
`col ρ ⊆ Q_l` is equivalent to the isorank condition
`range (S_lᵀ ρ) ⊆ range ρ_obs^(l)`, so the local constraints are exactly the isorank
hypotheses. -/
public theorem range_le_liftedConstraint_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : V →ₗ[ℂ] W) (A : W →ₗ[ℂ] W) (ρ : V →ₗ[ℂ] V) :
    LinearMap.range ρ ≤ liftedConstraint S A ↔ IsIsorankWith A (S ∘ₗ ρ) := by
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    have hv : ρ v ∈ LinearMap.range ρ := LinearMap.mem_range.mpr ⟨v, rfl⟩
    have hQ : ρ v ∈ liftedConstraint S A := h hv
    exact (mem_liftedConstraint (S := S) (A := A) (v := ρ v)).mp hQ
  · intro h
    exact range_le_liftedConstraint S A ρ h

omit [FiniteDimensional ℂ V] in
/-- Section III-B, p. 3, of arXiv:2602.15202v1 (display `col ρ ⊆ ⋂_l Q_l`): if every
observed block is isorank with the corresponding restricted operator,
`range (S_lᵀ ρ) ⊆ range ρ_obs^(l)` for all `l`, then `range ρ ⊆ ⋂ l, Q l`. -/
public theorem range_le_iInf_liftedConstraint {ι : Type*}
    {U : ι → Type*} [∀ l, AddCommGroup (U l)] [∀ l, Module ℂ (U l)]
    (S : ∀ l, V →ₗ[ℂ] U l) (A : ∀ l, U l →ₗ[ℂ] U l) (ρ : V →ₗ[ℂ] V)
    (h : ∀ l, IsIsorankWith (A l) (S l ∘ₗ ρ)) :
    LinearMap.range ρ ≤ ⨅ l, liftedConstraint (S l) (A l) :=
  le_iInf fun l => range_le_liftedConstraint (S l) (A l) ρ (h l)

omit [FiniteDimensional ℂ V] in
/-- Section III-B, p. 3, of arXiv:2602.15202v1: the lifted constraint subspace `Q_l` is
monotone in the observed local range, so sharper local observations give smaller
constraint subspaces. -/
public theorem liftedConstraint_mono {W : Type*} [AddCommGroup W] [Module ℂ W]
    {S : V →ₗ[ℂ] W} {A A' : W →ₗ[ℂ] W} (h : LinearMap.range A ≤ LinearMap.range A') :
    liftedConstraint S A ≤ liftedConstraint S A' := by
  intro v hv
  rw [mem_liftedConstraint] at hv
  rw [mem_liftedConstraint]
  exact h hv

/-- Section III-B, p. 3, of arXiv:2602.15202v1: if all local blocks are isorank with the
restriction and the intersection of the lifted constraint subspaces has dimension at most
that of `col ρ`, then `col ρ = ⋂ l, Q l`, i.e. the global column space is recovered
uniquely from the local submatrices. -/
public theorem range_eq_iInf_of_finrank_le {ι : Type*}
    {U : ι → Type*} [∀ l, AddCommGroup (U l)] [∀ l, Module ℂ (U l)]
    (S : ∀ l, V →ₗ[ℂ] U l) (A : ∀ l, U l →ₗ[ℂ] U l) (ρ : V →ₗ[ℂ] V)
    (h : ∀ l, IsIsorankWith (A l) (S l ∘ₗ ρ))
    (hfin : Module.finrank ℂ (↥(⨅ l, liftedConstraint (S l) (A l))) ≤
      Module.finrank ℂ (LinearMap.range ρ)) :
    LinearMap.range ρ = ⨅ l, liftedConstraint (S l) (A l) :=
  Submodule.eq_of_le_of_finrank_le (range_le_iInf_liftedConstraint S A ρ h) hfin

/-- Section III-B, p. 3, of arXiv:2602.15202v1, minimal-intersection form
`dim (⋂ l, Q l) = R = dim (col ρ)`: if the intersection of the lifted constraint subspaces
has exactly the dimension of `col ρ`, then `col ρ = ⋂ l, Q l`. -/
public theorem range_eq_iInf_of_finrank_eq {ι : Type*}
    {U : ι → Type*} [∀ l, AddCommGroup (U l)] [∀ l, Module ℂ (U l)]
    (S : ∀ l, V →ₗ[ℂ] U l) (A : ∀ l, U l →ₗ[ℂ] U l) (ρ : V →ₗ[ℂ] V)
    (h : ∀ l, IsIsorankWith (A l) (S l ∘ₗ ρ))
    (hfin : Module.finrank ℂ (↥(⨅ l, liftedConstraint (S l) (A l))) =
      Module.finrank ℂ (LinearMap.range ρ)) :
    LinearMap.range ρ = ⨅ l, liftedConstraint (S l) (A l) :=
  range_eq_iInf_of_finrank_le S A ρ h (le_of_eq hfin)

/-- Section III-B, p. 3, of arXiv:2602.15202v1, unique identifiability: any subspace `T`
that contains `col ρ` and whose dimension is at most that of `col ρ` coincides with
`col ρ`. Applied to `T = ⋂ l, Q l`, this is the uniqueness of the global column space
following `col ρ = ⋂_l Q l`. -/
public theorem eq_of_le_of_finrank_le_range
    (ρ : V →ₗ[ℂ] V) (T : Submodule ℂ V)
    (hle : LinearMap.range ρ ≤ T)
    (hfin : Module.finrank ℂ T ≤ Module.finrank ℂ (LinearMap.range ρ)) :
    T = LinearMap.range ρ :=
  (Submodule.eq_of_le_of_finrank_le hle hfin).symm

omit [FiniteDimensional ℂ V] in
/-- Section III-B, p. 3, of arXiv:2602.15202v1: for a single observed block, the isorank
condition together with `dim (range ρ_obs^(l)) ≤ dim (range (S_lᵀ ρ))` forces
`range (S_lᵀ ρ) = range ρ_obs^(l)`, so the local observation exhausts the restricted
column space. -/
public theorem range_eq_of_finrank_le {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    (S : V →ₗ[ℂ] W) (A : W →ₗ[ℂ] W) (ρ : V →ₗ[ℂ] V)
    (h : IsIsorankWith A (S ∘ₗ ρ))
    (hfin : Module.finrank ℂ (LinearMap.range A) ≤
      Module.finrank ℂ (LinearMap.range (S ∘ₗ ρ))) :
    LinearMap.range (S ∘ₗ ρ) = LinearMap.range A := by
  have h' : LinearMap.range (S ∘ₗ ρ) ≤ LinearMap.range A := h
  exact Submodule.eq_of_le_of_finrank_le h' hfin

end QatlibQuantumMeasurement.Papers.LowRankAlg26

end
