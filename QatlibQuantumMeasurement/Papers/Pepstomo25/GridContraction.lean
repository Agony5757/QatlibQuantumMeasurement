module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Open-boundary rectangular tensor contractions, arXiv:2509.16852v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.Pepstomo25

open scoped ComplexOrder

/-- Sites of a positive-by-positive rectangle, indexed by row and column. -/
abbrev Site (q p : ℕ) := Fin (q + 1) × Fin (p + 1)

/-- Internal bonds, horizontal first and vertical second. Exterior rank-one legs are omitted. -/
abbrev Bond (q p : ℕ) := (Fin (q + 1) × Fin p) ⊕ (Fin q × Fin (p + 1))

/-- First site of an internal nearest-neighbor bond. -/
def bondStart {q p : ℕ} : Bond q p → Site q p
  | .inl (a, b) => (a, b.castSucc)
  | .inr (a, b) => (a.castSucc, b)

/-- Second site of an internal nearest-neighbor bond. -/
def bondEnd {q p : ℕ} : Bond q p → Site q p
  | .inl (a, b) => (a, b.succ)
  | .inr (a, b) => (a.succ, b)

/-- The horizontal and vertical virtual indices attached to a site. -/
abbrev Incident {q p : ℕ} (v : Site q p) := {e : Bond q p // bondStart e = v ∨ bondEnd e = v}

/-- A physical configuration gives the qudit label at each site. -/
abbrev Configuration (q p d : ℕ) := Site q p → Fin d

/-- The physical ket index and the incident virtual indices of a PEPS site tensor. -/
abbrev StateCores {q p : ℕ} (B : Bond q p → Type*) (d : ℕ) :=
  (v : Site q p) → Fin d → ((e : Incident v) → B e.1) → ℂ

/-- The physical bra and ket indices and the incident virtual indices of a PEPO site tensor. -/
abbrev OperatorCores {q p : ℕ} (B : Bond q p → Type*) (d : ℕ) :=
  (v : Site q p) → Fin d → Fin d → ((e : Incident v) → B e.1) → ℂ

variable {q p d : ℕ} {B : Bond q p → Type*} [∀ e, Fintype (B e)]

/-- Eq. (11): one shared index per internal edge, contracted over the rectangle. -/
noncomputable def contractState (A : StateCores B d) (i : Configuration q p d) : ℂ :=
  ∑ s : (e : Bond q p) → B e, ∏ v, A v (i v) (fun e => s e.1)

/-- Eq. (13): the same contraction with one physical row and column index at each site. -/
noncomputable def contractOperator (A : OperatorCores B d) :
    Matrix (Configuration q p d) (Configuration q p d) ℂ :=
  fun i j => ∑ s : (e : Bond q p) → B e, ∏ v, A v (i v) (j v) (fun e => s e.1)

/-- Tensoring the ket and conjugate bra site factors pairs the two independent virtual indices
on each internal edge. -/
noncomputable def densityCores (A : StateCores B d) : OperatorCores (fun e => B e × B e) d :=
  fun v i j s => A v i (fun e => (s e).1) * star (A v j (fun e => (s e).2))

private def splitAssignments : ((e : Bond q p) → B e × B e) ≃
    (((e : Bond q p) → B e) × ((e : Bond q p) → B e)) where
  toFun s := (fun e => (s e).1, fun e => (s e).2)
  invFun s e := (s.1 e, s.2 e)
  left_inv s := by funext e; exact Prod.eta (s e)
  right_inv s := rfl

/-- The pure density `u u†` in Section 2.2 has an explicit double-layer PEPO representation
on the same lattice, with the product of the ket and bra bond dimensions on each edge. -/
theorem contract_densityCores (A : StateCores B d) :
    contractOperator (densityCores A) = Matrix.vecMulVec (contractState A) (star (contractState A)) := by
  ext i j
  let f (s : (e : Bond q p) → B e) := ∏ v, A v (i v) (fun e => s e.1)
  change (∑ s : (e : Bond q p) → B e × B e,
      ∏ v, A v (i v) (fun e => (s e.1).1) * star (A v (j v) (fun e => (s e.1).2))) =
    (∑ s, f s) * star (∑ s : (e : Bond q p) → B e, ∏ v, A v (j v) (fun e => s e.1))
  rw [star_sum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (splitAssignments (B := B))
  intro s
  rw [Finset.prod_mul_distrib]
  simp only [splitAssignments, Equiv.coe_fn_mk, f, star_prod]

/-- The local virtual dimension of the pure-density PEPO is the square of the PEPS dimension. -/
theorem density_bond_dimension (e : Bond q p) :
    Fintype.card (B e × B e) = Fintype.card (B e) ^ 2 := by
  rw [Fintype.card_prod, pow_two]

/-- The double-layer construction gives a positive semidefinite matrix. -/
theorem contract_densityCores_posSemidef (A : StateCores B d) :
    (contractOperator (densityCores A)).PosSemidef := by
  rw [contract_densityCores]
  exact Matrix.posSemidef_vecMulVec_self_star _

end QatlibQuantumMeasurement.Papers.Pepstomo25
