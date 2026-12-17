module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Indexed marginal imposition and linear feasibility

Propositions 2, 3 and 5–7 of arXiv:2209.14154v1. Rᵢ denotes reduction
followed by normalized identity extension. The general result needs only
idempotence and commutation of these linear maps and agreement of targets
on pairwise intersections. Each nonempty sublist contributes separately.
-/

@[expose] public section

open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

/-- Extend a marginal by the maximally mixed operator on its complement. -/
public noncomputable def extend {d : ℕ} (e : ℕ) (A : Operator d) :
    Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  TensorGate A ((e : ℂ)⁻¹ • (1 : Operator e))

/-- The extension is a right inverse of partial trace at positive dimension. -/
public theorem trace_extend {d e : ℕ} (he : 0 < e) (A : Operator d) :
    PartialTrace (extend e A) = A := by
  ext i j
  have h : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  simp [PartialTrace, extend, tensorGate_apply]
  field_simp

/-- Extracting and re-extending a marginal is an idempotent operation. -/
public theorem extension_idem {d e : ℕ} (he : 0 < e)
    (X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    extend e (PartialTrace (extend e (PartialTrace X))) = extend e (PartialTrace X) := by
  rw [trace_extend he]

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]
variable (R : ι → V →ₗ[ℂ] V) (σ : ι → V)

/-- Replace the old extended marginal by the prescribed one. -/
public noncomputable def impose (i : ι) (X : V) : V := X - R i X + σ i

/-- Apply the last constraint in the list first. -/
public noncomputable def sweep : List ι → V → V
  | [], X => X
  | i :: is, X => impose R σ i (sweep is X)

/-- After one replacement the required marginal is exact. -/
public theorem imposed (i : ι) (X : V) (hid : ∀ Y, R i (R i Y) = R i Y)
    (hσ : R i (σ i) = σ i) : R i (impose R σ i X) = σ i := by
  simp [impose, hid, hσ]

/-- An already fixed marginal survives a second imposition provided the
overlap agrees and the two reduction maps commute. -/
public theorem preserved (i j : ι) (X : V) (hx : R j X = σ j)
    (hc : ∀ Y, R j (R i Y) = R i (R j Y)) (hs : R j (σ i) = R i (σ j)) :
    R j (impose R σ i X) = σ j := by
  simp [impose, hc, hx, hs]

/-- A pair of impositions commutes precisely when the two targets coincide
on the overlap, for commuting linear reductions. -/
public theorem commute_iff (i j : ι) (hc : ∀ Y, R j (R i Y) = R i (R j Y)) :
    Function.Commute (impose R σ i) (impose R σ j) ↔ R i (σ j) = R j (σ i) := by
  constructor
  · intro h
    have he := h 0
    simp only [impose, map_zero, sub_zero, zero_add] at he
    exact neg_injective (add_left_cancel (a := σ i + σ j) (by
      calc
        σ i + σ j + -R i (σ j) = σ j - R i (σ j) + σ i := by abel
        _ = σ i - R j (σ i) + σ j := he
        _ = σ i + σ j + -R j (σ i) := by abel))
  · intro hs X
    simp only [impose, map_add, map_sub, hc, hs]
    abel

/-- After the full sweep all imposed marginals agree with their targets. -/
public theorem sweep_exact (hid : ∀ i X, R i (R i X) = R i X)
    (ht : ∀ i, R i (σ i) = σ i) (hc : ∀ i j X, R j (R i X) = R i (R j X))
    (hs : ∀ i j, R j (σ i) = R i (σ j)) (is : List ι) (X : V) :
    ∀ j ∈ is, R j (sweep R σ is X) = σ j := by
  induction is with
  | nil => simp
  | cons i is ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · exact imposed R σ j _ (hid j) (ht j)
    · exact preserved R σ i j _ (ih j hm) (hc i j) (hs i j)

/-- Proposition 6, without requiring a pre-existing compatible global state. -/
public theorem fixed_iff (hid : ∀ i X, R i (R i X) = R i X)
    (ht : ∀ i, R i (σ i) = σ i) (hc : ∀ i j X, R j (R i X) = R i (R j X))
    (hs : ∀ i j, R j (σ i) = R i (σ j)) (is : List ι) (X : V) :
    sweep R σ is X = X ↔ ∀ j ∈ is, R j X = σ j := by
  constructor
  · intro h
    simpa only [h] using sweep_exact R σ hid ht hc hs is X
  · intro h
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [sweep, ih (fun j hj => h j (List.mem_cons_of_mem i hj)), impose,
        h i (List.mem_cons_self), sub_add_cancel]

/-- Nonempty indexed sublists. Equal projected intersections retain their multiplicity. -/
public def selections : List ι → List (List ι)
  | [] => []
  | i :: is => [i] :: (selections is ++ (selections is).map (List.cons i))

/-- Counting selected positions includes every nonempty index subset. -/
public theorem selection_count (is : List ι) : (selections is).length + 1 = 2 ^ is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [selections, List.length_cons, List.length_append, List.length_map, pow_succ]
    omega

/-- The unsigned marginal discrepancy at a nonempty intersection, obtained
by successively restricting the last selected target and the input. -/
public noncomputable def difference (X : V) : List ι → V
  | [] => 0
  | [i] => R i X - σ i
  | i :: j :: is => R i (difference X (j :: is))

/-- The alternating intersection term. A new leading index restricts the
intersection by its reduction and reverses the sign. -/
public noncomputable def term (X : V) : List ι → V
  | [] => 0
  | [i] => σ i - R i X
  | i :: j :: is => -R i (term X (j :: is))

/-- The parity in Eq. (4) depends on the number of selected indices. -/
public theorem term_sign (X : V) (is : List ι) :
    term R σ X is = (-1 : ℂ) ^ is.length • difference R σ X is := by
  induction is with
  | nil => simp [term, difference]
  | cons i is ih =>
    cases is with
    | nil => simp [term, difference]
    | cons j js =>
      rw [term, difference, ih, map_smul]
      simp only [List.length_cons, pow_succ, mul_neg_one, neg_smul]

private theorem mapped_terms (i : ι) (X : V) (is : List ι) :
    (((selections is).map (List.cons i)).map (term R σ X)).sum =
      -R i (((selections is).map (term R σ X)).sum) := by
  have hn : ∀ l ∈ selections is, l ≠ [] := by
    induction is with
    | nil => simp [selections]
    | cons j is ih =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hr
      · simp
      rcases List.mem_append.mp hr with hm | hm
      · exact ih l hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      simp
  generalize selections is = ls at *
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have h := hn l List.mem_cons_self
    cases l with
    | nil => contradiction
    | cons j js =>
      simp only [List.map_cons, List.sum_cons, term, map_add, neg_add,
        ih (fun t ht => hn t (List.mem_cons_of_mem _ ht))]

/-- The closed form from Eq. (4), with each indexed intersection counted. -/
public theorem closed_form (is : List ι) (X : V) :
    sweep R σ is X = X + ((selections is).map (term R σ X)).sum := by
  induction is with
  | nil => simp [sweep, selections]
  | cons i is ih =>
    rw [sweep, impose, ih, map_add, selections, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, mapped_terms, term]
    abel

/-- Proposition 7 in the finite matrix model. The positivity and trace
constraints apply to the witness, independently of the affine equation. -/
public theorem feasible_iff {d : ℕ} (P : ι → Operator d →ₗ[ℂ] Operator d)
    (τ : ι → Operator d) (hid : ∀ i X, P i (P i X) = P i X)
    (ht : ∀ i, P i (τ i) = τ i) (hc : ∀ i j X, P j (P i X) = P i (P j X))
    (hs : ∀ i j, P j (τ i) = P i (τ j)) (is : List ι) :
    (∃ X, IsDensityOperator X ∧ ∀ j ∈ is, P j X = τ j) ↔
      ∃ X, IsDensityOperator X ∧ ((selections is).map (term P τ X)).sum = 0 := by
  apply exists_congr
  intro X
  rw [← fixed_iff P τ hid ht hc hs, closed_form, add_eq_left]

end QatlibQuantumMeasurement.Papers.MarginalFix22
