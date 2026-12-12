module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.Matrix

@[expose] public section

/-!
# One-card graph-state reconstruction

The computational-basis reduction in Propositions 1–2 and Eqs. (15)–(23)
of arXiv:1802.00783v1.
-/

namespace QatlibQuantumMeasurement.Papers.UlamGraph18

abbrev Bit := ZMod 2

/-- The sign acquired under a conditional phase gate of the given bit. -/
public def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

private theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bit_one_ne_zero : (1 : Bit) ≠ 0 := by decide
private theorem bit_one_add_one : (1 : Bit) + 1 = 0 := by decide
private theorem sign_zero : sign 0 = 1 := ite_eq_left rfl
private theorem sign_one : sign 1 = -1 := ite_eq_right bit_one_ne_zero

private theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp only [zero_add,add_zero,bit_one_add_one,sign_zero,sign_one,one_mul,mul_one,neg_mul_neg]

private theorem sign_nonzero (a : Bit) : sign a ≠ 0 := by
  unfold sign
  split <;> norm_num

private theorem sign_injective : Function.Injective sign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  all_goals first | rfl | norm_num [sign_zero,sign_one] at h

/-- The accumulated controlled-Z phase of the graph on retained vertices. -/
public def quadraticPhase {d : Type*} (edges : Finset (d × d)) (x : d → Bit) : Bit :=
  ∑ e ∈ edges, x e.1 * x e.2

/-- The deleted vertex's incident edges give the phase of the local Z pattern. -/
public def neighborPhase {d : Type*} [Fintype d] (neighbors x : d → Bit) : Bit :=
  ∑ i, neighbors i * x i

private theorem sign_sum {i : Type*} (s : Finset i) (f : i → Bit) :
    sign (∑ k ∈ s, f k) = ∏ k ∈ s, sign (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert k s hk ih => simp [Finset.sum_insert hk, Finset.prod_insert hk, sign_add, ih]

/-- Eq. (12)'s controlled-Z gate product gives the sign of the graph phase. -/
public theorem controlled_phase_product {d : Type*} (edges : Finset (d × d)) (x : d → Bit) :
    sign (quadraticPhase edges x) = ∏ e ∈ edges, sign (x e.1 * x e.2) :=
  sign_sum edges _

/-- Eq. (23)'s extra phase factors independently over the neighboring vertices. -/
public theorem neighbor_Z_product {d : Type*} [Fintype d] (neighbors x : d → Bit) (t : Bit) :
    sign (t * neighborPhase neighbors x) = ∏ i, sign (t * (neighbors i * x i)) := by
  rw [neighborPhase, Finset.mul_sum]
  exact sign_sum Finset.univ _

/-- The computational-basis graph density matrix with one distinguished
vertex, from the product of conditional phase gates in Eq. (15). -/
public noncomputable def graphDensity {d : Type*} [Fintype d] [DecidableEq d]
    (f : (d → Bit) → Bit) (neighbors : d → Bit) :
    Matrix ((d → Bit) × Bit) ((d → Bit) × Bit) ℝ :=
  Matrix.of fun x y => sign (f x.1 + x.2 * neighborPhase neighbors x.1) *
    sign (f y.1 + y.2 * neighborPhase neighbors y.1) / (2 * (Fintype.card (d → Bit) : ℝ))

/-- The graph's one-vertex-deleted quantum card. -/
public noncomputable def card {d : Type*} [Fintype d] [DecidableEq d]
    (f : (d → Bit) → Bit) (neighbors : d → Bit) : Matrix (d → Bit) (d → Bit) ℝ :=
  (graphDensity f neighbors).traceRight

/-- The normalized mixture of the vertex-deleted and vertex-shrunken
sign states is exactly the computational partial trace in Eq. (21). -/
public theorem card_mixture {d : Type*} [Fintype d] [DecidableEq d]
    (f : (d → Bit) → Bit) (neighbors x y : d → Bit) :
    card f neighbors x y =
      (sign (f x) * sign (f y) +
        sign (f x + neighborPhase neighbors x) * sign (f y + neighborPhase neighbors y)) /
        (2 * (Fintype.card (d → Bit) : ℝ)) := by
  have sumBit (g : Bit → ℝ) : (∑ i, g i) = g 0 + g 1 := by
    have bits : (Finset.univ : Finset Bit) = {0,1} := by decide
    rw [bits, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [card, graphDensity, Matrix.traceRight, sumBit, add_div]

private theorem add_bit_self (z : Bit) : z + z = 0 := by
  fin_cases z <;> decide

/-- Entries within one incident-parity class retain their full sign,
and entries between parity classes vanish. -/
public theorem card_formula {d : Type*} [Fintype d] [DecidableEq d]
    (f : (d → Bit) → Bit) (neighbors x y : d → Bit) :
    card f neighbors x y =
      if neighborPhase neighbors x = neighborPhase neighbors y then
        sign (f x + f y) / (Fintype.card (d → Bit) : ℝ) else 0 := by
  rw [card_mixture]
  have products :
      sign (f x) * sign (f y) +
        sign (f x + neighborPhase neighbors x) * sign (f y + neighborPhase neighbors y) =
      sign (f x + f y) *
        (1 + sign (neighborPhase neighbors x) * sign (neighborPhase neighbors y)) := by
    simp only [sign_add]
    ring
  rw [products]
  split_ifs with h
  · rw [h]
    have hs : sign (neighborPhase neighbors y) * sign (neighborPhase neighbors y) = 1 := by
      rw [← sign_add, add_bit_self]
      exact sign_zero
    rw [hs, show (1 : ℝ)+1=2 by norm_num, mul_comm (sign (f x + f y))]
    rw [mul_div_mul_left _ _ (by norm_num)]
  · have hprod : sign (neighborPhase neighbors x) * sign (neighborPhase neighbors y) = -1 := by
      rcases bit_cases (neighborPhase neighbors x) with hx | hx <;>
        rcases bit_cases (neighborPhase neighbors y) with hy | hy <;>
        simp [hx, hy, sign_zero, sign_one] at h ⊢
    rw [hprod, add_neg_cancel, mul_zero, zero_div]

/-- Reading the zero row of a single card determines every neighbor of the
deleted vertex by testing the corresponding one-excitation column. -/
public theorem neighbors_recover {d : Type*} [Fintype d] [DecidableEq d]
    {f g : (d → Bit) → Bit} {a b : d → Bit} (hcard : card f a = card g b) : a = b := by
  have row_test (q : (d → Bit) → Bit) (neighbors : d → Bit) (i : d) :
      card q neighbors (Pi.single i 1) 0 ≠ 0 ↔ neighbors i = 0 := by
    rw [card_formula]
    simp [neighborPhase, Pi.single_apply, mul_ite, sign_nonzero]
  funext i
  have hz : a i = 0 ↔ b i = 0 := by
    rw [← row_test f a i, ← row_test g b i, hcard]
  rcases bit_cases (a i) with ha | ha <;> rcases bit_cases (b i) with hb | hb <;>
    simp [ha, hb] at hz ⊢

/-- Within a parity class, a single card fixes the relative sign of every
pair of computational amplitudes. -/
public theorem relative_phase_recover {d : Type*} [Fintype d] [DecidableEq d]
    {f g : (d → Bit) → Bit} {neighbors : d → Bit} (hcard : card f neighbors = card g neighbors)
    {x y : d → Bit} (h : neighborPhase neighbors x = neighborPhase neighbors y) :
    f x + g x = f y + g y := by
  have denominator : (Fintype.card (d → Bit) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have entry := congrFun (congrFun hcard x) y
  rw [card_formula, card_formula, ite_eq_left h, ite_eq_left h] at entry
  have same := sign_injective ((div_left_inj' denominator).mp entry)
  calc
    f x + g x = (f x + f y) + (g x + g y) + (f y + g y) := by
      rw [show (f x + f y) + (g x + g y) + (f y + g y) =
        (f x + g x) + ((f y + f y) + (g y + g y)) by ring]
      simp [add_bit_self]
    _ = f y + g y := by rw [same, add_bit_self, zero_add]

/-- The normalized phases on the entire card are unique up to one
deleted-vertex neighbor-Z pattern. This is the ambiguity in Eq. (22). -/
public theorem phase_up_to_neighbor_Z {d : Type*} [Fintype d] [DecidableEq d]
    {f g : (d → Bit) → Bit} {a b : d → Bit} (hf : f 0 = 0) (hg : g 0 = 0)
    (hcard : card f a = card g b) :
    a = b ∧ ∃ t : Bit, ∀ x, g x = f x + t * neighborPhase a x := by
  have same := neighbors_recover hcard
  subst b
  refine ⟨rfl, ?_⟩
  have zeroPhase : neighborPhase a 0 = 0 := by simp [neighborPhase]
  have zeroFiber (x : d → Bit) (hx : neighborPhase a x = 0) : f x + g x = 0 := by
    rw [← zeroPhase] at hx
    rw [relative_phase_recover hcard hx, hf, hg, zero_add]
  by_cases existsOdd : ∃ y, neighborPhase a y ≠ 0
  · obtain ⟨y, hy⟩ := existsOdd
    refine ⟨f y + g y, fun x => ?_⟩
    by_cases hx : neighborPhase a x = 0
    · have h := zeroFiber x hx
      rw [hx, mul_zero, add_zero]
      calc
        g x = f x + (f x + g x) := by simp [← add_assoc, add_bit_self]
        _ = f x := by rw [h, add_zero]
    · have hy1 : neighborPhase a y = 1 := (bit_cases _).resolve_left hy
      have hx1 : neighborPhase a x = 1 := (bit_cases _).resolve_left hx
      have h := relative_phase_recover hcard (hx1.trans hy1.symm)
      rw [hx1, mul_one, ← h, ← add_assoc, add_bit_self, zero_add]
  · refine ⟨0, fun x => ?_⟩
    have hx := of_not_not (fun hx : neighborPhase a x ≠ 0 => existsOdd ⟨x,hx⟩)
    have h := zeroFiber x hx
    simp only [zero_mul, add_zero]
    calc
      g x = f x + (f x + g x) := by simp [← add_assoc, add_bit_self]
      _ = f x := by rw [h, add_zero]

/-- Applying the same neighbor-Z pattern to both branches leaves the card unchanged. -/
public theorem card_neighbor_Z_invariant {d : Type*} [Fintype d] [DecidableEq d]
    (f : (d → Bit) → Bit) (neighbors : d → Bit) (t : Bit) :
    card (fun x => f x + t * neighborPhase neighbors x) neighbors = card f neighbors := by
  ext x y
  rw [card_formula, card_formula]
  split_ifs with h
  · rw [h, show f x + t * neighborPhase neighbors y + (f y + t * neighborPhase neighbors y) =
        f x + f y + (t * neighborPhase neighbors y + t * neighborPhase neighbors y) by ring,
        add_bit_self, add_zero]
  · rfl

end QatlibQuantumMeasurement.Papers.UlamGraph18
