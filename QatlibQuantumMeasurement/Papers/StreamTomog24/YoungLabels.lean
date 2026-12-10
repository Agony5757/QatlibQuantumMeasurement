module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

/-! The Young-label and tableau count estimates used in the memory analysis of
Hu, Cervero-Martín, Theil, Mančinska and Tomamichel, arXiv:2410.16220v2. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

/-- Weak compositions of n into r positions, with parts bounded by n. -/
abbrev WeakComposition (n r : ℕ) :=
  {parts : Fin r → Fin (n+1) // (∑ i, (parts i).val) = n}

noncomputable instance (n r : ℕ) : Fintype (WeakComposition n r) := Fintype.ofFinite _

/-- The final part is determined by the total and all preceding parts.
This is the box-grouping count in Appendix A, Lemma 21. -/
theorem weakComposition_succ_card_le (n r : ℕ) :
    Fintype.card (WeakComposition n (r+1)) ≤ (n+1)^r := by
  let encode (parts : WeakComposition n (r+1)) (i : Fin r) := parts.val i.castSucc
  have h : Function.Injective encode := by
    intro parts μ hEq
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
    apply Fin.ext
    have hsum : (∑ j : Fin r, (parts.val j.castSucc).val) =
        ∑ j : Fin r, (μ.val j.castSucc).val :=
      Finset.sum_congr rfl fun j _ => congrArg Fin.val (congrFun hEq j)
    have hparts := parts.property
    have hμ := μ.property
    rw [Fin.sum_univ_castSucc] at hparts hμ
    omega
  simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective encode h

private theorem rowLen_le_card (shape : YoungDiagram) (i : ℕ) :
    shape.rowLen i ≤ shape.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (fun _ hm => (YoungDiagram.mem_row_iff.mp hm).1)

private theorem row_lt_of_cell {shape : YoungDiagram} {i j r : ℕ}
    (hr : shape.colLen 0 ≤ r) (hcell : (i,j) ∈ shape) : i < r :=
  ((YoungDiagram.mem_iff_lt_colLen.mp hcell).trans_le
    (shape.colLen_anti 0 j (Nat.zero_le j))).trans_le hr

/-- Young labels of n boxes and at most r rows. -/
abbrev YoungLabel (n r : ℕ) := {shape : YoungDiagram // shape.card = n ∧ shape.colLen 0 ≤ r}

/-- The number of Young labels of n boxes with at most r nonzero rows
is at most (n+1)^r (Eq. (37)). -/
theorem youngLabel_card_le (n r : ℕ) : Nat.card (YoungLabel n r) ≤ (n+1)^r := by
  let encode (shape : YoungLabel n r) (i : Fin r) : Fin (n+1) :=
    ⟨shape.val.rowLen i, by
      have hi := rowLen_le_card shape.val i
      rw [shape.property.1] at hi
      omega⟩
  have h : Function.Injective encode := by
    intro A B hEq
    apply Subtype.ext
    ext x
    rcases x with ⟨i,j⟩
    change ((i,j) ∈ A.val) ↔ ((i,j) ∈ B.val)
    by_cases hi : i < r
    · have hlen := congrArg Fin.val (congrFun hEq ⟨i,hi⟩)
      change A.val.rowLen i = B.val.rowLen i at hlen
      rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hlen]
    · exact iff_of_false (fun h => hi (row_lt_of_cell A.property.2 h))
        (fun h => hi (row_lt_of_cell B.property.2 h))
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi_const] using Nat.card_le_card_of_injective encode h

/-- Semistandard Young tableaux with letters less than d in each cell. -/
abbrev BoundedTableau (shape : YoungDiagram) (d : ℕ) :=
  {T : SemistandardYoungTableau shape // ∀ i j, (i,j) ∈ shape → T i j < d}

private theorem monotone_word_eq_of_counts {k : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v)
    (hc : ∀ a, (List.ofFn u).count a = (List.ofFn v).count a) : u = v := by
  have hp : List.Perm (List.ofFn u) (List.ofFn v) := List.perm_iff_count.mpr hc
  have hU : (List.ofFn u).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun _ _ h => hu h.le
  have hV : (List.ofFn v).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun _ _ h => hv h.le
  exact List.ofFn_injective (hp.eq_of_pairwise' hU hV)

private def rowWord {shape : YoungDiagram} (T : SemistandardYoungTableau shape) (i : ℕ)
    (j : Fin (shape.rowLen i)) : ℕ := T i j

private theorem rowWord_monotone {shape : YoungDiagram} (T : SemistandardYoungTableau shape)
    (i : ℕ) : Monotone (rowWord T i) :=
  fun _ b h => T.row_weak_of_le h (YoungDiagram.mem_iff_lt_rowLen.mpr b.isLt)

private theorem rowWord_count_zero {shape : YoungDiagram} {d : ℕ} (T : BoundedTableau shape d)
    (i a : ℕ) (ha : d ≤ a) : (List.ofFn (rowWord T.val i)).count a = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
  have h := T.property i j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)
  change rowWord T.val i j < d at h
  exact (not_lt_of_ge ha) (hj ▸ h)

/-- The number of semistandard tableaux of a rank-r Young label on d letters
is at most (n+1)^(d*r). Each row is determined by its letter counts. -/
theorem semistandardTableau_card_le {n r : ℕ} (shape : YoungLabel n r) (d : ℕ) :
    Nat.card (BoundedTableau shape.val d) ≤ (n+1)^(d*r) := by
  let encode (T : BoundedTableau shape.val d) (i : Fin r) (a : Fin d) : Fin (n+1) :=
    ⟨(List.ofFn (rowWord T.val i)).count a.val, by
      have h := List.count_le_length (l := List.ofFn (rowWord T.val i)) (a := a.val)
      rw [List.length_ofFn] at h
      exact h.trans_lt (rowLen_le_card shape.val i |>.trans_lt (by rw [shape.property.1]; omega))⟩
  have h : Function.Injective encode := by
    intro S T hEq
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hcell : (i,j) ∈ shape.val
    · have hi : i < r := row_lt_of_cell shape.property.2 hcell
      have hrow : rowWord S.val i = rowWord T.val i := by
        apply monotone_word_eq_of_counts (rowWord_monotone S.val i) (rowWord_monotone T.val i)
        intro a
        by_cases ha : a < d
        · exact congrArg Fin.val (congrFun (congrFun hEq ⟨i,hi⟩) ⟨a,ha⟩)
        · rw [rowWord_count_zero S i a (le_of_not_gt ha), rowWord_count_zero T i a (le_of_not_gt ha)]
      exact congrFun hrow ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hcell⟩
    · rw [S.val.zeros hcell, T.val.zeros hcell]
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi_const, pow_mul] using
    Nat.card_le_card_of_injective encode h

/-- The tableau index fits in an explicit qubit register. The bound uses the
same row restriction at each prefix. -/
theorem tableau_register_capacity {n r : ℕ} (shape : YoungLabel n r) (d : ℕ) :
    Nat.card (BoundedTableau shape.val d) ≤ 2^(Nat.clog 2 (n+1) * (d*r)) := by
  rw [pow_mul]
  exact (semistandardTableau_card_le shape d).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (n+1)) _)

/-- Given the Schur block's tableau basis, its register together with a
measurement outcome register fits in the sum of their qubit budgets. -/
theorem schur_outcome_register_capacity {n r d q : ℕ} (shape : YoungLabel n r)
    {H O : Type*} [Fintype H] [Fintype O] (basis : H ≃ BoundedTableau shape.val d)
    (hO : Fintype.card O ≤ 2^q) :
    Fintype.card (H × O) ≤ 2^(Nat.clog 2 (n+1)*(d*r)+q) := by
  rw [Fintype.card_prod, pow_add]
  have h := tableau_register_capacity shape d
  rw [← Nat.card_congr basis, Nat.card_eq_fintype_card] at h
  exact Nat.mul_le_mul h hO

end QatlibQuantumMeasurement.Papers.StreamTomog24
