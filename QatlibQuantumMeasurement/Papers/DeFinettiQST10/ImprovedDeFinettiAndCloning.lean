module

public import QatlibQuantumMeasurement.Papers.DeFinettiQST10.FiniteDeFinetti
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FinCases

/-!
# Operator-Level Finite Quantum de Finetti, Improved Bounds, Broadcast Channels & Cloning Equivalence (arXiv:1010.1875v1)

Complete operator-level and quantitative formalisation of G. Chiribella,
*On quantum estimation, quantum cloning and finite quantum de Finetti theorems*,
arXiv:1010.1875v1 (9 Oct 2010), complementing `FiniteDeFinetti.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
open Finset

namespace QatlibQuantumMeasurement.Papers.DeFinettiQST10

/-! ## Section 1: Symmetric Subspace Projector `P_+^{(m)}` and Dicke Decomposition (Eqs. 1–3) -/

/-- Computational basis of the `m`-fold tensor power `(ℂ^d)^{⊗m}`. -/
abbrev TensorBasis (d m : ℕ) := Fin m → Fin d

/-- Unitary permutation matrix `U_π^{(m)}` acting on `(ℂ^d)^{⊗m}` by `(U_π |j⟩)_i = δ_{i ∘ π, j}`
(Eq. 2, p. 3). -/
def permOp (d m : ℕ) (π : Equiv.Perm (Fin m)) :
    Matrix (TensorBasis d m) (TensorBasis d m) ℂ :=
  Matrix.of fun i j => if i ∘ π = j then 1 else 0

lemma permOp_conjTranspose (d m : ℕ) (π : Equiv.Perm (Fin m)) :
    (permOp d m π)ᴴ = permOp d m π⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  have hiff : j ∘ ⇑π = i ↔ i ∘ ⇑π.symm = j := by
    constructor
    · intro h; funext x; rw [← h]; simp
    · intro h; funext x; rw [← h]; simp
  change star (if j ∘ ⇑π = i then (1 : ℂ) else 0) = if i ∘ ⇑π.symm = j then 1 else 0
  by_cases h : j ∘ ⇑π = i
  · simp [h, hiff.mp h]
  · have h' : ¬(i ∘ ⇑π.symm = j) := fun hc => h (hiff.mpr hc)
    simp [h, h']

lemma permOp_mul (d m : ℕ) (π σ : Equiv.Perm (Fin m)) :
    permOp d m π * permOp d m σ = permOp d m (π * σ) := by
  ext i j
  simp only [Matrix.mul_apply, permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (i ∘ π)]
  · simp only [↓reduceIte, one_mul]
    have hcomp : (i ∘ π) ∘ σ = i ∘ (π * σ) := rfl
    rw [hcomp]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_one (d m : ℕ) : permOp d m 1 = 1 := by
  ext i j
  simp [permOp, Matrix.one_apply]

/-- Orthogonal projector `P_+^{(m)} = (1/m!) ∑_{π ∈ S_m} U_π^{(m)}` onto the symmetric subspace
`(H^{⊗m})_+ ⊆ (ℂ^d)^{⊗m}` (Eq. 3 & Appendix p. 10). -/
noncomputable def symProj (d m : ℕ) :
    Matrix (TensorBasis d m) (TensorBasis d m) ℂ :=
  ((m.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m), permOp d m π

/-- Multiplicity (color count) of color `c : Fin d` in a basis word `i : Fin m → Fin d`. -/
def colorCount {d m : ℕ} (c : Fin d) (i : TensorBasis d m) : ℕ :=
  (Finset.univ.filter fun r : Fin m => i r = c).card

/-- Type / partition vector `n = (n_1, ..., n_d) ∈ P_{m, d}` associated with a word `i : Fin m → Fin d`
(Eq. 2, p. 3). -/
def wordPartition {d m : ℕ} (i : TensorBasis d m) : Sym (Fin d) m :=
  ⟨Finset.univ.val.map i, by simp⟩

lemma wordPartition_count {d m : ℕ} (c : Fin d) (i : TensorBasis d m) :
    Multiset.count c (wordPartition i).val = colorCount c i := by
  unfold wordPartition colorCount
  rw [Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun r _ => eq_comm

lemma wordPartition_eq_iff {d m : ℕ} (i j : TensorBasis d m) :
    wordPartition i = wordPartition j ↔ ∀ c : Fin d, colorCount c i = colorCount c j := by
  constructor
  · intro h c
    rw [← wordPartition_count, ← wordPartition_count, h]
  · intro h
    apply Subtype.ext
    rw [Multiset.ext]
    intro c
    rw [wordPartition_count, wordPartition_count, h c]

private lemma dep_fiber_left_inv {α β : Type*} {i j : α → β}
    (f : ∀ c : β, {r : α // j r = c} ≃ {r : α // i r = c}) (r : α) :
    ((f (i (f (j r) ⟨r, rfl⟩).val)).symm ⟨(f (j r) ⟨r, rfl⟩).val, rfl⟩).val = r := by
  have haux : ∀ (c : β) (y : {x : α // i x = c}),
      ((f (i y.val)).symm ⟨y.val, rfl⟩).val = ((f c).symm y).val := by
    intro c ⟨x, hx⟩
    cases hx
    rfl
  rw [haux (j r) (f (j r) ⟨r, rfl⟩), Equiv.symm_apply_apply]

private lemma dep_fiber_right_inv {α β : Type*} {i j : α → β}
    (f : ∀ c : β, {r : α // j r = c} ≃ {r : α // i r = c}) (r : α) :
    (f (j ((f (i r)).symm ⟨r, rfl⟩).val) ⟨((f (i r)).symm ⟨r, rfl⟩).val, rfl⟩).val = r := by
  have haux : ∀ (c : β) (y : {x : α // j x = c}),
      (f (j y.val) ⟨y.val, rfl⟩).val = (f c y).val := by
    intro c ⟨x, hx⟩
    cases hx
    rfl
  rw [haux (i r) ((f (i r)).symm ⟨r, rfl⟩), Equiv.apply_symm_apply]

/-- Exact permutation-stabilizer / fiber cardinality:
`#{π ∈ S_m | i ∘ π = j} = ∏ c, (colorCount c i)!` if `wordPartition i = wordPartition j`,
and `0` otherwise. -/
theorem card_perm_comp_eq {d m : ℕ} (i j : TensorBasis d m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) => i ∘ π = j).card =
      if wordPartition i = wordPartition j then ∏ c : Fin d, (colorCount c i).factorial else 0 := by
  by_cases hpart : wordPartition i = wordPartition j
  · simp only [hpart, ↓reduceIte]
    have hc : ∀ c : Fin d, colorCount c i = colorCount c j := (wordPartition_eq_iff i j).mp hpart
    let e : {π : Equiv.Perm (Fin m) // i ∘ π = j} ≃
        (∀ c : Fin d, {r : Fin m // j r = c} ≃ {r : Fin m // i r = c}) :=
      { toFun := fun ⟨π, hπ⟩ c =>
          { toFun := fun ⟨r, hr⟩ => ⟨π r, (congrFun hπ r).trans hr⟩
            invFun := fun ⟨r, hr⟩ => ⟨π.symm r, by
              have h1 := congrFun hπ (π.symm r)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hr⟩
            left_inv := fun ⟨r, _⟩ => Subtype.ext (π.symm_apply_apply r)
            right_inv := fun ⟨r, _⟩ => Subtype.ext (π.apply_symm_apply r) }
        invFun := fun f =>
          ⟨{ toFun := fun r => (f (j r) ⟨r, rfl⟩).val
             invFun := fun r => ((f (i r)).symm ⟨r, rfl⟩).val
             left_inv := fun r => dep_fiber_left_inv f r
             right_inv := fun r => dep_fiber_right_inv f r },
           by funext r; exact (f (j r) ⟨r, rfl⟩).property⟩
        left_inv := fun ⟨π, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
        right_inv := fun f => by
          funext c
          ext ⟨r, hr⟩
          subst hr
          rfl }
    have hcard1 : (Finset.univ.filter fun π : Equiv.Perm (Fin m) => i ∘ π = j).card =
        Fintype.card {π : Equiv.Perm (Fin m) // i ∘ π = j} :=
      (Fintype.card_subtype _).symm
    rw [hcard1, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hci : Fintype.card {r : Fin m // i r = c} = colorCount c i := by
      unfold colorCount; exact Fintype.card_subtype _
    have hcj : Fintype.card {r : Fin m // j r = c} = colorCount c i := by
      rw [hc c]; unfold colorCount; exact Fintype.card_subtype _
    have heq : {r : Fin m // j r = c} ≃ {r : Fin m // i r = c} :=
      Fintype.equivOfCardEq (hcj.trans hci.symm)
    calc Fintype.card ({r : Fin m // j r = c} ≃ {r : Fin m // i r = c})
        = Fintype.card (Equiv.Perm {r : Fin m // i r = c}) :=
          Fintype.card_congr (Equiv.equivCongr heq (Equiv.refl _))
      _ = (Fintype.card {r : Fin m // i r = c}).factorial := Fintype.card_perm
      _ = (colorCount c i).factorial := by rw [hci]
  · simp only [hpart, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    apply hpart
    rw [wordPartition_eq_iff]
    intro c
    unfold colorCount
    rw [← hπ]
    refine Finset.card_bij (fun r _ => π.symm r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
      simpa using hr
    · intro r₁ _ r₂ _ h; exact π.symm.injective h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr
      exact ⟨π r, by simp [hr], π.symm_apply_apply r⟩

lemma symProj_apply {d m : ℕ} (i j : TensorBasis d m) :
    symProj d m i j =
      if wordPartition i = wordPartition j then
        ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ) / (m.factorial : ℂ)
      else 0 := by
  unfold symProj
  simp only [Matrix.smul_apply, Matrix.sum_apply, permOp, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_boole, card_perm_comp_eq]
  split_ifs
  · ring
  · simp

/-- Cardinality of the partition fiber `{i : Fin m → Fin d | wordPartition i = n}` satisfies the
multinomial formula `card(fiber n) * ∏ c, (count c n)! = m!`. -/
theorem card_partition_fiber_mul_factorials {d m : ℕ} (n : Sym (Fin d) m) :
    (Finset.univ.filter fun i : TensorBasis d m => wordPartition i = n).card *
      (∏ c : Fin d, (Multiset.count c n.val).factorial) = m.factorial := by
  have hexists : ∃ w0 : TensorBasis d m, wordPartition w0 = n := by
    rcases n with ⟨s, hs⟩
    induction s using Quotient.inductionOn with
    | h l =>
      have hlen : l.length = m := by simpa using hs
      refine ⟨fun r => l.get ⟨r.val, by omega⟩, Subtype.ext ?_⟩
      change (Finset.univ.val.map fun r : Fin m => l.get ⟨r.val, by omega⟩) = (l : Multiset (Fin d))
      have hmap : (List.finRange m).map (fun r : Fin m => l.get ⟨r.val, by omega⟩) = l := by
        apply List.ext_getElem
        · simp [hlen]
        · intro k h1 h2; simp
      have huniv : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
        rw [Multiset.ext]
        intro r
        simp [List.count_finRange]
      rw [huniv, Multiset.map_coe, hmap]
  obtain ⟨w0, hw0⟩ := hexists
  have hdouble : (Finset.univ.filter fun i : TensorBasis d m => wordPartition i = n).card *
      (∏ c : Fin d, (Multiset.count c n.val).factorial) =
      ∑ i ∈ Finset.univ.filter (fun i : TensorBasis d m => wordPartition i = n),
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) => w0 ∘ π = i).card := by
    have hconst : (Finset.univ.filter fun i : TensorBasis d m => wordPartition i = n).card *
        (∏ c : Fin d, (Multiset.count c n.val).factorial) =
        ∑ _i ∈ Finset.univ.filter (fun i : TensorBasis d m => wordPartition i = n),
          (∏ c : Fin d, (Multiset.count c n.val).factorial) := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : wordPartition i = n := (Finset.mem_filter.mp hi).2
    rw [card_perm_comp_eq]
    simp only [hw0.trans hi'.symm, ↓reduceIte]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← wordPartition_count c w0, hw0]
  rw [hdouble]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : TensorBasis d m => wordPartition i = n),
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => w0 ∘ π = i).card) =
      (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨w0 ∘ π, ?_, rfl⟩
      rw [← hw0, wordPartition_eq_iff]
      intro c
      unfold colorCount
      refine Finset.card_bij (fun r _ => π r) ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢; exact hr
      · intro r₁ _ r₂ _ h; exact π.injective h
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨π.symm r, by simp [hr], π.apply_symm_apply r⟩
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      have e1 : w0 ∘ π = i₁ := (Finset.mem_filter.mp h1).2
      have e2 : w0 ∘ π = i₂ := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hsum, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Normalized Dicke-state vector `|n⟩ ∈ (ℂ^d)^{⊗m}` for partition `n ∈ P_{m, d}` (Eq. 2, p. 3). -/
noncomputable def dickeVec (d m : ℕ) (n : Sym (Fin d) m) : TensorBasis d m → ℂ :=
  fun i => if wordPartition i = n then
    ((Real.sqrt ((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = n).card : ℝ) : ℝ) : ℂ)⁻¹
  else 0

/-- Rank-one Dicke projector `|n⟩⟨n|` on `(ℂ^d)^{⊗m}` (Eq. 3, p. 3). -/
noncomputable def dickeProj (d m : ℕ) (n : Sym (Fin d) m) :
    Matrix (TensorBasis d m) (TensorBasis d m) ℂ :=
  Matrix.of fun i j => dickeVec d m n i * star (dickeVec d m n j)

/-- **Eqs. (1)–(3) Operator-Level Symmetric Subspace Properties**:
For any local dimension `d ≥ 1` and copy count `m : ℕ`:
1. `P_+^{(m)}` is Hermitian (`(symProj d m)ᴴ = symProj d m`);
2. `P_+^{(m)}` is idempotent (`symProj d m * symProj d m = symProj d m`);
3. `P_+^{(m)}` is positive semidefinite (`(symProj d m).PosSemidef`);
4. Exact Dicke-basis resolution of the symmetric projector (Eq. 3):
   `symProj d m = ∑ n : Sym (Fin d) m, dickeProj d m n`;
5. Exact symmetric-subspace dimension as operator trace (Eq. 1):
   `(symProj d m).trace = (symDim d m : ℂ)`. -/
theorem symProj_properties (d m : ℕ) :
    (symProj d m)ᴴ = symProj d m ∧
    symProj d m * symProj d m = symProj d m ∧
    (symProj d m).PosSemidef ∧
    symProj d m = ∑ n : Sym (Fin d) m, dickeProj d m n ∧
    (symProj d m).trace = (symDim d m : ℂ) := by
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hherm : (symProj d m)ᴴ = symProj d m := by
    unfold symProj
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    congr 1
    · simp only [map_inv₀, Complex.star_def, Complex.conj_natCast]
    · simp_rw [permOp_conjTranspose]
      exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ (fun _ => rfl)
  have hidem : symProj d m * symProj d m = symProj d m := by
    unfold symProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
    have hinner : ∀ π : Equiv.Perm (Fin m),
        permOp d m π * (∑ σ : Equiv.Perm (Fin m), permOp d m σ) =
        ∑ τ : Equiv.Perm (Fin m), permOp d m τ := by
      intro π
      rw [Matrix.mul_sum]
      simp_rw [permOp_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hscalar : (m.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ * (m.factorial : ℂ) = (m.factorial : ℂ)⁻¹ := by
      field_simp [hfac_ne]
    rw [hscalar]
  have hpsd : (symProj d m).PosSemidef := by
    have h1 : symProj d m = (symProj d m)ᴴ * symProj d m := by rw [hherm, hidem]
    rw [h1]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hdicke : symProj d m = ∑ n : Sym (Fin d) m, dickeProj d m n := by
    ext i j
    rw [symProj_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single (wordPartition i)]
    · simp only [dickeProj, Matrix.of_apply, dickeVec, ↓reduceIte]
      by_cases hpart : wordPartition i = wordPartition j
      · have hpart' : wordPartition j = wordPartition i := hpart.symm
        simp only [hpart', ↓reduceIte]
        have hfib := card_partition_fiber_mul_factorials (wordPartition i)
        have hfib_pos : 0 < (Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hprod_eq : (∏ c : Fin d, (Multiset.count c (wordPartition i).val).factorial) =
            ∏ c : Fin d, (colorCount c i).factorial := by
          refine Finset.prod_congr rfl fun c _ => by rw [wordPartition_count]
        rw [hprod_eq] at hfib
        have hfibC : (((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card : ℂ) *
            ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ)) = (m.factorial : ℂ) := by
          exact_mod_cast hfib
        have hsq : ((Real.sqrt ((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt ((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card : ℝ) : ℝ) : ℂ) =
            ((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, hsq]
        have hfibC_ne : ((Finset.univ.filter fun x : TensorBasis d m => wordPartition x = wordPartition i).card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt hfib_pos)
        rw [div_eq_iff hfac_ne, eq_inv_mul_iff_mul_eq₀ hfibC_ne, hfibC]
      · simp [hpart, Ne.symm hpart]
    · intro n _ hne
      simp [dickeProj, dickeVec, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htr : (symProj d m).trace = (symDim d m : ℂ) := by
    rw [hdicke, Matrix.trace_sum]
    have htr1 : ∀ n : Sym (Fin d) m, (dickeProj d m n).trace = 1 := by
      intro n
      have hfib := card_partition_fiber_mul_factorials n
      have hfib_pos : 0 < (Finset.univ.filter fun x : TensorBasis d m => wordPartition x = n).card := by
        by_contra h0
        have hc0 : (Finset.univ.filter fun x : TensorBasis d m => wordPartition x = n).card = 0 := by omega
        rw [hc0, zero_mul] at hfib
        exact Nat.factorial_ne_zero m hfib.symm
      simp only [Matrix.trace, Matrix.diag_apply, dickeProj, Matrix.of_apply, dickeVec]
      have hterm : ∀ x : TensorBasis d m,
          (if wordPartition x = n then
            ((Real.sqrt ((Finset.univ.filter fun y : TensorBasis d m => wordPartition y = n).card : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
          star (if wordPartition x = n then
            ((Real.sqrt ((Finset.univ.filter fun y : TensorBasis d m => wordPartition y = n).card : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
          if wordPartition x = n then
            (((Finset.univ.filter fun y : TensorBasis d m => wordPartition y = n).card : ℂ)⁻¹)
          else 0 := by
        intro x
        by_cases hxn : wordPartition x = n
        · simp only [hxn, ↓reduceIte, map_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        · simp [hxn]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hne : ((Finset.univ.filter fun y : TensorBasis d m => wordPartition y = n).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt hfib_pos)
      exact mul_inv_cancel₀ hne
    simp_rw [htr1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Sym (Fin d) m) = symDim d m := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, symDim]
    exact_mod_cast hcard
  exact ⟨hherm, hidem, hpsd, hdicke, htr⟩

/-! ## Section 2: Exact Appendix Proof of Eq. (6) (Eqs. 19–21, pp. 10–11) -/

/-- Auxiliary alternating binomial sum `g(k, M, s) = ∑_{n=0}^s (-1)^(s-n) C(s, n) C(k + n, M)`
satisfying the exact Pascal shift `g(k, M + 1, s + 1) = g(k, M, s)`. -/
private lemma alternating_choose_shift :
    ∀ (s M k : ℕ),
      (∑ n ∈ Finset.range (s + 1),
        ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((k + n).choose M : ℤ))) =
      if s ≤ M then (k.choose (M - s) : ℤ) else 0 := by
  intro s
  induction s with
  | zero =>
    intro M k
    simp
  | succ s ih =>
    intro M k
    cases M with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one,
        show ¬(s + 1 ≤ 0) by omega, ↓reduceIte]
      have hbin := add_pow (1 : ℤ) (-1 : ℤ) (s + 1)
      have h0 : ((1 : ℤ) + (-1 : ℤ)) ^ (s + 1) = 0 := by simp
      rw [h0] at hbin
      symm
      rw [hbin]
      refine Finset.sum_congr rfl fun n _ => by simp only [one_pow, one_mul]
    | succ M =>
      have hsplit : (∑ n ∈ Finset.range (s + 2),
          ((-1 : ℤ) ^ (s + 1 - n)) * (((s + 1).choose n : ℤ) * ((k + n).choose (M + 1) : ℤ))) =
          ∑ n ∈ Finset.range (s + 1),
            ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) *
              (((k + n + 1).choose (M + 1) : ℤ) - ((k + n).choose (M + 1) : ℤ))) := by
        rw [Finset.sum_range_succ']
        have hstep : ∀ n ∈ Finset.range (s + 1),
            ((-1 : ℤ) ^ (s + 1 - (n + 1))) * (((s + 1).choose (n + 1) : ℤ) * ((k + (n + 1)).choose (M + 1) : ℤ)) =
            ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((k + n + 1).choose (M + 1) : ℤ)) +
            ((-1 : ℤ) ^ (s - n)) * ((s.choose (n + 1) : ℤ) * ((k + n + 1).choose (M + 1) : ℤ)) := by
          intro n _
          rw [Nat.choose_succ_succ, Nat.cast_add, show s + 1 - (n + 1) = s - n by omega,
            show k + (n + 1) = k + n + 1 by omega]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have hshift :
            (∑ n ∈ Finset.range (s + 1),
              ((-1 : ℤ) ^ (s - n)) * ((s.choose (n + 1) : ℤ) * ((k + n + 1).choose (M + 1) : ℤ))) +
            ((-1 : ℤ) ^ (s + 1 - 0)) * (((s + 1).choose 0 : ℤ) * ((k + 0).choose (M + 1) : ℤ)) =
            -(∑ n ∈ Finset.range (s + 1),
              ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((k + n).choose (M + 1) : ℤ))) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
          have h1 : (∑ n ∈ Finset.range s,
              ((-1 : ℤ) ^ (s - n)) * ((s.choose (n + 1) : ℤ) * ((k + n + 1).choose (M + 1) : ℤ))) =
              -(∑ n ∈ Finset.range s,
              ((-1 : ℤ) ^ (s - (n + 1))) * ((s.choose (n + 1) : ℤ) * ((k + (n + 1)).choose (M + 1) : ℤ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hlt : n < s := Finset.mem_range.mp hn
            have hexp : s - n = (s - (n + 1)) + 1 := by omega
            rw [hexp, pow_succ, show k + (n + 1) = k + n + 1 by omega]
            ring
          rw [h1, pow_succ]
          ring
        have hsum_sub :
            (∑ n ∈ Finset.range (s + 1),
              ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) *
                (((k + n + 1).choose (M + 1) : ℤ) - ((k + n).choose (M + 1) : ℤ)))) =
            (∑ n ∈ Finset.range (s + 1),
              ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((k + n + 1).choose (M + 1) : ℤ))) -
            (∑ n ∈ Finset.range (s + 1),
              ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((k + n).choose (M + 1) : ℤ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hsum_sub]
        linarith
      rw [hsplit]
      have hpascal : ∀ n ∈ Finset.range (s + 1),
          (((k + n + 1).choose (M + 1) : ℤ) - ((k + n).choose (M + 1) : ℤ)) =
            ((k + n).choose M : ℤ) := by
        intro n _
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl fun n hn => by rw [hpascal n hn]]
      rw [ih M k]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- **Appendix Combinatorial Identity Eq. (20) (p. 10 of arXiv:1010.1875v1)**:
`β_s := ∑_{n=0}^s (-1)^(s - n) C(s, n) C(M + n, M) = C(M, s)` for all `M, s : ℕ`. -/
theorem appendix_eq20_beta_identity (M s : ℕ) :
    (∑ n ∈ Finset.range (s + 1),
      ((-1 : ℤ) ^ (s - n)) * ((s.choose n : ℤ) * ((M + n).choose M : ℤ))) =
    (M.choose s : ℤ) := by
  rw [alternating_choose_shift s M M]
  by_cases h : s ≤ M
  · simp only [h, ↓reduceIte, Nat.choose_symm h]
  · simp only [h, ↓reduceIte, Nat.choose_eq_zero_of_lt (show M < s by omega), Nat.cast_zero]

/-- Concatenation of basis words `a : Fin m → Fin d` and `b : Fin n → Fin d` into
`Fin (m + n) → Fin d`. -/
def appendBasis {d m n : ℕ} (a : TensorBasis d m) (b : TensorBasis d n) : TensorBasis d (m + n) :=
  fun r => if h : r.val < m then a ⟨r.val, h⟩ else b ⟨r.val - m, by omega⟩

/-- Left and right splitting of a basis word `x : Fin (m + n) → Fin d`. -/
def splitLeft {d m n : ℕ} (x : TensorBasis d (m + n)) : TensorBasis d m :=
  fun r => x ⟨r.val, by omega⟩

def splitRight {d m n : ℕ} (x : TensorBasis d (m + n)) : TensorBasis d n :=
  fun r => x ⟨m + r.val, by omega⟩

lemma split_append {d m n : ℕ} (a : TensorBasis d m) (b : TensorBasis d n) :
    splitLeft (appendBasis a b) = a ∧ splitRight (appendBasis a b) = b := by
  constructor
  · ext r; simp [splitLeft, appendBasis, r.isLt]
  · ext r; simp [splitRight, appendBasis]

lemma append_split {d m n : ℕ} (x : TensorBasis d (m + n)) :
    appendBasis (splitLeft x) (splitRight x) = x := by
  funext r
  by_cases h : r.val < m
  · simp [appendBasis, splitLeft, h]
  · simp only [appendBasis, splitRight, h, ↓reduceDIte]
    exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Equivalence `TensorBasis d (m + n) ≃ TensorBasis d m × TensorBasis d n`. -/
def tensorBasisSplitEquiv (d m n : ℕ) :
    TensorBasis d (m + n) ≃ TensorBasis d m × TensorBasis d n where
  toFun x := (splitLeft x, splitRight x)
  invFun p := appendBasis p.1 p.2
  left_inv := append_split
  right_inv p := Prod.ext (split_append p.1 p.2).1 (split_append p.1 p.2).2

/-- Tensor product of matrices `A ⊗ B` on `(ℂ^d)^{⊗(m + n)}`. -/
def tensorMat {d m n : ℕ}
    (A : Matrix (TensorBasis d m) (TensorBasis d m) ℂ)
    (B : Matrix (TensorBasis d n) (TensorBasis d n) ℂ) :
    Matrix (TensorBasis d (m + n)) (TensorBasis d (m + n)) ℂ :=
  Matrix.of fun i j => A (splitLeft i) (splitLeft j) * B (splitRight i) (splitRight j)

/-- Partial trace `Tr_m` over the first `m` subsystems (Eq. 5, p. 3). -/
def partialTraceFirst {d m n : ℕ}
    (X : Matrix (TensorBasis d (m + n)) (TensorBasis d (m + n)) ℂ) :
    Matrix (TensorBasis d n) (TensorBasis d n) ℂ :=
  Matrix.of fun i j => ∑ a : TensorBasis d m, X (appendBasis a i) (appendBasis a j)

/-- Partial trace `Tr_{M - s}` over the last `M - s` subsystems (Eq. 6, p. 4). -/
def partialTraceLast {d s M : ℕ} (hsM : s ≤ M)
    (X : Matrix (TensorBasis d M) (TensorBasis d M) ℂ) :
    Matrix (TensorBasis d s) (TensorBasis d s) ℂ :=
  Matrix.of fun i j =>
    ∑ b : TensorBasis d (M - s),
      X (fun r => appendBasis i b ⟨r.val, by omega⟩)
        (fun r => appendBasis j b ⟨r.val, by omega⟩)

/-- Cast-embedded tensor product `ρ ⊗ I^{⊗(k - s)}` on `(ℂ^d)^{⊗k}` for `s ≤ k` (Eq. 7, p. 4). -/
def tensorMatIdRight {d s k : ℕ} (hsk : s ≤ k)
    (ρ : Matrix (TensorBasis d s) (TensorBasis d s) ℂ) :
    Matrix (TensorBasis d k) (TensorBasis d k) ℂ :=
  Matrix.of fun i j =>
    let il : TensorBasis d s := fun r => i ⟨r.val, by omega⟩
    let jl : TensorBasis d s := fun r => j ⟨r.val, by omega⟩
    let ir : TensorBasis d (k - s) := fun r => i ⟨s + r.val, by omega⟩
    let jr : TensorBasis d (k - s) := fun r => j ⟨s + r.val, by omega⟩
    ρ il jl * (if ir = jr then 1 else 0)

/-- **Universal measure-and-prepare channel `U^{MeasPrep}_{M,k}` (Eq. 5, p. 3)** on `(ℂ^d)^{⊗M}`:
`U^{MeasPrep}_{M,k}(ρ) = (d_+^{(M)} / d_+^{(M+k)}) Tr_M [(ρ ⊗ I^{⊗k}) P_+^{(M+k)}]`. -/
noncomputable def universalMeasPrepOp (d M k : ℕ)
    (ρ : Matrix (TensorBasis d M) (TensorBasis d M) ℂ) :
    Matrix (TensorBasis d k) (TensorBasis d k) ℂ :=
  ((symDim d M : ℂ) / (symDim d (M + k) : ℂ)) •
    partialTraceFirst (tensorMat ρ 1 * symProj d (M + k))

/-- **Universal `s → k` cloning channel `UClon_{s,k}` (Eq. 7, p. 4)**:
`UClon_{s,k}(ρ) = (d_+^{(s)} / d_+^{(k)}) P_+^{(k)} (ρ ⊗ I^{⊗(k - s)}) P_+^{(k)}`. -/
noncomputable def universalClonerOp (d s k : ℕ) (hsk : s ≤ k)
    (ρ : Matrix (TensorBasis d s) (TensorBasis d s) ℂ) :
    Matrix (TensorBasis d k) (TensorBasis d k) ℂ :=
  ((symDim d s : ℂ) / (symDim d k : ℂ)) •
    (symProj d k * tensorMatIdRight hsk ρ * symProj d k)

/-- `m`-fold tensor power of a pure state `|ψ⟩⟨ψ|^{⊗m}` on `(ℂ^d)^{⊗m}`. -/
def pureProdState (d m : ℕ) (ψ : Fin d → ℂ) :
    Matrix (TensorBasis d m) (TensorBasis d m) ℂ :=
  Matrix.of fun i j => (∏ r : Fin m, ψ (i r)) * star (∏ r : Fin m, ψ (j r))

/-- Diagonal unitary tensor power `U^{⊗m}` on `(ℂ^d)^{⊗m}` for `U : Matrix (Fin d) (Fin d) ℂ`. -/
def tensorPowMat (d m : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (TensorBasis d m) (TensorBasis d m) ℂ :=
  Matrix.of fun i j => ∏ r : Fin m, U (i r) (j r)

lemma tensorPowMat_conjTranspose (d m : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPowMat d m U)ᴴ = tensorPowMat d m Uᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tensorPowMat, Matrix.of_apply, star_prod]

lemma tensorPowMat_mul (d m : ℕ) (U V : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowMat d m U * tensorPowMat d m V = tensorPowMat d m (U * V) := by
  ext i j
  simp only [Matrix.mul_apply, tensorPowMat, Matrix.of_apply]
  have h : (∏ r : Fin m, ∑ c : Fin d, U (i r) c * V c (j r)) =
      ∑ k : TensorBasis d m, ∏ r : Fin m, (U (i r) (k r) * V (k r) (j r)) :=
    Fintype.prod_sum (fun (r : Fin m) (c : Fin d) => U (i r) c * V c (j r))
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorPowMat_one (d m : ℕ) : tensorPowMat d m 1 = 1 := by
  ext i j
  simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ r : Fin m, i r ≠ j r := by
      by_contra hall
      apply h; funext r
      by_contra hr; exact hall ⟨r, hr⟩
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

lemma tensorPowMat_comm_permOp (d m : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin m)) :
    tensorPowMat d m U * permOp d m π = permOp d m π * tensorPowMat d m U := by
  ext i j
  simp only [Matrix.mul_apply, permOp, tensorPowMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (j ∘ ⇑π.symm)]
  · rw [Finset.sum_eq_single (i ∘ ⇑π)]
    · have h1 : (j ∘ ⇑π.symm) ∘ ⇑π = j := by funext r; simp
      simp only [h1, ↓reduceIte, mul_one, one_mul]
      exact (Fintype.prod_equiv π (fun r => U (i (π r)) (j r)) (fun r => U (i r) (j (π.symm r)))
        (fun r => by simp)).symm
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have : ¬(k ∘ ⇑π = j) := fun hc => hk (by funext r; rw [← hc]; simp)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tensorPowMat_comm_symProj (d m : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowMat d m U * symProj d m = symProj d m * tensorPowMat d m U := by
  unfold symProj
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun π _ => tensorPowMat_comm_permOp d m U π

lemma pureProdState_unitary_conj (d m : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    tensorPowMat d m U * pureProdState d m ψ * (tensorPowMat d m U)ᴴ =
      pureProdState d m (U.mulVec ψ) := by
  ext i j
  rw [tensorPowMat_conjTranspose]
  simp only [Matrix.mul_apply, tensorPowMat, pureProdState, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hL : ∀ b : TensorBasis d m,
      (∑ a : TensorBasis d m, (∏ r : Fin m, U (i r) (a r)) *
        ((∏ r : Fin m, ψ (a r)) * star (∏ r : Fin m, ψ (b r)))) =
      (∏ r : Fin m, U.mulVec ψ (i r)) * star (∏ r : Fin m, ψ (b r)) := by
    intro b
    have hf : ∀ a : TensorBasis d m,
        (∏ r : Fin m, U (i r) (a r)) * ((∏ r : Fin m, ψ (a r)) * star (∏ r : Fin m, ψ (b r))) =
        (∏ r : Fin m, (U (i r) (a r) * ψ (a r))) * star (∏ r : Fin m, ψ (b r)) := by
      intro a; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hf, ← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum (fun (r : Fin m) (c : Fin d) => U (i r) c * ψ c)).symm
  simp_rw [hL]
  have hR : (∑ b : TensorBasis d m,
      ((∏ r : Fin m, U.mulVec ψ (i r)) * star (∏ r : Fin m, ψ (b r))) *
        (∏ r : Fin m, star (U (j r) (b r)))) =
      (∏ r : Fin m, U.mulVec ψ (i r)) *
        ∑ b : TensorBasis d m, ∏ r : Fin m, (star (U (j r) (b r)) * star (ψ (b r))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_prod, Finset.prod_mul_distrib]; ring
  rw [hR]
  congr 1
  rw [star_prod, ← Fintype.prod_sum (fun (r : Fin m) (c : Fin d) => star (U (j r) c) * star (ψ c))]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']

/-! ### Exact Operator-Level Appendix Derivation: Eqs. (19), (21) and Eq. (6) -/

/-- Exact unitary Householder reflection mapping the standard basis vector `e₀` to any unit vector
`ψ : Fin d → ℂ` (`∑ c, star (ψ c) * ψ c = 1`), with `‖w‖² = 2 + 2‖ψ 0‖ ≥ 2 > 0` (no singular case). -/
theorem exists_unitary_mulVec_basis0 {d : ℕ} (hd : 1 ≤ d) (ψ : Fin d → ℂ)
    (hψ : ∑ c : Fin d, star (ψ c) * ψ c = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ U.mulVec (Pi.single ⟨0, hd⟩ 1) = ψ := by
  let e0Idx : Fin d := ⟨0, hd⟩
  let e0 : Fin d → ℂ := Pi.single e0Idx 1
  let α : ℂ := if ψ e0Idx = 0 then 1 else -ψ e0Idx / ((‖ψ e0Idx‖ : ℝ) : ℂ)
  have hα_mul : star α * α = 1 := by
    dsimp only [α]
    by_cases h0 : ψ e0Idx = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal]
      have hn : ‖ψ e0Idx‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hnC : ((‖ψ e0Idx‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      have hmul : (starRingEnd ℂ) (ψ e0Idx) * ψ e0Idx = ((‖ψ e0Idx‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hnC]
      linear_combination hmul
  have hα_psi0 : star α * ψ e0Idx = -((‖ψ e0Idx‖ : ℝ) : ℂ) := by
    dsimp only [α]
    by_cases h0 : ψ e0Idx = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal]
      have hnC : ((‖ψ e0Idx‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hmul : (starRingEnd ℂ) (ψ e0Idx) * ψ e0Idx = ((‖ψ e0Idx‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hnC]
      linear_combination -hmul
  have hψ0_α : star (ψ e0Idx) * α = -((‖ψ e0Idx‖ : ℝ) : ℂ) := by
    have h := congrArg (starRingEnd ℂ) hα_psi0
    simpa [map_mul, Complex.star_def, mul_comm] using h
  let w : Fin d → ℂ := fun c => α * e0 c - ψ c
  let denomR : ℝ := 2 + 2 * ‖ψ e0Idx‖
  have hdenom_pos : 0 < denomR := by dsimp only [denomR]; positivity
  have hdenomC_ne : (denomR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdenom_pos)
  have hw_norm : ∑ c : Fin d, star (w c) * w c = (denomR : ℂ) := by
    have hterm : ∀ c : Fin d, star (w c) * w c =
        star (α * e0 c) * (α * e0 c) - star (α * e0 c) * ψ c -
        star (ψ c) * (α * e0 c) + star (ψ c) * ψ c := by
      intro c; dsimp only [w]; simp only [star_sub]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ c : Fin d, star (α * e0 c) * (α * e0 c) = 1 := by
      rw [Finset.sum_eq_single e0Idx]
      · simp only [e0, Pi.single_eq_same, mul_one]; exact hα_mul
      · intro c _ hc; simp [e0, Pi.single_eq_of_ne hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ c : Fin d, star (α * e0 c) * ψ c = -((‖ψ e0Idx‖ : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single e0Idx]
      · simp only [e0, Pi.single_eq_same, mul_one]; exact hα_psi0
      · intro c _ hc; simp [e0, Pi.single_eq_of_ne hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs3 : ∑ c : Fin d, star (ψ c) * (α * e0 c) = -((‖ψ e0Idx‖ : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single e0Idx]
      · simp only [e0, Pi.single_eq_same, mul_one]; exact hψ0_α
      · intro c _ hc; simp [e0, Pi.single_eq_of_ne hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, hs3, hψ]
    dsimp only [denomR]; push_cast; ring
  have hw_e0 : ∑ c : Fin d, star (w c) * (α * e0 c) = (denomR : ℂ) / 2 := by
    rw [Finset.sum_eq_single e0Idx]
    · dsimp only [w]
      simp only [e0, Pi.single_eq_same, mul_one, star_sub]
      rw [sub_mul, hα_mul, hψ0_α]
      dsimp only [denomR]; push_cast; ring
    · intro c _ hc; simp [e0, Pi.single_eq_of_ne hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  let H : Matrix (Fin d) (Fin d) ℂ :=
    1 - ((2 / (denomR : ℂ))) • Matrix.of (fun i j => w i * star (w j))
  have hHh : Hᴴ = H := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_sub, star_mul']
    have hsc : star ((2 : ℂ) / (denomR : ℂ)) = (2 : ℂ) / (denomR : ℂ) := by
      simp only [map_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat]
    rw [hsc, star_star]
    by_cases hij : j = i
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]
  have hH2 : H * H = 1 := by
    ext i j
    simp only [H, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hrank1 : (∑ k : Fin d, ((2 / (denomR : ℂ)) * (w i * star (w k))) *
        ((2 / (denomR : ℂ)) * (w k * star (w j)))) =
        (4 / (denomR : ℂ)) * (w i * star (w j)) := by
      have hf : ∀ k : Fin d, ((2 / (denomR : ℂ)) * (w i * star (w k))) *
          ((2 / (denomR : ℂ)) * (w k * star (w j))) =
          ((2 / (denomR : ℂ)) ^ 2 * (w i * star (w j))) * (star (w k) * w k) := by
        intro k; ring
      simp_rw [hf, ← Finset.mul_sum, hw_norm]
      field_simp [hdenomC_ne]; ring
    have hsplit : (∑ k : Fin d, ((if i = k then (1 : ℂ) else 0) - (2 / (denomR : ℂ)) * (w i * star (w k))) *
        ((if k = j then (1 : ℂ) else 0) - (2 / (denomR : ℂ)) * (w k * star (w j)))) =
        (if i = j then (1 : ℂ) else 0) -
        (2 / (denomR : ℂ)) * (w i * star (w j)) -
        (2 / (denomR : ℂ)) * (w i * star (w j)) +
        (∑ k : Fin d, ((2 / (denomR : ℂ)) * (w i * star (w k))) *
          ((2 / (denomR : ℂ)) * (w k * star (w j)))) := by
      have hexp : ∀ k : Fin d,
          ((if i = k then (1 : ℂ) else 0) - (2 / (denomR : ℂ)) * (w i * star (w k))) *
          ((if k = j then (1 : ℂ) else 0) - (2 / (denomR : ℂ)) * (w k * star (w j))) =
          (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) -
          (if i = k then (1 : ℂ) else 0) * ((2 / (denomR : ℂ)) * (w k * star (w j))) -
          ((2 / (denomR : ℂ)) * (w i * star (w k))) * (if k = j then (1 : ℂ) else 0) +
          ((2 / (denomR : ℂ)) * (w i * star (w k))) * ((2 / (denomR : ℂ)) * (w k * star (w j))) := by
        intro k; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ k : Fin d, (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : ∑ k : Fin d, (if i = k then (1 : ℂ) else 0) * ((2 / (denomR : ℂ)) * (w k * star (w j))) =
          (2 / (denomR : ℂ)) * (w i * star (w j)) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s3 : ∑ k : Fin d, ((2 / (denomR : ℂ)) * (w i * star (w k))) * (if k = j then (1 : ℂ) else 0) =
          (2 / (denomR : ℂ)) * (w i * star (w j)) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2, s3]
    rw [hsplit, hrank1]
    ring
  refine ⟨α • H, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, hHh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH2]
    have : α * star α = 1 := by rw [mul_comm, hα_mul]
    rw [this, one_smul]
  · rw [Matrix.conjTranspose_smul, hHh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH2,
      hα_mul, one_smul]
  · funext i
    change ((α • H) *ᵥ e0) i = ψ i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ j : Fin d, (α * ((if i = j then (1 : ℂ) else 0) -
        (2 / (denomR : ℂ)) * (w i * star (w j)))) * e0 j =
        (if i = j then (1 : ℂ) else 0) * (α * e0 j) -
        ((2 / (denomR : ℂ)) * w i) * (star (w j) * (α * e0 j)) := by
      intro j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_e0]
    have s1 : ∑ j : Fin d, (if i = j then (1 : ℂ) else 0) * (α * e0 j) = α * e0 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1]
    have hcoeff : (2 / (denomR : ℂ)) * w i * ((denomR : ℂ) / 2) = w i := by
      field_simp [hdenomC_ne]
    rw [hcoeff]
    dsimp only [w]; ring

/-- Color count of `appendBasis a b` equals the sum of color counts of `a` and `b`. -/
private lemma colorCount_appendBasis {d m n : ℕ} (c : Fin d)
    (a : TensorBasis d m) (b : TensorBasis d n) :
    colorCount c (appendBasis a b) = colorCount c a + colorCount c b := by
  unfold colorCount
  let S := Finset.univ.filter fun r : Fin (m + n) => appendBasis a b r = c
  let S1 := S.filter fun r : Fin (m + n) => r.val < m
  let S2 := S.filter fun r : Fin (m + n) => ¬(r.val < m)
  have hpart : S.card = S1.card + S2.card := by
    have hunion : S1 ∪ S2 = S := by
      ext r; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun r h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : S1.card = (Finset.univ.filter fun r : Fin m => a r = c).card := by
    refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hlt⟩
      have heq := (Finset.mem_filter.mp hrS).2
      simp only [appendBasis, hlt, ↓reduceDIte] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
    · intro r hr
      have heq := (Finset.mem_filter.mp hr).2
      have hlt : r.val < m := r.isLt
      refine ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlt⟩, ?_⟩
      · simp [appendBasis, hlt, heq]
      · exact Fin.ext rfl
  have h2 : S2.card = (Finset.univ.filter fun r : Fin n => b r = c).card := by
    refine Finset.card_bij (fun r hr => ⟨r.val - m, by
      have hlt := r.isLt
      have hge : ¬(r.val < m) := (Finset.mem_filter.mp hr).2
      omega⟩) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hge⟩
      have heq := (Finset.mem_filter.mp hrS).2
      simp only [appendBasis, hge, ↓reduceDIte] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have hge1 : ¬(r₁.val < m) := (Finset.mem_filter.mp hr₁).2
      have hge2 : ¬(r₂.val < m) := (Finset.mem_filter.mp hr₂).2
      have hv : r₁.val - m = r₂.val - m := congrArg Fin.val h
      apply Fin.ext; omega
    · intro r hr
      have heq := (Finset.mem_filter.mp hr).2
      have hlt : r.val < n := r.isLt
      refine ⟨⟨m + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp only; omega⟩, ?_⟩
      · simp only [appendBasis, show ¬(m + r.val < m) by omega, ↓reduceDIte]
        have : (⟨m + r.val - m, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
        rw [this, heq]
      · apply Fin.ext; dsimp only; omega
  exact hpart.trans (by rw [h1, h2])

/-- Color count of a constant word `fun _ => e0`. -/
private lemma colorCount_const {d m : ℕ} (c e0 : Fin d) :
    colorCount c (fun _ : Fin m => e0) = if c = e0 then m else 0 := by
  unfold colorCount
  by_cases h : c = e0
  · subst h; simp
  · have hne : e0 ≠ c := Ne.symm h
    simp [h, hne]

/-- Exact fiber count for words in `Fin k → Fin d` sharing `wordPartition i` and starting with `s`
copies of `e0`: yields the exact eigenvalue `C(colorCount e0 i, s) / C(k, s)` for the cloning operator. -/
private lemma card_zero_prefix_fiber {d k s : ℕ} (hd : 1 ≤ d) (hsk : s ≤ k)
    (i : TensorBasis d k) :
    let e0 : Fin d := ⟨0, hd⟩
    (Finset.univ.filter fun x : TensorBasis d k =>
        wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0).card *
      ((∏ c : Fin d, (colorCount c i).factorial) * k.choose s) =
    k.factorial * (colorCount e0 i).choose s := by
  intro e0
  by_cases hs0 : s ≤ colorCount e0 i
  · let F_pref := Finset.univ.filter fun x : TensorBasis d k =>
      wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0
    have hs_le_count : s ≤ Multiset.count e0 (wordPartition i).val := by
      rw [wordPartition_count]; exact hs0
    have hm_rep_le : Multiset.replicate s e0 ≤ (wordPartition i).val :=
      Multiset.le_iff_count.mpr fun c => by
        by_cases hc : c = e0
        · subst hc; rw [Multiset.count_replicate_self]; exact hs_le_count
        · rw [Multiset.count_replicate]; simp [Ne.symm hc]
    let m_red : Multiset (Fin d) := (wordPartition i).val - Multiset.replicate s e0
    have hm_red_card : Multiset.card m_red = k - s := by
      have hadd := Multiset.sub_add_cancel hm_rep_le
      have hcard := congrArg Multiset.card hadd
      have hwi : Multiset.card (wordPartition i).val = k := (wordPartition i).property
      simp only [Multiset.card_add, Multiset.card_replicate] at hcard
      rw [hwi] at hcard
      exact Nat.eq_sub_of_add_eq hcard
    let n_red : Sym (Fin d) (k - s) := ⟨m_red, hm_red_card⟩
    -- Bijection between `F_pref` and `{y : TensorBasis d (k - s) | wordPartition y = n_red}`:
    have hcard_eq : F_pref.card =
        (Finset.univ.filter fun y : TensorBasis d (k - s) => wordPartition y = n_red).card := by
      refine Finset.card_bij
        (fun (x : TensorBasis d k) _ => fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hpart, hpref⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        rw [Multiset.ext]
        intro c
        rw [wordPartition_count]
        change colorCount c (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) =
          Multiset.count c ((wordPartition i).val - Multiset.replicate s e0)
        rw [Multiset.count_sub, wordPartition_count, ← (wordPartition_eq_iff x i).mp hpart c]
        have hx_app : (fun r : Fin (s + (k - s)) => x ⟨r.val, by omega⟩) =
            appendBasis (fun _ : Fin s => e0) (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) := by
          funext r
          by_cases hr : r.val < s
          · simp only [appendBasis, hr, ↓reduceDIte]
            exact hpref ⟨r.val, hr⟩
          · simp only [appendBasis, hr, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp only; omega))
        have hcc_eq : colorCount c x = colorCount c (fun r : Fin (s + (k - s)) => x ⟨r.val, by omega⟩) := by
          unfold colorCount
          refine Finset.card_bij (fun r _ => ⟨r.val, by omega⟩) ?_ ?_ ?_
          · intro r hr; simpa using hr
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro r hr
            refine ⟨⟨r.val, by omega⟩, by simpa using hr, Fin.ext rfl⟩
        rw [hcc_eq, hx_app, colorCount_appendBasis, colorCount_const]
        by_cases hc : c = e0
        · subst hc; simp
        · rw [Multiset.count_replicate]; simp [hc, Ne.symm hc]
      · intro x₁ hx₁ x₂ hx₂ htail
        have hp1 := (Finset.mem_filter.mp hx₁).2.2
        have hp2 := (Finset.mem_filter.mp hx₂).2.2
        funext r
        by_cases hr : r.val < s
        · have e1 := hp1 ⟨r.val, hr⟩
          have e2 := hp2 ⟨r.val, hr⟩
          exact e1.trans e2.symm
        · have ht := congrFun htail ⟨r.val - s, by omega⟩
          have hr1 : (⟨s + (r.val - s), by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
          rwa [hr1] at ht
      · intro y hy
        have hyp : wordPartition y = n_red := (Finset.mem_filter.mp hy).2
        let x : TensorBasis d k := fun r => appendBasis (fun _ : Fin s => e0) y ⟨r.val, by omega⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [wordPartition_eq_iff]
          intro c
          have hcc_x : colorCount c x = colorCount c (appendBasis (fun _ : Fin s => e0) y) := by
            unfold colorCount
            refine Finset.card_bij (fun r _ => ⟨r.val, by omega⟩) ?_ ?_ ?_
            · intro r hr; simpa [x] using hr
            · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro r hr; refine ⟨⟨r.val, by omega⟩, by simpa [x] using hr, Fin.ext rfl⟩
          rw [hcc_x, colorCount_appendBasis, colorCount_const, ← wordPartition_count c y, hyp]
          change (if c = e0 then s else 0) + Multiset.count c ((wordPartition i).val - Multiset.replicate s e0) =
            colorCount c i
          rw [Multiset.count_sub, wordPartition_count]
          by_cases hc : c = e0
          · subst hc; simp only [↓reduceIte, Multiset.count_replicate_self]; omega
          · rw [Multiset.count_replicate]; simp [hc, Ne.symm hc]
        · intro r; simp [x, appendBasis, r.isLt]
        · funext r
          simp only [x, appendBasis, show ¬(s + r.val < s) by omega, ↓reduceDIte]
          exact congrArg y (Fin.ext (by dsimp only; omega))
    have hfib_red := card_partition_fiber_mul_factorials n_red
    have hprod_rel : (∏ c : Fin d, (colorCount c i).factorial) * (colorCount e0 i - s).factorial =
        (∏ c : Fin d, (Multiset.count c n_red.val).factorial) * (colorCount e0 i).factorial := by
      have hL := Finset.mul_prod_erase Finset.univ (fun c : Fin d => (colorCount c i).factorial) (Finset.mem_univ e0)
      have hR := Finset.mul_prod_erase Finset.univ (fun c : Fin d => (Multiset.count c n_red.val).factorial) (Finset.mem_univ e0)
      have herase : (∏ c ∈ Finset.univ.erase e0, (colorCount c i).factorial) =
          ∏ c ∈ Finset.univ.erase e0, (Multiset.count c n_red.val).factorial := by
        refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ e0 := (Finset.mem_erase.mp hc).1
        change (colorCount c i).factorial = (Multiset.count c ((wordPartition i).val - Multiset.replicate s e0)).factorial
        rw [Multiset.count_sub, wordPartition_count, Multiset.count_replicate]
        simp [Ne.symm hne]
      have he0_red : Multiset.count e0 n_red.val = colorCount e0 i - s := by
        change Multiset.count e0 ((wordPartition i).val - Multiset.replicate s e0) = colorCount e0 i - s
        rw [Multiset.count_sub, wordPartition_count, Multiset.count_replicate_self]
      rw [← hL, ← hR, herase, he0_red]
      ring
    have hchoose_k : k.choose s * s.factorial * (k - s).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsk
    have hchoose_n0 : (colorCount e0 i).choose s * s.factorial * (colorCount e0 i - s).factorial =
        (colorCount e0 i).factorial :=
      Nat.choose_mul_factorial_mul_factorial hs0
    have hpos_cancel : 0 < s.factorial * (colorCount e0 i - s).factorial :=
      Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos_cancel
    change F_pref.card * ((∏ c : Fin d, (colorCount c i).factorial) * k.choose s) *
        (s.factorial * (colorCount e0 i - s).factorial) =
      k.factorial * (colorCount e0 i).choose s * (s.factorial * (colorCount e0 i - s).factorial)
    calc F_pref.card * ((∏ c : Fin d, (colorCount c i).factorial) * k.choose s) *
          (s.factorial * (colorCount e0 i - s).factorial)
        = (F_pref.card * (∏ c : Fin d, (Multiset.count c n_red.val).factorial)) *
          (k.choose s * s.factorial) * (colorCount e0 i).factorial := by
            rw [hcard_eq]
            have := congrArg (fun t => F_pref.card * t * (k.choose s * s.factorial)) hprod_rel
            rw [hcard_eq] at this
            linarith
      _ = (k - s).factorial * (k.choose s * s.factorial) * (colorCount e0 i).factorial := by
            rw [hcard_eq, hfib_red]
      _ = (k.choose s * s.factorial * (k - s).factorial) * (colorCount e0 i).factorial := by ring
      _ = k.factorial * (colorCount e0 i).factorial := by rw [hchoose_k]
      _ = k.factorial * ((colorCount e0 i).choose s * s.factorial * (colorCount e0 i - s).factorial) := by
            rw [hchoose_n0]
      _ = k.factorial * (colorCount e0 i).choose s * (s.factorial * (colorCount e0 i - s).factorial) := by ring
  · -- Case `s > colorCount e0 i`: both sides vanish!
    have h0_rhs : (colorCount e0 i).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0_lhs : (Finset.univ.filter fun x : TensorBasis d k =>
        wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hpart, hpref⟩
      have hcc := (wordPartition_eq_iff x i).mp hpart e0
      have hge : s ≤ colorCount e0 x := by
        unfold colorCount
        have hinj : (Finset.univ : Finset (Fin s)).card ≤
            (Finset.univ.filter fun r : Fin k => x r = e0).card := by
          refine Finset.card_le_card_of_injOn (fun r : Fin s => ⟨r.val, by omega⟩) ?_ ?_
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref r⟩
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        simpa using hinj
      omega
    rw [h0_lhs, h0_rhs]; simp

/-- **Exact Operator-Level Appendix Eq. (19) (p. 10 of arXiv:1010.1875v1)**:
For `d ≥ 1`, `M, k : ℕ`, and `e₀ = Pi.single 0 1`, the action of `U^{MeasPrep}_{M,k}` on
`|e₀⟩⟨e₀|^{⊗M}` equals the exact diagonal matrix in the Dicke basis:
`U^{MeasPrep}_{M,k}(|e₀⟩⟨e₀|^{⊗M})_{i,j} = (d_+^{(M)} / d_+^{(M+k)}) C(M+k, k)⁻¹ C(M + n₀(i), M) (P_+^{(k)})_{i,j}`. -/
theorem appendix_eq19_operator (d M k : ℕ) (hd : 1 ≤ d) :
    let e0Idx : Fin d := ⟨0, hd⟩
    let e0 : Fin d → ℂ := Pi.single e0Idx 1
    universalMeasPrepOp d M k (pureProdState d M e0) =
      (((symDim d M : ℂ) / (symDim d (M + k) : ℂ)) * (((M + k).choose k : ℂ)⁻¹)) •
        Matrix.of fun i j : TensorBasis d k =>
          (((M + colorCount e0Idx i).choose M : ℂ) * symProj d k i j) := by
  intro e0Idx e0
  unfold universalMeasPrepOp
  -- Show `partialTraceFirst (tensorMat (pureProdState d M e0) 1 * symProj d (M + k)) i j =
  --   C(M+k, k)⁻¹ * C(M + colorCount e0Idx i, M) * symProj d k i j`:
  have hpt : partialTraceFirst (tensorMat (pureProdState d M e0) 1 * symProj d (M + k)) =
      (((M + k).choose k : ℂ)⁻¹) • Matrix.of fun i j : TensorBasis d k =>
        (((M + colorCount e0Idx i).choose M : ℂ) * symProj d k i j) := by
    let const0 : TensorBasis d M := fun _ => e0Idx
    have hpure0 : ∀ a b : TensorBasis d M,
        pureProdState d M e0 a b = if a = const0 ∧ b = const0 then 1 else 0 := by
      intro a b
      have hprod : ∀ x : TensorBasis d M, (∏ r : Fin M, e0 (x r)) = if x = const0 then 1 else 0 := by
        intro x
        by_cases hx : x = const0
        · subst hx; simp [const0, e0]
        · simp only [hx, ↓reduceIte]
          have hex : ∃ r : Fin M, x r ≠ e0Idx := by
            by_contra hall; apply hx; funext r
            by_contra hr; exact hall ⟨r, hr⟩
          obtain ⟨r, hr⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [e0, Pi.single_eq_of_ne hr])
      simp only [pureProdState, Matrix.of_apply, hprod]
      by_cases ha : a = const0 <;> by_cases hb : b = const0 <;> simp [ha, hb]
    ext i j
    simp only [partialTraceFirst, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      tensorMat, Matrix.one_apply]
    -- Collapse sums over `a : TensorBasis d M` and `x : TensorBasis d (M + k)` using `hpure0` & `1`:
    have hinner : ∀ a : TensorBasis d M,
        (∑ x : TensorBasis d (M + k),
          pureProdState d M e0 (splitLeft (appendBasis a i)) (splitLeft x) *
          (if splitRight (appendBasis a i) = splitRight x then (1 : ℂ) else 0) *
          symProj d (M + k) x (appendBasis a j)) =
        if a = const0 then symProj d (M + k) (appendBasis const0 i) (appendBasis const0 j) else 0 := by
      intro a
      rw [(split_append a i).1, (split_append a i).2]
      by_cases ha : a = const0
      · subst ha
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (appendBasis const0 i)]
        · rw [(split_append const0 i).1, (split_append const0 i).2, hpure0]
          simp
        · intro x _ hx
          rw [hpure0]
          by_cases hsl : splitLeft x = const0
          · by_cases hsr : i = splitRight x
            · exfalso; apply hx; rw [← append_split x, hsl, ← hsr]
            · simp [hsr]
          · simp [hsl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hpure0]; simp [ha]
    simp_rw [hinner]
    rw [Finset.sum_eq_single const0]
    · simp only [↓reduceIte]
      rw [symProj_apply, symProj_apply]
      have hpart_iff : wordPartition (appendBasis const0 i) = wordPartition (appendBasis const0 j) ↔
          wordPartition i = wordPartition j := by
        simp only [wordPartition_eq_iff, colorCount_appendBasis, Nat.add_left_cancel_iff]
      by_cases hpart : wordPartition i = wordPartition j
      · have hpart' : wordPartition (appendBasis const0 i) = wordPartition (appendBasis const0 j) :=
          hpart_iff.mpr hpart
        simp only [hpart, hpart', ↓reduceIte]
        -- Ratio of factorials: `∏ c, (colorCount c (append const0 i))! = ((M + n0)! / n0!) * ∏ c, (colorCount c i)!`
        have hprod_app : (∏ c : Fin d, (colorCount c (appendBasis const0 i)).factorial) * (colorCount e0Idx i).factorial =
            (M + colorCount e0Idx i).factorial * (∏ c : Fin d, (colorCount c i).factorial) := by
          have hL := Finset.mul_prod_erase Finset.univ
            (fun c : Fin d => (colorCount c (appendBasis const0 i)).factorial) (Finset.mem_univ e0Idx)
          have hR := Finset.mul_prod_erase Finset.univ
            (fun c : Fin d => (colorCount c i).factorial) (Finset.mem_univ e0Idx)
          have herase : (∏ c ∈ Finset.univ.erase e0Idx, (colorCount c (appendBasis const0 i)).factorial) =
              ∏ c ∈ Finset.univ.erase e0Idx, (colorCount c i).factorial := by
            refine Finset.prod_congr rfl fun c hc => ?_
            have hne : c ≠ e0Idx := (Finset.mem_erase.mp hc).1
            rw [colorCount_appendBasis, colorCount_const]; simp [hne]
          have he0 : colorCount e0Idx (appendBasis const0 i) = M + colorCount e0Idx i := by
            rw [colorCount_appendBasis, colorCount_const]; simp
          rw [← hL, ← hR, herase, he0]; ring
        have hchoose_mk : (M + k).choose k * k.factorial * M.factorial = (M + k).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show k ≤ M + k by omega)
          rw [show M + k - k = M by omega] at this
          linarith
        have hchoose_mn0 : (M + colorCount e0Idx i).choose M * M.factorial * (colorCount e0Idx i).factorial =
            (M + colorCount e0Idx i).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show M ≤ M + colorCount e0Idx i by omega)
          rw [show M + colorCount e0Idx i - M = colorCount e0Idx i by omega] at this
          linarith
        have hMk_ne : ((M + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hM_ne : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn0_ne : ((colorCount e0Idx i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hcmk_ne : (((M + k).choose k : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
        have hprodC : (((∏ c : Fin d, (colorCount c (appendBasis const0 i)).factorial : ℕ) : ℂ) *
            ((colorCount e0Idx i).factorial : ℂ)) =
            (((M + colorCount e0Idx i).factorial : ℂ) * ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ)) := by
          exact_mod_cast hprod_app
        have hcmkC : (((M + k).choose k : ℂ) * (k.factorial : ℂ) * (M.factorial : ℂ)) = ((M + k).factorial : ℂ) := by
          exact_mod_cast hchoose_mk
        have hcmn0C : (((M + colorCount e0Idx i).choose M : ℂ) * (M.factorial : ℂ) * ((colorCount e0Idx i).factorial : ℂ)) =
            ((M + colorCount e0Idx i).factorial : ℂ) := by
          exact_mod_cast hchoose_mn0
        field_simp [hMk_ne, hk_ne, hcmk_ne]
        apply mul_right_cancel₀ (mul_ne_zero hM_ne hn0_ne)
        calc (((∏ c : Fin d, (colorCount c (appendBasis const0 i)).factorial : ℕ) : ℂ) *
              ((M + k).choose k : ℂ) * (k.factorial : ℂ)) * ((M.factorial : ℂ) * ((colorCount e0Idx i).factorial : ℂ))
            = (((∏ c : Fin d, (colorCount c (appendBasis const0 i)).factorial : ℕ) : ℂ) * ((colorCount e0Idx i).factorial : ℂ)) *
              (((M + k).choose k : ℂ) * (k.factorial : ℂ) * (M.factorial : ℂ)) := by ring
          _ = (((M + colorCount e0Idx i).factorial : ℂ) * ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ)) *
              ((M + k).factorial : ℂ) := by rw [hprodC, hcmkC]
          _ = ((((M + colorCount e0Idx i).choose M : ℂ) * (M.factorial : ℂ) * ((colorCount e0Idx i).factorial : ℂ)) *
              ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ)) * ((M + k).factorial : ℂ) := by rw [hcmn0C]
          _ = (((M + k).factorial : ℂ) * ((M + colorCount e0Idx i).choose M : ℂ) *
              ((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ)) * ((M.factorial : ℂ) * ((colorCount e0Idx i).factorial : ℂ)) := by ring
      · have hpart' : ¬(wordPartition (appendBasis const0 i) = wordPartition (appendBasis const0 j)) :=
          fun hc => hpart (hpart_iff.mp hc)
        simp [hpart, hpart']
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpt, smul_smul]

/-- **Exact Operator-Level Appendix Eq. (21) (p. 10 of arXiv:1010.1875v1)**:
`∑_{n ∈ P_{k,d}} C(M + n₁, M) |n⟩⟨n| = ∑_{s=0}^k C(k, s) C(M, s) P_+^{(k)} (|e₀⟩⟨e₀|^{⊗s} ⊗ I^{⊗(k-s)}) P_+^{(k)}`. -/
theorem appendix_eq21_operator (d M k : ℕ) (hd : 1 ≤ d) :
    let e0Idx : Fin d := ⟨0, hd⟩
    let e0 : Fin d → ℂ := Pi.single e0Idx 1
    Matrix.of (fun i j : TensorBasis d k => (((M + colorCount e0Idx i).choose M : ℂ) * symProj d k i j)) =
      ∑ s : Fin (k + 1),
        (((k.choose s.val : ℂ) * (M.choose s.val : ℂ))) •
          (symProj d k * tensorMatIdRight (Nat.le_of_lt_succ s.isLt) (pureProdState d s.val e0) * symProj d k) := by
  intro e0Idx e0
  -- First compute each cloning sandwich `P_+^{(k)} (|e0⟩⟨e0|^{⊗s} ⊗ I^{⊗(k-s)}) P_+^{(k)}` entrywise:
  have hsand : ∀ (s : ℕ) (hsk : s ≤ k) (i j : TensorBasis d k),
      (symProj d k * tensorMatIdRight hsk (pureProdState d s e0) * symProj d k) i j =
        (((colorCount e0Idx i).choose s : ℂ) / (k.choose s : ℂ)) * symProj d k i j := by
    intro s hsk i j
    have hdiag : ∀ x y : TensorBasis d k,
        tensorMatIdRight hsk (pureProdState d s e0) x y =
          if x = y ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx then 1 else 0 := by
      intro x y
      simp only [tensorMatIdRight, pureProdState, Matrix.of_apply]
      have hprod : ∀ z : TensorBasis d s, (∏ r : Fin s, e0 (z r)) = if ∀ r : Fin s, z r = e0Idx then 1 else 0 := by
        intro z
        by_cases hz : ∀ r : Fin s, z r = e0Idx
        · simp [hz, e0]
        · simp only [hz, ↓reduceIte]
          have hex : ∃ r : Fin s, z r ≠ e0Idx := by
            by_contra hall; apply hz; intro r
            by_contra hr; exact hall ⟨r, hr⟩
          obtain ⟨r, hr⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [e0, Pi.single_eq_of_ne hr])
      rw [hprod, hprod]
      by_cases hxy : x = y
      · subst hxy
        by_cases hp : ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx
        · simp [hp]
        · simp [hp]
      · simp only [hxy, false_and, ↓reduceIte]
        by_cases htail : (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) =
            (fun r : Fin (k - s) => y ⟨s + r.val, by omega⟩)
        · by_cases hpx : ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx
          · by_cases hpy : ∀ r : Fin s, y ⟨r.val, by omega⟩ = e0Idx
            · exfalso; apply hxy; funext r
              by_cases hr : r.val < s
              · exact (hpx ⟨r.val, hr⟩).trans (hpy ⟨r.val, hr⟩).symm
              · have ht := congrFun htail ⟨r.val - s, by omega⟩
                have hr1 : (⟨s + (r.val - s), by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
                rwa [hr1] at ht
            · simp [hpx, hpy]
          · simp [hpx]
        · simp [htail]
    simp only [Matrix.mul_apply]
    have hcollapse : (∑ x : TensorBasis d k,
        (∑ y : TensorBasis d k, symProj d k i y * tensorMatIdRight hsk (pureProdState d s e0) y x) *
          symProj d k x j) =
        ∑ x ∈ Finset.univ.filter (fun x : TensorBasis d k =>
            wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx),
          symProj d k i x * symProj d k x j := by
      have h1 : ∀ x : TensorBasis d k,
          (∑ y : TensorBasis d k, symProj d k i y * tensorMatIdRight hsk (pureProdState d s e0) y x) *
            symProj d k x j =
          if wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx then
            symProj d k i x * symProj d k x j
          else 0 := by
        intro x
        rw [Finset.sum_eq_single x]
        · rw [hdiag x x]
          by_cases hpx : ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx
          · by_cases hwx : wordPartition x = wordPartition i
            · simp [hpx, hwx]
            · simp only [hpx, hwx, false_and, ↓reduceIte, true_and]
              rw [symProj_apply]; simp [Ne.symm hwx]
          · simp [hpx]
        · intro y _ hyx; rw [hdiag y x]; simp [hyx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [← Finset.sum_filter]
    rw [hcollapse]
    by_cases hpart : wordPartition i = wordPartition j
    · have hterm : ∀ x ∈ Finset.univ.filter (fun x : TensorBasis d k =>
            wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx),
          symProj d k i x * symProj d k x j =
            (((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ) / (k.factorial : ℂ)) * symProj d k i j := by
        intro x hx
        have hwx : wordPartition x = wordPartition i := (Finset.mem_filter.mp hx).2.1
        rw [symProj_apply i x, symProj_apply x j, symProj_apply i j]
        simp only [hwx.symm, hwx.trans hpart, ↓reduceIte]
        have hpeq : (∏ c : Fin d, (colorCount c x).factorial) = ∏ c : Fin d, (colorCount c i).factorial :=
          Finset.prod_congr rfl fun c _ => by rw [(wordPartition_eq_iff x i).mp hwx c]
        rw [hpeq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hfib := card_zero_prefix_fiber hd hsk i
      have hfibC : ((Finset.univ.filter fun x : TensorBasis d k =>
            wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx).card : ℂ) *
          (((∏ c : Fin d, (colorCount c i).factorial : ℕ) : ℂ) * (k.choose s : ℂ)) =
          (k.factorial : ℂ) * ((colorCount e0Idx i).choose s : ℂ) := by
        exact_mod_cast hfib
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hck_ne : (k.choose s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hsk))
      field_simp [hk_ne, hck_ne]
      linear_combination hfibC
    · have hzero : ∀ x ∈ Finset.univ.filter (fun x : TensorBasis d k =>
            wordPartition x = wordPartition i ∧ ∀ r : Fin s, x ⟨r.val, by omega⟩ = e0Idx),
          symProj d k i x * symProj d k x j = 0 := by
        intro x hx
        have hwx : wordPartition x = wordPartition i := (Finset.mem_filter.mp hx).2.1
        rw [symProj_apply x j]
        have hne : ¬(wordPartition x = wordPartition j) := fun hc => hpart (hwx.symm.trans hc)
        simp [hne]
      rw [Finset.sum_eq_zero hzero, symProj_apply i j]
      simp [hpart]
  -- Sum over `s : Fin (k + 1)` and apply Chu–Vandermonde `∑_{s=0}^k C(M, s) C(n0, s) = C(M + n0, M)`:
  ext i j
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ s : Fin (k + 1),
      (k.choose s.val : ℂ) * (M.choose s.val : ℂ) *
        (symProj d k * tensorMatIdRight (Nat.le_of_lt_succ s.isLt) (pureProdState d s.val e0) * symProj d k) i j =
      ((M.choose s.val * (colorCount e0Idx i).choose s.val : ℕ) : ℂ) * symProj d k i j := by
    intro s
    rw [hsand s.val (Nat.le_of_lt_succ s.isLt) i j]
    have hck_ne : (k.choose s.val : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ s.isLt)))
    push_cast
    field_simp [hck_ne]
  simp_rw [hterm, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun s => ((M.choose s * (colorCount e0Idx i).choose s : ℕ) : ℂ))]
  congr 1
  have hcv : ∑ s ∈ Finset.range (k + 1), M.choose s * (colorCount e0Idx i).choose s =
      (M + colorCount e0Idx i).choose M := by
    have hn0_le : colorCount e0Idx i ≤ k := by
      unfold colorCount
      calc (Finset.univ.filter fun r : Fin k => i r = e0Idx).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := by simp
    have hcut : ∑ s ∈ Finset.range (k + 1), M.choose s * (colorCount e0Idx i).choose s =
        ∑ s ∈ Finset.range (colorCount e0Idx i + 1), M.choose s * (colorCount e0Idx i).choose s := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs => ?_
      have hgt : colorCount e0Idx i < s := by simp only [Finset.mem_range] at hs; omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    rw [hcut]
    have hsym : ∀ s ∈ Finset.range (colorCount e0Idx i + 1),
        M.choose s * (colorCount e0Idx i).choose s =
          M.choose s * (colorCount e0Idx i).choose (colorCount e0Idx i - s) := by
      intro s hs
      rw [Nat.choose_symm (by simp only [Finset.mem_range] at hs; omega)]
    rw [Finset.sum_congr rfl hsym]
    have hv := Nat.add_choose_eq M (colorCount e0Idx i) (colorCount e0Idx i)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => M.choose a * (colorCount e0Idx i).choose b)] at hv
    rw [← hv, ← Nat.choose_symm (show M ≤ M + colorCount e0Idx i by omega)]
    congr 1; omega
  exact_mod_cast hcv.symm

/-- Exact scalar coefficient identity bridging Eqs. (19), (21), and (7) to `lossWeight d M k s` (Eq. 6). -/
private lemma eq6_coefficient_identity {d M k s : ℕ} (hd : 1 ≤ d) (hsk : s ≤ k) :
    ((symDim d M : ℂ) / (symDim d (M + k) : ℂ)) * (((M + k).choose k : ℂ)⁻¹) *
      ((k.choose s : ℂ) * (M.choose s : ℂ)) =
    (lossWeight d M k s : ℂ) * ((symDim d s : ℂ) / (symDim d k : ℂ)) := by
  have hnat : symDim d M * k.choose s * M.choose s * symDim d k * (d + M + k - 1).choose k =
      M.choose s * (d + k - 1).choose (k - s) * symDim d s * symDim d (M + k) * (M + k).choose k := by
    have hdm : symDim d M * M.factorial * (d - 1).factorial = (d + M - 1).factorial := by
      unfold symDim
      have := Nat.choose_mul_factorial_mul_factorial (show M ≤ d + M - 1 by omega)
      rw [show d + M - 1 - M = d - 1 by omega] at this; exact this
    have hdmk : symDim d (M + k) * (M + k).factorial * (d - 1).factorial = (d + M + k - 1).factorial := by
      unfold symDim
      rw [show d + (M + k) - 1 = d + M + k - 1 by omega]
      have := Nat.choose_mul_factorial_mul_factorial (show M + k ≤ d + M + k - 1 by omega)
      rw [show d + M + k - 1 - (M + k) = d - 1 by omega] at this; exact this
    have hdk : symDim d k * k.factorial * (d - 1).factorial = (d + k - 1).factorial := by
      unfold symDim
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ d + k - 1 by omega)
      rw [show d + k - 1 - k = d - 1 by omega] at this; exact this
    have hds : symDim d s * s.factorial * (d - 1).factorial = (d + s - 1).factorial := by
      unfold symDim
      have := Nat.choose_mul_factorial_mul_factorial (show s ≤ d + s - 1 by omega)
      rw [show d + s - 1 - s = d - 1 by omega] at this; exact this
    have hcks : k.choose s * s.factorial * (k - s).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsk
    have hcmk : (M + k).choose k * k.factorial * M.factorial = (M + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ M + k by omega)
      rw [show M + k - k = M by omega] at this; linarith
    have hcdmk : (d + M + k - 1).choose k * k.factorial * (d + M - 1).factorial = (d + M + k - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ d + M + k - 1 by omega)
      rw [show d + M + k - 1 - k = d + M - 1 by omega] at this; linarith
    have hcdks : (d + k - 1).choose (k - s) * (k - s).factorial * (d + s - 1).factorial = (d + k - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k - s ≤ d + k - 1 by omega)
      rw [show d + k - 1 - (k - s) = d + s - 1 by omega] at this; linarith
    -- Multiply both sides by the strictly positive common factor `F`:
    let F : ℕ := M.factorial * (d - 1).factorial * s.factorial * (k - s).factorial * k.factorial * (M + k).factorial * (d - 1).factorial
    have hF_pos : 0 < F := by
      dsimp only [F]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
        (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hF_pos
    have hLHS : symDim d M * k.choose s * M.choose s * symDim d k * (d + M + k - 1).choose k * F =
        M.choose s * (d + M + k - 1).factorial * (d + k - 1).factorial * (M + k).factorial := by
      dsimp only [F]
      calc symDim d M * k.choose s * M.choose s * symDim d k * (d + M + k - 1).choose k *
            (M.factorial * (d - 1).factorial * s.factorial * (k - s).factorial * k.factorial * (M + k).factorial * (d - 1).factorial)
          = M.choose s * (d + M + k - 1).choose k * (symDim d M * M.factorial * (d - 1).factorial) *
            (k.choose s * s.factorial * (k - s).factorial) *
            (symDim d k * k.factorial * (d - 1).factorial) * (M + k).factorial := by ring
        _ = M.choose s * ((d + M + k - 1).choose k * k.factorial * (d + M - 1).factorial) *
            (d + k - 1).factorial * (M + k).factorial := by rw [hdm, hcks, hdk]; ring
        _ = M.choose s * (d + M + k - 1).factorial * (d + k - 1).factorial * (M + k).factorial := by rw [hcdmk]
    have hRHS : M.choose s * (d + k - 1).choose (k - s) * symDim d s * symDim d (M + k) * (M + k).choose k * F =
        M.choose s * (d + M + k - 1).factorial * (d + k - 1).factorial * (M + k).factorial := by
      dsimp only [F]
      calc M.choose s * (d + k - 1).choose (k - s) * symDim d s * symDim d (M + k) * (M + k).choose k *
            (M.factorial * (d - 1).factorial * s.factorial * (k - s).factorial * k.factorial * (M + k).factorial * (d - 1).factorial)
          = M.choose s * (d + k - 1).choose (k - s) * (k - s).factorial *
            (symDim d s * s.factorial * (d - 1).factorial) *
            (symDim d (M + k) * (M + k).factorial * (d - 1).factorial) *
            ((M + k).choose k * k.factorial * M.factorial) := by ring
        _ = M.choose s * ((d + k - 1).choose (k - s) * (k - s).factorial * (d + s - 1).factorial) *
            (d + M + k - 1).factorial * (M + k).factorial := by rw [hds, hdmk, hcmk]; ring
        _ = M.choose s * (d + M + k - 1).factorial * (d + k - 1).factorial * (M + k).factorial := by rw [hcdks]; ring
    exact hLHS.trans hRHS.symm
  unfold lossWeight
  push_cast
  have hdmk_ne : (symDim d (M + k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (symDim_pos hd _))
  have hdk_ne : (symDim d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (symDim_pos hd _))
  have hcmk_ne : ((M + k).choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have hcdmk_ne : ((d + M + k - 1).choose k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  field_simp [hdmk_ne, hdk_ne, hcmk_ne, hcdmk_ne]
  have hnatC : ((symDim d M * k.choose s * M.choose s * symDim d k * (d + M + k - 1).choose k : ℕ) : ℂ) =
      ((M.choose s * (d + k - 1).choose (k - s) * symDim d s * symDim d (M + k) * (M + k).choose k : ℕ) : ℂ) := by
    exact_mod_cast hnat
  push_cast at hnatC
  linear_combination hnatC

/-- Unitary covariance of `universalMeasPrepOp` and `universalClonerOp` under `U^{⊗m}`. -/
private lemma universal_channels_unitary_covariant {d M k : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    (∀ ρ : Matrix (TensorBasis d M) (TensorBasis d M) ℂ,
      universalMeasPrepOp d M k (tensorPowMat d M U * ρ * (tensorPowMat d M U)ᴴ) =
        tensorPowMat d k U * universalMeasPrepOp d M k ρ * (tensorPowMat d k U)ᴴ) ∧
    (∀ (s : ℕ) (hsk : s ≤ k) (ρ : Matrix (TensorBasis d s) (TensorBasis d s) ℂ),
      universalClonerOp d s k hsk (tensorPowMat d s U * ρ * (tensorPowMat d s U)ᴴ) =
        tensorPowMat d k U * universalClonerOp d s k hsk ρ * (tensorPowMat d k U)ᴴ) := by
  have hU_pow_r : ∀ m, tensorPowMat d m U * (tensorPowMat d m U)ᴴ = 1 := fun m => by
    rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hUr, tensorPowMat_one]
  have hU_pow_l : ∀ m, (tensorPowMat d m U)ᴴ * tensorPowMat d m U = 1 := fun m => by
    rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hUl, tensorPowMat_one]
  have htensor_pow_split : ∀ (m n : ℕ) (V : Matrix (Fin d) (Fin d) ℂ),
      tensorPowMat d (m + n) V = tensorMat (tensorPowMat d m V) (tensorPowMat d n V) := by
    intro m n V
    ext i j
    simp only [tensorPowMat, tensorMat, Matrix.of_apply, splitLeft, splitRight]
    let e : Fin (m + n) ≃ Fin m ⊕ Fin n :=
      { toFun := fun r => if h : r.val < m then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - m, by omega⟩
        invFun := fun u => match u with
          | Sum.inl r => ⟨r.val, by omega⟩
          | Sum.inr r => ⟨m + r.val, by omega⟩
        left_inv := fun r => by
          by_cases h : r.val < m
          · simp [h]
          · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
        right_inv := fun u => by
          cases u with
          | inl r => simp [r.isLt]
          | inr r => simp }
    rw [Fintype.prod_equiv e (fun r => V (i r) (j r)) (fun u => match u with
        | Sum.inl r => V (i ⟨r.val, by omega⟩) (j ⟨r.val, by omega⟩)
        | Sum.inr r => V (i ⟨m + r.val, by omega⟩) (j ⟨m + r.val, by omega⟩)) ?_, Fintype.prod_sum_type]
    intro r
    by_cases h : r.val < m
    · simp [e, h]
    · simp only [e, Equiv.coe_fn_mk, h, ↓reduceDIte]
      have hfin : (⟨m + (r.val - m), by omega⟩ : Fin (m + n)) = r := Fin.ext (by dsimp only; omega)
      rw [hfin]
  have htensor_mul : ∀ {m n : ℕ}
      (A₁ A₂ : Matrix (TensorBasis d m) (TensorBasis d m) ℂ)
      (B₁ B₂ : Matrix (TensorBasis d n) (TensorBasis d n) ℂ),
      tensorMat A₁ B₁ * tensorMat A₂ B₂ = tensorMat (A₁ * A₂) (B₁ * B₂) := by
    intro m n A₁ A₂ B₁ B₂
    ext i j
    simp only [Matrix.mul_apply, tensorMat, Matrix.of_apply]
    rw [← Fintype.sum_equiv (tensorBasisSplitEquiv d m n).symm _ _ (fun _ => rfl)]
    simp only [tensorBasisSplitEquiv, Equiv.coe_fn_symm_mk, split_append, Fintype.sum_prod_type]
    calc (∑ a : TensorBasis d m, ∑ b : TensorBasis d n,
            A₁ (splitLeft i) a * B₁ (splitRight i) b * (A₂ a (splitLeft j) * B₂ b (splitRight j)))
        = ∑ a : TensorBasis d m, (A₁ (splitLeft i) a * A₂ a (splitLeft j)) *
            (∑ b : TensorBasis d n, B₁ (splitRight i) b * B₂ b (splitRight j)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a : TensorBasis d m, A₁ (splitLeft i) a * A₂ a (splitLeft j)) *
            (∑ b : TensorBasis d n, B₁ (splitRight i) b * B₂ b (splitRight j)) := by
          rw [Finset.sum_mul]
  constructor
  · intro ρ
    unfold universalMeasPrepOp
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hconj_in : tensorMat (tensorPowMat d M U * ρ * (tensorPowMat d M U)ᴴ) 1 * symProj d (M + k) =
        tensorPowMat d (M + k) U * (tensorMat ρ 1 * symProj d (M + k)) * (tensorPowMat d (M + k) U)ᴴ := by
      have h1 : tensorMat (tensorPowMat d M U * ρ * (tensorPowMat d M U)ᴴ) 1 =
          tensorPowMat d (M + k) U * tensorMat ρ 1 * (tensorPowMat d (M + k) U)ᴴ := by
        rw [tensorPowMat_conjTranspose d (M + k) U, htensor_pow_split M k U, htensor_pow_split M k Uᴴ,
          ← tensorPowMat_conjTranspose d M U, ← tensorPowMat_conjTranspose d k U,
          htensor_mul, htensor_mul, Matrix.mul_one, hU_pow_r k]
      rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, tensorPowMat_conjTranspose d (M + k) U,
        tensorPowMat_comm_symProj d (M + k) Uᴴ, ← tensorPowMat_conjTranspose d (M + k) U]
      simp only [Matrix.mul_assoc]
    rw [hconj_in]
    let X : Matrix (TensorBasis d (M + k)) (TensorBasis d (M + k)) ℂ := tensorMat ρ 1 * symProj d (M + k)
    change partialTraceFirst (tensorPowMat d (M + k) U * X * (tensorPowMat d (M + k) U)ᴴ) =
      tensorPowMat d k U * partialTraceFirst X * (tensorPowMat d k U)ᴴ
    ext i j
    rw [tensorPowMat_conjTranspose d (M + k) U, htensor_pow_split M k U, htensor_pow_split M k Uᴴ,
      ← tensorPowMat_conjTranspose d M U, ← tensorPowMat_conjTranspose d k U]
    simp only [partialTraceFirst, Matrix.of_apply, Matrix.mul_apply, tensorMat]
    have h4 : (∑ a : TensorBasis d M,
        ∑ y : TensorBasis d (M + k),
          (∑ x : TensorBasis d (M + k),
            tensorPowMat d M U (splitLeft (appendBasis a i)) (splitLeft x) *
              tensorPowMat d k U (splitRight (appendBasis a i)) (splitRight x) * X x y) *
          ((tensorPowMat d M U)ᴴ (splitLeft y) (splitLeft (appendBasis a j)) *
            (tensorPowMat d k U)ᴴ (splitRight y) (splitRight (appendBasis a j)))) =
        ∑ y1 : TensorBasis d M, ∑ y2 : TensorBasis d k, ∑ x1 : TensorBasis d M, ∑ x2 : TensorBasis d k,
          (∑ a : TensorBasis d M, (tensorPowMat d M U)ᴴ y1 a * tensorPowMat d M U a x1) *
          (tensorPowMat d k U i x2 * X (appendBasis x1 x2) (appendBasis y1 y2) * (tensorPowMat d k U)ᴴ y2 j) := by
      have hrewrite : ∀ a : TensorBasis d M,
          (∑ y : TensorBasis d (M + k),
            (∑ x : TensorBasis d (M + k),
              tensorPowMat d M U (splitLeft (appendBasis a i)) (splitLeft x) *
                tensorPowMat d k U (splitRight (appendBasis a i)) (splitRight x) * X x y) *
            ((tensorPowMat d M U)ᴴ (splitLeft y) (splitLeft (appendBasis a j)) *
              (tensorPowMat d k U)ᴴ (splitRight y) (splitRight (appendBasis a j)))) =
          ∑ y1 : TensorBasis d M, ∑ y2 : TensorBasis d k, ∑ x1 : TensorBasis d M, ∑ x2 : TensorBasis d k,
            ((tensorPowMat d M U)ᴴ y1 a * tensorPowMat d M U a x1) *
            (tensorPowMat d k U i x2 * X (appendBasis x1 x2) (appendBasis y1 y2) * (tensorPowMat d k U)ᴴ y2 j) := by
        intro a
        rw [(split_append a i).1, (split_append a i).2, (split_append a j).1, (split_append a j).2]
        rw [← Fintype.sum_equiv (tensorBasisSplitEquiv d M k).symm _ _ (fun _ => rfl)]
        simp only [tensorBasisSplitEquiv, Equiv.coe_fn_symm_mk, split_append, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
        rw [← Fintype.sum_equiv (tensorBasisSplitEquiv d M k).symm _ _ (fun _ => rfl)]
        simp only [tensorBasisSplitEquiv, Equiv.coe_fn_symm_mk, split_append, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
    rw [h4]
    have hcontract : ∀ y1 x1 : TensorBasis d M,
        (∑ a : TensorBasis d M, (tensorPowMat d M U)ᴴ y1 a * tensorPowMat d M U a x1) =
          if y1 = x1 then 1 else 0 := by
      intro y1 x1
      have h := congrFun (congrFun (hU_pow_l M) y1) x1
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hcontract]
    have hcol : ∀ y1 : TensorBasis d M, ∀ y2 : TensorBasis d k,
        (∑ x1 : TensorBasis d M, ∑ x2 : TensorBasis d k,
          (if y1 = x1 then (1 : ℂ) else 0) *
            (tensorPowMat d k U i x2 * X (appendBasis x1 x2) (appendBasis y1 y2) * (tensorPowMat d k U)ᴴ y2 j)) =
        ∑ x2 : TensorBasis d k,
          tensorPowMat d k U i x2 * X (appendBasis y1 x2) (appendBasis y1 y2) * (tensorPowMat d k U)ᴴ y2 j := by
      intro y1 y2
      rw [Finset.sum_eq_single y1]
      · simp
      · intro x1 _ hx1; simp [Ne.symm hx1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcol]
    rw [Finset.sum_comm]
    have hRHS : (∑ y2 : TensorBasis d k,
        (∑ x2 : TensorBasis d k,
          tensorPowMat d k U i x2 * ∑ y1 : TensorBasis d M, X (appendBasis y1 x2) (appendBasis y1 y2)) *
        (tensorPowMat d k U)ᴴ y2 j) =
      ∑ y2 : TensorBasis d k, ∑ y1 : TensorBasis d M, ∑ x2 : TensorBasis d k,
        tensorPowMat d k U i x2 * X (appendBasis y1 x2) (appendBasis y1 y2) * (tensorPowMat d k U)ᴴ y2 j := by
      refine Finset.sum_congr rfl fun y2 _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    exact hRHS.symm
  · intro s hsk ρ
    unfold universalClonerOp
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hid : tensorMatIdRight hsk (tensorPowMat d s U * ρ * (tensorPowMat d s U)ᴴ) =
        tensorPowMat d k U * tensorMatIdRight hsk ρ * (tensorPowMat d k U)ᴴ := by
      -- Prove entrywise via the `Fin k ≃ Fin s × Fin (k - s)` splitting:
      let splitS : TensorBasis d k ≃ TensorBasis d s × TensorBasis d (k - s) :=
        { toFun := fun x => (fun r => x ⟨r.val, by omega⟩, fun r => x ⟨s + r.val, by omega⟩)
          invFun := fun p r => if h : r.val < s then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - s, by omega⟩
          left_inv := fun x => by
            funext r
            by_cases h : r.val < s
            · simp [h]
            · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp only; omega))
          right_inv := fun p => Prod.ext (by funext r; simp [r.isLt]) (by funext r; simp) }
      have hU_split : ∀ (V : Matrix (Fin d) (Fin d) ℂ) (x y : TensorBasis d k),
          tensorPowMat d k V x y =
            tensorPowMat d s V (splitS x).1 (splitS y).1 *
            tensorPowMat d (k - s) V (splitS x).2 (splitS y).2 := by
        intro V x y
        simp only [tensorPowMat, Matrix.of_apply, splitS, Equiv.coe_fn_mk]
        let e : Fin k ≃ Fin s ⊕ Fin (k - s) :=
          { toFun := fun r => if h : r.val < s then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - s, by omega⟩
            invFun := fun u => match u with
              | Sum.inl r => ⟨r.val, by omega⟩
              | Sum.inr r => ⟨s + r.val, by omega⟩
            left_inv := fun r => by
              by_cases h : r.val < s
              · simp [h]
              · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
            right_inv := fun u => by
              cases u with
              | inl r => simp [r.isLt]
              | inr r => simp }
        rw [Fintype.prod_equiv e (fun r => V (x r) (y r)) (fun u => match u with
            | Sum.inl r => V (x ⟨r.val, by omega⟩) (y ⟨r.val, by omega⟩)
            | Sum.inr r => V (x ⟨s + r.val, by omega⟩) (y ⟨s + r.val, by omega⟩)) ?_, Fintype.prod_sum_type]
        intro r
        by_cases h : r.val < s
        · simp [e, h]
        · simp only [e, Equiv.coe_fn_mk, h, ↓reduceDIte]
          have hfin : (⟨s + (r.val - s), by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
          rw [hfin]
      ext i j
      rw [tensorPowMat_conjTranspose d s U, tensorPowMat_conjTranspose d k U]
      simp only [Matrix.mul_apply, tensorMatIdRight, Matrix.of_apply]
      rw [← Fintype.sum_equiv splitS.symm _ _ (fun _ => rfl)]
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ (y1 : TensorBasis d s) (y2 : TensorBasis d (k - s)),
          (∑ x : TensorBasis d k,
            tensorPowMat d k U i x *
              (ρ (fun r => x ⟨r.val, by omega⟩) (fun r => splitS.symm (y1, y2) ⟨r.val, by omega⟩) *
                if (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) =
                  (fun r : Fin (k - s) => splitS.symm (y1, y2) ⟨s + r.val, by omega⟩) then 1 else 0)) =
          (∑ x1 : TensorBasis d s, tensorPowMat d s U (splitS i).1 x1 * ρ x1 y1) *
            tensorPowMat d (k - s) U (splitS i).2 y2 := by
        intro y1 y2
        have hy1 : (fun r : Fin s => splitS.symm (y1, y2) ⟨r.val, by omega⟩) = y1 :=
          congrArg Prod.fst (splitS.apply_symm_apply (y1, y2))
        have hy2 : (fun r : Fin (k - s) => splitS.symm (y1, y2) ⟨s + r.val, by omega⟩) = y2 :=
          congrArg Prod.snd (splitS.apply_symm_apply (y1, y2))
        rw [hy1, hy2]
        rw [← Fintype.sum_equiv splitS.symm _ _ (fun _ => rfl)]
        simp only [Fintype.sum_prod_type]
        have hterm : ∀ (x1 : TensorBasis d s) (x2 : TensorBasis d (k - s)),
            tensorPowMat d k U i (splitS.symm (x1, x2)) *
              (ρ (fun r => splitS.symm (x1, x2) ⟨r.val, by omega⟩) y1 *
                if (fun r : Fin (k - s) => splitS.symm (x1, x2) ⟨s + r.val, by omega⟩) = y2 then (1 : ℂ) else 0) =
            if x2 = y2 then
              (tensorPowMat d s U (splitS i).1 x1 * ρ x1 y1) * tensorPowMat d (k - s) U (splitS i).2 y2
            else 0 := by
          intro x1 x2
          have hx1 : (fun r : Fin s => splitS.symm (x1, x2) ⟨r.val, by omega⟩) = x1 :=
            congrArg Prod.fst (splitS.apply_symm_apply (x1, x2))
          have hx2 : (fun r : Fin (k - s) => splitS.symm (x1, x2) ⟨s + r.val, by omega⟩) = x2 :=
            congrArg Prod.snd (splitS.apply_symm_apply (x1, x2))
          rw [hU_split U i (splitS.symm (x1, x2)), splitS.apply_symm_apply, hx1, hx2]
          by_cases h : x2 = y2
          · subst h; simp only [↓reduceIte, mul_one]; ring
          · simp [h]
        simp_rw [hterm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single y2]
        · simp only [↓reduceIte]
        · intro x2 _ hx2; simp [hx2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstep : (∑ y1 : TensorBasis d s, ∑ y2 : TensorBasis d (k - s),
          (∑ x : TensorBasis d k,
            tensorPowMat d k U i x *
              (ρ (fun r => x ⟨r.val, by omega⟩) (fun r => splitS.symm (y1, y2) ⟨r.val, by omega⟩) *
                if (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) =
                  (fun r : Fin (k - s) => splitS.symm (y1, y2) ⟨s + r.val, by omega⟩) then 1 else 0)) *
          tensorPowMat d k Uᴴ (splitS.symm (y1, y2)) j) =
        (∑ y1 : TensorBasis d s, (∑ x1 : TensorBasis d s, tensorPowMat d s U (splitS i).1 x1 * ρ x1 y1) *
            tensorPowMat d s Uᴴ y1 (splitS j).1) *
          (∑ y2 : TensorBasis d (k - s), tensorPowMat d (k - s) U (splitS i).2 y2 *
            tensorPowMat d (k - s) Uᴴ y2 (splitS j).2) := by
        have h1 : ∀ y1 y2,
            (∑ x : TensorBasis d k,
              tensorPowMat d k U i x *
                (ρ (fun r => x ⟨r.val, by omega⟩) (fun r => splitS.symm (y1, y2) ⟨r.val, by omega⟩) *
                  if (fun r : Fin (k - s) => x ⟨s + r.val, by omega⟩) =
                    (fun r : Fin (k - s) => splitS.symm (y1, y2) ⟨s + r.val, by omega⟩) then 1 else 0)) *
            tensorPowMat d k Uᴴ (splitS.symm (y1, y2)) j =
            ((∑ x1 : TensorBasis d s, tensorPowMat d s U (splitS i).1 x1 * ρ x1 y1) *
              tensorPowMat d s Uᴴ y1 (splitS j).1) *
            (tensorPowMat d (k - s) U (splitS i).2 y2 * tensorPowMat d (k - s) Uᴴ y2 (splitS j).2) := by
          intro y1 y2
          rw [hinner y1 y2, hU_split Uᴴ (splitS.symm (y1, y2)) j, splitS.apply_symm_apply]
          ring
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hstep]
      have hUr_ks : (∑ y2 : TensorBasis d (k - s),
          tensorPowMat d (k - s) U (splitS i).2 y2 * tensorPowMat d (k - s) Uᴴ y2 (splitS j).2) =
          if (splitS i).2 = (splitS j).2 then 1 else 0 := by
        have h := congrFun (congrFun (hU_pow_r (k - s)) (splitS i).2) (splitS j).2
        rw [tensorPowMat_conjTranspose] at h
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      rw [hUr_ks]
      rfl
    rw [hid]
    calc symProj d k * (tensorPowMat d k U * tensorMatIdRight hsk ρ * (tensorPowMat d k U)ᴴ) * symProj d k
        = (symProj d k * tensorPowMat d k U) * tensorMatIdRight hsk ρ * ((tensorPowMat d k U)ᴴ * symProj d k) := by
          simp only [Matrix.mul_assoc]
      _ = (tensorPowMat d k U * symProj d k) * tensorMatIdRight hsk ρ * (symProj d k * (tensorPowMat d k U)ᴴ) := by
          rw [tensorPowMat_comm_symProj d k U, tensorPowMat_conjTranspose, ← tensorPowMat_comm_symProj d k Uᴴ]
      _ = tensorPowMat d k U * (symProj d k * tensorMatIdRight hsk ρ * symProj d k) * (tensorPowMat d k U)ᴴ := by
          simp only [Matrix.mul_assoc]

/-- **Complete Operator-Level Eq. (6), `UClon_{k,k} = id`, and Exact Operator-Level Fidelity (pp. 3–4, 10–11)**:
For any local dimension `d ≥ 1`, copy counts `k ≤ M`:
1. **Exact Eq. (6) on EVERY unit pure state `|ψ⟩ ∈ ℂ^d`** (`∑ c, star (ψ c) * ψ c = 1`):
   `U^{MeasPrep}_{M,k}(|ψ⟩⟨ψ|^{⊗M}) = ∑_{s=0}^k p_s UClon_{s,k}(Tr_{M-s}[|ψ⟩⟨ψ|^{⊗M}])`;
2. **Exact Eq. (6) on the entire symmetric-span operator space** `ρ = ∑_t c_t |ψ_t⟩⟨ψ_t|^{⊗M}`:
   `U^{MeasPrep}_{M,k}(ρ) = ∑_{s=0}^k p_s UClon_{s,k}(Tr_{M-s}[ρ])`;
3. **`UClon_{k,k}` is the identity on `(H^{⊗k})_+`**:
   `universalClonerOp d k k (le_refl k) ρ = symProj d k * ρ * symProj d k`;
4. **Exact operator-level optimal estimation fidelity (p. 3, below Eq. 5)**:
   `Tr(|ψ⟩⟨ψ|^{⊗k} * U^{MeasPrep}_{M,k}(|ψ⟩⟨ψ|^{⊗M})) = (d_+^{(M)} / d_+^{(M+k)} : ℂ) = (estimationFidelity d M k : ℂ)`. -/
theorem eq6_loss_then_clone_pure_and_span (d M k : ℕ) (hd : 1 ≤ d) (hkM : k ≤ M) :
    (∀ ψ : Fin d → ℂ, (∑ c : Fin d, star (ψ c) * ψ c = 1) →
      universalMeasPrepOp d M k (pureProdState d M ψ) =
        ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
          universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt)
            (partialTraceLast (le_trans (Nat.le_of_lt_succ s.isLt) hkM) (pureProdState d M ψ))) ∧
    (∀ (n : ℕ) (coeff : Fin n → ℂ) (ψ : Fin n → Fin d → ℂ),
      (∀ t, ∑ c : Fin d, star (ψ t c) * ψ t c = 1) →
      let ρ := ∑ t : Fin n, coeff t • pureProdState d M (ψ t)
      universalMeasPrepOp d M k ρ =
        ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
          universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt)
            (partialTraceLast (le_trans (Nat.le_of_lt_succ s.isLt) hkM) ρ)) ∧
    (∀ ρ : Matrix (TensorBasis d k) (TensorBasis d k) ℂ,
      universalClonerOp d k k (le_refl k) ρ = symProj d k * ρ * symProj d k) ∧
    (∀ ψ : Fin d → ℂ, (∑ c : Fin d, star (ψ c) * ψ c = 1) →
      (pureProdState d k ψ * universalMeasPrepOp d M k (pureProdState d M ψ)).trace =
        ((symDim d M : ℂ) / (symDim d (M + k) : ℂ))) := by
  have hpt_pure : ∀ (s : ℕ) (hsM : s ≤ M) (ψ : Fin d → ℂ),
      (∑ c : Fin d, star (ψ c) * ψ c = 1) →
      partialTraceLast hsM (pureProdState d M ψ) = pureProdState d s ψ := by
    intro s hsM ψ hψ
    ext i j
    simp only [partialTraceLast, pureProdState, Matrix.of_apply]
    have hprod_split : ∀ (x : TensorBasis d s) (b : TensorBasis d (M - s)),
        (∏ r : Fin M, ψ (appendBasis x b ⟨r.val, by omega⟩)) =
          (∏ r : Fin s, ψ (x r)) * (∏ r : Fin (M - s), ψ (b r)) := by
      intro x b
      let e : Fin M ≃ Fin s ⊕ Fin (M - s) :=
        { toFun := fun r => if h : r.val < s then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - s, by omega⟩
          invFun := fun u => match u with
            | Sum.inl r => ⟨r.val, by omega⟩
            | Sum.inr r => ⟨s + r.val, by omega⟩
          left_inv := fun r => by
            by_cases h : r.val < s
            · simp [h]
            · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
          right_inv := fun u => by
            cases u with
            | inl r => simp [r.isLt]
            | inr r => simp }
      rw [Fintype.prod_equiv e (fun r => ψ (appendBasis x b ⟨r.val, by omega⟩)) (fun u => match u with
          | Sum.inl r => ψ (x r)
          | Sum.inr r => ψ (b r)) ?_, Fintype.prod_sum_type]
      intro r
      by_cases h : r.val < s
      · simp [e, appendBasis, h]
      · simp [e, appendBasis, h]
    have hterm : ∀ b : TensorBasis d (M - s),
        (∏ r : Fin M, ψ (appendBasis i b ⟨r.val, by omega⟩)) *
          star (∏ r : Fin M, ψ (appendBasis j b ⟨r.val, by omega⟩)) =
        ((∏ r : Fin s, ψ (i r)) * star (∏ r : Fin s, ψ (j r))) *
          ∏ r : Fin (M - s), (star (ψ (b r)) * ψ (b r)) := by
      intro b
      rw [hprod_split i b, hprod_split j b, star_mul']
      simp_rw [star_prod]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum1 : (∑ b : TensorBasis d (M - s), ∏ r : Fin (M - s), (star (ψ (b r)) * ψ (b r))) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin (M - s)) (c : Fin d) => star (ψ c) * ψ c)]
      simp only [hψ, Finset.prod_const_one]
    rw [hsum1, mul_one]
  -- Core Eq. (6) for the canonical basis vector `e0`:
  have heq6_e0 :
      let e0Idx : Fin d := ⟨0, hd⟩
      let e0 : Fin d → ℂ := Pi.single e0Idx 1
      universalMeasPrepOp d M k (pureProdState d M e0) =
        ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
          universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt) (pureProdState d s.val e0) := by
    intro e0Idx e0
    rw [appendix_eq19_operator d M k hd, appendix_eq21_operator d M k hd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold universalClonerOp
    rw [smul_smul, smul_smul, eq6_coefficient_identity hd (Nat.le_of_lt_succ s.isLt)]
  -- Extend Eq. (6) to EVERY unit pure state `ψ` via Householder unitary `U`:
  have hpart1 : ∀ ψ : Fin d → ℂ, (∑ c : Fin d, star (ψ c) * ψ c = 1) →
      universalMeasPrepOp d M k (pureProdState d M ψ) =
        ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
          universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt)
            (partialTraceLast (le_trans (Nat.le_of_lt_succ s.isLt) hkM) (pureProdState d M ψ)) := by
    intro ψ hψ
    obtain ⟨U, hUr, hUl, hUψ⟩ := exists_unitary_mulVec_basis0 hd ψ hψ
    let e0 : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
    have hcov := universal_channels_unitary_covariant (M := M) (k := k) U hUl hUr
    have hψ_m : ∀ m, pureProdState d m ψ =
        tensorPowMat d m U * pureProdState d m e0 * (tensorPowMat d m U)ᴴ := fun m => by
      rw [pureProdState_unitary_conj, hUψ]
    have hR : (∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
        universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt)
          (partialTraceLast (le_trans (Nat.le_of_lt_succ s.isLt) hkM) (pureProdState d M ψ))) =
      ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
        universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt) (pureProdState d s.val ψ) :=
      Finset.sum_congr rfl fun s _ => by rw [hpt_pure s.val _ ψ hψ]
    rw [hR, hψ_m M, hcov.1, heq6_e0, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hψ_m s.val, hcov.2 s.val (Nat.le_of_lt_succ s.isLt), Matrix.mul_smul, Matrix.smul_mul]
  -- Linearity helpers for `universalMeasPrepOp`, `universalClonerOp`, `partialTraceLast`:
  have hmp_lin : ∀ (n : ℕ) (coeff : Fin n → ℂ) (X : Fin n → Matrix (TensorBasis d M) (TensorBasis d M) ℂ),
      universalMeasPrepOp d M k (∑ t, coeff t • X t) =
        ∑ t, coeff t • universalMeasPrepOp d M k (X t) := by
    intro n coeff X
    unfold universalMeasPrepOp
    have hpt_lin' : partialTraceFirst (tensorMat (∑ t, coeff t • X t) 1 * symProj d (M + k)) =
        ∑ t, coeff t • partialTraceFirst (tensorMat (X t) 1 * symProj d (M + k)) := by
      ext i j
      simp only [partialTraceFirst, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, tensorMat]
      have h1 : ∀ a : TensorBasis d M,
          (∑ x : TensorBasis d (M + k),
            (∑ t : Fin n, coeff t * X t (splitLeft (appendBasis a i)) (splitLeft x)) *
              (1 : Matrix (TensorBasis d k) (TensorBasis d k) ℂ) (splitRight (appendBasis a i)) (splitRight x) *
              symProj d (M + k) x (appendBasis a j)) =
          ∑ t : Fin n, coeff t * ∑ x : TensorBasis d (M + k),
            X t (splitLeft (appendBasis a i)) (splitLeft x) *
              (1 : Matrix (TensorBasis d k) (TensorBasis d k) ℂ) (splitRight (appendBasis a i)) (splitRight x) *
              symProj d (M + k) x (appendBasis a j) := by
        intro a
        have h2 : ∀ x,
            (∑ t : Fin n, coeff t * X t (splitLeft (appendBasis a i)) (splitLeft x)) *
              (1 : Matrix (TensorBasis d k) (TensorBasis d k) ℂ) (splitRight (appendBasis a i)) (splitRight x) *
              symProj d (M + k) x (appendBasis a j) =
            ∑ t : Fin n, coeff t * (X t (splitLeft (appendBasis a i)) (splitLeft x) *
              (1 : Matrix (TensorBasis d k) (TensorBasis d k) ℂ) (splitRight (appendBasis a i)) (splitRight x) *
              symProj d (M + k) x (appendBasis a j)) := fun x => by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    rw [hpt_lin', Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => smul_comm _ _ _
  have hclon_lin : ∀ (s : ℕ) (hsk : s ≤ k) (n : ℕ) (coeff : Fin n → ℂ)
      (X : Fin n → Matrix (TensorBasis d s) (TensorBasis d s) ℂ),
      universalClonerOp d s k hsk (∑ t, coeff t • X t) =
        ∑ t, coeff t • universalClonerOp d s k hsk (X t) := by
    intro s hsk n coeff X
    unfold universalClonerOp
    have hid_lin : tensorMatIdRight hsk (∑ t, coeff t • X t) =
        ∑ t, coeff t • tensorMatIdRight hsk (X t) := by
      ext i j
      simp only [tensorMatIdRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hid_lin, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  have hptlast_lin : ∀ (s : ℕ) (hsM : s ≤ M) (n : ℕ) (coeff : Fin n → ℂ)
      (X : Fin n → Matrix (TensorBasis d M) (TensorBasis d M) ℂ),
      partialTraceLast hsM (∑ t, coeff t • X t) =
        ∑ t, coeff t • partialTraceLast hsM (X t) := by
    intro s hsM n coeff X
    ext i j
    simp only [partialTraceLast, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro n coeff ψ hψ ρ
    dsimp only [ρ]
    rw [hmp_lin]
    have hstep : ∀ t : Fin n, coeff t • universalMeasPrepOp d M k (pureProdState d M (ψ t)) =
        ∑ s : Fin (k + 1), (lossWeight d M k s.val : ℂ) •
          (coeff t • universalClonerOp d s.val k (Nat.le_of_lt_succ s.isLt)
            (partialTraceLast (le_trans (Nat.le_of_lt_succ s.isLt) hkM) (pureProdState d M (ψ t)))) := by
      intro t
      rw [hpart1 (ψ t) (hψ t), Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => smul_comm _ _ _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hptlast_lin, hclon_lin, Finset.smul_sum]
  · intro ρ
    unfold universalClonerOp
    have h1 : (symDim d k : ℂ) / (symDim d k : ℂ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (ne_of_gt (symDim_pos hd k)))
    have hid : tensorMatIdRight (le_refl k) ρ = ρ := by
      ext i j
      simp only [tensorMatIdRight, Matrix.of_apply]
      have hsub : (fun r : Fin (k - k) => i ⟨k + r.val, by omega⟩) =
          (fun r : Fin (k - k) => j ⟨k + r.val, by omega⟩) := by
        funext r; exact absurd r.isLt (by omega)
      simp only [hsub, ↓reduceIte, mul_one]
    rw [h1, one_smul, hid]
  · intro ψ hψ
    obtain ⟨U, hUr, hUl, hUψ⟩ := exists_unitary_mulVec_basis0 hd ψ hψ
    let e0Idx : Fin d := ⟨0, hd⟩
    let e0 : Fin d → ℂ := Pi.single e0Idx 1
    have hcov := universal_channels_unitary_covariant (M := M) (k := k) U hUl hUr
    have hψ_m : ∀ m, pureProdState d m ψ =
        tensorPowMat d m U * pureProdState d m e0 * (tensorPowMat d m U)ᴴ := fun m => by
      rw [pureProdState_unitary_conj, hUψ]
    have hU_l : (tensorPowMat d k U)ᴴ * tensorPowMat d k U = 1 := by
      rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hUl, tensorPowMat_one]
    rw [hψ_m k, hψ_m M, hcov.1]
    have hcyc : ((tensorPowMat d k U * pureProdState d k e0 * (tensorPowMat d k U)ᴴ) *
        (tensorPowMat d k U * universalMeasPrepOp d M k (pureProdState d M e0) * (tensorPowMat d k U)ᴴ)).trace =
        (pureProdState d k e0 * universalMeasPrepOp d M k (pureProdState d M e0)).trace := by
      calc ((tensorPowMat d k U * pureProdState d k e0 * (tensorPowMat d k U)ᴴ) *
            (tensorPowMat d k U * universalMeasPrepOp d M k (pureProdState d M e0) * (tensorPowMat d k U)ᴴ)).trace
          = (tensorPowMat d k U * (pureProdState d k e0 * ((tensorPowMat d k U)ᴴ * tensorPowMat d k U) *
              universalMeasPrepOp d M k (pureProdState d M e0)) * (tensorPowMat d k U)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((tensorPowMat d k U)ᴴ * (tensorPowMat d k U * (pureProdState d k e0 *
              universalMeasPrepOp d M k (pureProdState d M e0)))).trace := by
            rw [hU_l, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (pureProdState d k e0 * universalMeasPrepOp d M k (pureProdState d M e0)).trace := by
            rw [← Matrix.mul_assoc, hU_l, Matrix.one_mul]
    rw [hcyc, appendix_eq19_operator d M k hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    let const0k : TensorBasis d k := fun _ => e0Idx
    have htr_e0 : (pureProdState d k e0 * Matrix.of fun i j : TensorBasis d k =>
        ((M + colorCount e0Idx i).choose M : ℂ) * symProj d k i j).trace =
        ((M + k).choose k : ℂ) := by
      have hpure0 : ∀ a b : TensorBasis d k,
          pureProdState d k e0 a b = if a = const0k ∧ b = const0k then 1 else 0 := by
        intro a b
        have hprod : ∀ x : TensorBasis d k, (∏ r : Fin k, e0 (x r)) = if x = const0k then 1 else 0 := by
          intro x
          by_cases hx : x = const0k
          · subst hx; simp [const0k, e0]
          · simp only [hx, ↓reduceIte]
            have hex : ∃ r : Fin k, x r ≠ e0Idx := by
              by_contra hall; apply hx; funext r
              by_contra hr; exact hall ⟨r, hr⟩
            obtain ⟨r, hr⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [e0, Pi.single_eq_of_ne hr])
        simp only [pureProdState, Matrix.of_apply, hprod]
        by_cases ha : a = const0k <;> by_cases hb : b = const0k <;> simp [ha, hb]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single const0k]
      · rw [Finset.sum_eq_single const0k]
        · rw [hpure0]; simp only [and_self, ↓reduceIte, one_mul]
          have hcc : colorCount e0Idx const0k = k := by simp [const0k, colorCount_const]
          have hsp : symProj d k const0k const0k = 1 := by
            rw [symProj_apply]; simp only [↓reduceIte]
            have hprod : (∏ c : Fin d, (colorCount c const0k).factorial) = k.factorial := by
              rw [Finset.prod_eq_single e0Idx]
              · rw [hcc]
              · intro c _ hc; simp [const0k, colorCount_const, hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hprod, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
          rw [hcc, hsp, mul_one, show (M + k).choose M = (M + k).choose k by
            rw [← Nat.choose_symm (show M ≤ M + k by omega)]; congr 1; omega]
        · intro x _ hx; rw [hpure0]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hpure0]; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr_e0]
    have hcmk_ne : ((M + k).choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    field_simp [hcmk_ne]

/-! ## Section 3: Theorem 2 — Operator-Level Eq. (13), Analytic Eq. (12) & Observation (pp. 5–6) -/

/-- **Operator-Level Proof of Theorem 2 Eq. (13) (p. 6 of arXiv:1010.1875v1)**:
Given any finite coherent-state ensemble decomposition `ρ = ∑ i, A i` and `ρ̃ = ∑ i, B i * A i * B i`
with `A i ≥ 0`, `B iᴴ = B i`, `Tr ρ = Tr ρ̃ = 1`, and `∑ i, A i * B i = α • ρ` (`0 ≤ α ≤ 1`):
1. Exact operator identity Eq. (13): `ρ - ρ̃ = C + Cᴴ - D` with `C = ∑ i, A i * (1 - B i)`
   and `D = ∑ i, (1 - B i) * A i * (1 - B i)`;
2. `C = (1 - α) • ρ` is PSD, `D` is PSD, and `D.trace.re = 2 * C.trace.re = 2 * (1 - α)`;
3. Exact Qatlib `Matrix.traceNorm` bound: `(ρ - ρ̃).traceNorm ≤ 4 * (1 - α)`. -/
theorem theorem2_operator_traceNorm_eq13 {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (A B : ι → Matrix m m ℂ) (α : ℝ) (hα1 : α ≤ 1)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).IsHermitian)
    (hTrρ : (∑ i, A i).trace = 1) (hTrρtilde : (∑ i, B i * A i * B i).trace = 1)
    (hAB : ∑ i, A i * B i = (α : ℂ) • ∑ i, A i) :
    let ρ := ∑ i, A i
    let ρtilde := ∑ i, B i * A i * B i
    let C := ∑ i, A i * (1 - B i)
    let D := ∑ i, (1 - B i) * A i * (1 - B i)
    ρ - ρtilde = C + Cᴴ - D ∧
    C = ((1 - α : ℝ) : ℂ) • ρ ∧
    C.PosSemidef ∧ D.PosSemidef ∧
    D.trace.re = 2 * (1 - α) ∧
    (ρ - ρtilde).traceNorm ≤ 4 * (1 - α) := by
  intro ρ ρtilde C D
  have hterm : ∀ i : ι, A i - B i * A i * B i =
      A i * (1 - B i) + (1 - B i) * A i - (1 - B i) * A i * (1 - B i) := by
    intro i
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hC_herm : Cᴴ = ∑ i, (1 - B i) * A i := by
    dsimp only [C]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (hB i).eq, (hA i).1.eq]
  have heq13 : ρ - ρtilde = C + Cᴴ - D := by
    dsimp only [ρ, ρtilde, C, D]
    rw [hC_herm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hC_eq : C = ((1 - α : ℝ) : ℂ) • ρ := by
    dsimp only [C, ρ]
    have hsplit : ∀ i : ι, A i * (1 - B i) = A i - A i * B i := fun i => by
      rw [Matrix.mul_sub, Matrix.mul_one]
    simp_rw [hsplit, Finset.sum_sub_distrib, hAB]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hρ_psd : ρ.PosSemidef := by
    dsimp only [ρ]
    exact Finset.sum_induction A Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero (fun i _ => hA i)
  have hC_psd : C.PosSemidef := by
    rw [hC_eq]
    have hreal : ((1 - α : ℝ) : ℂ) • ρ = (1 - α) • ρ := by ext a b; simp [Complex.real_smul]
    rw [hreal]
    exact hρ_psd.smul (by linarith)
  have hD_psd : D.PosSemidef := by
    dsimp only [D]
    refine Finset.sum_induction (fun i => (1 - B i) * A i * (1 - B i)) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
    have h1B : (1 - B i)ᴴ = 1 - B i := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hB i).eq]
    have hrew : (1 - B i) * A i * (1 - B i) = (1 - B i) * A i * (1 - B i)ᴴ := by rw [h1B]
    rw [hrew]
    exact (hA i).mul_mul_conjTranspose_same (1 - B i)
  have hTrC : C.trace = ((1 - α : ℝ) : ℂ) := by
    rw [hC_eq, Matrix.trace_smul, hTrρ, smul_eq_mul, mul_one]
  have hTrD : D.trace.re = 2 * (1 - α) := by
    have htr_eq := congrArg Matrix.trace heq13
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hTrρ, hTrρtilde, sub_self,
      Matrix.trace_conjTranspose, hTrC] at htr_eq
    have hre := congrArg Complex.re htr_eq
    simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_re] at hre
    linarith
  have hnormC : C.traceNorm = 1 - α := by
    have h : (C.traceNorm : ℂ) = C.trace := hC_psd.traceNorm_eq_trace
    rw [hTrC] at h
    exact Complex.ofReal_injective h
  have hnormD : D.traceNorm = 2 * (1 - α) := by
    have h : (D.traceNorm : ℂ) = D.trace := hD_psd.traceNorm_eq_trace
    have hre := congrArg Complex.re h
    simpa only [Complex.ofReal_re, hTrD] using hre
  have hnorm_bound : (ρ - ρtilde).traceNorm ≤ 4 * (1 - α) := by
    have h1 : (C + Cᴴ + -D).traceNorm ≤ (C + Cᴴ).traceNorm + (-D).traceNorm :=
      Matrix.traceNorm_add_le (C + Cᴴ) (-D)
    have h2 : (C + Cᴴ).traceNorm ≤ C.traceNorm + Cᴴ.traceNorm :=
      Matrix.traceNorm_add_le C Cᴴ
    have h3 : (-D).traceNorm = D.traceNorm := Matrix.traceNorm_neg D
    have h4 : Cᴴ.traceNorm = C.traceNorm := Matrix.traceNorm_conjTranspose C
    rw [heq13, sub_eq_add_neg]
    linarith
  exact ⟨heq13, hC_eq, hC_psd, hD_psd, hTrD, hnorm_bound⟩

/-- Exact binomial ratio inequality from the proof of Theorem 2 (p. 6):
`d_+^{(M - k)} / d_+^{(M)} ≥ (1 - k / M)^d` for all `d ≥ 1`, `M ≥ 1`, `k ≤ M`. -/
theorem symDim_ratio_ge_one_sub_pow (d M k : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hkM : k ≤ M) :
    (1 - (k : ℝ) / (M : ℝ)) ^ d ≤ (symDim d (M - k) : ℝ) / (symDim d M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hM_pos]; exact_mod_cast hkM
  have hbase_le1 : 1 - (k : ℝ) / (M : ℝ) ≤ 1 := by
    have : 0 ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos)
    linarith
  -- Express `symDim d (M - k) / symDim d M = ∏_{j < d - 1} (M - k + 1 + j) / (M + 1 + j)`:
  have hratio_prod : ∀ r : ℕ,
      (((r + (M - k)).choose r : ℝ) / ((r + M).choose r : ℝ)) =
        ∏ j ∈ Finset.range r, (((M - k : ℕ) : ℝ) + 1 + (j : ℝ)) / ((M : ℝ) + 1 + (j : ℝ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ← ih]
      have h1 : ((r + 1 + (M - k)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((r + (M - k)).choose r : ℝ) * (((M - k : ℕ) : ℝ) + 1 + (r : ℝ)) := by
        have hnat := Nat.add_one_mul_choose_eq (r + (M - k)) r
        have hnat' : (r + 1 + (M - k)).choose (r + 1) * (r + 1) =
            (r + (M - k)).choose r * ((M - k) + 1 + r) := by
          have := hnat
          rw [show r + (M - k) + 1 = r + 1 + (M - k) by omega] at this
          linarith
        exact_mod_cast hnat'
      have h2 : ((r + 1 + M).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((r + M).choose r : ℝ) * ((M : ℝ) + 1 + (r : ℝ)) := by
        have hnat := Nat.add_one_mul_choose_eq (r + M) r
        have hnat' : (r + 1 + M).choose (r + 1) * (r + 1) =
            (r + M).choose r * (M + 1 + r) := by
          have := hnat
          rw [show r + M + 1 = r + 1 + M by omega] at this
          linarith
        exact_mod_cast hnat'
      have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hc1_ne : ((r + 1 + M).choose (r + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
      have hc0_ne : ((r + M).choose r : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
      have hden_ne : (M : ℝ) + 1 + (r : ℝ) ≠ 0 := by positivity
      field_simp [hc1_ne, hc0_ne, hden_ne]
      apply mul_right_cancel₀ hr1_ne
      calc ((r + 1 + (M - k)).choose (r + 1) : ℝ) * ((r + M).choose r : ℝ) * ((M : ℝ) + 1 + (r : ℝ)) * ((r + 1 : ℕ) : ℝ)
          = (((r + 1 + (M - k)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (((r + M).choose r : ℝ) * ((M : ℝ) + 1 + (r : ℝ))) := by ring
        _ = (((r + (M - k)).choose r : ℝ) * (((M - k : ℕ) : ℝ) + 1 + (r : ℝ))) * (((r + 1 + M).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
            rw [h1, ← h2]
        _ = ((r + 1 + M).choose (r + 1) : ℝ) * ((r + (M - k)).choose r : ℝ) * (((M - k : ℕ) : ℝ) + 1 + (r : ℝ)) * ((r + 1 : ℕ) : ℝ) := by ring
  have hsym_eq : (symDim d (M - k) : ℝ) / (symDim d M : ℝ) =
      (((d - 1) + (M - k)).choose (d - 1) : ℝ) / (((d - 1) + M).choose (d - 1) : ℝ) := by
    rw [symDim_eq_choose_sub d (M - k) hd, symDim_eq_choose_sub d M hd,
      show d + (M - k) - 1 = (d - 1) + (M - k) by omega,
      show d + M - 1 = (d - 1) + M by omega]
  rw [hsym_eq, hratio_prod (d - 1)]
  have hfactor : ∀ j : ℕ,
      1 - (k : ℝ) / (M : ℝ) ≤ (((M - k : ℕ) : ℝ) + 1 + (j : ℝ)) / ((M : ℝ) + 1 + (j : ℝ)) := by
    intro j
    have hden_pos : (0 : ℝ) < (M : ℝ) + 1 + (j : ℝ) := by positivity
    rw [Nat.cast_sub hkM, sub_div' (ne_of_gt hM_pos), div_le_div_iff₀ hM_pos hden_pos]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hprod_ge : ∀ n : ℕ, (1 - (k : ℝ) / (M : ℝ)) ^ n ≤
      ∏ j ∈ Finset.range n, (((M - k : ℕ) : ℝ) + 1 + (j : ℝ)) / ((M : ℝ) + 1 + (j : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hfactor n) hbase_nn (Finset.prod_nonneg fun j _ => by positivity)
  have hpow_le : (1 - (k : ℝ) / (M : ℝ)) ^ d ≤ (1 - (k : ℝ) / (M : ℝ)) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hbase_nn _) hbase_le1
  exact le_trans hpow_le (hprod_ge (d - 1))

/-- Generalized Bernoulli inequality `(1 - x)^α ≥ 1 - α x` for `α ≥ 1` and `0 ≤ x ≤ 1` (used in
Theorem 2, p. 6 of arXiv:1010.1875v1). -/
theorem bernoulli_rpow_ge {α x : ℝ} (hα : 1 ≤ α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - α * x ≤ (1 - x) ^ α := by
  by_cases hlt : x < 1
  · let φ : ℝ → ℝ := fun t => (1 - t) ^ α - (1 - α * t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt φ (α * (1 - (1 - t) ^ (α - 1))) t := by
      intro t ht
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ α) (-1 * α * (1 - t) ^ (α - 1)) t :=
        h1.rpow_const (Or.inl (ne_of_gt h1t_pos))
      have h3 : HasDerivAt (fun s : ℝ => 1 - α * s) (-α) t := by
        simpa using ((hasDerivAt_id t).const_mul α).const_sub (1 : ℝ)
      convert h2.sub h3 using 1
      ring
    have hmono : MonotoneOn φ (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1t_nn : 0 ≤ 1 - t := by linarith [ht'.2]
        have h1t_le1 : 1 - t ≤ 1 := by linarith [ht'.1]
        have hpow_le1 : (1 - t) ^ (α - 1) ≤ 1 := Real.rpow_le_one h1t_nn h1t_le1 (by linarith)
        have : 0 ≤ 1 - (1 - t) ^ (α - 1) := by linarith
        exact mul_nonneg (by linarith) this
    have h0x := hmono ⟨le_refl 0, hx0⟩ ⟨hx0, le_refl x⟩ hx0
    have hφ0 : φ 0 = 0 := by simp [φ]
    dsimp only [φ] at h0x
    linarith [hφ0]
  · have hx_eq : x = 1 := by linarith
    subst hx_eq
    have hα_ne : α ≠ 0 := by linarith
    rw [sub_self, Real.zero_rpow hα_ne]
    linarith

/-- **Theorem 2 Analytic Inequality Chain Eq. (12) (p. 5–6 of arXiv:1010.1875v1)**:
For ALL `d ≥ 1`, `M ≥ 1`, and `k ≤ M`:
`0 ≤ 4 * (1 - √(d_+^{(M - k)} / d_+^{(M)})) ≤ 2 * k * d / M`. -/
theorem theorem2_sqrt_and_linear_bound_eq12 (d M k : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hkM : k ≤ M) :
    0 ≤ 4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ))) ∧
    4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ))) ≤
      2 * (k : ℝ) * (d : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsymM_pos : (0 : ℝ) < (symDim d M : ℝ) := Nat.cast_pos.mpr (symDim_pos hd M)
  have hsym_le : symDim d (M - k) ≤ symDim d M := by
    rw [symDim_eq_choose_sub d (M - k) hd, symDim_eq_choose_sub d M hd]
    exact Nat.choose_le_choose (d - 1) (by omega)
  have hrat_le1 : (symDim d (M - k) : ℝ) / (symDim d M : ℝ) ≤ 1 := by
    rw [div_le_one hsymM_pos]; exact_mod_cast hsym_le
  have hsqrt_le1 : Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ)) ≤ 1 := by
    calc Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrat_le1
      _ = 1 := Real.sqrt_one
  refine ⟨by linarith, ?_⟩
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : symDim 1 (M - k) = 1 := by simp [symDim]
    have h2 : symDim 1 M = 1 := by simp [symDim]
    rw [h1, h2]
    simp only [Nat.cast_one, div_one, Real.sqrt_one, sub_self, mul_zero]
    positivity
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    let x : ℝ := (k : ℝ) / (M : ℝ)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos)
    have hx1 : x ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hkM)
    have h1x_nn : 0 ≤ 1 - x := by linarith
    have hpow := symDim_ratio_ge_one_sub_pow d M k hd hM hkM
    have hsqrt_ge : (1 - x) ^ ((d : ℝ) / 2) ≤ Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ)) := by
      have hsq : ((1 - x) ^ ((d : ℝ) / 2)) ^ 2 = (1 - x) ^ d := by
        rw [← Real.rpow_natCast ((1 - x) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul h1x_nn]
        have hexp : (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [← Real.sqrt_sq (Real.rpow_nonneg h1x_nn _), hsq]
      exact Real.sqrt_le_sqrt hpow
    have hbern := bernoulli_rpow_ge (show (1 : ℝ) ≤ (d : ℝ) / 2 by linarith) hx0 hx1
    have hlin : 4 * (1 - (1 - ((d : ℝ) / 2) * x)) = 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) := by
      dsimp only [x]; ring
    linarith

/-- **Observation (p. 5 of arXiv:1010.1875v1)**:
The Theorem 1 bound `2k(d + k - 1)/(M + d)` is at most the Theorem 2 bound `2kd/M`
if and only if `M(k - 1) ≤ d²` (for `d ≥ 1, M ≥ 1, k ≥ 1`). -/
theorem theorem2_vs_theorem1_observation (d M k : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hk : 1 ≤ k) :
    diamondErrorBound d k M ≤ 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) ↔
      M * (k - 1) ≤ d ^ 2 := by
  unfold diamondErrorBound
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMd_pos : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  rw [div_le_div_iff₀ hMd_pos hM_pos]
  constructor
  · intro h
    have hmul : (2 * (k : ℝ)) * (((d : ℝ) + (k : ℝ) - 1) * (M : ℝ)) ≤
        (2 * (k : ℝ)) * ((d : ℝ) * ((M : ℝ) + (d : ℝ))) := by linarith
    have hcancel := le_of_mul_le_mul_left hmul h2k_pos
    have hreal : ((M : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((d ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow]; nlinarith
    exact_mod_cast hreal
  · intro h
    have hreal : ((M : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow] at hreal
    nlinarith

/-! ## Section 4: Diamond-Norm Superoperators, Theorems 3–4 (Eq. 14) & Cloning Equivalence (Eq. 15) -/

/-- A complex linear superoperator `Φ : Lin(ℂ^α) → Lin(ℂ^β)` between finite matrix spaces. -/
abbrev SuperOp (α β : Type*) := Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ

/-- Ancilla extension `(I_{ℂ^m} ⊗ Φ)` acting blockwise on `Matrix (Fin m × α) (Fin m × α) ℂ`. -/
def tensorIdSuperOp (m : ℕ) {α β : Type*} (Φ : SuperOp α β) :
    SuperOp (Fin m × α) (Fin m × β) where
  toFun X := Matrix.of fun p q =>
    Φ (Matrix.of fun a b => X (p.1, a) (q.1, b)) p.2 q.2
  map_add' X Y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply]
    have h : (Matrix.of fun a b => X (p.1, a) (q.1, b) + Y (p.1, a) (q.1, b)) =
        Matrix.of (fun a b => X (p.1, a) (q.1, b)) + Matrix.of (fun a b => Y (p.1, a) (q.1, b)) := by
      ext a b; rfl
    rw [h, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : (Matrix.of fun a b => c * X (p.1, a) (q.1, b)) =
        c • Matrix.of (fun a b => X (p.1, a) (q.1, b)) := by
      ext a b; rfl
    rw [h, map_smul, Matrix.smul_apply, smul_eq_mul]

lemma tensorIdSuperOp_comp (m : ℕ) {α β γ : Type*} (Φ : SuperOp β γ) (Ψ : SuperOp α β) :
    tensorIdSuperOp m (Φ.comp Ψ) = (tensorIdSuperOp m Φ).comp (tensorIdSuperOp m Ψ) := by
  ext X p q
  simp only [tensorIdSuperOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Matrix.of_apply]
  congr 1

lemma tensorIdSuperOp_add (m : ℕ) {α β : Type*} (Φ Ψ : SuperOp α β) :
    tensorIdSuperOp m (Φ + Ψ) = tensorIdSuperOp m Φ + tensorIdSuperOp m Ψ := by
  ext X p q
  simp [tensorIdSuperOp]

lemma tensorIdSuperOp_sub (m : ℕ) {α β : Type*} (Φ Ψ : SuperOp α β) :
    tensorIdSuperOp m (Φ - Ψ) = tensorIdSuperOp m Φ - tensorIdSuperOp m Ψ := by
  ext X p q
  simp [tensorIdSuperOp]

lemma tensorIdSuperOp_smul (m : ℕ) {α β : Type*} (c : ℂ) (Φ : SuperOp α β) :
    tensorIdSuperOp m (c • Φ) = c • tensorIdSuperOp m Φ := by
  ext X p q
  simp [tensorIdSuperOp]

/-- **Diamond-norm upper bound `‖Φ‖_⋄ ≤ B` (Eq. 9, p. 4)** via Qatlib's `Matrix.traceNorm`:
for EVERY finite ancilla dimension `m : ℕ` and EVERY bipartite matrix `X`,
`‖(I_m ⊗ Φ)(X)‖₁ ≤ B · ‖X‖₁`. -/
def DiamondNormLe {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : SuperOp α β) (B : ℝ) : Prop :=
  ∀ (m : ℕ) (X : Matrix (Fin m × α) (Fin m × α) ℂ),
    (tensorIdSuperOp m Φ X).traceNorm ≤ B * X.traceNorm

/-- Submultiplicativity of the diamond norm: `‖Φ ∘ Ψ‖_⋄ ≤ ‖Φ‖_⋄ ‖Ψ‖_⋄` (used in Theorems 3–4 & Cor. 2). -/
theorem diamondNormLe_comp {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {Φ : SuperOp β γ} {Ψ : SuperOp α β} {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hΦ : DiamondNormLe Φ B₁) (hΨ : DiamondNormLe Ψ B₂) :
    DiamondNormLe (Φ.comp Ψ) (B₁ * B₂) := by
  intro m X
  rw [tensorIdSuperOp_comp, LinearMap.comp_apply]
  calc (tensorIdSuperOp m Φ (tensorIdSuperOp m Ψ X)).traceNorm
      ≤ B₁ * (tensorIdSuperOp m Ψ X).traceNorm := hΦ m _
    _ ≤ B₁ * (B₂ * X.traceNorm) := mul_le_mul_of_nonneg_left (hΨ m X) hB₁
    _ = (B₁ * B₂) * X.traceNorm := by ring

/-- Triangle inequality for the diamond norm: `‖Φ + Ψ‖_⋄ ≤ B₁ + B₂`. -/
theorem diamondNormLe_add {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ Ψ : SuperOp α β} {B₁ B₂ : ℝ} (hΦ : DiamondNormLe Φ B₁) (hΨ : DiamondNormLe Ψ B₂) :
    DiamondNormLe (Φ + Ψ) (B₁ + B₂) := by
  intro m X
  rw [tensorIdSuperOp_add, LinearMap.add_apply]
  calc (tensorIdSuperOp m Φ X + tensorIdSuperOp m Ψ X).traceNorm
      ≤ (tensorIdSuperOp m Φ X).traceNorm + (tensorIdSuperOp m Ψ X).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ B₁ * X.traceNorm + B₂ * X.traceNorm := add_le_add (hΦ m X) (hΨ m X)
    _ = (B₁ + B₂) * X.traceNorm := by ring

/-- Difference triangle inequality for the diamond norm: `‖Φ - Ψ‖_⋄ ≤ B₁ + B₂`. -/
theorem diamondNormLe_sub {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ Ψ : SuperOp α β} {B₁ B₂ : ℝ} (hΦ : DiamondNormLe Φ B₁) (hΨ : DiamondNormLe Ψ B₂) :
    DiamondNormLe (Φ - Ψ) (B₁ + B₂) := by
  intro m X
  rw [tensorIdSuperOp_sub, LinearMap.sub_apply, sub_eq_add_neg]
  calc (tensorIdSuperOp m Φ X + -(tensorIdSuperOp m Ψ X)).traceNorm
      ≤ (tensorIdSuperOp m Φ X).traceNorm + (-(tensorIdSuperOp m Ψ X)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = (tensorIdSuperOp m Φ X).traceNorm + (tensorIdSuperOp m Ψ X).traceNorm := by
        rw [Matrix.traceNorm_neg]
    _ ≤ B₁ * X.traceNorm + B₂ * X.traceNorm := add_le_add (hΦ m X) (hΨ m X)
    _ = (B₁ + B₂) * X.traceNorm := by ring

/-- Scalar homogeneity of the diamond norm: `‖c • Φ‖_⋄ ≤ ‖c‖ · B`. -/
theorem diamondNormLe_smul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ : SuperOp α β} {B : ℝ} (c : ℂ) (hΦ : DiamondNormLe Φ B) :
    DiamondNormLe (c • Φ) (‖c‖ * B) := by
  intro m X
  rw [tensorIdSuperOp_smul, LinearMap.smul_apply, Matrix.traceNorm_smul]
  calc ‖c‖ * (tensorIdSuperOp m Φ X).traceNorm
      ≤ ‖c‖ * (B * X.traceNorm) := mul_le_mul_of_nonneg_left (hΦ m X) (norm_nonneg c)
    _ = (‖c‖ * B) * X.traceNorm := by ring

/-- Monotonicity of `DiamondNormLe` in the upper bound `B₁ ≤ B₂`. -/
theorem diamondNormLe_mono {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ : SuperOp α β} {B₁ B₂ : ℝ} (hΦ : DiamondNormLe Φ B₁) (hle : B₁ ≤ B₂) :
    DiamondNormLe Φ B₂ :=
  fun m X => le_trans (hΦ m X) (mul_le_mul_of_nonneg_right hle (Matrix.traceNorm_nonneg X))

/-- **Operator-Level Convex-Mixture Bound (Theorem 1 Proof Core, p. 4)**:
If `Φ = p • Tr + (1 - p) • Rest` with `0 ≤ p ≤ 1` and `‖Tr‖_⋄ ≤ 1`, `‖Rest‖_⋄ ≤ 1`, then
`‖Φ - Tr‖_⋄ ≤ 2(1 - p)`. -/
theorem diamondNormLe_convex_diff {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {TrCh Rest : SuperOp α β} {p : ℝ} (hp1 : p ≤ 1)
    (hTr : DiamondNormLe TrCh 1) (hRest : DiamondNormLe Rest 1) :
    DiamondNormLe (((p : ℂ) • TrCh + ((1 - p : ℝ) : ℂ) • Rest) - TrCh) (2 * (1 - p)) := by
  have hrewrite : ((p : ℂ) • TrCh + ((1 - p : ℝ) : ℂ) • Rest) - TrCh =
      ((1 - p : ℝ) : ℂ) • (Rest - TrCh) := by
    ext X i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hrewrite]
  have hdiff : DiamondNormLe (Rest - TrCh) (1 + 1) := diamondNormLe_sub hRest hTr
  have hsm := diamondNormLe_smul ((1 - p : ℝ) : ℂ) hdiff
  have hnorm : ‖((1 - p : ℝ) : ℂ)‖ = 1 - p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hnorm] at hsm
  have heq : (1 - p) * (1 + 1) = 2 * (1 - p) := by ring
  rwa [heq] at hsm

/-- Specialization of `DiamondNormLe` to a single density matrix `ρ` (`m = 1`):
`‖Φ(ρ) - Ψ(ρ)‖₁ ≤ B` (Corollary 1 & Sec. 2.2 proof step). -/
theorem traceNorm_sub_le_of_diamondNormLe {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Φ Ψ : SuperOp α β} {B : ℝ}
    (h : DiamondNormLe (Φ - Ψ) B) {ρ : Matrix α α ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    (Φ ρ - Ψ ρ).traceNorm ≤ B := by
  let eA : Fin 1 × α ≃ α := Equiv.uniqueProd α (Fin 1)
  let eB : Fin 1 × β ≃ β := Equiv.uniqueProd β (Fin 1)
  let X : Matrix (Fin 1 × α) (Fin 1 × α) ℂ := Matrix.reindex eA.symm eA.symm ρ
  have hX_norm : X.traceNorm = 1 := by
    have hX_psd : X.PosSemidef := by
      have : X = Matrix.submatrix ρ eA eA := rfl
      rw [this]
      exact hρ_psd.submatrix eA
    have hX_tr : X.trace = 1 := by
      rw [← hρ_tr]
      simp only [Matrix.trace, Matrix.diag_apply, X, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv eA _ _ (fun _ => rfl)
    have hEq : (X.traceNorm : ℂ) = X.trace := hX_psd.traceNorm_eq_trace
    rw [hX_tr] at hEq
    exact Complex.ofReal_injective hEq
  have hY_eq : tensorIdSuperOp 1 (Φ - Ψ) X = Matrix.reindex eB.symm eB.symm (Φ ρ - Ψ ρ) := by
    ext p q
    simp only [tensorIdSuperOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, X, eA, eB]
    have hblock : (Matrix.of fun a b => ρ ((Equiv.uniqueProd α (Fin 1)).symm.symm (p.1, a))
        ((Equiv.uniqueProd α (Fin 1)).symm.symm (q.1, b))) = ρ := by
      ext a b; rfl
    rw [hblock]
    rfl
  have hY_norm : (tensorIdSuperOp 1 (Φ - Ψ) X).traceNorm = (Φ ρ - Ψ ρ).traceNorm := by
    rw [hY_eq]
    let U : Matrix (Fin 1 × β) β ℂ := Matrix.of fun p b => if eB p = b then 1 else 0
    have hp (a b : β) : (Uᴴ * U) a b = if a = b then 1 else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
      rw [Finset.sum_eq_single (eB.symm a)]
      · simp
      · intro p _ hp'
        have : eB p ≠ a := fun hc => hp' (eB.injective (by simpa using hc))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrew : Matrix.reindex eB.symm eB.symm (Φ ρ - Ψ ρ) = U * (Φ ρ - Ψ ρ) * Uᴴ := by
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, U, Matrix.of_apply]
      rw [Finset.sum_eq_single (eB q)]
      · rw [Finset.sum_eq_single (eB p)]
        · simp [eB]
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew]
    rw [Matrix.traceNorm_isometry_right (u := U) (by
      ext a b; by_cases hab : a = b <;> simpa [Matrix.one_apply, hab] using hp a b)]
    rw [Matrix.traceNorm_isometry_left (u := U) (by
      ext a b; by_cases hab : a = b <;> simpa [Matrix.one_apply, hab] using hp a b)]
  have hbound := h 1 X
  rw [hY_norm, hX_norm, mul_one] at hbound
  exact hbound

/-- **Theorem 3 (Eq. 14, p. 6–7 of arXiv:1010.1875v1 — Finite de Finetti for Symmetric Broadcast Channels)**:
For any symmetric broadcast channel `E : Lin(H_in) → Lin((H^{⊗M})_+)` (`DiamondNormLe E 1`) and any
`U^{MeasPrep}_{M,k}` satisfying Theorem 2's diamond-norm bound `4(1 - √(d_+^{(M-k)} / d_+^{(M)}))`,
the measure-and-prepare approximation `Ẽ^{(k)} = U^{MeasPrep}_{M,k} ∘ E` satisfies Eq. (14):
`‖Ẽ^{(k)} - E^{(k)}‖_⋄ ≤ 4(1 - √(d_+^{(M-k)} / d_+^{(M)})) ≤ 2 k d / M`. -/
theorem theorem3_symmetric_broadcast_deFinetti
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {d M k : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hkM : k ≤ M)
    (E : SuperOp α β) (U_MP Tr_Mk : SuperOp β γ)
    (hE : DiamondNormLe E 1)
    (hThm2 : DiamondNormLe (U_MP - Tr_Mk)
      (4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ))))) :
    DiamondNormLe (U_MP.comp E - Tr_Mk.comp E)
      (4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ)))) ∧
    DiamondNormLe (U_MP.comp E - Tr_Mk.comp E) (2 * (k : ℝ) * (d : ℝ) / (M : ℝ)) := by
  have hlin : U_MP.comp E - Tr_Mk.comp E = (U_MP - Tr_Mk).comp E := by
    ext X i j; simp
  have h12 := theorem2_sqrt_and_linear_bound_eq12 d M k hd hM hkM
  have h1 : DiamondNormLe (U_MP.comp E - Tr_Mk.comp E)
      (4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ)))) := by
    rw [hlin]
    have hcomp := diamondNormLe_comp h12.1 hThm2 hE
    rwa [mul_one] at hcomp
  exact ⟨h1, diamondNormLe_mono h1 h12.2⟩

/-- **Theorem 4 (p. 7 of arXiv:1010.1875v1 — Finite de Finetti for Permutationally Invariant Broadcast Channels)**:
Given a covariant Stinespring purification `F : Lin(H_in) → Lin((K^{⊗M})_+)` (`dim K = d²`) and
environment partial trace `Tr_envk` (`DiamondNormLe Tr_envk 1`) with `E^{(k)} = Tr_envk ∘ F^{(k)}`
and `Ẽ^{(k)} = Tr_envk ∘ F̃^{(k)}`, Eq. (14) holds with the substitution `d → d²`:
`‖Ẽ^{(k)} - E^{(k)}‖_⋄ ≤ 4(1 - √(d²_+^{(M-k)} / d²_+^{(M)})) ≤ 2 k d² / M`. -/
theorem theorem4_pi_broadcast_deFinetti
    {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {d M k : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hkM : k ≤ M)
    (F : SuperOp α β) (U_MP_d2 Tr_Mk_d2 : SuperOp β γ) (Tr_envk : SuperOp γ δ)
    (hF : DiamondNormLe F 1) (hTrEnv : DiamondNormLe Tr_envk 1)
    (hThm2_d2 : DiamondNormLe (U_MP_d2 - Tr_Mk_d2)
      (4 * (1 - Real.sqrt ((symDim (d ^ 2) (M - k) : ℝ) / (symDim (d ^ 2) M : ℝ))))) :
    let Fk := Tr_Mk_d2.comp F
    let Ftildek := U_MP_d2.comp F
    let Ek := Tr_envk.comp Fk
    let Etildek := Tr_envk.comp Ftildek
    DiamondNormLe (Etildek - Ek)
      (4 * (1 - Real.sqrt ((symDim (d ^ 2) (M - k) : ℝ) / (symDim (d ^ 2) M : ℝ)))) ∧
    DiamondNormLe (Etildek - Ek) (2 * (k : ℝ) * ((d : ℝ) ^ 2) / (M : ℝ)) := by
  intro Fk Ftildek Ek Etildek
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have h3 := theorem3_symmetric_broadcast_deFinetti hd2 hM hkM F U_MP_d2 Tr_Mk_d2 hF hThm2_d2
  have hsub : Etildek - Ek = Tr_envk.comp (Ftildek - Fk) := by
    ext X i j; simp [Etildek, Ek, map_sub]
  have h1 : DiamondNormLe (Etildek - Ek)
      (4 * (1 - Real.sqrt ((symDim (d ^ 2) (M - k) : ℝ) / (symDim (d ^ 2) M : ℝ)))) := by
    rw [hsub]
    have hcomp := diamondNormLe_comp (by norm_num : (0 : ℝ) ≤ 1) hTrEnv h3.1
    rwa [one_mul] at hcomp
  have h2 : DiamondNormLe (Etildek - Ek) (2 * (k : ℝ) * ((d : ℝ) ^ 2) / (M : ℝ)) := by
    rw [hsub]
    have hcomp := diamondNormLe_comp (by norm_num : (0 : ℝ) ≤ 1) hTrEnv h3.2
    rw [one_mul, Nat.cast_pow] at hcomp
    exact hcomp
  exact ⟨h1, h2⟩

/-- **Sec. 2.2 (Eq. 15 & Strong Equivalence Between Asymptotic Cloning and State Estimation, pp. 7–8)**:
Given an ensemble `{|ψ_x⟩, p_x}` (`x ∈ X`, `∑ p_x = 1`, `p_x ≥ 0`), single-copy cloning channels
`Clon_M^{(1)}` and measure-and-prepare approximants `Cloñ_M^{(1)}` satisfying Eq. (15) with `k = 1`
(`‖Clon_M^{(1)} - Cloñ_M^{(1)}‖_⋄ ≤ 2 d² / M`), and optimal estimation fidelity `F_est` satisfying
`F_{Cloñ_M} ≤ F_est ≤ F_{Clon_M}`:
1. For every pure input state `|ψ_x⟩`, the single-copy fidelity gap satisfies
   `|F_clon(M, x) - F_{cloñ}(M, x)| ≤ 2 d² / M`;
2. The ensemble average fidelity gap satisfies `0 ≤ F_clon(M) - F_est ≤ 2 d² / M`;
3. Exact asymptotic limit: `lim_{M → ∞} F_clon(M) = F_est`. -/
theorem asymptotic_cloning_equals_estimation
    {α X : Type*} [Fintype α] [DecidableEq α] [Fintype X]
    (d : ℕ) (px : X → ℝ) (hpx_nn : ∀ x, 0 ≤ px x) (hpx_sum : ∑ x, px x = 1)
    (ρ_in : X → Matrix α α ℂ) (hρ_psd : ∀ x, (ρ_in x).PosSemidef) (hρ_tr : ∀ x, (ρ_in x).trace = 1)
    (P_out : X → Matrix (Fin d) (Fin d) ℂ)
    (hP_herm : ∀ x, (P_out x).IsHermitian) (hP_proj : ∀ x, P_out x * P_out x = P_out x)
    (Clon1 ClonTilde1 : ℕ → SuperOp α (Fin d))
    (hEq15 : ∀ M : ℕ, 1 ≤ M → DiamondNormLe (Clon1 M - ClonTilde1 M) (2 * ((d : ℝ) ^ 2) / (M : ℝ)))
    (F_est : ℝ)
    (hEst_ge : ∀ M : ℕ, 1 ≤ M →
      (∑ x, px x * (P_out x * ClonTilde1 M (ρ_in x)).trace.re) ≤ F_est)
    (hClon_ge : ∀ M : ℕ, 1 ≤ M →
      F_est ≤ ∑ x, px x * (P_out x * Clon1 M (ρ_in x)).trace.re) :
    let F_clon : ℕ → ℝ := fun M => ∑ x, px x * (P_out x * Clon1 M (ρ_in x)).trace.re
    (∀ (M : ℕ) (_hM : 1 ≤ M) (x : X),
      |(P_out x * Clon1 M (ρ_in x)).trace.re - (P_out x * ClonTilde1 M (ρ_in x)).trace.re| ≤
        2 * ((d : ℝ) ^ 2) / (M : ℝ)) ∧
    (∀ (M : ℕ) (_hM : 1 ≤ M), 0 ≤ F_clon M - F_est ∧ F_clon M - F_est ≤ 2 * ((d : ℝ) ^ 2) / (M : ℝ)) ∧
    Filter.Tendsto F_clon Filter.atTop (nhds F_est) := by
  intro F_clon
  -- For any Hermitian projector `P` (`Pᴴ = P`, `P² = P`), `‖P‖_op ≤ 1` hence `|Tr(P Δ).re| ≤ ‖Δ‖_tr`:
  have hproj_bound : ∀ (P Δ : Matrix (Fin d) (Fin d) ℂ),
      P.IsHermitian → P * P = P → |(P * Δ).trace.re| ≤ Δ.traceNorm := by
    intro P Δ hPh hPp
    have hPstar : IsStarProjection P := ⟨hPp, hPh.eq⟩
    have hP_norm : ‖P‖ ≤ 1 := hPstar.norm_le
    have hAbs : ‖(P * Δ).trace‖ ≤ Δ.traceNorm := calc
      ‖(P * Δ).trace‖ ≤ (P * Δ).traceNorm := Matrix.abs_trace_le_traceNorm _
      _ ≤ ‖P‖ * Δ.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
      _ ≤ 1 * Δ.traceNorm := mul_le_mul_of_nonneg_right hP_norm (Matrix.traceNorm_nonneg _)
      _ = Δ.traceNorm := one_mul _
    exact (Complex.abs_re_le_norm _).trans hAbs
  have hsingle : ∀ (M : ℕ) (_hM : 1 ≤ M) (x : X),
      |(P_out x * Clon1 M (ρ_in x)).trace.re - (P_out x * ClonTilde1 M (ρ_in x)).trace.re| ≤
        2 * ((d : ℝ) ^ 2) / (M : ℝ) := by
    intro M hM x
    have hdiff_tr : (P_out x * Clon1 M (ρ_in x)).trace.re - (P_out x * ClonTilde1 M (ρ_in x)).trace.re =
        (P_out x * (Clon1 M (ρ_in x) - ClonTilde1 M (ρ_in x))).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hdiff_tr]
    exact (hproj_bound (P_out x) _ (hP_herm x) (hP_proj x)).trans
      (traceNorm_sub_le_of_diamondNormLe (hEq15 M hM) (hρ_psd x) (hρ_tr x))
  have havg : ∀ (M : ℕ) (_hM : 1 ≤ M),
      0 ≤ F_clon M - F_est ∧ F_clon M - F_est ≤ 2 * ((d : ℝ) ^ 2) / (M : ℝ) := by
    intro M hM
    refine ⟨by linarith [hClon_ge M hM], ?_⟩
    calc F_clon M - F_est
        ≤ F_clon M - ∑ x, px x * (P_out x * ClonTilde1 M (ρ_in x)).trace.re := by
          linarith [hEst_ge M hM]
      _ = ∑ x, px x * ((P_out x * Clon1 M (ρ_in x)).trace.re -
            (P_out x * ClonTilde1 M (ρ_in x)).trace.re) := by
          dsimp only [F_clon]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, px x * |(P_out x * Clon1 M (ρ_in x)).trace.re -
            (P_out x * ClonTilde1 M (ρ_in x)).trace.re| :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hpx_nn x)
      _ ≤ ∑ x, px x * (2 * ((d : ℝ) ^ 2) / (M : ℝ)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsingle M hM x) (hpx_nn x)
      _ = (∑ x, px x) * (2 * ((d : ℝ) ^ 2) / (M : ℝ)) := by rw [← Finset.sum_mul]
      _ = 2 * ((d : ℝ) ^ 2) / (M : ℝ) := by rw [hpx_sum, one_mul]
  refine ⟨hsingle, havg, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 1 (2 * ((d : ℝ) ^ 2) / ε))
  refine ⟨max 1 N0, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 N0) hM
  have hMN0 : N0 ≤ M := le_trans (le_max_right 1 N0) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : 2 * ((d : ℝ) ^ 2) / ε < (M : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) (by exact_mod_cast hMN0)
  have hlt : 2 * ((d : ℝ) ^ 2) / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hε).mp hgt
    linarith
  have hgap := havg M hM1
  rw [Real.dist_eq, abs_of_nonneg hgap.1]
  exact lt_of_le_of_lt hgap.2 hlt

/-! ## Section 5: Quantum Capacity Bounds (Eq. 16, Corollary 2 Eqs. 17–18, Erratum `e001`) & Copy Complexity -/

/-- Binary entropy in base 2: `H₂(x) = -x log₂ x - (1 - x) log₂(1 - x)` (Eq. 16, p. 8). -/
noncomputable def binaryEntropy2 (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- **Eq. (16) (p. 8 of arXiv:1010.1875v1)**:
The binary entropy `H₂(x)` is nonnegative on `[0, 1]`, vanishes at `0`, and is continuous at `0`,
so the Leung–Smith continuity upper bound `(16 k d / M) log₂(d_+^{(k)}) + 4 H₂(2 k d / M)` vanishes
as `M → ∞`. -/
theorem capacity_continuity_bound_eq16_tendsto_zero (d k : ℕ) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ binaryEntropy2 x) ∧
    binaryEntropy2 0 = 0 ∧
    Filter.Tendsto
      (fun M : ℕ => (16 * (k : ℝ) * (d : ℝ) / (M : ℝ)) * Real.logb 2 (symDim d k : ℝ) +
        4 * binaryEntropy2 (2 * (k : ℝ) * (d : ℝ) / (M : ℝ)))
      Filter.atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_nn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ binaryEntropy2 x := by
    intro x hx0 hx1
    unfold binaryEntropy2
    have h1 : 0 ≤ -x * Real.logb 2 x := by
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · simp
      · have hle : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hpos) hx1
        have hlb : Real.logb 2 x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hlog2_pos)
        nlinarith
    have h2 : 0 ≤ -(1 - x) * Real.logb 2 (1 - x) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - x by linarith) with h0 | hpos
      · rw [← h0]; simp
      · have hle : Real.log (1 - x) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (by linarith)
        have hlb : Real.logb 2 (1 - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hlog2_pos)
        nlinarith
    linarith
  have hH0 : binaryEntropy2 0 = 0 := by
    simp [binaryEntropy2, Real.logb_zero, Real.logb_one]
  refine ⟨hH_nn, hH0, ?_⟩
  have hmul_log_cont : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have hH_cont : Continuous binaryEntropy2 := by
    unfold binaryEntropy2
    have hrew : (fun x : ℝ => -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)) =
        fun x : ℝ => -((x * Real.log x) / Real.log 2) - (((1 - x) * Real.log (1 - x)) / Real.log 2) := by
      funext x; simp only [Real.logb]; ring
    rw [hrew]
    exact (hmul_log_cont.div_const _).neg.sub
      (((hmul_log_cont.comp (continuous_const.sub continuous_id)).div_const _))
  have htend_inv : Filter.Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht1 : Filter.Tendsto
      (fun M : ℕ => (16 * (k : ℝ) * (d : ℝ) / (M : ℝ)) * Real.logb 2 (symDim d k : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (htend_inv.const_mul (16 * (k : ℝ) * (d : ℝ) * Real.logb 2 (symDim d k : ℝ)))
    simp only [mul_zero] at h
    convert h using 1
    funext M; ring
  have ht2 : Filter.Tendsto (fun M : ℕ => 2 * (k : ℝ) * (d : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
    have h := htend_inv.const_mul (2 * (k : ℝ) * (d : ℝ))
    simp only [mul_zero] at h
    convert h using 1
    funext M; ring
  have ht3 : Filter.Tendsto (fun M : ℕ => 4 * binaryEntropy2 (2 * (k : ℝ) * (d : ℝ) / (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (hH_cont.continuousAt.tendsto.comp ht2).const_mul 4
    simpa [hH0] using h
  simpa using ht1.add ht3

/-- **Corollary 2 (Eq. 17 & Corrected Linear Upper Bounds, pp. 8–9 of arXiv:1010.1875v1)**:
Given a symmetric broadcast channel `E : Lin(H_in) → Lin((H^{⊗M})_+)` (`dim H_in = d_in`),
its `k`-receiver restriction `E^{(k)} = Tr_{M-k} ∘ E` and measure-and-prepare approximant
`Ẽ^{(k)} = U^{MeasPrep}_{M,k} ∘ E`, transposition maps `Θ_in, Θ_+^{(M)}, Θ_+^{(k)}` with
`‖Θ_in‖_⋄ ≤ d_in`, `‖Θ_+^{(k)}‖_⋄ ≤ d_+^{(k)}`, `‖Ẽ^{(k)} ∘ Θ_in‖_⋄ ≤ 1`,
`‖Θ_+^{(M)} ∘ E ∘ Θ_in‖_⋄ ≤ 1`, `Θ_+^{(M)} ∘ Θ_+^{(M)} = id`, `Θ_+^{(k)} ∘ Θ_+^{(k)} = id`,
and transposition covariance `Θ_+^{(k)} ∘ (U^{MeasPrep}_{M,k} - Tr_{M-k}) ∘ Θ_+^{(M)} = U^{MeasPrep}_{M,k} - Tr_{M-k}`:
1. Both Holevo–Werner diamond-norm bounds hold:
   `DiamondNormLe (E^{(k)} ∘ Θ_in) (1 + 2 k d d_in / M)` and
   `DiamondNormLe (E^{(k)} ∘ Θ_in) (1 + 2 k d d_+^{(k)} / M)`;
2. Hence any quantum capacity `Q` satisfying the Holevo–Werner transposition bound
   `∀ B > 0, DiamondNormLe (E^{(k)} ∘ Θ_in) B → Q ≤ Real.logb 2 B` satisfies exact Eq. (17):
   `Q ≤ min (log₂(1 + 2 k d d_+^{(k)} / M)) (log₂(1 + 2 k d d_in / M))`;
3. Exact base-2 linear upper bound:
   `min (log₂(1 + 2 k d d_+^{(k)} / M)) (log₂(1 + 2 k d d_in / M)) ≤ min (2 k d d_+^{(k)} / (M ln 2)) (2 k d d_in / (M ln 2))`,
   while in natural-logarithm units (nats) Eq. (18) holds verbatim:
   `min (ln(1 + 2 k d d_+^{(k)} / M)) (ln(1 + 2 k d d_in / M)) ≤ min (2 k d d_+^{(k)} / M) (2 k d d_in / M)`. -/
theorem corollary2_quantum_capacity_eq17
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {d M k d_in : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hkM : k ≤ M)
    (E : SuperOp α β) (U_MP Tr_Mk : SuperOp β γ)
    (Θ_in : SuperOp α α) (Θ_M : SuperOp β β) (Θ_k : SuperOp γ γ)
    (hE : DiamondNormLe E 1)
    (hThm2 : DiamondNormLe (U_MP - Tr_Mk)
      (4 * (1 - Real.sqrt ((symDim d (M - k) : ℝ) / (symDim d M : ℝ)))))
    (hEtildeΘ : DiamondNormLe ((U_MP.comp E).comp Θ_in) 1)
    (hΘin : DiamondNormLe Θ_in (d_in : ℝ))
    (hΘk : DiamondNormLe Θ_k (symDim d k : ℝ))
    (hΘM_E_Θin : DiamondNormLe ((Θ_M.comp E).comp Θ_in) 1)
    (_hΘM_inv : Θ_M.comp Θ_M = LinearMap.id)
    (_hΘk_inv : Θ_k.comp Θ_k = LinearMap.id)
    (hΘ_cov : (Θ_k.comp (U_MP - Tr_Mk)).comp Θ_M = U_MP - Tr_Mk)
    (Q : ℝ) (hHW : ∀ B : ℝ, 0 < B → DiamondNormLe ((Tr_Mk.comp E).comp Θ_in) B → Q ≤ Real.logb 2 B) :
    let x_sym : ℝ := 2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / (M : ℝ)
    let x_in : ℝ := 2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / (M : ℝ)
    DiamondNormLe ((Tr_Mk.comp E).comp Θ_in) (1 + x_in) ∧
    DiamondNormLe ((Tr_Mk.comp E).comp Θ_in) (1 + x_sym) ∧
    Q ≤ min (Real.logb 2 (1 + x_sym)) (Real.logb 2 (1 + x_in)) ∧
    min (Real.logb 2 (1 + x_sym)) (Real.logb 2 (1 + x_in)) ≤
      min (x_sym / Real.log 2) (x_in / Real.log 2) ∧
    min (Real.log (1 + x_sym)) (Real.log (1 + x_in)) ≤ min x_sym x_in := by
  intro x_sym x_in
  have h12 := theorem2_sqrt_and_linear_bound_eq12 d M k hd hM hkM
  have hMP_lin : DiamondNormLe (U_MP - Tr_Mk) (2 * (k : ℝ) * (d : ℝ) / (M : ℝ)) :=
    diamondNormLe_mono hThm2 h12.2
  have h3 := theorem3_symmetric_broadcast_deFinetti hd hM hkM E U_MP Tr_Mk hE hThm2
  have hdecomp : (Tr_Mk.comp E).comp Θ_in =
      (U_MP.comp E).comp Θ_in - ((U_MP.comp E - Tr_Mk.comp E).comp Θ_in) := by
    ext X i j; simp
  have hroute1 : DiamondNormLe ((Tr_Mk.comp E).comp Θ_in) (1 + x_in) := by
    rw [hdecomp]
    have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) := by positivity
    have hcomp := diamondNormLe_comp hnn h3.2 hΘin
    have hsub := diamondNormLe_sub hEtildeΘ hcomp
    have heq : 1 + 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) * (d_in : ℝ) = 1 + x_in := by
      dsimp only [x_in]; ring
    rwa [heq] at hsub
  have hroute2 : DiamondNormLe ((Tr_Mk.comp E).comp Θ_in) (1 + x_sym) := by
    have hdecomp2 : (Tr_Mk.comp E).comp Θ_in =
        (U_MP.comp E).comp Θ_in -
          (Θ_k.comp ((U_MP - Tr_Mk).comp ((Θ_M.comp E).comp Θ_in))) := by
      have hfactor : Θ_k.comp ((U_MP - Tr_Mk).comp ((Θ_M.comp E).comp Θ_in)) =
          (U_MP.comp E - Tr_Mk.comp E).comp Θ_in := by
        -- Use `Θ_k ∘ (U_MP - Tr_Mk) ∘ Θ_M = U_MP - Tr_Mk`? Wait: rewrite `(U_MP - Tr_Mk)` via `hΘ_cov`:
        calc Θ_k.comp ((U_MP - Tr_Mk).comp ((Θ_M.comp E).comp Θ_in))
            = ((Θ_k.comp (U_MP - Tr_Mk)).comp Θ_M).comp (E.comp Θ_in) := by
              ext X i j; simp
          _ = (U_MP - Tr_Mk).comp (E.comp Θ_in) := by rw [hΘ_cov]
          _ = (U_MP.comp E - Tr_Mk.comp E).comp Θ_in := by ext X i j; simp
      rw [hfactor]; exact hdecomp
    rw [hdecomp2]
    have hnn1 : (0 : ℝ) ≤ 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) := by positivity
    have hnn2 : (0 : ℝ) ≤ (symDim d k : ℝ) := Nat.cast_nonneg _
    have hc1 := diamondNormLe_comp hnn1 hMP_lin hΘM_E_Θin
    rw [mul_one] at hc1
    have hc2 := diamondNormLe_comp hnn2 hΘk hc1
    have hsub := diamondNormLe_sub hEtildeΘ hc2
    have heq : 1 + (symDim d k : ℝ) * (2 * (k : ℝ) * (d : ℝ) / (M : ℝ)) = 1 + x_sym := by
      dsimp only [x_sym]; ring
    rwa [heq] at hsub
  have hx_sym_nn : 0 ≤ x_sym := by dsimp only [x_sym]; positivity
  have hx_in_nn : 0 ≤ x_in := by dsimp only [x_in]; positivity
  have hQ : Q ≤ min (Real.logb 2 (1 + x_sym)) (Real.logb 2 (1 + x_in)) :=
    le_min (hHW _ (by linarith) hroute2) (hHW _ (by linarith) hroute1)
  have hlog_le : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ x := fun x hx => by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_le : ∀ x : ℝ, 0 ≤ x → Real.logb 2 (1 + x) ≤ x / Real.log 2 := fun x hx =>
    div_le_div_of_nonneg_right (hlog_le x hx) (le_of_lt hlog2_pos)
  exact ⟨hroute1, hroute2, hQ,
    min_le_min (hlogb_le x_sym hx_sym_nn) (hlogb_le x_in hx_in_nn),
    min_le_min (hlog_le x_sym hx_sym_nn) (hlog_le x_in hx_in_nn)⟩

/-- **Confirmed Erratum `e001` (Corollary 2 Eq. 18, pp. 8–9 of arXiv:1010.1875v1)**:
On p. 8 the paper explicitly defines `log` as the **base-2 logarithm** (`log₂`), yet on p. 9 claims
that Eq. (18) follows from Eq. (17) via `log(1 + x) ≤ x`.
1. For EVERY `x ∈ (0, 1)` (precisely the large-`M` regime `2 k d d_in / M < 1` where Corollary 2 is
   nontrivial!), `log₂(1 + x) > x` strictly, so the base-2 inequality `log₂(1 + x) ≤ x` is FALSE;
2. Explicit witness in Corollary 2: `d = 2, k = 1, d_in = 2, M = 16` gives
   `x = 2 k d d_in / M = 2 k d d_+^{(k)} / M = 1/2`, where `log₂(1 + 1/2) = log₂(3/2) > 1/2`;
3. The corrected base-2 linear bound is `log₂(1 + x) ≤ x / ln 2` (for all `x ≥ 0`), while Eq. (18)
   holds verbatim when capacities are measured in nats (`ln(1 + x) ≤ x`). -/
theorem corollary2_eq18_base2_erratum_e001 :
    (∀ x : ℝ, 0 < x → x < 1 → x < Real.logb 2 (1 + x)) ∧
    (let x : ℝ := 2 * (1 : ℝ) * (2 : ℝ) * (2 : ℝ) / (16 : ℝ)
     x = 1 / 2 ∧ x < Real.logb 2 (1 + x)) ∧
    (∀ x : ℝ, 0 ≤ x → Real.logb 2 (1 + x) ≤ x / Real.log 2) ∧
    (∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstrict : ∀ x : ℝ, 0 < x → x < 1 → x < Real.logb 2 (1 + x) := by
    intro x hx0 hx1
    unfold Real.logb
    rw [lt_div_iff₀ hlog2_pos]
    have hconc := strictConcaveOn_log_Ioi.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num : (1 : ℝ) ≠ 2)
      (show 0 < 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    have hcomb : (1 - x) * 1 + x * 2 = 1 + x := by ring
    rwa [hcomb] at hconc
  refine ⟨hstrict, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    have hx : 2 * (1 : ℝ) * (2 : ℝ) * (2 : ℝ) / (16 : ℝ) = 1 / 2 := by norm_num
    rw [hx]
    exact hstrict (1 / 2) (by norm_num) (by norm_num)
  · intro x hx
    exact div_le_div_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)])
      (le_of_lt hlog2_pos)
  · intro x hx
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

/-- **Resource / Copy-Complexity Inversion (Theorems 1–4, Eq. 15, Corollary 2)**:
For any target accuracy `ε > 0` (or capacity tolerance `δ > 0`) and `d ≥ 1`, `k ≥ 1`:
1. Theorem 2 / Theorem 3 (symmetric subspace): `M ≥ 2 k d / ε` suffices for `2 k d / M ≤ ε`;
2. Theorem 1 / Corollary 1: `M ≥ 2 k (d + k - 1) / ε` suffices for `diamondErrorBound d k M ≤ ε`;
3. Theorem 4 / Eq. (15) (permutationally invariant / cloning): `M ≥ 2 k d² / ε` suffices for
   `2 k d² / M ≤ ε`;
4. Corollary 2 (base-2 quantum capacity): `M ≥ 2 k d * min (symDim d k) d_in / (Real.log 2 * δ)`
   suffices for `min (log₂(1 + 2 k d d_+^{(k)} / M)) (log₂(1 + 2 k d d_in / M)) ≤ δ`. -/
theorem copy_complexity_inversion (d k d_in M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (2 * (k : ℝ) * (d : ℝ) / ε ≤ (M : ℝ) → 2 * (k : ℝ) * (d : ℝ) / (M : ℝ) ≤ ε) ∧
    (2 * (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ε ≤ (M : ℝ) → diamondErrorBound d k M ≤ ε) ∧
    (2 * (k : ℝ) * ((d : ℝ) ^ 2) / ε ≤ (M : ℝ) → 2 * (k : ℝ) * ((d : ℝ) ^ 2) / (M : ℝ) ≤ ε) ∧
    (2 * (k : ℝ) * (d : ℝ) * (min (symDim d k : ℝ) (d_in : ℝ)) / (Real.log 2 * δ) ≤ (M : ℝ) →
      min (Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / (M : ℝ)))
          (Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / (M : ℝ))) ≤ δ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ hε).mp h
    linarith
  · intro h
    unfold diamondErrorBound
    have hMd_pos : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by positivity
    rw [div_le_iff₀ hMd_pos]
    have h1 := (div_le_iff₀ hε).mp h
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  · intro h
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ hε).mp h
    linarith
  · intro h
    have hld_pos : 0 < Real.log 2 * δ := mul_pos hlog2_pos hδ
    have h1 := (div_le_iff₀ hld_pos).mp h
    have hlogb_le : ∀ x : ℝ, 0 ≤ x → Real.logb 2 (1 + x) ≤ x / Real.log 2 := fun x hx =>
      div_le_div_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)])
        (le_of_lt hlog2_pos)
    have hmin_le : min (Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / (M : ℝ)))
        (Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / (M : ℝ))) ≤
        2 * (k : ℝ) * (d : ℝ) * min (symDim d k : ℝ) (d_in : ℝ) / ((M : ℝ) * Real.log 2) := by
      have hkd_nn : (0 : ℝ) ≤ 2 * (k : ℝ) * (d : ℝ) := by positivity
      rcases le_total (symDim d k : ℝ) (d_in : ℝ) with hle | hle
      · rw [min_eq_left hle]
        calc min _ _ ≤ Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / (M : ℝ)) := min_le_left _ _
          _ ≤ (2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / (M : ℝ)) / Real.log 2 :=
              hlogb_le _ (by positivity)
          _ = 2 * (k : ℝ) * (d : ℝ) * (symDim d k : ℝ) / ((M : ℝ) * Real.log 2) := by ring
      · rw [min_eq_right hle]
        calc min _ _ ≤ Real.logb 2 (1 + 2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / (M : ℝ)) := min_le_right _ _
          _ ≤ (2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / (M : ℝ)) / Real.log 2 :=
              hlogb_le _ (by positivity)
          _ = 2 * (k : ℝ) * (d : ℝ) * (d_in : ℝ) / ((M : ℝ) * Real.log 2) := by ring
    refine le_trans hmin_le ?_
    rw [div_le_iff₀ (mul_pos hM_pos hlog2_pos)]
    linarith

end QatlibQuantumMeasurement.Papers.DeFinettiQST10
