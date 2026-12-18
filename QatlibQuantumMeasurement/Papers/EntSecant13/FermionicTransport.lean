module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import QatlibQuantumMeasurement.Papers.EntSecant13.FermionicW

@[expose] public section

/-!
# General fermionic transport and Theorem 7.2(iii) counterexample (`EntSecant13`)

We construct rank-preserving embedding and contraction maps transporting the basic fermionic
exceptional 3-form `fermionW` from `Λ³ ℂ⁶` to `Λ^(3+k) ℂⁿ` for every `k : ℕ` and `n ≥ 6 + k`
(equivalently `L ≥ 3` and `n - L ≥ 3`). Every transported state is nonzero, alternating, has
exact Plücker rank three, has topological border rank at most two, and is therefore exceptional
at border rank two.

We also prove that every alternating `m`-tensor in `ℂ^(m+1)` is decomposable (Plücker rank at
most one), so no alternating state in `Λ^m ℂ^(m+1)` is exceptional at any border rank. Taking
`L = 5, n = 6` refutes the printed condition `n - L ≤ 3` in Theorem 7.2(iii) and Remark 7.1 of
Sawicki–Tsanov, arXiv:1302.4459v1 (confirmed erratum `e002`; the proof on p. 11 uses a subspace
of dimension `L + 3`, requiring the repaired condition `n - L ≥ 3`).
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix Topology
open Filter

/-- An alternating tensor vanishes whenever two of its coordinate slots coincide. -/
public theorem IsAlternatingTensor.eq_zero_of_eq {L n : ℕ} {ψ : FermionTensor L n}
    (hψ : IsAlternatingTensor ψ) {x : Fin L → Fin n} {i j : Fin L}
    (hij : i ≠ j) (hx : x i = x j) : ψ x = 0 := by
  have hcomp : (fun k => x (Equiv.swap i j k)) = x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hx]
    · by_cases hkj : k = j
      · subst hkj; simp [hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := hψ (Equiv.swap i j) x
  rw [hcomp, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have h2 : (2 : ℂ) * ψ x = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Zero belongs to every affine Plücker cone. -/
public theorem zero_mem_fermionCone (L n : ℕ) : (0 : FermionTensor L n) ∈ fermionCone L n :=
  ⟨0, fun _ _ => 0, by simp⟩

/-- Increasing the rank bound preserves `RankAtMost` whenever `0 ∈ X`. -/
private theorem rankAtMost_mono_of_zero_mem {V : Type*} [AddCommMonoid V] {X : Set V}
    (h0 : (0 : V) ∈ X) {r s : ℕ} (hrs : r ≤ s) {ψ : V} (h : RankAtMost X r ψ) :
    RankAtMost X s ψ := by
  rcases h with ⟨f, hf, hsum⟩
  let g : Fin s → V := fun i => if hi : i.val < r then f ⟨i.val, hi⟩ else 0
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp [g]
    split_ifs with hi
    · exact hf ⟨i.val, hi⟩
    · exact h0
  · rw [← hsum]
    have hsplit : ∑ i : Fin s, g i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < r), g i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hlt : ¬ i.val < r := by simpa using hi
      simp [g, hlt]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
    · intro j _
      refine ⟨Fin.castLE hrs j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, ?_⟩
      exact Fin.ext rfl
    · intro i hi
      have hlt : i.val < r := (Finset.mem_filter.mp hi).2
      simp [g, hlt]

/-!
### Elementary column-elimination determinant lemma
-/

/-- A matrix `U = I + e_{j0} cᵀ` with `c j0 = 0` has determinant `1`. -/
private theorem det_unitRowElim {m : ℕ} (j0 : Fin m) (c : Fin m → ℂ) (hc0 : c j0 = 0) :
    (Matrix.of fun i j : Fin m =>
      (if i = j then (1 : ℂ) else 0) + (if i = j0 then c j else 0)).det = 1 := by
  let U : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + (if i = j0 then c j else 0)
  change U.det = 1
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = j0
    · subst hk; simp [U, hc0]
    · simp [U, hk]
  · intro σ _ hσ
    have hex : ∃ k : Fin m, σ k ≠ k := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    rcases hex with ⟨k, hk⟩
    have hzero : ∏ i : Fin m, U (σ i) i = 0 := by
      by_cases hkj : σ k = j0
      · have hkne : k ≠ j0 := by intro h; subst h; exact hk hkj
        have hj0ne : σ j0 ≠ j0 := by
          intro h
          apply hkne
          exact σ.injective (hkj.trans h.symm)
        apply Finset.prod_eq_zero (Finset.mem_univ j0)
        simp [U, hj0ne]
      · apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp [U, hk, hkj]
    rw [hzero, mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-!
### One-step fermion embedding (`∧ e_n`) and contraction (`ι_{e^n}`)
-/

/-- Lifts a vector in `ℂⁿ` to `ℂ^(n+1)` by setting the last coordinate to zero. -/
public def liftLast {n : ℕ} (a : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  fun z => if h : z.val < n then a ⟨z.val, h⟩ else 0

/-- Contracts the last particle slot against `eₙ` and restricts the remaining `L` slots to `ℂⁿ`. -/
public def contractLast (L n : ℕ) : FermionTensor (L + 1) (n + 1) →ₗ[ℂ] FermionTensor L n where
  toFun ψ x := ψ (Fin.snoc (fun i => Fin.castSucc (x i)) (Fin.last n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Wedges a tensor in `Λ^L ℂⁿ` on the right with the new basis vector `eₙ` in `Λ^(L+1) ℂ^(n+1)`. -/
public def appendLast (L n : ℕ) : FermionTensor L n →ₗ[ℂ] FermionTensor (L + 1) (n + 1) where
  toFun ψ x :=
    ∑ i : Fin (L + 1),
      if h : x i = Fin.last n ∧ ∀ j : Fin L, (x (i.succAbove j)).val < n then
        (-1 : ℂ) ^ (L + i.val) * ψ (fun j => ⟨(x (i.succAbove j)).val, h.2 j⟩)
      else 0
  map_add' ψ φ := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  map_smul' c ψ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring

/-- `appendLast` sends an exterior product to the exterior product wedged with `eₙ`. -/
public theorem appendLast_wedgeProd {L n : ℕ} (v : Fin L → Fin n → ℂ) :
    appendLast L n (wedgeProd v) =
      wedgeProd (Fin.snoc (fun j => liftLast (v j)) (basisVectorN (Fin.last n))) := by
  funext x
  simp only [appendLast, LinearMap.coe_mk, AddHom.coe_mk, wedgeProd]
  rw [Matrix.det_succ_column _ (Fin.last L)]
  apply Finset.sum_congr rfl
  intro i _
  have hlast : (Matrix.of fun r c =>
      Fin.snoc (α := fun _ => Fin (n + 1) → ℂ)
        (fun j => liftLast (v j)) (basisVectorN (Fin.last n)) c (x r)) i (Fin.last L) =
      if x i = Fin.last n then 1 else 0 := by
    simp [Fin.snoc_last, basisVectorN]
  rw [hlast]
  by_cases hxi : x i = Fin.last n
  · by_cases hrest : ∀ j : Fin L, (x (i.succAbove j)).val < n
    · have hcond : x i = Fin.last n ∧ ∀ j : Fin L, (x (i.succAbove j)).val < n := ⟨hxi, hrest⟩
      rw [dite_eq_left hcond, ite_eq_left hxi, mul_one, Fin.val_last, add_comm (i.val) L]
      congr 1
      congr 1
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.snoc_castSucc,
        liftLast]
      rw [dite_eq_left (hrest r)]
    · have hcond : ¬ (x i = Fin.last n ∧ ∀ j : Fin L, (x (i.succAbove j)).val < n) := fun h =>
        hrest h.2
      rw [dite_eq_right hcond, ite_eq_left hxi, mul_one]
      rcases not_forall.mp hrest with ⟨j0, hj0⟩
      symm
      apply mul_eq_zero_of_right
      apply Matrix.det_eq_zero_of_row_eq_zero j0
      intro c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.snoc_castSucc,
        liftLast]
      rw [dite_eq_right hj0]
  · have hcond : ¬ (x i = Fin.last n ∧ ∀ j : Fin L, (x (i.succAbove j)).val < n) := fun h =>
      hxi h.1
    rw [dite_eq_right hcond, ite_eq_right hxi, mul_zero, zero_mul]

/-- `appendLast` preserves the affine Plücker cone. -/
public theorem appendLast_mem {L n : ℕ} {ψ : FermionTensor L n} (hψ : ψ ∈ fermionCone L n) :
    appendLast L n ψ ∈ fermionCone (L + 1) (n + 1) := by
  rcases hψ with ⟨c, v, rfl⟩
  rw [map_smul, appendLast_wedgeProd]
  exact ⟨c, Fin.snoc (fun j => liftLast (v j)) (basisVectorN (Fin.last n)), rfl⟩

/-- `contractLast` is left inverse to `appendLast`. -/
public theorem contractLast_appendLast {L n : ℕ} (ψ : FermionTensor L n) :
    contractLast L n (appendLast L n ψ) = ψ := by
  funext x
  simp only [contractLast, appendLast, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (Fin.last L)]
  · have hlast : Fin.snoc (α := fun _ => Fin (n + 1))
        (fun i => Fin.castSucc (x i)) (Fin.last n) (Fin.last L) = Fin.last n :=
      Fin.snoc_last _ _
    have hrest : ∀ j : Fin L,
        (Fin.snoc (α := fun _ => Fin (n + 1))
          (fun i => Fin.castSucc (x i)) (Fin.last n) ((Fin.last L).succAbove j)).val < n := by
      intro j
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
      exact (x j).isLt
    rw [dite_eq_left ⟨hlast, hrest⟩]
    have hpow : (-1 : ℂ) ^ (L + (Fin.last L).val) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul]
    congr 1
    funext j
    apply Fin.ext
    simp [Fin.succAbove_last, Fin.snoc_castSucc]
  · intro i _ hi
    have hne : Fin.snoc (α := fun _ => Fin (n + 1))
        (fun j => Fin.castSucc (x j)) (Fin.last n) i ≠ Fin.last n := by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [Fin.snoc_castSucc]
      exact Fin.castSucc_ne_last (x j)
    rw [dite_eq_right (fun h => hne h.1)]
  · intro h
    exact absurd (Finset.mem_univ (Fin.last L)) h

/-- `contractLast` maps every Plücker generator into the lower-dimensional Plücker cone. -/
public theorem contractLast_wedgeProd_mem {L n : ℕ} (v : Fin (L + 1) → Fin (n + 1) → ℂ) :
    contractLast L n (wedgeProd v) ∈ fermionCone L n := by
  by_cases hall : ∀ j : Fin (L + 1), v j (Fin.last n) = 0
  · have hzero : contractLast L n (wedgeProd v) = 0 := by
      funext x
      simp only [contractLast, LinearMap.coe_mk, AddHom.coe_mk, wedgeProd, Pi.zero_apply]
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last L)
      intro j
      simp [Fin.snoc_last, hall j]
    rw [hzero]
    exact zero_mem_fermionCone L n
  · rcases not_forall.mp hall with ⟨j0, hj0⟩
    let c : Fin (L + 1) → ℂ := fun j =>
      if j = j0 then 0 else -(v j (Fin.last n) / v j0 (Fin.last n))
    let w : Fin L → Fin n → ℂ := fun k z =>
      v (j0.succAbove k) (Fin.castSucc z) + c (j0.succAbove k) * v j0 (Fin.castSucc z)
    refine ⟨(-1 : ℂ) ^ (L + j0.val) * v j0 (Fin.last n), w, ?_⟩
    funext x
    let y : Fin (L + 1) → Fin (n + 1) := Fin.snoc (fun i => Fin.castSucc (x i)) (Fin.last n)
    let M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ := Matrix.of fun i j => v j (y i)
    let U : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
      Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + (if i = j0 then c j else 0)
    have hUdet : U.det = 1 := det_unitRowElim j0 c (by simp [c])
    have hMU_apply (i j : Fin (L + 1)) : (M * U) i j = v j (y i) + c j * v j0 (y i) := by
      simp only [Matrix.mul_apply, M, U, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin (L + 1), v k (y i) * (if k = j then (1 : ℂ) else 0) = v j (y i) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : ∑ k : Fin (L + 1), v k (y i) * (if k = j0 then c j else 0) =
          c j * v j0 (y i) := by
        rw [Finset.sum_eq_single j0]
        · simp [mul_comm]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [h1, h2]
    change M.det = ((-1 : ℂ) ^ (L + j0.val) * v j0 (Fin.last n)) * wedgeProd w x
    have hMU : M.det = (M * U).det := by rw [Matrix.det_mul, hUdet, mul_one]
    rw [hMU, Matrix.det_succ_row (M * U) (Fin.last L)]
    rw [Finset.sum_eq_single j0]
    · have hdiag : (M * U) (Fin.last L) j0 = v j0 (Fin.last n) := by
        rw [hMU_apply]
        simp [c, y, Fin.snoc_last]
      rw [hdiag, Fin.val_last]
      unfold wedgeProd
      congr 1
      apply congrArg Matrix.det
      ext r k
      simp only [Matrix.submatrix_apply, hMU_apply, Matrix.of_apply, Fin.succAbove_last, y,
        Fin.snoc_castSucc, w]
    · intro j _ hj
      have h0 : (M * U) (Fin.last L) j = 0 := by
        rw [hMU_apply]
        simp only [y, Fin.snoc_last, c, ite_eq_right hj]
        field_simp [hj0]
        ring
      rw [h0, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j0) h

/-- `contractLast` preserves the affine Plücker cone. -/
public theorem contractLast_mem {L n : ℕ} {ψ : FermionTensor (L + 1) (n + 1)}
    (hψ : ψ ∈ fermionCone (L + 1) (n + 1)) : contractLast L n ψ ∈ fermionCone L n := by
  rcases hψ with ⟨c, v, rfl⟩
  rw [map_smul]
  rcases contractLast_wedgeProd_mem v with ⟨d, w, hw⟩
  exact ⟨c * d, w, by rw [hw, smul_smul]⟩

/-!
### Iterated transport to `Λ^(3+k) ℂⁿ` for all `n ≥ 6 + k`
-/

/-- Iterated embedding from `Λ³ ℂ⁶` into `Λ^(3+k) ℂ^(6+k)` by wedging with `e₆ ∧ ... ∧ e_{5+k}`. -/
public def embedFermionStep : (k : ℕ) → FermionTensor 3 6 →ₗ[ℂ] FermionTensor (3 + k) (6 + k)
  | 0 => LinearMap.id
  | k + 1 => (appendLast (3 + k) (6 + k)).comp (embedFermionStep k)

/-- Iterated contraction from `Λ^(3+k) ℂ^(6+k)` back to `Λ³ ℂ⁶`. -/
public def projectFermionStep : (k : ℕ) → FermionTensor (3 + k) (6 + k) →ₗ[ℂ] FermionTensor 3 6
  | 0 => LinearMap.id
  | k + 1 => (projectFermionStep k).comp (contractLast (3 + k) (6 + k))

/-- Iterated contraction is left inverse to iterated embedding. -/
public theorem projectFermionStep_embedFermionStep (k : ℕ) (ψ : FermionTensor 3 6) :
    projectFermionStep k (embedFermionStep k ψ) = ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change projectFermionStep k (contractLast (3 + k) (6 + k)
      (appendLast (3 + k) (6 + k) (embedFermionStep k ψ))) = ψ
    rw [contractLast_appendLast, ih]

/-- Iterated embedding preserves the affine Plücker cone. -/
public theorem embedFermionStep_mem (k : ℕ) {ψ : FermionTensor 3 6}
    (hψ : ψ ∈ fermionCone 3 6) :
    embedFermionStep k ψ ∈ fermionCone (3 + k) (6 + k) := by
  induction k with
  | zero => exact hψ
  | succ k ih => exact appendLast_mem ih

/-- Iterated contraction preserves the affine Plücker cone. -/
public theorem projectFermionStep_mem (k : ℕ) {ψ : FermionTensor (3 + k) (6 + k)}
    (hψ : ψ ∈ fermionCone (3 + k) (6 + k)) :
    projectFermionStep k ψ ∈ fermionCone 3 6 := by
  induction k with
  | zero => exact hψ
  | succ k ih => exact ih (contractLast_mem hψ)

/-- Lifts a vector in `ℂᵐ` to `ℂⁿ` by zero-padding coordinates `≥ m`. -/
public def liftDim {m n : ℕ} (a : Fin m → ℂ) : Fin n → ℂ :=
  fun z => if h : z.val < m then a ⟨z.val, h⟩ else 0

/-- Embeds `Λ^L ℂᵐ` into `Λ^L ℂⁿ` (`m ≤ n`) by zero-padding coordinates outside `Fin m`. -/
public def embedFermionDims {L m n : ℕ} (_hmn : m ≤ n) :
    FermionTensor L m →ₗ[ℂ] FermionTensor L n where
  toFun ψ x := if h : ∀ i : Fin L, (x i).val < m then ψ (fun i => ⟨(x i).val, h i⟩) else 0
  map_add' ψ φ := by
    funext x
    by_cases h : ∀ i : Fin L, (x i).val < m <;> simp [h]
  map_smul' c ψ := by
    funext x
    by_cases h : ∀ i : Fin L, (x i).val < m <;> simp [h]

/-- Projects `Λ^L ℂⁿ` onto `Λ^L ℂᵐ` (`m ≤ n`) by restricting single-particle indices to `Fin m`. -/
public def projectFermionDims {L m n : ℕ} (hmn : m ≤ n) :
    FermionTensor L n →ₗ[ℂ] FermionTensor L m where
  toFun ψ x := ψ (fun i => Fin.castLE hmn (x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension embedding sends an exterior product to the exterior product of lifted vectors. -/
public theorem embedFermionDims_wedgeProd {L m n : ℕ} (hmn : m ≤ n)
    (v : Fin L → Fin m → ℂ) :
    embedFermionDims hmn (wedgeProd v) = wedgeProd (fun j => liftDim (n := n) (v j)) := by
  funext x
  simp only [embedFermionDims, LinearMap.coe_mk, AddHom.coe_mk, wedgeProd]
  by_cases h : ∀ i : Fin L, (x i).val < m
  · rw [dite_eq_left h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, liftDim, dite_eq_left (h i)]
  · rw [dite_eq_right h]
    rcases not_forall.mp h with ⟨i0, hi0⟩
    symm
    apply Matrix.det_eq_zero_of_row_eq_zero i0
    intro j
    simp only [Matrix.of_apply, liftDim, dite_eq_right hi0]

/-- Dimension projection sends an exterior product to the exterior product of restricted vectors. -/
public theorem projectFermionDims_wedgeProd {L m n : ℕ} (hmn : m ≤ n)
    (v : Fin L → Fin n → ℂ) :
    projectFermionDims hmn (wedgeProd v) =
      wedgeProd (fun j z => v j (Fin.castLE hmn z)) := by
  funext x
  rfl

/-- Dimension projection is left inverse to dimension embedding. -/
public theorem projectFermionDims_embedFermionDims {L m n : ℕ} (hmn : m ≤ n)
    (ψ : FermionTensor L m) :
    projectFermionDims hmn (embedFermionDims hmn ψ) = ψ := by
  funext x
  simp only [projectFermionDims, embedFermionDims, LinearMap.coe_mk, AddHom.coe_mk]
  have hx : ∀ i : Fin L, (Fin.castLE hmn (x i)).val < m := fun i => (x i).isLt
  rw [dite_eq_left hx]
  congr 1

/-- Dimension embedding preserves the affine Plücker cone. -/
public theorem embedFermionDims_mem {L m n : ℕ} (hmn : m ≤ n)
    {ψ : FermionTensor L m} (hψ : ψ ∈ fermionCone L m) :
    embedFermionDims hmn ψ ∈ fermionCone L n := by
  rcases hψ with ⟨c, v, rfl⟩
  rw [map_smul, embedFermionDims_wedgeProd]
  exact ⟨c, fun j => liftDim (n := n) (v j), rfl⟩

/-- Dimension projection preserves the affine Plücker cone. -/
public theorem projectFermionDims_mem {L m n : ℕ} (hmn : m ≤ n)
    {ψ : FermionTensor L n} (hψ : ψ ∈ fermionCone L n) :
    projectFermionDims hmn ψ ∈ fermionCone L m := by
  rcases hψ with ⟨c, v, rfl⟩
  rw [map_smul, projectFermionDims_wedgeProd]
  exact ⟨c, fun j z => v j (Fin.castLE hmn z), rfl⟩

/-- The transported fermionic W state in `Λ^(3+k) ℂⁿ` for every `n ≥ 6 + k`
(equivalently `L ≥ 3` and `n - L ≥ 3`). -/
public def generalFermionW {k n : ℕ} (hn : 6 + k ≤ n) : FermionTensor (3 + k) n :=
  embedFermionDims hn (embedFermionStep k fermionW)

/-- Every transported fermionic W state is alternating. -/
public theorem generalFermionW_alternating {k n : ℕ} (hn : 6 + k ≤ n) :
    IsAlternatingTensor (generalFermionW hn) := by
  have h1 : IsAlternatingTensor (embedFermionStep k fermionW) := by
    have hdecomp : embedFermionStep k fermionW =
        embedFermionStep k (fermionBasis3 0 1 3) -
          embedFermionStep k (fermionBasis3 0 2 4) +
          embedFermionStep k (fermionBasis3 1 2 5) := by
      simp only [fermionW, map_add, map_sub]
    rw [hdecomp]
    have hmem_alt : ∀ {ψ : FermionTensor 3 6}, ψ ∈ fermionCone 3 6 →
        IsAlternatingTensor (embedFermionStep k ψ) := by
      intro ψ hψ
      rcases embedFermionStep_mem k hψ with ⟨c, v, hv⟩
      rw [hv]
      exact (wedgeProd_alternating v).smul c
    refine ((hmem_alt ?_).sub (hmem_alt ?_)).add (hmem_alt ?_)
    · exact ⟨1, ![basisVectorN 0, basisVectorN 1, basisVectorN 3], by simp [fermionBasis3]⟩
    · exact ⟨1, ![basisVectorN 0, basisVectorN 2, basisVectorN 4], by simp [fermionBasis3]⟩
    · exact ⟨1, ![basisVectorN 1, basisVectorN 2, basisVectorN 5], by simp [fermionBasis3]⟩
  intro e x
  simp only [generalFermionW, embedFermionDims, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : ∀ i : Fin (3 + k), (x i).val < 6 + k
  · have hxe : ∀ i : Fin (3 + k), (x (e i)).val < 6 + k := fun i => hx (e i)
    rw [dite_eq_left hxe, dite_eq_left hx]
    exact h1 e (fun i => ⟨(x i).val, hx i⟩)
  · have hxe : ¬ ∀ i : Fin (3 + k), (x (e i)).val < 6 + k := by
      intro hall
      apply hx
      intro i
      simpa using hall (e.symm i)
    rw [dite_eq_right hxe, dite_eq_right hx, mul_zero]

/-- Every transported fermionic W state is nonzero. -/
public theorem generalFermionW_ne_zero {k n : ℕ} (hn : 6 + k ≤ n) :
    generalFermionW hn ≠ 0 := by
  intro h
  have hp : projectFermionStep k (projectFermionDims hn (generalFermionW hn)) = 0 := by
    rw [h]; simp
  rw [generalFermionW, projectFermionDims_embedFermionDims,
    projectFermionStep_embedFermionStep] at hp
  exact fermionW_ne_zero hp

/-- **Repaired Theorem 7.2(iii) exact rank:** for every `L = 3 + k` and `n ≥ 6 + k`
(i.e. `L ≥ 3` and `n - L ≥ 3`), the transported fermionic W state has exact Plücker rank three. -/
public theorem generalFermionW_rank_three {k n : ℕ} (hn : 6 + k ≤ n) :
    RankAtMost (fermionCone (3 + k) n) 3 (generalFermionW hn) ∧
    ¬ RankAtMost (fermionCone (3 + k) n) 2 (generalFermionW hn) := by
  constructor
  · exact rankAtMost_map (embedFermionDims hn) (fun _ h => embedFermionDims_mem hn h)
      (rankAtMost_map (embedFermionStep k) (fun _ h => embedFermionStep_mem k h)
        fermionW_rankAtMost_three)
  · intro h
    have hp := rankAtMost_map (projectFermionStep k) (fun _ h => projectFermionStep_mem k h)
      (rankAtMost_map (projectFermionDims hn) (fun _ h => projectFermionDims_mem hn h) h)
    rw [generalFermionW, projectFermionDims_embedFermionDims,
      projectFermionStep_embedFermionStep] at hp
    exact fermionW_not_rankAtMost_two hp

/-- **Repaired Theorem 7.2(iii) border rank:** for every `L = 3 + k` and `n ≥ 6 + k`, the
transported fermionic W state has topological border rank at most two. -/
public theorem generalFermionW_borderRankAtMost_two {k n : ℕ} (hn : 6 + k ≤ n) :
    BorderRankAtMost (fermionCone (3 + k) n) 2 (generalFermionW hn) := by
  let emb : FermionTensor 3 6 →ₗ[ℂ] FermionTensor (3 + k) n :=
    (embedFermionDims hn).comp (embedFermionStep k)
  let s : ℕ → FermionTensor (3 + k) n :=
    fun m => emb (fermionApprox (((m + 1 : ℕ) : ℂ)⁻¹))
  have hzero : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hparam : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hzero, Eventually.of_forall fun m => ?_⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℂ) ≠ 0)
  have hlim : Tendsto s atTop (𝓝 (generalFermionW hn)) := by
    have h1 := emb.continuous_of_finiteDimensional.continuousAt.tendsto.comp tendsto_fermionApprox
    exact h1.comp hparam
  apply borderRankAtMost_of_tendsto (s := s) (ψ := generalFermionW hn)
    (X := fermionCone (3 + k) n) ?_ hlim
  intro m
  exact rankAtMost_map (embedFermionDims hn) (fun _ h => embedFermionDims_mem hn h)
    (rankAtMost_map (embedFermionStep k) (fun _ h => embedFermionStep_mem k h)
      (fermionApprox_rankAtMost_two _))

/-- **Repaired Theorem 7.2(iii):** for every `L = 3 + k` and `n ≥ 6 + k` (i.e. `L ≥ 3` and
`n - L ≥ 3`), the transported fermionic W state is exceptional at border rank two. -/
public theorem generalFermionW_exceptionalAt_two {k n : ℕ} (hn : 6 + k ≤ n) :
    ExceptionalAt (fermionCone (3 + k) n) 2 (generalFermionW hn) :=
  ⟨generalFermionW_borderRankAtMost_two hn, (generalFermionW_rank_three hn).2⟩

/-!
### Confirmed counterexample `e002`: Theorem 7.2(iii) printed hypothesis `n - L ≤ 3`
-/

/-- Two alternating `m`-tensors over `ℂ^(m+1)` that agree on every strictly increasing omission
`q.succAbove` are identically equal. -/
private theorem alternating_codimOne_ext {m : ℕ} {ψ φ : FermionTensor m (m + 1)}
    (hψ : IsAlternatingTensor ψ) (hφ : IsAlternatingTensor φ)
    (hagree : ∀ q : Fin (m + 1), ψ q.succAbove = φ q.succAbove) : ψ = φ := by
  funext x
  by_cases hinj : Function.Injective x
  · have hcard : (Finset.univ.image x).card < Fintype.card (Fin (m + 1)) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    have hne : Finset.univ.image x ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    have hex : ∃ q : Fin (m + 1), q ∉ Finset.univ.image x := by
      by_contra hall
      push Not at hall
      apply hne
      ext z
      simp [hall z]
    rcases hex with ⟨q, hq⟩
    have hxne : ∀ i : Fin m, x i ≠ q := by
      intro i hi
      exact hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hfactor : ∀ i : Fin m, ∃ j : Fin m, q.succAbove j = x i := fun i =>
      Fin.exists_succAbove_eq (hxne i)
    choose f hf using hfactor
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      apply hinj
      rw [← hf i₁, ← hf i₂, heq]
    let e : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hx_eq : x = fun i => q.succAbove (e i) := by
      funext i
      exact (hf i).symm
    rw [hx_eq, hψ e q.succAbove, hφ e q.succAbove, hagree q]
  · simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨i, j, hxy, hij⟩
    rw [hψ.eq_zero_of_eq hij hxy, hφ.eq_zero_of_eq hij hxy]

/-- Every alternating `(m+1)`-tensor in `ℂ^(m+2)` is decomposable (lies in the affine Plücker
cone, hence has Plücker rank at most one). -/
public theorem alternating_codimOne_mem_fermionCone {m : ℕ}
    {ψ : FermionTensor (m + 1) (m + 2)} (hψ : IsAlternatingTensor ψ) :
    ψ ∈ fermionCone (m + 1) (m + 2) := by
  let c : Fin (m + 2) → ℂ := fun q => (-1 : ℂ) ^ q.val * ψ q.succAbove
  by_cases hall : ∀ q : Fin (m + 2), c q = 0
  · have hzero : ψ = 0 := by
      apply alternating_codimOne_ext hψ (fun _ _ => by simp)
      intro q
      have hcq := hall q
      dsimp [c] at hcq
      have hsign : (-1 : ℂ) ^ q.val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hcq).resolve_left hsign
    rw [hzero]
    exact zero_mem_fermionCone (m + 1) (m + 2)
  · rcases not_forall.mp hall with ⟨p, hp⟩
    let v : Fin (m + 1) → Fin (m + 2) → ℂ := fun k z =>
      c p * basisVectorN (p.succAbove k) z - c (p.succAbove k) * basisVectorN p z
    refine ⟨(-1 : ℂ) ^ p.val * ((c p) ^ m)⁻¹, v, ?_⟩
    symm
    apply alternating_codimOne_ext ((wedgeProd_alternating v).smul _) hψ
    intro q
    simp only [Pi.smul_apply, smul_eq_mul, wedgeProd]
    have hdetq : (Matrix.of fun i k : Fin (m + 1) => v k (q.succAbove i)).det =
        (-1 : ℂ) ^ (p.val + q.val) * c q * (c p) ^ m := by
      by_cases hqp : q = p
      · subst hqp
        have hdiag : (Matrix.of fun i k : Fin (m + 1) => v k (q.succAbove i)) =
            (c q) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
          ext i k
          have hne : q.succAbove i ≠ q := Fin.succAbove_ne q i
          simp only [Matrix.of_apply, v, basisVectorN, hne, ↓reduceIte, mul_zero, sub_zero,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hik : i = k
          · subst hik; simp
          · have hneq : q.succAbove i ≠ q.succAbove k := fun h =>
              hik ((Fin.succAbove_right_injective) h)
            simp [hik, hneq]
        rw [hdiag, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        have hpow : (-1 : ℂ) ^ (q.val + q.val) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hpow, one_mul, pow_succ']
      · obtain ⟨r0, hr0⟩ := Fin.exists_succAbove_eq (Ne.symm hqp)
        obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq hqp
        rw [Matrix.det_succ_column _ k0]
        rw [Finset.sum_eq_single r0]
        · have hentry : (Matrix.of fun i k : Fin (m + 1) => v k (q.succAbove i)) r0 k0 = -c q := by
            have hne : p ≠ q := Ne.symm hqp
            simp [v, hr0, hk0, basisVectorN, hne]
          have hminor : ((Matrix.of fun i k : Fin (m + 1) => v k (q.succAbove i)).submatrix
              r0.succAbove k0.succAbove) = (c p) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
            have hsucc_eq : ∀ i : Fin m,
                q.succAbove (r0.succAbove i) = p.succAbove (k0.succAbove i) := by
              have hstrict1 : StrictMono (fun i : Fin m => q.succAbove (r0.succAbove i)) :=
                (Fin.strictMono_succAbove q).comp (Fin.strictMono_succAbove r0)
              have hstrict2 : StrictMono (fun i : Fin m => p.succAbove (k0.succAbove i)) :=
                (Fin.strictMono_succAbove p).comp (Fin.strictMono_succAbove k0)
              have hrange : Set.range (fun i : Fin m => q.succAbove (r0.succAbove i)) =
                  Set.range (fun i : Fin m => p.succAbove (k0.succAbove i)) := by
                ext z
                constructor
                · rintro ⟨i, rfl⟩
                  have hne_p : q.succAbove (r0.succAbove i) ≠ p := by
                    rw [← hr0]
                    intro heq
                    exact Fin.succAbove_ne r0 i (Fin.succAbove_right_injective heq)
                  have hne_q : q.succAbove (r0.succAbove i) ≠ q := Fin.succAbove_ne q _
                  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne_p
                  have hkne : k ≠ k0 := by
                    intro heq
                    rw [heq, hk0] at hk
                    exact hne_q hk.symm
                  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkne
                  exact ⟨j, hk⟩
                · rintro ⟨j, rfl⟩
                  have hne_q : p.succAbove (k0.succAbove j) ≠ q := by
                    rw [← hk0]
                    intro heq
                    exact Fin.succAbove_ne k0 j (Fin.succAbove_right_injective heq)
                  have hne_p : p.succAbove (k0.succAbove j) ≠ p := Fin.succAbove_ne p _
                  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne_q
                  have hrne : r ≠ r0 := by
                    intro heq
                    rw [heq, hr0] at hr
                    exact hne_p hr.symm
                  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrne
                  exact ⟨i, hr⟩
              intro i
              exact congrFun (hstrict1.range_inj_of_wellFoundedLT hstrict2 |>.mp hrange) i
            ext i k
            simp only [Matrix.submatrix_apply, Matrix.of_apply, v, basisVectorN, hsucc_eq i,
              Fin.succAbove_ne, ↓reduceIte, mul_zero, sub_zero, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul]
            by_cases hik : i = k
            · subst hik; simp
            · have hneq : p.succAbove (k0.succAbove i) ≠ p.succAbove (k0.succAbove k) := fun h =>
                hik (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
              simp [hik, hneq]
          have hvalsum : r0.val + k0.val + 1 = p.val + q.val := by
            rcases lt_or_gt_of_ne hqp with hlt | hgt
            · have hr0_val : r0.val + 1 = p.val := by
                have := congrArg Fin.val hr0
                have hnotlt : ¬ r0.castSucc < q := by
                  intro hlt'
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hr0
                  have hv := congrArg Fin.val hr0
                  simp only [Fin.val_castSucc] at hv
                  have hql : r0.val < q.val := hlt'
                  omega
                rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hnotlt)] at hr0
                simpa using congrArg Fin.val hr0
              have hk0_val : k0.val = q.val := by
                have hlt' : k0.castSucc < p := by
                  by_contra hle
                  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hle)] at hk0
                  have hv := congrArg Fin.val hk0
                  have hpl : p.val ≤ k0.val := le_of_not_gt hle
                  simp only [Fin.val_succ] at hv
                  omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hk0
                simpa using congrArg Fin.val hk0
              omega
            · have hr0_val : r0.val = p.val := by
                have hlt' : r0.castSucc < q := by
                  by_contra hle
                  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hle)] at hr0
                  have hv := congrArg Fin.val hr0
                  have hql : q.val ≤ r0.val := le_of_not_gt hle
                  simp only [Fin.val_succ] at hv
                  omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hr0
                simpa using congrArg Fin.val hr0
              have hk0_val : k0.val + 1 = q.val := by
                have hnotlt : ¬ k0.castSucc < p := by
                  intro hlt'
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hk0
                  have hv := congrArg Fin.val hk0
                  have hpl : k0.val < p.val := hlt'
                  omega
                rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hnotlt)] at hk0
                simpa using congrArg Fin.val hk0
              omega
          rw [hentry, hminor, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          have hsign : (-1 : ℂ) ^ (r0.val + k0.val) * (-c q) =
              (-1 : ℂ) ^ (p.val + q.val) * c q := by
            rw [← hvalsum, pow_succ]
            ring
          calc
            (-1 : ℂ) ^ (r0.val + k0.val) * -c q * c p ^ m
              = ((-1 : ℂ) ^ (r0.val + k0.val) * (-c q)) * c p ^ m := rfl
            _ = (-1 : ℂ) ^ (p.val + q.val) * c q * c p ^ m := by rw [hsign]
        · intro i _ hi
          have hne_p : q.succAbove i ≠ p := by
            rw [← hr0]
            intro heq
            exact hi (Fin.succAbove_right_injective heq)
          have hne_q : q.succAbove i ≠ q := Fin.succAbove_ne q i
          have h0 : (Matrix.of fun r k : Fin (m + 1) => v k (q.succAbove r)) i k0 = 0 := by
            simp [v, hk0, basisVectorN, hne_p, hne_q]
          rw [h0, mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ r0) h
    rw [hdetq]
    have hpowp : (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ (p.val + q.val) = (-1 : ℂ) ^ q.val := by
      rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hpowq : (-1 : ℂ) ^ q.val * (-1 : ℂ) ^ q.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcp : (c p) ^ m ≠ 0 := pow_ne_zero m hp
    calc
      (-1 : ℂ) ^ p.val * (c p ^ m)⁻¹ * ((-1 : ℂ) ^ (p.val + q.val) * c q * c p ^ m)
        = ((-1 : ℂ) ^ p.val * (-1 : ℂ) ^ (p.val + q.val)) * c q * ((c p ^ m)⁻¹ * c p ^ m) := by
          ring
      _ = (-1 : ℂ) ^ q.val * c q * 1 := by rw [hpowp, inv_mul_cancel₀ hcp]
      _ = (-1 : ℂ) ^ q.val * ((-1 : ℂ) ^ q.val * ψ q.succAbove) := by simp [c]
      _ = ((-1 : ℂ) ^ q.val * (-1 : ℂ) ^ q.val) * ψ q.succAbove := by ring
      _ = ψ q.succAbove := by rw [hpowq, one_mul]

/-- No alternating `(m+1)`-tensor in `ℂ^(m+2)` is exceptional at any border rank `r`. -/
public theorem alternating_codimOne_not_exceptional {m r : ℕ}
    {ψ : FermionTensor (m + 1) (m + 2)} (hψ : IsAlternatingTensor ψ) :
    ¬ ExceptionalAt (fermionCone (m + 1) (m + 2)) r ψ := by
  intro ⟨hborder, hnotrank⟩
  cases r with
  | zero =>
    have hset : {v : FermionTensor (m + 1) (m + 2) |
        RankAtMost (fermionCone (m + 1) (m + 2)) 0 v} = {0} := by
      ext v
      exact rankAtMost_zero_iff (fermionCone (m + 1) (m + 2)) v
    have h0 : ψ = 0 := by
      have hmem : ψ ∈ closure ({0} : Set (FermionTensor (m + 1) (m + 2))) := by
        simpa [BorderRankAtMost, hset] using hborder
      simpa [closure_singleton] using hmem
    exact hnotrank ((rankAtMost_zero_iff _ _).mpr h0)
  | succ r =>
    have hr1 : RankAtMost (fermionCone (m + 1) (m + 2)) 1 ψ :=
      rankAtMost_one_of_mem (alternating_codimOne_mem_fermionCone hψ)
    exact hnotrank (rankAtMost_mono_of_zero_mem (zero_mem_fermionCone (m + 1) (m + 2))
      (Nat.succ_le_succ (Nat.zero_le r)) hr1)

/-- **Confirmed counterexample `e002` to Theorem 7.2(iii) and Remark 7.1 as printed.**
At `L = 5, n = 6`, all printed hypotheses `L ≥ 3`, `n ≥ 6`, `n - L ≤ 3` (and `1 ≤ L < n`) hold,
yet every alternating 5-tensor in `Λ⁵ ℂ⁶` is decomposable (Plücker rank at most one), so no
exceptional states exist at any border rank. The proof of Theorem 7.2(iii) chooses a subspace
of dimension `L + 3`, requiring the repaired inequality `n - L ≥ 3`. -/
public theorem erratum_e002_theorem72_fermion_n_sub_L_le_3_counterexample :
    (3 ≤ (5 : ℕ) ∧ 6 ≤ (6 : ℕ) ∧ (6 - 5 : ℕ) ≤ 3) ∧
    ∀ (r : ℕ) (ψ : FermionTensor 5 6),
      IsAlternatingTensor ψ → ¬ ExceptionalAt (fermionCone 5 6) r ψ :=
  ⟨by decide, fun _ _ hψ => alternating_codimOne_not_exceptional hψ⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
