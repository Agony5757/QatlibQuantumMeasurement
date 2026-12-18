/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMeasurement.Papers.BayesPost14.DirichletMean
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Permanent and `α`-permanent Bayesian quantum state posterior (1403.5158v1)

This module completes the formalization of V. S. Shchesnovich, *Explicit form of the Bayesian
posterior estimate of a quantum state under the Hilbert-Schmidt prior*, arXiv:1403.5158v1
(`BayesPost14`), complementing `DirichletMean.lean`.

Main results:
1. Matrix permanent (`matrixPermanent`), permutation cycle count (`permCycleCount`), and
   `α`-permanent (`alphaPermanent`, Eqs. (8) & (22)), with `per₁ = per`,
   `per_{-1}(A) = (-1)^N det(A)` (Sec. 5), independent row/column permutation invariance of `per`
   (Sec. 3), and simultaneous conjugation invariance of `per_α` (Sec. 4).
2. Symmetric subspace projector `S_N = (1/N!) ∑_σ P_σ` (Eq. (6)): Hermiticity, idempotence,
   commutation with permutation operators, exact dimension `Tr(S_N) = C(N + d - 1, N)`, and the
   permanent evaluation identity (Eq. (7)).
3. Exact pure-state and mixed-state posteriors (Eqs. (9)–(10) & (24)), ancilla cycle-counting
   identity (Eq. (20)), total probability formula (Eq. (21)), positivity (`per_{d_A}(Gram) ≥ 0`),
   Hermiticity, positive semidefiniteness, unit trace, and rescaling invariance.
4. **Repaired exact cycle-glued `α`-permanent bordered Laplace expansion**
   (`alphaPermanent_bordered_expansion`), which specializes at `α = 1` to the pure-state Laplace
   expansion Eq. (11) & Appendix A Eqs. (A.1)–(A.3), and yields Eqs. (13)–(15) (qubit Bloch
   vector and pure von Neumann Laplace rule), exact rising factorial `per_α(J_n) = ∏_{r < n} (α + r)`
   (repaired Eq. (26)), mixed von Neumann Laplace rule Eq. (27), and `O(1/N)` asymptotic
   convergence to empirical frequencies (Sec. 5).
5. Three formally proved source-errata counterexamples:
   - `erratum_e001_eq25_exponent_counterexample` (p. 8 Eq. (25): `[d_A - 1]^{δ_{k,l}}` evaluates to
     `1` for `k ≠ l`, violating both Eq. (24) and unit trace at `N = 2, d_S = 2, d_A = 2`).
   - `erratum_e002_eqB4_and_eq25_minor_counterexample` (p. 8 Eq. (25) & p. 12 Eq. (B.4): even with
     `(d_A - 1) δ_{k,l}`, standard row/column deletion `A(l, k)` breaks cycle gluing for `d_A ≥ 2`
     and `N ≥ 3`, violating both Eq. (24) and unit trace at `N = 3, d_S = 2, d_A = 2`).
   - `erratum_e003_eq26_rising_factorial_counterexample` (p. 9 Eq. (26): printed
     `per_{d_A}(A) = n_k d_A per_{d_A}(A(k, k))` fails for all `n_k ≥ 2, d_A ≥ 2`, witnessed at
     `n₀ = 2, d_A = 2` where `per₂(J₂) = 6 ≠ 8 = 2 · 2 · per₂(J₁)`).
-/

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.BayesPost14

open Matrix Equiv.Perm
open scoped BigOperators ComplexOrder Matrix

/-! ## Section 1: Matrix permanent, cycle count, and `α`-permanent (Eqs. (8), (22), Sec. 5) -/

/-- The matrix permanent `per(A) = ∑_{σ ∈ S_N} ∏_i A_{i, σ(i)}` of Eq. (8). -/
public def matrixPermanent {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    (A : Matrix α α R) : R :=
  ∑ σ : Equiv.Perm α, ∏ i : α, A i (σ i)

/-- Number of disjoint cycles `cyc(σ)` (including fixed points / 1-cycles) in the cycle
decomposition of a permutation `σ` of a finite type `α` (Sec. 4, Eq. (20) & Eq. (22)):
defined as the cardinality of the quotient by `Equiv.Perm.SameCycle σ`. -/
public noncomputable def permCycleCount {α : Type*} [Fintype α] (σ : Equiv.Perm α) : ℕ :=
  let : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := Classical.decRel _
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The matrix `α`-permanent of Eq. (22):
`per_a(A) = ∑_{σ ∈ S_N} a^{cyc(σ)} ∏_i A_{i, σ(i)}`. -/
public noncomputable def alphaPermanent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a : R) (A : Matrix ι ι R) : R :=
  ∑ σ : Equiv.Perm ι, a ^ permCycleCount σ * ∏ i : ι, A i (σ i)

/-- At `a = 1`, the `α`-permanent reduces to the ordinary matrix permanent: `per₁(A) = per(A)`. -/
public theorem alphaPermanent_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    alphaPermanent (1 : R) A = matrixPermanent A := by
  simp [alphaPermanent, matrixPermanent]

/-- `permCycleCount` of the identity permutation equals `Fintype.card α`. -/
public theorem permCycleCount_one {α : Type*} [Fintype α] :
    permCycleCount (1 : Equiv.Perm α) = Fintype.card α := by
  classical
  unfold permCycleCount
  let e : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α)) ≃ α :=
    { toFun := Quotient.lift id fun _ _ h => Equiv.Perm.sameCycle_one.mp h
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

/-- `permCycleCount` is invariant under reindexing by any equivalence `e : α ≃ β`. -/
public theorem permCycleCount_conj_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    permCycleCount (e.permCongr σ) = permCycleCount σ := by
  classical
  unfold permCycleCount
  have hpow : ∀ (k : ℤ) (x : α), (e.permCongr σ ^ k) (e x) = e ((σ ^ k) x) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
      rw [hsucc, _root_.zpow_add, zpow_one, _root_.zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
    | pred m ih =>
      intro x
      have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
      rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, _root_.zpow_add, _root_.zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      have hinv : (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := by
        ext y
        apply (e.permCongr σ).injective
        simp [Equiv.permCongr_apply]
      rw [hinv]
      simp [Equiv.permCongr_apply]
  have hrel : ∀ x y : α, (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow k x] at hk
      exact ⟨k, e.injective hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, (hpow k x).trans (congrArg e hk)⟩
  let qEquiv : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (e.permCongr σ)) :=
    { toFun := Quotient.lift (fun x => Quotient.mk _ (e x)) fun x y h =>
        Quotient.sound ((hrel x y).mpr h)
      invFun := Quotient.lift (fun y => Quotient.mk _ (e.symm y)) fun y1 y2 h => by
        apply Quotient.sound
        have h' : (e.permCongr σ).SameCycle (e (e.symm y1)) (e (e.symm y2)) := by
          rw [e.apply_symm_apply, e.apply_symm_apply]; exact h
        exact (hrel _ _).mp h'
      left_inv := fun q => Quotient.inductionOn q fun x => by simp
      right_inv := fun q => Quotient.inductionOn q fun y => by simp }
  exact (Fintype.card_congr qEquiv).symm

/-- Conjugation invariance of `permCycleCount` within `Equiv.Perm α`. -/
public theorem permCycleCount_conj {α : Type*} [Fintype α] (τ σ : Equiv.Perm α) :
    permCycleCount (τ * σ * τ⁻¹) = permCycleCount σ := by
  have h : τ * σ * τ⁻¹ = τ.permCongr σ := by
    ext x; simp
  rw [h]
  exact permCycleCount_conj_equiv τ σ

/-- `permCycleCount` is invariant under permutation inversion: `cyc(σ⁻¹) = cyc(σ)`. -/
public theorem permCycleCount_inv {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    permCycleCount σ⁻¹ = permCycleCount σ := by
  classical
  unfold permCycleCount
  let qEquiv : Quotient (Equiv.Perm.SameCycle.setoid σ⁻¹) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    { toFun := Quotient.lift (Quotient.mk _) fun _ _ h =>
        Quotient.sound (Equiv.Perm.sameCycle_inv.mp h)
      invFun := Quotient.lift (Quotient.mk _) fun _ _ h =>
        Quotient.sound (Equiv.Perm.sameCycle_inv.mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  exact Fintype.card_congr qEquiv

/-- Invariance of the ordinary permanent under independent row and column permutations
(Sec. 3, p. 5). -/
public theorem matrixPermanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {R : Type*} [CommRing R]
    (A : Matrix β β R) (e₁ e₂ : α ≃ β) :
    matrixPermanent (A.submatrix e₁ e₂) = matrixPermanent A := by
  unfold matrixPermanent
  let f : Equiv.Perm α ≃ Equiv.Perm β :=
    { toFun := fun σ => e₁.symm.trans (σ.trans e₂)
      invFun := fun τ => e₁.trans (τ.trans e₂.symm)
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext y; simp }
  refine Fintype.sum_equiv f _ _ fun σ => ?_
  refine Fintype.prod_equiv e₁ _ _ fun i => ?_
  simp [f, Matrix.submatrix_apply]

/-- Simultaneous row/column reindexing invariance of the `α`-permanent (Sec. 4, p. 8):
`per_a(A.submatrix e e) = per_a(A)` for any bijection `e : α ≃ β`. -/
public theorem alphaPermanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {R : Type*} [CommRing R]
    (a : R) (A : Matrix β β R) (e : α ≃ β) :
    alphaPermanent a (A.submatrix e e) = alphaPermanent a A := by
  unfold alphaPermanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [permCycleCount_conj_equiv e σ]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply, Matrix.submatrix_apply]

/-- Diagonal row/column rescaling of the `α`-permanent:
`per_a(diag(r) A diag(c)) = (∏_i r_i c_i) per_a(A)` (Sec. 3, p. 6). -/
public theorem alphaPermanent_scale_rows_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a : R) (r c : ι → R) (A : Matrix ι ι R) :
    alphaPermanent a (Matrix.of fun i j => r i * c j * A i j) =
      (∏ i : ι, r i * c i) * alphaPermanent a A := by
  unfold alphaPermanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i : ι, r i * c (σ i) * A i (σ i) =
      (∏ i : ι, r i * c i) * ∏ i : ι, A i (σ i) := by
    have hc : ∏ i : ι, c (σ i) = ∏ i : ι, c i :=
      Fintype.prod_equiv σ _ _ fun _ => rfl
    calc
      ∏ i : ι, r i * c (σ i) * A i (σ i)
          = (∏ i : ι, r i) * (∏ i : ι, c (σ i)) * (∏ i : ι, A i (σ i)) := by
            simp only [Finset.prod_mul_distrib]
      _ = (∏ i : ι, r i) * (∏ i : ι, c i) * (∏ i : ι, A i (σ i)) := by rw [hc]
      _ = (∏ i : ι, r i * c i) * ∏ i : ι, A i (σ i) := by
            simp only [Finset.prod_mul_distrib]
  simp only [Matrix.of_apply, hprod]
  ring

/-- `permCycleCount` equals the number of nontrivial cycles (`σ.cycleType.card`) plus the number
of fixed points (`Fintype.card α - σ.cycleType.sum`). -/
public theorem permCycleCount_eq_cycleType_add_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    permCycleCount σ = σ.cycleType.card + (Fintype.card α - σ.cycleType.sum) := by
  classical
  have hfix : Fintype.card {x : α // σ x = x} = Fintype.card α - σ.cycleType.sum :=
    Equiv.Perm.card_fixedPoints σ
  have hct : σ.cycleType.card = σ.cycleFactorsFinset.card := by
    simp [Equiv.Perm.cycleType]
  rw [← hfix, hct]
  unfold permCycleCount
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  have hsame_fix : ∀ {x y : α}, σ.SameCycle x y → σ x = x → x = y := by
    intro x y ⟨k, hk⟩ hx
    have hpow : ∀ n : ℤ, (σ ^ n) x = x := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
      | pred m ih =>
        have hinv : σ⁻¹ x = x := by
          have := σ.symm_apply_apply x
          rwa [hx] at this
        rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    exact (hpow k).symm.trans hk
  let toSum : Q → (σ.cycleFactorsFinset ⊕ {x : α // σ x = x}) :=
    Quotient.lift
      (fun x => if hx : σ x = x then Sum.inr ⟨x, hx⟩
                else Sum.inl ⟨σ.cycleOf x,
                  Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
                    (Equiv.Perm.mem_support.mpr hx)⟩)
      (fun x y hxy => by
        have hiff := hxy.apply_eq_self_iff
        by_cases hx : σ x = x
        · have hy : σ y = y := hiff.mp hx
          have heq : x = y := hsame_fix hxy hx
          subst heq
          simp [hx]
        · have hy : σ y ≠ y := fun h => hx (hiff.mpr h)
          simp only [dite_eq_right hx, dite_eq_right hy]
          exact congrArg Sum.inl (Subtype.ext hxy.cycleOf_eq))
  let fromSum : (σ.cycleFactorsFinset ⊕ {x : α // σ x = x}) → Q
    | .inl c =>
        Quotient.mk _ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.choose
    | .inr x => Quotient.mk _ x.1
  let e : Q ≃ (σ.cycleFactorsFinset ⊕ {x : α // σ x = x}) :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun q => Quotient.inductionOn q fun x => by
        by_cases hx : σ x = x
        · simp [toSum, fromSum, hx]
        · simp only [toSum, Quotient.lift_mk, dite_eq_right hx, fromSum]
          apply Quotient.sound
          set c := σ.cycleOf x
          have hc : c ∈ σ.cycleFactorsFinset :=
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)
          set y := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
          have hy_mem : y ∈ c.support :=
            Equiv.Perm.mem_support.mpr (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose_spec.1
          have hy_eq : σ.cycleOf y = c :=
            ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc y).mpr hy_mem).symm
          have hy_supp : y ∈ σ.support :=
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hy_eq ▸ hc)
          have hx_supp : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
          exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hy_supp hx_supp).mpr hy_eq
      right_inv := fun s => by
        rcases s with ⟨c, hc⟩ | ⟨x, hx⟩
        · simp only [fromSum, toSum, Quotient.lift_mk]
          set y := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
          have hy_mem : y ∈ c.support :=
            Equiv.Perm.mem_support.mpr (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose_spec.1
          have hy_eq : σ.cycleOf y = c :=
            ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc y).mpr hy_mem).symm
          have hy_ne : σ y ≠ y :=
            Equiv.Perm.mem_support.mp
              (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hy_eq ▸ hc))
          simp only [dite_eq_right hy_ne]
          exact congrArg Sum.inl (Subtype.ext hy_eq)
        · simp [fromSum, toSum, hx] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  exact hcard

/-- Sec. 5 (p. 9): at `α = -1`, the `α`-permanent equals `(-1)^N det(A)`. -/
public theorem alphaPermanent_neg_one_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    alphaPermanent (-1 : R) A = (-1 : R) ^ Fintype.card ι * A.det := by
  rw [alphaPermanent, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hle : σ.cycleType.sum ≤ Fintype.card ι := Equiv.Perm.sum_cycleType_le σ
  have hparity : (-1 : R) ^ permCycleCount σ =
      (-1 : R) ^ Fintype.card ι * ((Equiv.Perm.sign σ : ℤ) : R) := by
    rw [permCycleCount_eq_cycleType_add_fixed σ, Equiv.Perm.sign_of_cycleType σ]
    have hcast : (((((-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) : ℤˣ) : ℤ) : R)) =
        (-1 : R) ^ (σ.cycleType.sum + σ.cycleType.card) := by
      simp
    rw [hcast, ← pow_add]
    have hmul : (-1 : R) ^ (σ.cycleType.card + (Fintype.card ι - σ.cycleType.sum)) *
        (-1 : R) ^ (2 * σ.cycleType.sum) =
        (-1 : R) ^ (Fintype.card ι + (σ.cycleType.sum + σ.cycleType.card)) := by
      rw [← pow_add]
      congr 1; omega
    have h2 : (-1 : R) ^ (2 * σ.cycleType.sum) = 1 := by
      rw [pow_mul]; norm_num
    simpa [h2] using hmul
  rw [hparity, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rfl

/-! ## Section 2: Symmetric subspace projector `S_N` (Eq. (6)) and permanent identity (Eq. (7)) -/

/-- Permutation operator `P_σ` acting on the `N`-fold tensor product `(ℂ^d)^{⊗ N}` (Eq. (6)):
`⟨x | P_σ | y⟩ = ∏_{i : Fin N} δ_{x_i, y_{σ(i)}}`. -/
public def permOp (d N : ℕ) (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun x y => if ∀ i : Fin N, x i = y (σ i) then 1 else 0

/-- The symmetric subspace projector `S_N = (1 / N!) ∑_{σ ∈ S_N} P_σ` of Eq. (6). -/
public noncomputable def symProjector (d N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ((N.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), permOp d N σ

/-- Multiplicativity of the permutation representation: `P_σ * P_τ = P_{σ * τ}`. -/
public theorem permOp_mul (d N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    permOp d N σ * permOp d N τ = permOp d N (τ * σ) := by
  ext x z
  rw [Matrix.mul_apply]
  have hsingle : ∀ y : Fin N → Fin d,
      permOp d N σ x y * permOp d N τ y z =
        if y = fun j => x (σ⁻¹ j) then permOp d N τ y z else 0 := by
    intro y
    unfold permOp
    simp only [Matrix.of_apply]
    by_cases h1 : ∀ i : Fin N, x i = y (σ i)
    · have hy : y = fun j => x (σ⁻¹ j) := by
        funext j; simpa using (h1 (σ⁻¹ j)).symm
      rw [ite_eq_left h1, ite_eq_left hy, one_mul]
    · have hy : y ≠ fun j => x (σ⁻¹ j) := by
        intro heq; apply h1; intro i; rw [heq]; simp
      rw [ite_eq_right h1, ite_eq_right hy, zero_mul]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold permOp
  simp only [Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h i
    have hi := h (σ i)
    simpa [Equiv.Perm.mul_apply] using hi
  · intro h j
    have hj := h (σ⁻¹ j)
    simpa [Equiv.Perm.mul_apply] using hj

/-- Adjoint of a permutation operator: `P_σ† = P_{σ⁻¹}`. -/
public theorem permOp_conjTranspose (d N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permOp d N σ)ᴴ = permOp d N σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  by_cases h : ∀ i : Fin N, y i = x (σ i)
  · have h' : ∀ j : Fin N, x j = y (σ⁻¹ j) := fun j => by simpa using (h (σ⁻¹ j)).symm
    rw [ite_eq_left h, ite_eq_left h', star_one]
  · have h' : ¬ ∀ j : Fin N, x j = y (σ⁻¹ j) := fun h2 => h fun i => by
      simpa using (h2 (σ i)).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- Eq. (6): the symmetric projector `S_N` is Hermitian (`S_N† = S_N`). -/
public theorem symProjector_isHermitian (d N : ℕ) : (symProjector d N).IsHermitian := by
  rw [Matrix.IsHermitian, symProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star ((N.factorial : ℂ)⁻¹) = (N.factorial : ℂ)⁻¹ := by simp
  rw [hstar]
  congr 1
  simp_rw [permOp_conjTranspose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun _ => rfl

/-- Eq. (6): the symmetric projector `S_N` commutes with every permutation operator `P_τ`. -/
public theorem symProjector_comm_permOp (d N : ℕ) (τ : Equiv.Perm (Fin N)) :
    symProjector d N * permOp d N τ = permOp d N τ * symProjector d N := by
  unfold symProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  simp_rw [permOp_mul]
  have h1 : ∑ σ : Equiv.Perm (Fin N), permOp d N (τ * σ) =
      ∑ σ : Equiv.Perm (Fin N), permOp d N σ :=
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  have h2 : ∑ σ : Equiv.Perm (Fin N), permOp d N (σ * τ) =
      ∑ σ : Equiv.Perm (Fin N), permOp d N σ :=
    Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl
  rw [h1, h2]

/-- Eq. (6): the symmetric projector `S_N` is idempotent (`S_N * S_N = S_N`). -/
public theorem symProjector_idempotent (d N : ℕ) :
    symProjector d N * symProjector d N = symProjector d N := by
  have hfact_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  unfold symProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin N),
      permOp d N σ * ∑ τ : Equiv.Perm (Fin N), permOp d N τ =
        ∑ τ : Equiv.Perm (Fin N), permOp d N τ := by
    intro σ
    rw [Matrix.mul_sum]
    simp_rw [permOp_mul]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  field_simp [hfact_ne]

/-- Eq. (6): the symmetric projector `S_N` is positive semidefinite. -/
public theorem symProjector_posSemidef (d N : ℕ) : (symProjector d N).PosSemidef := by
  have h : symProjector d N = (symProjector d N)ᴴ * symProjector d N := by
    rw [(symProjector_isHermitian d N).eq, symProjector_idempotent d N]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Eq. (6) (p. 5): the trace of the symmetric subspace projector equals the symmetric subspace
dimension `Tr(S_N) = Nat.choose (d + N - 1) N` (equivalently `(N + d - 1)! / (N! (d - 1)!)`). -/
public theorem trace_symProjector (d N : ℕ) :
    (symProjector d N).trace = (Nat.choose (d + N - 1) N : ℂ) := by
  classical
  have hfact_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  let act : MulAction (Equiv.Perm (Fin N)) (Fin N → Fin d) :=
    { smul := fun σ x i => x (σ⁻¹ i)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let : MulAction (Equiv.Perm (Fin N)) (Fin N → Fin d) := act
  have htr_sum :
      (∑ σ : Equiv.Perm (Fin N), permOp d N σ).trace =
        ((∑ σ : Equiv.Perm (Fin N), Fintype.card (MulAction.fixedBy (Fin N → Fin d) σ) : ℕ) : ℂ) := by
    rw [Matrix.trace_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.trace, Fintype.card_subtype]
    simp only [Matrix.diag_apply, permOp, Matrix.of_apply, Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy]
    constructor
    · intro h; funext i; change x (σ⁻¹ i) = x i; simpa using h (σ⁻¹ i)
    · intro h i
      have hi : x (σ⁻¹ (σ i)) = x (σ i) := congrFun h (σ i)
      simpa using hi
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin N)) (Fin N → Fin d)
  let toSym : (Fin N → Fin d) → Sym (Fin d) N :=
    fun x => ⟨Multiset.ofList (List.ofFn x), by simp⟩
  have hsym_count : ∀ (x : Fin N → Fin d) (a : Fin d),
      Multiset.count a (toSym x).1 = (Finset.univ.filter fun i : Fin N => x i = a).card := by
    intro x a
    have hcoe : Multiset.count a (toSym x).1 = List.count a (List.ofFn x) :=
      Multiset.coe_count a (List.ofFn x)
    rw [hcoe, List.count_eq_length_filter]
    have h2 : ∀ l : List (Fin N),
        ((l.map x).filter (fun b => b == a)).length = (l.filter (fun i => x i == a)).length := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        by_cases h : (x hd == a) = true <;> simp [h, ih]
    rw [List.ofFn_eq_map, h2]
    have hnodup : (List.finRange N).Nodup := List.nodup_finRange N
    have hcard_eq :
        ((List.finRange N).filter (fun i => x i == a)).toFinset =
          Finset.univ.filter (fun i : Fin N => x i = a) := by
      ext i; simp
    rw [← hcard_eq, List.toFinset_card_of_nodup (hnodup.filter _)]
  have horb_equiv : ∀ x y : Fin N → Fin d,
      (MulAction.orbitRel (Equiv.Perm (Fin N)) (Fin N → Fin d)).r x y ↔ toSym x = toSym y := by
    intro x y
    constructor
    · rintro ⟨σ, rfl⟩
      apply Subtype.ext
      ext a
      rw [hsym_count, hsym_count]
      refine Finset.card_bij (fun i _ => σ⁻¹ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i1 _ i2 _ h; exact σ⁻¹.injective h
      · intro j hj
        refine ⟨σ j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        change y (σ⁻¹ (σ j)) = a
        simpa using hj
    · intro hEq
      have hcard_a : ∀ a : Fin d,
          Fintype.card {i : Fin N // x i = a} = Fintype.card {i : Fin N // y i = a} := by
        intro a
        rw [Fintype.card_subtype, Fintype.card_subtype, ← hsym_count x a, ← hsym_count y a, hEq]
      let f_a (a : Fin d) : {i : Fin N // x i = a} ≃ {i : Fin N // y i = a} :=
        Fintype.equivOfCardEq (hcard_a a)
      have hcast_symm : ∀ {a b : Fin d} (hab : a = b) (j : Fin N) (hj : y j = a),
          ((f_a a).symm ⟨j, hj⟩).1 = ((f_a b).symm ⟨j, hab ▸ hj⟩).1 := by
        rintro a _ rfl _ _; rfl
      have hcast_to : ∀ {a b : Fin d} (hab : a = b) (i : Fin N) (hi : x i = a),
          (f_a a ⟨i, hi⟩).1 = (f_a b ⟨i, hab ▸ hi⟩).1 := by
        rintro a _ rfl _ _; rfl
      let σ : Equiv.Perm (Fin N) :=
        { toFun := fun j => ((f_a (y j)).symm ⟨j, rfl⟩).1
          invFun := fun i => (f_a (x i) ⟨i, rfl⟩).1
          left_inv := fun j => by
            dsimp only
            set i := (f_a (y j)).symm ⟨j, rfl⟩
            have hi : x i.1 = y j := i.2
            rw [hcast_to hi i.1 rfl]
            simp [i]
          right_inv := fun i => by
            dsimp only
            set j := f_a (x i) ⟨i, rfl⟩
            have hj : y j.1 = x i := j.2
            rw [hcast_symm hj j.1 rfl]
            simp [j] }
      refine ⟨σ, ?_⟩
      funext i
      change y (σ⁻¹ i) = x i
      exact (f_a (x i) ⟨i, rfl⟩).2
  let qEquiv : MulAction.orbitRel.Quotient (Equiv.Perm (Fin N)) (Fin N → Fin d) ≃ Sym (Fin d) N :=
    { toFun := Quotient.lift toSym fun x y h => (horb_equiv x y).mp h
      invFun := fun s =>
        let l := Quotient.out s.1
        have hl : l.length = N := by
          have : (Multiset.ofList l).card = N := by
            have hq : (Multiset.ofList l : Multiset (Fin d)) = s.1 := Quotient.out_eq s.1
            rw [hq]; exact s.2
          simpa using this
        Quotient.mk _ (fun i : Fin N => l.get ⟨i.val, hl.symm ▸ i.isLt⟩)
      left_inv := fun q => Quotient.inductionOn q fun x => by
        apply Quotient.sound
        change (MulAction.orbitRel (Equiv.Perm (Fin N)) (Fin N → Fin d)).r _ x
        rw [horb_equiv]
        apply Subtype.ext
        set s := toSym x
        set l := Quotient.out s.1
        have hl : l.length = N := by
          have : (Multiset.ofList l).card = N := by
            have hq : (Multiset.ofList l : Multiset (Fin d)) = s.1 := Quotient.out_eq s.1
            rw [hq]; exact s.2
          simpa using this
        have hlist : List.ofFn (fun i : Fin N => l.get ⟨i.val, hl.symm ▸ i.isLt⟩) = l := by
          apply List.ext_get (by simp [hl])
          intro i h1 h2
          simp
        change Multiset.ofList (List.ofFn (fun i : Fin N => l.get ⟨i.val, hl.symm ▸ i.isLt⟩)) = s.1
        rw [hlist]
        exact Quotient.out_eq s.1
      right_inv := fun s => by
        apply Subtype.ext
        set l := Quotient.out s.1
        have hl : l.length = N := by
          have : (Multiset.ofList l).card = N := by
            have hq : (Multiset.ofList l : Multiset (Fin d)) = s.1 := Quotient.out_eq s.1
            rw [hq]; exact s.2
          simpa using this
        have hlist : List.ofFn (fun i : Fin N => l.get ⟨i.val, hl.symm ▸ i.isLt⟩) = l := by
          apply List.ext_get (by simp [hl])
          intro i h1 h2
          simp
        change Multiset.ofList (List.ofFn (fun i : Fin N => l.get ⟨i.val, hl.symm ▸ i.isLt⟩)) = s.1
        rw [hlist]
        exact Quotient.out_eq s.1 }
  have horb_card :
      Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin N)) (Fin N → Fin d)) =
        Nat.choose (d + N - 1) N := by
    rw [Fintype.card_congr qEquiv, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [symProjector, Matrix.trace_smul, smul_eq_mul, htr_sum, hburn, horb_card,
    Fintype.card_perm, Fintype.card_fin]
  push_cast
  field_simp [hfact_ne]

/-- Tensor-product vector `|x₁⟩ ⊗ ... ⊗ |x_N⟩ ∈ (ℂ^d)^{⊗ N}`. -/
public def tensorVec {d N : ℕ} (x : Fin N → Fin d → ℂ) : (Fin N → Fin d) → ℂ :=
  fun k => ∏ i : Fin N, x i (k i)

/-- Gram matrix `A_{α, β} = ⟨x_α | y_β⟩` of two families of vectors in `ℂ^ι`. -/
public def crossGram {ι : Type*} [Fintype ι] {N : ℕ} (x y : Fin N → ι → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun α β => star (x α) ⬝ᵥ y β

/-- Hermitian Gram matrix `A_{α, β} = ⟨φ_α | φ_β⟩` of Eq. (10). -/
public def gramMat {ι : Type*} [Fintype ι] {N : ℕ} (φ : Fin N → ι → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  crossGram φ φ

/-- Eq. (7): the symmetric-subspace matrix element between two product states equals
`(1 / N!) * per(⟨x_α | y_β⟩)`. -/
public theorem symProjector_bilinear_eq_permanent {d N : ℕ} (x y : Fin N → Fin d → ℂ) :
    star (tensorVec x) ⬝ᵥ (symProjector d N).mulVec (tensorVec y) =
      ((N.factorial : ℂ)⁻¹) * matrixPermanent (crossGram x y) := by
  unfold symProjector
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hsum_op :
      star (tensorVec x) ⬝ᵥ (∑ σ : Equiv.Perm (Fin N), permOp d N σ).mulVec (tensorVec y) =
        ∑ σ : Equiv.Perm (Fin N),
          star (tensorVec x) ⬝ᵥ (permOp d N σ).mulVec (tensorVec y) := by
    simp [Matrix.sum_mulVec, dotProduct_sum]
  rw [hsum_op, matrixPermanent]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm :
      star (tensorVec x) ⬝ᵥ (permOp d N σ).mulVec (tensorVec y) =
        ∑ k : Fin N → Fin d, ∏ i : Fin N, star (x i (k i)) * y (σ i) (k i) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (permOp d N σ).mulVec (tensorVec y) k =
        tensorVec y (fun j => k (σ⁻¹ j)) := by
      rw [Matrix.mulVec, dotProduct]
      have hsingle : ∀ l : Fin N → Fin d,
          permOp d N σ k l * tensorVec y l =
            if l = fun j => k (σ⁻¹ j) then tensorVec y l else 0 := by
        intro l
        unfold permOp
        simp only [Matrix.of_apply]
        by_cases h1 : ∀ i : Fin N, k i = l (σ i)
        · have hl : l = fun j => k (σ⁻¹ j) := by
            funext j; simpa using (h1 (σ⁻¹ j)).symm
          rw [ite_eq_left h1, ite_eq_left hl, one_mul]
        · have hl : l ≠ fun j => k (σ⁻¹ j) := by
            intro heq; apply h1; intro i; rw [heq]; simp
          rw [ite_eq_right h1, ite_eq_right hl, zero_mul]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hmul, Pi.star_apply, tensorVec, tensorVec, star_prod]
    have hreindex : ∏ j : Fin N, y j (k (σ⁻¹ j)) = ∏ i : Fin N, y (σ i) (k i) :=
      Fintype.prod_equiv σ.symm _ _ fun j => by simp
    rw [hreindex, ← Finset.prod_mul_distrib]
  rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin N) (a : Fin d) => star (x i a) * y (σ i) a)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [crossGram, dotProduct]

/-- Every Gram matrix `A_{α, β} = ⟨φ_α | φ_β⟩` has nonnegative permanent (`0 ≤ per(A)`). -/
public theorem matrixPermanent_gram_nonneg {d N : ℕ} (φ : Fin N → Fin d → ℂ) :
    0 ≤ matrixPermanent (gramMat φ) := by
  have hpsd : 0 ≤ star (tensorVec φ) ⬝ᵥ (symProjector d N).mulVec (tensorVec φ) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (symProjector_posSemidef d N)).2 (tensorVec φ)
  rw [symProjector_bilinear_eq_permanent] at hpsd
  have hfact_pos : (0 : ℂ) ≤ (N.factorial : ℂ) := by
    exact_mod_cast (Nat.zero_le (N.factorial))
  have hfact_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hmul : 0 ≤ (N.factorial : ℂ) * (((N.factorial : ℂ)⁻¹) * matrixPermanent (gramMat φ)) :=
    mul_nonneg hfact_pos hpsd
  simpa [← mul_assoc, mul_inv_cancel₀ hfact_ne] using hmul

/-! ## Section 3: Ancilla cycle counting (Eq. (20)), total probability (Eq. (21)), and posteriors -/

/-- **Eq. (20) (ancilla cycle-counting identity)**: summing the product of Kronecker deltas
`∏_α δ_{j_α, j_{σ(α)}}` over all ancilla index assignments `j : Fin N → Fin d_A` equals
`d_A^{cyc(σ)}`. -/
public theorem ancilla_cycle_count_sum (N dA : ℕ) (σ : Equiv.Perm (Fin N)) :
    (∑ j : Fin N → Fin dA, ∏ i : Fin N, (if j i = j (σ i) then (1 : ℂ) else 0)) =
      (dA : ℂ) ^ permCycleCount σ := by
  classical
  have hprod_ite : ∀ j : Fin N → Fin dA,
      (∏ i : Fin N, (if j i = j (σ i) then (1 : ℂ) else 0)) =
        if ∀ i : Fin N, j i = j (σ i) then 1 else 0 := by
    intro j
    by_cases h : ∀ i : Fin N, j i = j (σ i)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)
  simp_rw [hprod_ite, Finset.sum_boole]
  let e : {j : Fin N → Fin dA // ∀ i : Fin N, j i = j (σ i)} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin dA) :=
    { toFun := fun j =>
        Quotient.lift j.1 fun x y ⟨k, hk⟩ => by
          have hpow : ∀ n : ℤ, j.1 ((σ ^ n) x) = j.1 x := by
            intro n
            induction n using Int.induction_on with
            | zero => rfl
            | succ m ih =>
              have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
              rw [hsucc, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply,
                ← j.2 ((σ ^ (m : ℤ)) x), ih]
            | pred m ih =>
              have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
              rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
              have hinv : j.1 (σ⁻¹ ((σ ^ (-m : ℤ)) x)) = j.1 ((σ ^ (-m : ℤ)) x) := by
                simpa using j.2 (σ⁻¹ ((σ ^ (-m : ℤ)) x))
              exact hinv.trans ih
          rw [← hk, hpow k]
      invFun := fun f =>
        ⟨fun i => f (Quotient.mk _ i),
         fun i => congrArg f (Quotient.sound ⟨1, by simp⟩)⟩
      left_inv := fun ⟨j, hj⟩ => by apply Subtype.ext; funext i; rfl
      right_inv := fun f => by funext q; exact Quotient.inductionOn q fun _ => rfl }
  have hcard :
      (Finset.univ.filter fun j : Fin N → Fin dA => ∀ i : Fin N, j i = j (σ i)).card =
        dA ^ permCycleCount σ := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    rfl
  rw [hcard]
  push_cast
  rfl

/-- Hilbert–Schmidt purification expansion of `per_{d_A}(gramMat φ)` (Eqs. (20)–(21)):
`per_{d_A}(gramMat φ)` equals the sum over all ancilla label sequences `j : Fin N → Fin d_A`
of the ordinary permanent of the system–ancilla product-vector Gram matrix. -/
public theorem alphaPermanent_gram_eq_sum_ancilla {dS N : ℕ} (dA : ℕ)
    (φ : Fin N → Fin dS → ℂ) :
    alphaPermanent (dA : ℂ) (gramMat φ) =
      ∑ j : Fin N → Fin dA,
        matrixPermanent
          (gramMat (fun α => fun (p : Fin dS × Fin dA) =>
            if p.2 = j α then φ α p.1 else 0)) := by
  unfold alphaPermanent matrixPermanent
  have hgram_sa : ∀ (j : Fin N → Fin dA) (α β : Fin N),
      gramMat (fun γ => fun (p : Fin dS × Fin dA) => if p.2 = j γ then φ γ p.1 else 0) α β =
        (if j α = j β then (1 : ℂ) else 0) * gramMat φ α β := by
    intro j α β
    unfold gramMat crossGram
    simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin dS,
        (∑ b : Fin dA, star (if b = j α then φ α a else 0) * (if b = j β then φ β a else 0)) =
          (if j α = j β then (1 : ℂ) else 0) * (star (φ α a) * φ β a) := by
      intro a
      rw [Finset.sum_eq_single (j α)]
      · by_cases hEq : j α = j β
        · simp [hEq]
        · simp [hEq]
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.mul_sum]
  calc
    ∑ σ : Equiv.Perm (Fin N), (dA : ℂ) ^ permCycleCount σ * ∏ i : Fin N, gramMat φ i (σ i)
        = ∑ σ : Equiv.Perm (Fin N),
            (∑ j : Fin N → Fin dA, ∏ i : Fin N, (if j i = j (σ i) then (1 : ℂ) else 0)) *
              ∏ i : Fin N, gramMat φ i (σ i) := by
          refine Finset.sum_congr rfl fun σ _ => by rw [ancilla_cycle_count_sum]
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N → Fin dA,
          ∏ i : Fin N, (if j i = j (σ i) then (1 : ℂ) else 0) * gramMat φ i (σ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (Finset.prod_mul_distrib).symm
    _ = ∑ j : Fin N → Fin dA, ∑ σ : Equiv.Perm (Fin N),
          ∏ i : Fin N, (if j i = j (σ i) then (1 : ℂ) else 0) * gramMat φ i (σ i) :=
          Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ =>
            Finset.prod_congr rfl fun i _ => (hgram_sa j i (σ i)).symm

/-- Nonnegativity of `per_{d_A}(gramMat φ)` for every nonnegative integer ancilla dimension `d_A`
and arbitrary outcome vectors `φ`. -/
public theorem alphaPermanent_gram_nonneg {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ) :
    0 ≤ alphaPermanent (dA : ℂ) (gramMat φ) := by
  rw [alphaPermanent_gram_eq_sum_ancilla]
  refine Finset.sum_nonneg fun j _ => ?_
  -- Reindex `Fin dS × Fin dA` to `Fin (dS * dA)` to apply `matrixPermanent_gram_nonneg`.
  let e : Fin (dS * dA) ≃ Fin dS × Fin dA := finProdFinEquiv.symm
  let ψ : Fin N → Fin (dS * dA) → ℂ := fun α k =>
    if (e k).2 = j α then φ α (e k).1 else 0
  have hgram_eq : gramMat (fun α (p : Fin dS × Fin dA) => if p.2 = j α then φ α p.1 else 0) =
      gramMat ψ := by
    ext α β
    unfold gramMat crossGram
    simp only [Matrix.of_apply, dotProduct, Pi.star_apply, ψ]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hgram_eq]
  exact matrixPermanent_gram_nonneg ψ

/-- Total measurement probability `P(n₁, ..., n_M)` under the Hilbert–Schmidt prior (Eq. (21)):
`((d_S d_A - 1)! / (N + d_S d_A - 1)!) * per_{d_A}(A)`. -/
public noncomputable def totalProbHS (dS dA N : ℕ) (φ : Fin N → Fin dS → ℂ) : ℂ :=
  ((Nat.factorial (dS * dA - 1) : ℂ) / (Nat.factorial (N + dS * dA - 1) : ℂ)) *
    alphaPermanent (dA : ℂ) (gramMat φ)

/-- The `(N + 1) × (N + 1)` bordered Gram matrix `B^{(i, j)}` of Eq. (10):
top-left `N × N` block is `A_{α, β} = ⟨φ_α | φ_β⟩`, last column is `V^{(j)}_α = ⟨φ_α | e_j⟩`,
last row is `(V^{(i)})†_β = ⟨e_i | φ_β⟩`, and bottom-right entry is `δ_{i, j}`. -/
public def borderedGram {dS N : ℕ} (φ : Fin N → Fin dS → ℂ) (i j : Fin dS) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun r c =>
    Fin.lastCases
      (Fin.lastCases (if i = j then 1 else 0) (fun β => φ β i) c)
      (fun α => Fin.lastCases (star (φ α j)) (fun β => gramMat φ α β) c)
      r

/-- **Eq. (24)**: exact Bayesian posterior density matrix `ρ^{(S)}` under the Hilbert–Schmidt
prior with ancilla dimension `d_A`:
`(ρ^{(S)})_{i, j} = per_{d_A}(B^{(i, j)}) / ((N + d_S d_A) per_{d_A}(A))`. -/
public noncomputable def mixedPosterior {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ) :
    Matrix (Fin dS) (Fin dS) ℂ :=
  Matrix.of fun i j =>
    alphaPermanent (dA : ℂ) (borderedGram φ i j) /
      (((N + dS * dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ))

/-- **Eq. (9)**: exact Bayesian posterior density matrix `ρ` for a pure state (`d_A = 1`):
`ρ_{i, j} = per(B^{(i, j)}) / ((N + d) per(A))`. -/
public noncomputable def purePosterior {d N : ℕ} (φ : Fin N → Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    matrixPermanent (borderedGram φ i j) /
      (((N + d : ℕ) : ℂ) * matrixPermanent (gramMat φ))

/-- Eq. (24) reduces identically to Eq. (9) when `d_A = 1` (pure state). -/
public theorem mixedPosterior_one_eq_purePosterior {d N : ℕ} (φ : Fin N → Fin d → ℂ) :
    mixedPosterior 1 φ = purePosterior φ := by
  ext i j
  simp [mixedPosterior, purePosterior, alphaPermanent_one]

/-! ## Section 4: Cycle-glued `α`-permanent Laplace expansion, trace, and von Neumann limit -/

/-- Standard `(N - 1) × (N - 1)` minor `A(r | c)` obtained by deleting row `r` and column `c`. -/
public def deleteRowCol {ι : Type*} {R : Type*} (A : Matrix ι ι R) (r c : ι) :
    Matrix {i : ι // i ≠ r} {j : ι // j ≠ c} R :=
  Matrix.of fun i j => A i.1 j.1

/-- Cycle-glued `(N - 1) × (N - 1)` minor `M_{r, c}(A)` (for `r ≠ c`) used in the exact
`α`-permanent Laplace expansion: indexed by `{i : ι // i ≠ r}`, row `r` is deleted and column `c`
is replaced by column `r` (equivalently gluing `i → r → c` into `i → c`). -/
public def gluedMinor {ι : Type*} [DecidableEq ι] {R : Type*} (A : Matrix ι ι R) (r c : ι) :
    Matrix {i : ι // i ≠ r} {i : ι // i ≠ r} R :=
  Matrix.of fun i k => A i.1 (if k.1 = c then r else k.1)

/-- Removing a fixed point `p` from a permutation `τ` (`τ p = p`) decreases `permCycleCount`
by exactly `1`. -/
public theorem permCycleCount_removeFixed {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (τ : Equiv.Perm α) (hfix : τ p = p) :
    let σ : Equiv.Perm {x : α // x ≠ p} :=
      { toFun := fun x => ⟨τ x.1, fun h => x.2 (τ.injective (h.trans hfix.symm))⟩
        invFun := fun x => ⟨τ⁻¹ x.1, fun h => x.2 (by
          have : τ (τ⁻¹ x.1) = τ p := congrArg τ h
          simpa [hfix] using this)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (τ.symm_apply_apply x)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (τ.apply_symm_apply x) }
    permCycleCount τ = permCycleCount σ + 1 := by
  classical
  intro σ
  have hsame : ∀ x y : {x : α // x ≠ p}, σ.SameCycle x y ↔ τ.SameCycle x.1 y.1 := by
    intro x y
    have hpow : ∀ (n : ℤ) (z : {x : α // x ≠ p}), ((σ ^ n) z).1 = (τ ^ n) z.1 := by
      intro n z
      induction n using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
        rw [hsucc, _root_.zpow_add, zpow_one, _root_.zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact congrArg (⇑τ) ih
      | pred m ih =>
        have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
        rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, _root_.zpow_add, _root_.zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact congrArg (⇑(τ⁻¹)) ih
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (hpow k x).symm.trans (congrArg Subtype.val hk)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((hpow k x).trans hk)⟩
  have hnot_p : ∀ x : α, τ.SameCycle x p → x = p := by
    rintro x ⟨k, hk⟩
    have hpow_p : ∀ n : ℤ, (τ ^ n) p = p := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred m ih =>
        have hinv : τ⁻¹ p = p := by
          have := τ.symm_apply_apply p
          rwa [hfix] at this
        rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    have h1 : x = (τ ^ (-k)) ((τ ^ k) x) := by simp
    rw [h1, hk, hpow_p (-k)]
  unfold permCycleCount
  let e : Quotient (Equiv.Perm.SameCycle.setoid τ) ≃
      Option (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    { toFun := Quotient.lift
        (fun x => if hx : x = p then none else some (Quotient.mk _ ⟨x, hx⟩))
        (fun x y hxy => by
          by_cases hx : x = p
          · subst x
            have hy : y = p := hnot_p y hxy.symm
            simp [hy]
          · have hy : y ≠ p := fun hy => hx (hnot_p x (hy ▸ hxy))
            simp only [dite_eq_right hx, dite_eq_right hy]
            exact congrArg some (Quotient.sound ((hsame ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)))
      invFun := fun o =>
        match o with
        | none => Quotient.mk _ p
        | some q => Quotient.lift (fun x : {x : α // x ≠ p} => Quotient.mk _ x.1)
            (fun x y h => Quotient.sound ((hsame x y).mp h)) q
      left_inv := fun q => Quotient.inductionOn q fun x => by
        by_cases hx : x = p
        · subst x; simp
        · simp [hx]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some q => exact Quotient.inductionOn q fun ⟨x, hx⟩ => by simp [hx] }
  rw [Fintype.card_congr e, Fintype.card_option]

/-- Shortening a permutation `τ` at a non-fixed point `p` (`τ p ≠ p`) by gluing `τ⁻¹ p ↦ τ p`
yields a permutation `σ` on `{x // x ≠ p}` with the **exact same number of cycles**:
`permCycleCount τ = permCycleCount σ`. -/
public theorem permCycleCount_shorten {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (τ : Equiv.Perm α) (hmove : τ p ≠ p) :
    let σ : Equiv.Perm {x : α // x ≠ p} :=
      { toFun := fun x =>
          if h : τ x.1 = p then ⟨τ p, hmove⟩
          else ⟨τ x.1, h⟩
        invFun := fun y =>
          if h : τ⁻¹ y.1 = p then ⟨τ⁻¹ p, fun heq => hmove (by
            have := congrArg τ heq; simpa using this.symm)⟩
          else ⟨τ⁻¹ y.1, h⟩
        left_inv := fun ⟨x, hx⟩ => by
          by_cases h1 : τ x = p
          · simp only [dite_eq_left h1]
            have h2 : τ⁻¹ (τ p) = p := τ.symm_apply_apply p
            simp only [dite_eq_left h2]
            exact Subtype.ext (by change τ⁻¹ p = x; rw [← h1]; simp)
          · simp only [dite_eq_right h1]
            have h2 : τ⁻¹ (τ x) ≠ p := by simpa using hx
            simp only [dite_eq_right h2]
            exact Subtype.ext (τ.symm_apply_apply x)
        right_inv := fun ⟨y, hy⟩ => by
          by_cases h1 : τ⁻¹ y = p
          · simp only [dite_eq_left h1]
            have h2 : τ (τ⁻¹ p) = p := τ.apply_symm_apply p
            simp only [dite_eq_left h2]
            exact Subtype.ext (by change τ p = y; rw [← h1]; simp)
          · simp only [dite_eq_right h1]
            have h2 : τ (τ⁻¹ y) ≠ p := by simpa using hy
            simp only [dite_eq_right h2]
            exact Subtype.ext (τ.apply_symm_apply y) }
    permCycleCount τ = permCycleCount σ := by
  classical
  intro σ
  have hstep_to : ∀ x : {x : α // x ≠ p}, τ.SameCycle x.1 (σ x).1 := by
    intro ⟨x, hx⟩
    by_cases h1 : τ x = p
    · have : (σ ⟨x, hx⟩).1 = τ p := by simp [σ, h1]
      rw [this]
      refine ⟨(2 : ℤ), ?_⟩
      change (τ ^ (2 : ℤ)) x = τ p
      rw [show (2 : ℤ) = 1 + 1 by norm_num, _root_.zpow_add_one, zpow_one,
        Equiv.Perm.mul_apply, h1]
    · have : (σ ⟨x, hx⟩).1 = τ x := by simp [σ, h1]
      rw [this]
      exact ⟨(1 : ℤ), by simp⟩
  have hstep_inv : ∀ x : {x : α // x ≠ p}, τ.SameCycle x.1 (σ⁻¹ x).1 := by
    intro x
    have h := (hstep_to (σ⁻¹ x)).symm
    have hcancel : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    rwa [hcancel] at h
  have hsame : ∀ x y : {x : α // x ≠ p}, σ.SameCycle x y ↔ τ.SameCycle x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      have hpow : ∀ n : ℤ, τ.SameCycle x.1 ((σ ^ n) x).1 := by
        intro n
        induction n using Int.induction_on with
        | zero => exact Equiv.Perm.SameCycle.refl τ x.1
        | succ m ih =>
          have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
          rw [hsucc, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
          exact ih.trans (hstep_to _)
        | pred m ih =>
          have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
          rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
          exact ih.trans (hstep_inv _)
      simpa [hk] using hpow k
    · rintro ⟨k, hk⟩
      have hτ_step : ∀ (n : ℕ) (z : α), (hz : z ≠ p) → (hz' : (τ ^ n) z ≠ p) →
          σ.SameCycle ⟨z, hz⟩ ⟨(τ ^ n) z, hz'⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro z hz hz'
          match n with
          | 0 => exact Equiv.Perm.SameCycle.refl σ _
          | 1 =>
            have h1 : τ z ≠ p := by simpa using hz'
            have hσz : σ ⟨z, hz⟩ = ⟨τ z, h1⟩ := by simp [σ, h1]
            exact ⟨1, by simpa using hσz⟩
          | m + 2 =>
            by_cases h1 : τ z = p
            · have h2 : (τ ^ 2) z = τ p := by simp [pow_two, Equiv.Perm.mul_apply, h1]
              have hσz : σ ⟨z, hz⟩ = ⟨τ p, hmove⟩ := by simp [σ, h1]
              have hrem : (τ ^ m) (τ p) = (τ ^ (m + 2)) z := by
                rw [← h2, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
              have hnext : σ.SameCycle ⟨τ p, hmove⟩ ⟨(τ ^ (m + 2)) z, hz'⟩ := by
                have h := ih m (by omega) (τ p) hmove (by rwa [hrem])
                simpa [hrem] using h
              have hfirst : σ.SameCycle ⟨z, hz⟩ ⟨τ p, hmove⟩ := ⟨1, by simpa using hσz⟩
              exact hfirst.trans hnext
            · have hσz : σ ⟨z, hz⟩ = ⟨τ z, h1⟩ := by simp [σ, h1]
              have hrem : (τ ^ (m + 1)) (τ z) = (τ ^ (m + 2)) z := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ]
              have hnext : σ.SameCycle ⟨τ z, h1⟩ ⟨(τ ^ (m + 2)) z, hz'⟩ := by
                have h := ih (m + 1) (by omega) (τ z) h1 (by rwa [hrem])
                simpa [hrem] using h
              have hfirst : σ.SameCycle ⟨z, hz⟩ ⟨τ z, h1⟩ := ⟨1, by simpa using hσz⟩
              exact hfirst.trans hnext
      have hord : 0 < orderOf τ := orderOf_pos τ
      let m : ℕ := (k % (orderOf τ : ℤ)).toNat
      have hm_eq : (τ ^ m) x.1 = y.1 := by
        have hmod_nonneg : 0 ≤ k % (orderOf τ : ℤ) :=
          Int.emod_nonneg k (by exact_mod_cast hord.ne')
        have hm_z : (m : ℤ) = k % (orderOf τ : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        have hdiv : k = (orderOf τ : ℤ) * (k / (orderOf τ : ℤ)) + (m : ℤ) := by
          rw [hm_z]; exact (Int.mul_ediv_add_emod k (orderOf τ : ℤ)).symm
        have hpow_ord : τ ^ (orderOf τ : ℤ) = 1 := by
          exact_mod_cast pow_orderOf_eq_one τ
        have hzpow : τ ^ k = τ ^ (m : ℤ) := by
          conv_lhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hpow_ord, _root_.one_zpow, one_mul]
        rw [← zpow_natCast, ← hzpow, hk]
      have hres := hτ_step m x.1 x.2 (by rw [hm_eq]; exact y.2)
      simpa [hm_eq] using hres
  unfold permCycleCount
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    { toFun := Quotient.lift (fun x : {x : α // x ≠ p} => Quotient.mk _ x.1)
        (fun x y h => Quotient.sound ((hsame x y).mp h))
      invFun := Quotient.lift
        (fun x : α => if hx : x = p then Quotient.mk _ ⟨τ p, hmove⟩
                      else Quotient.mk _ ⟨x, hx⟩)
        (fun x y hxy => by
          by_cases hx : x = p <;> by_cases hy : y = p
          · simp [hx, hy]
          · subst x
            simp only [dite_eq_right hy]
            simp only [↓reduceDIte]
            apply Quotient.sound
            change σ.SameCycle _ _
            rw [hsame]
            have hstep1 : τ.SameCycle p (τ p) := ⟨1, by simp⟩
            exact hstep1.symm.trans hxy
          · subst y
            simp only [dite_eq_right hx]
            simp only [↓reduceDIte]
            apply Quotient.sound
            change σ.SameCycle _ _
            rw [hsame]
            have hstep1 : τ.SameCycle p (τ p) := ⟨1, by simp⟩
            exact hxy.trans hstep1
          · simp only [dite_eq_right hx, dite_eq_right hy]
            exact Quotient.sound ((hsame ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
      left_inv := fun q => Quotient.inductionOn q fun ⟨x, hx⟩ => by simp [hx]
      right_inv := fun q => Quotient.inductionOn q fun x => by
        by_cases hx : x = p
        · subst x
          simp only [Quotient.lift_mk, ↓reduceDIte]
          have hstep1 : τ.SameCycle p (τ p) := ⟨1, by simp⟩
          exact Quotient.sound hstep1.symm
        · simp [hx] }
  exact (Fintype.card_congr e).symm

/-- **Exact row-glued expansion of `alphaPermanent`** along row `r` (for any finite type `ι`):
`per_a(A) = a * A r r * per_a(A(r|r)) + ∑_{c ≠ r} A r c * per_a(gluedMinor A r c)`.
This is the true `α`-permanent generalization of the Laplace expansion. -/
public theorem alphaPermanent_row_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a : R) (A : Matrix ι ι R) (r : ι) :
    alphaPermanent a A =
      a * A r r * alphaPermanent a (deleteRowCol A r r) +
        ∑ c : ι, if c ≠ r then A r c * alphaPermanent a (gluedMinor A r c) else 0 := by
  classical
  unfold alphaPermanent
  -- Partition `Equiv.Perm ι` by `σ r = c`.
  have hpart :
      (∑ σ : Equiv.Perm ι, a ^ permCycleCount σ * ∏ i : ι, A i (σ i)) =
        ∑ c : ι, ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)).filter (fun σ => σ r = c),
          a ^ permCycleCount σ * ∏ i : ι, A i (σ i) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  congr 1
  · -- Fixed-point fiber `σ r = r`: bijection with `Equiv.Perm {i // i ≠ r}`.
    let f : {σ : Equiv.Perm ι // σ r = r} ≃ Equiv.Perm {i : ι // i ≠ r} :=
      { toFun := fun ⟨σ, hσ⟩ =>
          { toFun := fun x => ⟨σ x.1, fun h => x.2 (σ.injective (h.trans hσ.symm))⟩
            invFun := fun x => ⟨σ⁻¹ x.1, fun h => x.2 (by
              have := congrArg σ h; simpa [hσ] using this)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
        invFun := fun τ =>
          ⟨{ toFun := fun x => if hx : x = r then r else (τ ⟨x, hx⟩).1
             invFun := fun x => if hx : x = r then r else (τ⁻¹ ⟨x, hx⟩).1
             left_inv := fun x => by
               by_cases hx : x = r
               · simp [hx]
               · simp only [dite_eq_right hx]
                 have hne : (τ ⟨x, hx⟩).1 ≠ r := (τ ⟨x, hx⟩).2
                 simp only [dite_eq_right hne]
                 exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
             right_inv := fun x => by
               by_cases hx : x = r
               · simp [hx]
               · simp only [dite_eq_right hx]
                 have hne : (τ⁻¹ ⟨x, hx⟩).1 ≠ r := (τ⁻¹ ⟨x, hx⟩).2
                 simp only [dite_eq_right hne]
                 exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩) },
           by simp⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext x
          by_cases hx : x = r
          · subst hx; simp [hσ]
          · simp [hx]
        right_inv := fun τ => by
          ext ⟨x, hx⟩; simp [hx] }
    rw [Finset.mul_sum, Finset.sum_subtype (p := fun σ : Equiv.Perm ι => σ r = r)
      (Finset.univ.filter fun σ : Equiv.Perm ι => σ r = r) (fun σ => by simp)]
    refine Fintype.sum_equiv f _ _ fun ⟨σ, hσ⟩ => ?_
    have hcyc : permCycleCount σ = permCycleCount (f ⟨σ, hσ⟩) + 1 :=
      permCycleCount_removeFixed r σ hσ
    have hprod : ∏ i : ι, A i (σ i) =
        A r r * ∏ i : {i : ι // i ≠ r}, deleteRowCol A r r i (f ⟨σ, hσ⟩ i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), hσ]
      congr 1
      rw [Finset.prod_subtype (p := fun i : ι => i ≠ r) (Finset.univ.erase r) (fun i => by simp)]
      rfl
    rw [hcyc, hprod, pow_succ]
    ring
  · -- Off-diagonal fibers `c ≠ r`: bijection with `Equiv.Perm {i // i ≠ r}` via `shorten`.
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset ι).erase r = Finset.univ.filter (fun c : ι => c ≠ r) := by
      ext c; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcr : c ≠ r := (Finset.mem_filter.mp hc).2
    let f : {σ : Equiv.Perm ι // σ r = c} ≃ Equiv.Perm {i : ι // i ≠ r} :=
      { toFun := fun ⟨σ, hσ⟩ =>
          { toFun := fun x =>
              if h : σ x.1 = r then ⟨c, hcr⟩ else ⟨σ x.1, h⟩
            invFun := fun y =>
              if h : σ⁻¹ y.1 = r then ⟨σ⁻¹ r, fun heq => hcr (by
                have := congrArg σ heq; simpa [hσ] using this.symm)⟩
              else ⟨σ⁻¹ y.1, h⟩
            left_inv := fun ⟨x, hx⟩ => by
              by_cases h1 : σ x = r
              · simp only [dite_eq_left h1]
                have h2 : σ⁻¹ c = r := by rw [← hσ]; simp
                simp only [dite_eq_left h2]
                exact Subtype.ext (by change σ⁻¹ r = x; rw [← h1]; simp)
              · simp only [dite_eq_right h1]
                have h2 : σ⁻¹ (σ x) ≠ r := by simpa using hx
                simp only [dite_eq_right h2]
                exact Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨y, hy⟩ => by
              by_cases h1 : σ⁻¹ y = r
              · simp only [dite_eq_left h1]
                have h2 : σ (σ⁻¹ r) = r := σ.apply_symm_apply r
                simp only [dite_eq_left h2]
                exact Subtype.ext (by change c = y; rw [← hσ, ← h1]; simp)
              · simp only [dite_eq_right h1]
                have h2 : σ (σ⁻¹ y) ≠ r := by simpa using hy
                simp only [dite_eq_right h2]
                exact Subtype.ext (σ.apply_symm_apply y) }
        invFun := fun (τ : Equiv.Perm {i : ι // i ≠ r}) =>
          ⟨{ toFun := fun x =>
               if hx : x = r then c
               else if (τ ⟨x, hx⟩).1 = c then r else (τ ⟨x, hx⟩).1
             invFun := fun y =>
               if hy : y = c then r
               else if hyr : y = r then (τ⁻¹ ⟨c, hcr⟩).1
               else (τ⁻¹ ⟨y, hyr⟩).1
             left_inv := fun x => by
               by_cases hx : x = r
               · subst x; simp
               · simp only [dite_eq_right hx]
                 by_cases htc : (τ ⟨x, hx⟩).1 = c
                 · simp only [ite_eq_left htc, dite_eq_right hcr.symm, ↓reduceDIte]
                   have hsub : τ ⟨x, hx⟩ = ⟨c, hcr⟩ := Subtype.ext htc
                   have := congrArg (⇑(τ⁻¹)) hsub
                   simpa using (congrArg Subtype.val this).symm
                 · have htr : (τ ⟨x, hx⟩).1 ≠ r := (τ ⟨x, hx⟩).2
                   simp only [ite_eq_right htc, dite_eq_right htc, dite_eq_right htr]
                   exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
             right_inv := fun y => by
               by_cases hyc : y = c
               · subst y; simp
               · simp only [dite_eq_right hyc]
                 by_cases hyr : y = r
                 · subst y
                   simp only [↓reduceDIte, dite_eq_right (τ⁻¹ ⟨c, hcr⟩).2]
                   simp
                 · simp only [dite_eq_right hyr, dite_eq_right (τ⁻¹ ⟨y, hyr⟩).2]
                   simp [hyc] },
           by simp⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext x
          dsimp only [Equiv.coe_fn_mk]
          by_cases hx : x = r
          · subst x; simp [hσ]
          · simp only [dite_eq_right hx]
            by_cases hsr : σ x = r
            · simp [hsr]
            · have hsc : σ x ≠ c := fun h => hx (σ.injective (h.trans hσ.symm))
              simp [hsr, hsc]
        right_inv := fun τ => by
          ext ⟨x, hx⟩
          simp only [Equiv.coe_fn_mk, dite_eq_right hx]
          by_cases htc : (τ ⟨x, hx⟩).1 = c
          · simp [htc]
          · have htr : (τ ⟨x, hx⟩).1 ≠ r := (τ ⟨x, hx⟩).2
            simp [htc, htr] }
    rw [Finset.mul_sum, Finset.sum_subtype (p := fun σ : Equiv.Perm ι => σ r = c)
      (Finset.univ.filter fun σ : Equiv.Perm ι => σ r = c) (fun σ => by simp)]
    refine Fintype.sum_equiv f _ _ fun ⟨σ, hσ⟩ => ?_
    have hcyc : permCycleCount σ = permCycleCount (f ⟨σ, hσ⟩) := by
      have h := permCycleCount_shorten r σ (hσ.symm ▸ hcr)
      convert h using 2
      ext ⟨x, hx⟩
      by_cases h1 : σ x = r <;> simp [f, h1, hσ]
    have hprod : ∏ i : ι, A i (σ i) =
        A r c * ∏ i : {i : ι // i ≠ r}, gluedMinor A r c i (f ⟨σ, hσ⟩ i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), hσ]
      congr 1
      rw [Finset.prod_subtype (p := fun i : ι => i ≠ r) (Finset.univ.erase r) (fun i => by simp)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp only [gluedMinor, Matrix.of_apply, f, Equiv.coe_fn_mk]
      by_cases h1 : σ i = r
      · simp [h1]
      · have h2 : σ i ≠ c := fun h => hi (σ.injective (h.trans hσ.symm))
        simp [h1, h2]
    rw [hcyc, hprod]
    ring

/-- Transpose invariance of `alphaPermanent`: `per_a(Aᵀ) = per_a(A)`. -/
public theorem alphaPermanent_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a : R) (A : Matrix ι ι R) :
    alphaPermanent a Aᵀ = alphaPermanent a A := by
  unfold alphaPermanent
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun σ => ?_
  change a ^ permCycleCount σ * ∏ i : ι, Aᵀ i (σ i) =
    a ^ permCycleCount σ⁻¹ * ∏ i : ι, A i (σ⁻¹ i)
  rw [permCycleCount_inv σ]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [Matrix.transpose_apply]

/-- **Repaired exact bordered `α`-permanent Laplace expansion** (correcting Appendix B, Eq. (B.4)
and Sec. 4, Eq. (25)): for any `(N + 1) × (N + 1)` matrix `B` with top-left `N × N` block `A`,
`per_a(B) = a B_{N,N} per_a(A) + ∑_r a B_{r,N} B_{N,r} per_a(A(r|r)) + ∑_{r ≠ c} B_{r,N} B_{N,c} per_a(gluedMinor A r c)`. -/
public theorem alphaPermanent_bordered_expansion {N : ℕ} {R : Type*} [CommRing R]
    (a : R) (B : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    let A : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => B i.castSucc j.castSucc
    alphaPermanent a B =
      a * B (Fin.last N) (Fin.last N) * alphaPermanent a A +
      ∑ r : Fin N, a * B r.castSucc (Fin.last N) * B (Fin.last N) r.castSucc *
        alphaPermanent a (deleteRowCol A r r) +
      ∑ r : Fin N, ∑ c : Fin N,
        if r ≠ c then
          B r.castSucc (Fin.last N) * B (Fin.last N) c.castSucc *
            alphaPermanent a (gluedMinor A r c)
        else 0 := by
  classical
  intro A
  -- Expand along the last row `Fin.last N` via `alphaPermanent_row_expansion`.
  rw [alphaPermanent_row_expansion a B (Fin.last N)]
  -- Identify `{i : Fin (N+1) // i ≠ Fin.last N} ≃ Fin N` via `Fin.castSucc`.
  let e : Fin N ≃ {i : Fin (N + 1) // i ≠ Fin.last N} :=
    { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun i => i.1.castPred i.2
      left_inv := fun i => Fin.castPred_castSucc
      right_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.castSucc_castPred i hi) }
  have hdiag : alphaPermanent a (deleteRowCol B (Fin.last N) (Fin.last N)) = alphaPermanent a A := by
    rw [← alphaPermanent_submatrix_equiv a (deleteRowCol B (Fin.last N) (Fin.last N)) e]
    rfl
  rw [hdiag]
  -- Evaluate the off-diagonal sum over `c : Fin (N+1)` with `c ≠ Fin.last N`.
  have hoff :
      (∑ c : Fin (N + 1),
          if c ≠ Fin.last N then
            B (Fin.last N) c * alphaPermanent a (gluedMinor B (Fin.last N) c)
          else 0) =
        ∑ c : Fin N, B (Fin.last N) c.castSucc *
          alphaPermanent a (Matrix.of fun i j : Fin N =>
            if j = c then B i.castSucc (Fin.last N) else A i j) := by
    rw [Fin.sum_univ_castSucc]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_left (Fin.castSucc_ne_last c)]
    congr 1
    rw [← alphaPermanent_submatrix_equiv a (gluedMinor B (Fin.last N) c.castSucc) e]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, gluedMinor, Matrix.of_apply, e, Equiv.coe_fn_mk, A,
      Fin.castSucc_inj]
    by_cases hj : j = c <;> simp [hj]
  rw [hoff]
  -- For each `c : Fin N`, expand the column-`c`-replaced matrix along column `c` (via transpose + row expansion)!
  have hcol : ∀ c : Fin N,
      alphaPermanent a (Matrix.of fun i j : Fin N =>
        if j = c then B i.castSucc (Fin.last N) else A i j) =
      a * B c.castSucc (Fin.last N) * alphaPermanent a (deleteRowCol A c c) +
      ∑ r : Fin N, if r ≠ c then
        B r.castSucc (Fin.last N) * alphaPermanent a (gluedMinor A r c) else 0 := by
    intro c
    set M : Matrix (Fin N) (Fin N) R :=
      Matrix.of fun i j : Fin N => if j = c then B i.castSucc (Fin.last N) else A i j
    rw [← alphaPermanent_transpose a M, alphaPermanent_row_expansion a Mᵀ c]
    have hdiag_c : deleteRowCol Mᵀ c c = (deleteRowCol A c c)ᵀ := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [deleteRowCol, M, hi]
    have hMcc : Mᵀ c c = B c.castSucc (Fin.last N) := by simp [M]
    rw [hMcc, hdiag_c, alphaPermanent_transpose]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrc : r ≠ c
    · rw [ite_eq_left hrc, ite_eq_left hrc]
      have hMcr : Mᵀ c r = B r.castSucc (Fin.last N) := by simp [M]
      rw [hMcr]
      congr 1
      -- Show `per_a(gluedMinor Mᵀ c r) = per_a(gluedMinor A r c)` via transpose + swap-index equivalence!
      rw [← alphaPermanent_transpose a (gluedMinor Mᵀ c r)]
      let f : {i : Fin N // i ≠ r} ≃ {j : Fin N // j ≠ c} :=
        { toFun := fun i =>
            if h : i.1 = c then ⟨r, hrc⟩ else ⟨i.1, h⟩
          invFun := fun j =>
            if h : j.1 = r then ⟨c, hrc.symm⟩ else ⟨j.1, h⟩
          left_inv := fun ⟨i, hi⟩ => by
            by_cases h : i = c
            · subst h; simp
            · simp [h, hi]
          right_inv := fun ⟨j, hj⟩ => by
            by_cases h : j = r
            · subst h; simp
            · simp [h, hj] }
      rw [← alphaPermanent_submatrix_equiv a (gluedMinor Mᵀ c r)ᵀ f]
      congr 1
      ext ⟨i, hi⟩ ⟨k, hk⟩
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, gluedMinor, Matrix.of_apply,
        M, f, Equiv.coe_fn_mk]
      by_cases hic : i = c <;> by_cases hkc : k = c
      · simp [hic, hkc, hrc]
      · simp [hic, hkc]
      · simp [hic, hkc, hrc, hi]
      · simp [hic, hkc, hi]
    · simp [hrc]
  simp_rw [hcol, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hrc : r ≠ c
    · simp [hrc]; ring
    · simp [hrc]

/-- At `a = 1`, `per₁(gluedMinor A r c) = per₁(deleteRowCol A r c)` (since `per₁` is invariant
under arbitrary column permutations, explaining why Eq. (11) holds for pure states while Eq. (25)
breaks for `d_A ≥ 2` and `N ≥ 3`). -/
public theorem matrixPermanent_gluedMinor_eq_deleteRowCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (A : Matrix ι ι R) {r c : ι} (hrc : r ≠ c) :
    matrixPermanent (gluedMinor A r c) =
      ∑ σ : {i : ι // i ≠ r} ≃ {j : ι // j ≠ c}, ∏ i : {i : ι // i ≠ r}, A i.1 (σ i).1 := by
  unfold matrixPermanent
  let colEquiv : {i : ι // i ≠ r} ≃ {j : ι // j ≠ c} :=
    { toFun := fun k => if h : k.1 = c then ⟨r, hrc⟩ else ⟨k.1, h⟩
      invFun := fun j => if h : j.1 = r then ⟨c, hrc.symm⟩ else ⟨j.1, h⟩
      left_inv := fun ⟨k, hk⟩ => by by_cases h : k = c <;> simp [h, hk]
      right_inv := fun ⟨j, hj⟩ => by by_cases h : j = r <;> simp [h, hj] }
  let permEquiv : Equiv.Perm {i : ι // i ≠ r} ≃ ({i : ι // i ≠ r} ≃ {j : ι // j ≠ c}) :=
    { toFun := fun σ => σ.trans colEquiv
      invFun := fun τ => τ.trans colEquiv.symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  refine Fintype.sum_equiv permEquiv _ _ fun σ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [gluedMinor, Matrix.of_apply, permEquiv, colEquiv, Equiv.coe_fn_mk, Equiv.trans_apply]
  split_ifs <;> rfl

/-- **Repaired Eq. (25)**: exact cycle-glued Laplace expansion of the mixed-state posterior
`mixedPosterior dA φ` (Eq. (24)) for all `N, d_S, d_A`. -/
public theorem mixedPosterior_repaired_laplace_expansion {dS N : ℕ} (dA : ℕ)
    (φ : Fin N → Fin dS → ℂ) (i j : Fin dS) :
    mixedPosterior dA φ i j =
      ((dA : ℂ) * (if i = j then 1 else 0) * alphaPermanent (dA : ℂ) (gramMat φ) +
       ∑ r : Fin N, (dA : ℂ) * star (φ r j) * φ r i *
         alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) +
       ∑ r : Fin N, ∑ c : Fin N,
         if r ≠ c then
           star (φ r j) * φ c i * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
         else 0) /
      (((N + dS * dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ)) := by
  unfold mixedPosterior
  simp only [Matrix.of_apply]
  congr 1
  have hexp := alphaPermanent_bordered_expansion (dA : ℂ) (borderedGram φ i j)
  have hA : (Matrix.of fun α β : Fin N => borderedGram φ i j α.castSucc β.castSucc) = gramMat φ := by
    ext α β; simp [borderedGram]
  have hlast : borderedGram φ i j (Fin.last N) (Fin.last N) = if i = j then 1 else 0 := by
    simp [borderedGram]
  have hcol : ∀ r : Fin N, borderedGram φ i j r.castSucc (Fin.last N) = star (φ r j) := by
    intro r; simp [borderedGram]
  have hrow : ∀ c : Fin N, borderedGram φ i j (Fin.last N) c.castSucc = φ c i := by
    intro c; simp [borderedGram]
  simpa [hA, hlast, hcol, hrow] using hexp

/-- **Unit trace of `mixedPosterior` (Eq. (24))**: `Tr(ρ^{(S)}) = 1` for all `N, d_S, d_A`
whenever `per_{d_A}(A) ≠ 0` and `N + d_S d_A ≠ 0`. -/
public theorem mixedPosterior_trace {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ)
    (hND : N + dS * dA ≠ 0) (hper : alphaPermanent (dA : ℂ) (gramMat φ) ≠ 0) :
    (mixedPosterior dA φ).trace = 1 := by
  have hNDc : ((N + dS * dA : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hND
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, mixedPosterior_repaired_laplace_expansion]
  rw [← Finset.sum_div]
  have hnum :
      (∑ i : Fin dS,
        ((dA : ℂ) * (if i = i then (1 : ℂ) else 0) * alphaPermanent (dA : ℂ) (gramMat φ) +
         ∑ r : Fin N, (dA : ℂ) * star (φ r i) * φ r i *
           alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) +
         ∑ r : Fin N, ∑ c : Fin N,
           if r ≠ c then
             star (φ r i) * φ c i * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
           else 0)) =
        ((N + dS * dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ) := by
    simp only [ite_true, mul_one, Finset.sum_add_distrib]
    have h1 : (∑ _i : Fin dS, (dA : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ)) =
        ((dS * dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h2 :
        (∑ i : Fin dS, ∑ r : Fin N, (dA : ℂ) * star (φ r i) * φ r i *
            alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) +
        (∑ i : Fin dS, ∑ r : Fin N, ∑ c : Fin N,
            if r ≠ c then
              star (φ r i) * φ c i * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
            else 0) =
        (N : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ) := by
      have ha :
          (∑ i : Fin dS, ∑ r : Fin N, (dA : ℂ) * star (φ r i) * φ r i *
              alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) =
            ∑ r : Fin N, (dA : ℂ) * gramMat φ r r *
              alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdot : gramMat φ r r = ∑ i : Fin dS, star (φ r i) * φ r i := rfl
        rw [hdot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hb :
          (∑ i : Fin dS, ∑ r : Fin N, ∑ c : Fin N,
              if r ≠ c then
                star (φ r i) * φ c i * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
              else 0) =
            ∑ r : Fin N, ∑ c : Fin N,
              if c ≠ r then gramMat φ r c * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hrc : r ≠ c
        · have hcr : c ≠ r := hrc.symm
          simp_rw [ite_eq_left hrc]
          rw [ite_eq_left hcr]
          have hdot : gramMat φ r c = ∑ i : Fin dS, star (φ r i) * φ c i := rfl
          rw [hdot, Finset.sum_mul]
        · have hcr : ¬ c ≠ r := fun h => hrc h.symm
          simp [hrc, hcr]
      rw [ha, hb, ← Finset.sum_add_distrib]
      have hrow_eq : ∀ r : Fin N,
          (dA : ℂ) * gramMat φ r r * alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) +
            ∑ c : Fin N,
              (if c ≠ r then gramMat φ r c * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
               else 0) = alphaPermanent (dA : ℂ) (gramMat φ) :=
        fun r => (alphaPermanent_row_expansion (dA : ℂ) (gramMat φ) r).symm
      simp_rw [hrow_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, add_assoc, h2]
    push_cast
    ring
  simp only [ite_true] at hnum ⊢
  rw [hnum]
  exact div_self (mul_ne_zero hNDc hper)

/-- **Unit trace of `purePosterior` (Eq. (9) & Eq. (12))**: `Tr(ρ) = 1` for all `N, d` whenever
`per(A) ≠ 0` and `N + d ≠ 0`. -/
public theorem purePosterior_trace {d N : ℕ} (φ : Fin N → Fin d → ℂ)
    (hNd : N + d ≠ 0) (hper : matrixPermanent (gramMat φ) ≠ 0) :
    (purePosterior φ).trace = 1 := by
  rw [← mixedPosterior_one_eq_purePosterior]
  exact mixedPosterior_trace 1 φ (by simpa using hNd) (by simpa [alphaPermanent_one] using hper)

/-- Hermiticity of `mixedPosterior dA φ` (Eq. (24)): `(ρ^{(S)})† = ρ^{(S)}`. -/
public theorem mixedPosterior_isHermitian {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ) :
    (mixedPosterior dA φ).IsHermitian := by
  have hstar_gram : ∀ r c : Fin N, star (gramMat φ c r) = gramMat φ r c := by
    intro r c
    simp [gramMat, crossGram, dotProduct, star_sum, mul_comm]
  have hstar_per : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      star (alphaPermanent (dA : ℂ) M) = alphaPermanent (dA : ℂ) Mᴴ := by
    intro n M
    rw [← alphaPermanent_transpose (dA : ℂ) Mᴴ]
    unfold alphaPermanent
    simp only [star_sum, star_mul', star_pow, star_prod, Complex.star_def, Complex.conj_natCast,
      Matrix.transpose_apply, Matrix.conjTranspose_apply]
  have hA_H : (gramMat φ)ᴴ = gramMat φ := by
    ext r c; simp [Matrix.conjTranspose_apply, hstar_gram]
  have hB_H : ∀ i j : Fin dS, (borderedGram φ j i)ᴴ = borderedGram φ i j := by
    intro i j
    ext r c
    refine Fin.lastCases ?_ (fun α => ?_) r <;> refine Fin.lastCases ?_ (fun β => ?_) c
    · simp only [Matrix.conjTranspose_apply, borderedGram, Matrix.of_apply, Fin.lastCases_last]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    · simp [Matrix.conjTranspose_apply, borderedGram]
    · simp [Matrix.conjTranspose_apply, borderedGram]
    · simp [Matrix.conjTranspose_apply, borderedGram, hstar_gram]
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, mixedPosterior, Matrix.of_apply, star_div₀, star_mul',
    hstar_per, hB_H, hA_H]
  have hcast_star : star (((N + dS * dA : ℕ) : ℂ)) = ((N + dS * dA : ℕ) : ℂ) := by simp
  rw [hcast_star, mul_comm]

/-- **Eq. (11) & Appendix A Eqs. (A.1)–(A.3)**: exact pure-state Laplace expansion of
`purePosterior φ`:
`ρ_{i, j} = (δ_{i, j} per(A) + ∑_{r, c} ⟨φ_r | e_j⟩ ⟨e_i | φ_c⟩ per(A(r|c))) / ((N + d) per(A))`. -/
public theorem purePosterior_laplace_expansion {d N : ℕ} (φ : Fin N → Fin d → ℂ) (i j : Fin d) :
    purePosterior φ i j =
      ((if i = j then (1 : ℂ) else 0) * matrixPermanent (gramMat φ) +
       ∑ r : Fin N, ∑ c : Fin N,
         star (φ r j) * φ c i *
           (∑ σ : {a : Fin N // a ≠ r} ≃ {b : Fin N // b ≠ c},
             ∏ a : {a : Fin N // a ≠ r}, gramMat φ a.1 (σ a).1)) /
      (((N + d : ℕ) : ℂ) * matrixPermanent (gramMat φ)) := by
  rw [← mixedPosterior_one_eq_purePosterior, mixedPosterior_repaired_laplace_expansion]
  simp only [Nat.cast_one, one_mul, mul_one, alphaPermanent_one]
  congr 1
  rw [add_assoc]
  congr 1
  have hdiag : ∀ r : Fin N,
      matrixPermanent (deleteRowCol (gramMat φ) r r) =
        ∑ σ : {a : Fin N // a ≠ r} ≃ {b : Fin N // b ≠ r},
          ∏ a : {a : Fin N // a ≠ r}, gramMat φ a.1 (σ a).1 := fun _ => rfl
  have hsplit :
      (∑ r : Fin N, ∑ c : Fin N,
          star (φ r j) * φ c i *
            (∑ σ : {a : Fin N // a ≠ r} ≃ {b : Fin N // b ≠ c},
              ∏ a : {a : Fin N // a ≠ r}, gramMat φ a.1 (σ a).1)) =
        (∑ r : Fin N, star (φ r j) * φ r i * matrixPermanent (deleteRowCol (gramMat φ) r r)) +
        (∑ r : Fin N, ∑ c : Fin N,
          if r ≠ c then star (φ r j) * φ c i * matrixPermanent (gluedMinor (gramMat φ) r c)
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag r]
    congr 1
    rw [← Finset.sum_filter]
    have her : (Finset.univ : Finset (Fin N)).erase r =
        Finset.univ.filter fun c : Fin N => r ≠ c := by
      ext c; simp [ne_comm]
    rw [her]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hrc : r ≠ c := (Finset.mem_filter.mp hc).2
    rw [matrixPermanent_gluedMinor_eq_deleteRowCol (gramMat φ) hrc]
  exact hsplit.symm

/-- **Positive semidefiniteness of `mixedPosterior dA φ` (Eq. (24))** (and hence `purePosterior`
Eq. (9) at `d_A = 1`): whenever `0 < per_{d_A}(A)` and `N + d_S d_A > 0`, the exact posterior
density matrix `mixedPosterior dA φ` is positive semidefinite. -/
public theorem mixedPosterior_posSemidef {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ)
    (hND : 0 < N + dS * dA)
    (hper_pos : 0 < (alphaPermanent (dA : ℂ) (gramMat φ)).re) :
    (mixedPosterior dA φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨mixedPosterior_isHermitian dA φ, fun v => ?_⟩
  have hbilin :
      (∑ i : Fin dS, ∑ j : Fin dS,
          star (v i) * alphaPermanent (dA : ℂ) (borderedGram φ i j) * v j) =
        alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v)) := by
    have hsnoc_exp := alphaPermanent_bordered_expansion (dA : ℂ) (gramMat (Fin.snoc φ v))
    have hA_eq :
        (Matrix.of fun α β : Fin N => gramMat (Fin.snoc φ v) α.castSucc β.castSucc) = gramMat φ := by
      ext α β; simp [gramMat, crossGram]
    have hlast : gramMat (Fin.snoc φ v) (Fin.last N) (Fin.last N) =
        ∑ i : Fin dS, star (v i) * v i := by
      simp [gramMat, crossGram, dotProduct]
    have hcol : ∀ r : Fin N, gramMat (Fin.snoc φ v) r.castSucc (Fin.last N) =
        ∑ j : Fin dS, star (φ r j) * v j := by
      intro r; simp [gramMat, crossGram, dotProduct]
    have hrow : ∀ c : Fin N, gramMat (Fin.snoc φ v) (Fin.last N) c.castSucc =
        ∑ i : Fin dS, star (v i) * φ c i := by
      intro c; simp [gramMat, crossGram, dotProduct]
    have hB_exp : ∀ i j : Fin dS,
        alphaPermanent (dA : ℂ) (borderedGram φ i j) =
          (dA : ℂ) * (if i = j then 1 else 0) * alphaPermanent (dA : ℂ) (gramMat φ) +
          ∑ r : Fin N, (dA : ℂ) * star (φ r j) * φ r i *
            alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) +
          ∑ r : Fin N, ∑ c : Fin N,
            if r ≠ c then
              star (φ r j) * φ c i * alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
            else 0 := by
      intro i j
      have h := alphaPermanent_bordered_expansion (dA : ℂ) (borderedGram φ i j)
      have hA' : (Matrix.of fun α β : Fin N => borderedGram φ i j α.castSucc β.castSucc) = gramMat φ := by
        ext α β; simp [borderedGram]
      have hlast' : borderedGram φ i j (Fin.last N) (Fin.last N) = if i = j then 1 else 0 := by
        simp [borderedGram]
      have hcol' : ∀ r : Fin N, borderedGram φ i j r.castSucc (Fin.last N) = star (φ r j) := by
        intro r; simp [borderedGram]
      have hrow' : ∀ c : Fin N, borderedGram φ i j (Fin.last N) c.castSucc = φ c i := by
        intro c; simp [borderedGram]
      simpa [hA', hlast', hcol', hrow'] using h
    simp_rw [hB_exp, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsnoc_exp]
    simp only [hA_eq, hlast, hcol, hrow]
    congr 1
    · congr 1
      · calc
          ∑ i : Fin dS, ∑ j : Fin dS,
              star (v i) * ((dA : ℂ) * (if i = j then 1 else 0) *
                alphaPermanent (dA : ℂ) (gramMat φ)) * v j
              = ∑ i : Fin dS, star (v i) * ((dA : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ)) * v i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Ne.symm hji]
                · intro h; exact (h (Finset.mem_univ i)).elim
          _ = (dA : ℂ) * (∑ i : Fin dS, star (v i) * v i) * alphaPermanent (dA : ℂ) (gramMat φ) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
      · have hprod_ij : ∀ r : Fin N,
            (∑ i : Fin dS, ∑ j : Fin dS,
                star (v i) * ((dA : ℂ) * star (φ r j) * φ r i *
                  alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) * v j) =
              (dA : ℂ) * (∑ j : Fin dS, star (φ r j) * v j) * (∑ i : Fin dS, star (v i) * φ r i) *
                alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r) := by
          intro r
          symm
          calc
            (dA : ℂ) * (∑ j : Fin dS, star (φ r j) * v j) * (∑ i : Fin dS, star (v i) * φ r i) *
                alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)
                = ∑ i : Fin dS, ((dA : ℂ) * (∑ j : Fin dS, star (φ r j) * v j) *
                    (star (v i) * φ r i) *
                    alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ i : Fin dS, ∑ j : Fin dS,
                  star (v i) * ((dA : ℂ) * star (φ r j) * φ r i *
                    alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) * v j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
        calc
          ∑ i : Fin dS, ∑ j : Fin dS,
              star (v i) * (∑ r : Fin N, (dA : ℂ) * star (φ r j) * φ r i *
                alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) * v j
              = ∑ r : Fin N, ∑ i : Fin dS, ∑ j : Fin dS,
                  star (v i) * ((dA : ℂ) * star (φ r j) * φ r i *
                    alphaPermanent (dA : ℂ) (deleteRowCol (gramMat φ) r r)) * v j := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext j
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun r _ => hprod_ij r
    · have hprod_rc : ∀ r c : Fin N,
          (∑ i : Fin dS, ∑ j : Fin dS,
              star (v i) * (if r ≠ c then star (φ r j) * φ c i *
                alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c) else 0) * v j) =
            if r ≠ c then
              (∑ j : Fin dS, star (φ r j) * v j) * (∑ i : Fin dS, star (v i) * φ c i) *
                alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
            else 0 := by
        intro r c
        by_cases hrc : r ≠ c
        · simp_rw [ite_eq_left hrc]
          symm
          calc
            (∑ j : Fin dS, star (φ r j) * v j) * (∑ i : Fin dS, star (v i) * φ c i) *
                alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)
                = ∑ i : Fin dS, ((∑ j : Fin dS, star (φ r j) * v j) *
                    (star (v i) * φ c i) *
                    alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ i : Fin dS, ∑ j : Fin dS,
                  star (v i) * (star (φ r j) * φ c i *
                    alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c)) * v j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
        · simp [hrc]
      calc
        ∑ i : Fin dS, ∑ j : Fin dS,
            star (v i) * (∑ r : Fin N, ∑ c : Fin N,
              if r ≠ c then star (φ r j) * φ c i *
                alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c) else 0) * v j
            = ∑ r : Fin N, ∑ c : Fin N, ∑ i : Fin dS, ∑ j : Fin dS,
                star (v i) * (if r ≠ c then star (φ r j) * φ c i *
                  alphaPermanent (dA : ℂ) (gluedMinor (gramMat φ) r c) else 0) * v j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              -- Pull `r` then `c` out past `i, j`:
              have hpull1 : ∀ (f : Fin dS → Fin dS → Fin N → Fin N → ℂ),
                  (∑ i, ∑ j, ∑ r, ∑ c, f i j r c) = ∑ r, ∑ c, ∑ i, ∑ j, f i j r c := by
                intro f
                calc
                  (∑ i, ∑ j, ∑ r, ∑ c, f i j r c)
                      = ∑ i, ∑ r, ∑ j, ∑ c, f i j r c :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ r, ∑ i, ∑ j, ∑ c, f i j r c := Finset.sum_comm
                  _ = ∑ r, ∑ i, ∑ c, ∑ j, f i j r c :=
                        Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ r, ∑ c, ∑ i, ∑ j, f i j r c :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact hpull1 _
        _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => hprod_rc r c
  have hquad :
      star v ⬝ᵥ (mixedPosterior dA φ).mulVec v =
        alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v)) /
          (((N + dS * dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ)) := by
    rw [← hbilin, dotProduct]
    simp only [Matrix.mulVec, dotProduct, mixedPosterior, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  have hnum_nonneg : 0 ≤ alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v)) :=
    alphaPermanent_gram_nonneg dA (Fin.snoc φ v)
  have hper_nonneg : 0 ≤ alphaPermanent (dA : ℂ) (gramMat φ) :=
    alphaPermanent_gram_nonneg dA φ
  have hper_im : (alphaPermanent (dA : ℂ) (gramMat φ)).im = 0 :=
    (Complex.nonneg_iff.mp hper_nonneg).2.symm
  have hper_real : alphaPermanent (dA : ℂ) (gramMat φ) =
      ((alphaPermanent (dA : ℂ) (gramMat φ)).re : ℂ) := Complex.ext rfl hper_im
  have hnum_im : (alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v))).im = 0 :=
    (Complex.nonneg_iff.mp hnum_nonneg).2.symm
  have hnum_re : 0 ≤ (alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v))).re :=
    (Complex.nonneg_iff.mp hnum_nonneg).1
  have hnum_real : alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v)) =
      ((alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v))).re : ℂ) := Complex.ext rfl hnum_im
  rw [hnum_real, hper_real]
  have hden_pos : (0 : ℝ) < ((N + dS * dA : ℕ) : ℝ) * (alphaPermanent (dA : ℂ) (gramMat φ)).re :=
    mul_pos (Nat.cast_pos.mpr hND) hper_pos
  have hcast :
      ((alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v))).re : ℂ) /
        (((N + dS * dA : ℕ) : ℂ) * ((alphaPermanent (dA : ℂ) (gramMat φ)).re : ℂ)) =
      (((alphaPermanent (dA : ℂ) (gramMat (Fin.snoc φ v))).re /
        (((N + dS * dA : ℕ) : ℝ) * (alphaPermanent (dA : ℂ) (gramMat φ)).re) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  exact_mod_cast div_nonneg hnum_re hden_pos.le

/-- Rescaling invariance of `mixedPosterior` (Sec. 3, p. 6): scaling every outcome vector
`|φ_α⟩ ↦ λ_α |φ_α⟩` by nonzero complex scalars `λ_α ≠ 0` leaves `mixedPosterior dA φ` unchanged. -/
public theorem mixedPosterior_rescale {dS N : ℕ} (dA : ℕ) (φ : Fin N → Fin dS → ℂ)
    (lam : Fin N → ℂ) (hlam : ∀ α, lam α ≠ 0) :
    mixedPosterior dA (fun α a => lam α * φ α a) = mixedPosterior dA φ := by
  have hscaleA : gramMat (fun α a => lam α * φ α a) =
      Matrix.of fun α β => star (lam α) * lam β * gramMat φ α β := by
    ext α β
    simp only [gramMat, crossGram, Matrix.of_apply, dotProduct, Pi.star_apply, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  let lam' : Fin (N + 1) → ℂ := Fin.snoc (α := fun _ => ℂ) lam 1
  have hscaleB : ∀ i j : Fin dS,
      borderedGram (fun α a => lam α * φ α a) i j =
        Matrix.of fun r c =>
          star (lam' r) * lam' c * borderedGram φ i j r c := by
    intro i j
    ext r c
    refine Fin.lastCases ?_ (fun α => ?_) r <;> refine Fin.lastCases ?_ (fun β => ?_) c
    · simp [borderedGram, lam']
    · simp [borderedGram, lam']
    · simp [borderedGram, lam']
    · simp only [borderedGram, Matrix.of_apply, Fin.lastCases_castSucc, lam', Fin.snoc_castSucc]
      have := congrArg (fun M => M α β) hscaleA
      simpa using this
  have hprod_ne : (∏ α : Fin N, star (lam α) * lam α) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ =>
      mul_ne_zero (star_ne_zero.mpr (hlam α)) (hlam α)
  have hprod_snoc :
      (∏ r : Fin (N + 1), star (lam' r) * lam' r) =
        ∏ α : Fin N, star (lam α) * lam α := by
    rw [Fin.prod_univ_castSucc]
    simp [lam']
  ext i j
  simp only [mixedPosterior, Matrix.of_apply, hscaleA, hscaleB, alphaPermanent_scale_rows_cols,
    hprod_snoc]
  by_cases hper : alphaPermanent (dA : ℂ) (gramMat φ) = 0
  · simp [hper]
  · by_cases hND : ((N + dS * dA : ℕ) : ℂ) = 0
    · simp [hND]
    · field_simp [hprod_ne, hper, hND]

/-- All-ones `n × n` matrix `J_n` (Gram matrix of `n` identical unit vectors). -/
public def onesMat (n : ℕ) {R : Type*} [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

/-- **Repaired Eq. (26) (exact rising factorial for `per_a(J_n)`)**:
`per_a(J_n) = ∏_{r < n} (a + r)`. In particular, `per_{d_A}(J_{n+1}) = (n + d_A) * per_{d_A}(J_n)`,
NOT `(n + 1) * d_A * per_{d_A}(J_n)` as printed in Eq. (26). -/
public theorem alphaPermanent_ones {R : Type*} [CommRing R] (a : R) :
    ∀ n : ℕ, alphaPermanent a (onesMat n (R := R)) = ∏ r ∈ Finset.range n, (a + (r : R))
  | 0 => by
      rw [alphaPermanent, Fintype.sum_unique]
      simp [permCycleCount_one]
  | n + 1 => by
      have hexp := alphaPermanent_row_expansion a (onesMat (n + 1) (R := R)) 0
      let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
        { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          invFun := fun i => i.1.pred i.2
          left_inv := fun i => Fin.pred_succ i
          right_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.succ_pred i hi) }
      have hdel : alphaPermanent a (deleteRowCol (onesMat (n + 1) (R := R)) 0 0) =
          alphaPermanent a (onesMat n (R := R)) := by
        rw [← alphaPermanent_submatrix_equiv a _ e]
        rfl
      have hglue : ∀ c : Fin (n + 1), c ≠ 0 →
          alphaPermanent a (gluedMinor (onesMat (n + 1) (R := R)) 0 c) =
            alphaPermanent a (onesMat n (R := R)) := by
        intro c _
        rw [← alphaPermanent_submatrix_equiv a _ e]
        rfl
      have hsum :
          (∑ c : Fin (n + 1),
              if c ≠ 0 then onesMat (n + 1) (R := R) 0 c *
                alphaPermanent a (gluedMinor (onesMat (n + 1) (R := R)) 0 c)
              else 0) =
            (n : R) * alphaPermanent a (onesMat n (R := R)) := by
        rw [Fin.sum_univ_succ]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hterm : ∀ k : Fin n,
            (if k.succ ≠ 0 then onesMat (n + 1) (R := R) 0 k.succ *
              alphaPermanent a (gluedMinor (onesMat (n + 1) (R := R)) 0 k.succ) else 0) =
            alphaPermanent a (onesMat n (R := R)) := by
          intro k
          rw [ite_eq_left (Fin.succ_ne_zero k), hglue k.succ (Fin.succ_ne_zero k)]
          simp [onesMat]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hdel, hsum, alphaPermanent_ones a n]
      simp only [onesMat, Matrix.of_apply, mul_one, Finset.prod_range_succ]
      ring

/-- Multiplicativity of `alphaPermanent` on block-diagonal matrices (orthogonal POVM groups):
if `A` is supported on blocks indexed by `g : ι → κ` (i.e. `g i ≠ g j → A i j = 0`), then
`per_a(A) = ∏_{k : κ} per_a(A|_{g⁻¹(k)})`. -/
public theorem alphaPermanent_blockDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {R : Type*} [CommRing R]
    (a : R) (g : ι → κ) (A : Matrix ι ι R) (hblock : ∀ i j, g i ≠ g j → A i j = 0) :
    alphaPermanent a A =
      ∏ k : κ, alphaPermanent a (Matrix.of fun i j : {i : ι // g i = k} => A i.1 j.1) := by
  classical
  -- A permutation `σ` has nonzero weight only if `∀ i, g (σ i) = g i`.
  have hzero : ∀ σ : Equiv.Perm ι, (¬ ∀ i : ι, g (σ i) = g i) → ∏ i : ι, A i (σ i) = 0 := by
    intro σ hnot
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (hblock i0 (σ i0) hi0.symm)
  unfold alphaPermanent
  have hfilt :
      (∑ σ : Equiv.Perm ι, a ^ permCycleCount σ * ∏ i : ι, A i (σ i)) =
        ∑ σ : {σ : Equiv.Perm ι // ∀ i : ι, g (σ i) = g i},
          a ^ permCycleCount σ.1 * ∏ i : ι, A i (σ.1 i) := by
    have hsub :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i : ι, g (σ i) = g i),
            a ^ permCycleCount σ * ∏ i : ι, A i (σ i)) =
          ∑ σ : {σ : Equiv.Perm ι // ∀ i : ι, g (σ i) = g i},
            a ^ permCycleCount σ.1 * ∏ i : ι, A i (σ.1 i) :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ i : ι, g (σ i) = g i
    · simp [h]
    · simp [h, hzero σ h]
  rw [hfilt]
  -- Bijection between block-preserving permutations and `∀ k : κ, Equiv.Perm {i // g i = k}`.
  let e : {σ : Equiv.Perm ι // ∀ i : ι, g (σ i) = g i} ≃
      ((k : κ) → Equiv.Perm {i : ι // g i = k}) :=
    { toFun := fun ⟨σ, hσ⟩ k =>
        { toFun := fun ⟨i, hi⟩ => ⟨σ i, (hσ i).trans hi⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ⁻¹ j, by
            have := hσ (σ⁻¹ j); simpa [hj] using this.symm⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
      invFun := fun τ =>
        have hcast_inv : ∀ {k1 k2 : κ} (hk : k1 = k2) (j : ι) (hj : g j = k1),
            ((τ k1)⁻¹ ⟨j, hj⟩).1 = ((τ k2)⁻¹ ⟨j, hk ▸ hj⟩).1 := by
          rintro k1 _ rfl _ _; rfl
        have hcast_to : ∀ {k1 k2 : κ} (hk : k1 = k2) (i : ι) (hi : g i = k1),
            (τ k1 ⟨i, hi⟩).1 = (τ k2 ⟨i, hk ▸ hi⟩).1 := by
          rintro k1 _ rfl _ _; rfl
        ⟨{ toFun := fun i => (τ (g i) ⟨i, rfl⟩).1
           invFun := fun j => ((τ (g j))⁻¹ ⟨j, rfl⟩).1
           left_inv := fun i => by
             dsimp only
             set j := τ (g i) ⟨i, rfl⟩
             have hj : g j.1 = g i := j.2
             rw [hcast_inv hj j.1 rfl]
             simp [j]
           right_inv := fun j => by
             dsimp only
             set i := (τ (g j))⁻¹ ⟨j, rfl⟩
             have hi : g i.1 = g j := i.2
             rw [hcast_to hi i.1 rfl]
             simp [i] },
         fun i => (τ (g i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ => by apply Subtype.ext; ext i; rfl
      right_inv := fun τ => by
        funext k; ext ⟨i, hi⟩
        cases hi; rfl }
  -- Cycle count is additive over blocks: `cyc(σ) = ∑ k, cyc(e σ k)`.
  have hcyc_add : ∀ s : {σ : Equiv.Perm ι // ∀ i : ι, g (σ i) = g i},
      permCycleCount s.1 = ∑ k : κ, permCycleCount (e s k) := by
    intro ⟨σ, hσ⟩
    have hpow_g : ∀ (n : ℤ) (i : ι), g ((σ ^ n) i) = g i := by
      intro n i
      induction n using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
        rw [hsucc, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hσ, ih]
      | pred m ih =>
        have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
        rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
        have := hσ (σ⁻¹ ((σ ^ (-m : ℤ)) i))
        have h1 : g (σ⁻¹ ((σ ^ (-m : ℤ)) i)) = g ((σ ^ (-m : ℤ)) i) := by
          simpa using this.symm
        exact h1.trans ih
    have hsame_g : ∀ {x y : ι}, σ.SameCycle x y → g x = g y := by
      rintro x y ⟨n, rfl⟩; exact (hpow_g n x).symm
    have hsame_block : ∀ (k : κ) (x y : {i : ι // g i = k}),
        (e ⟨σ, hσ⟩ k).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
      intro k x y
      have hpow : ∀ (n : ℤ) (z : {i : ι // g i = k}), (((e ⟨σ, hσ⟩ k) ^ n) z).1 = (σ ^ n) z.1 := by
        intro n z
        induction n using Int.induction_on with
        | zero => rfl
        | succ m ih =>
          have hsucc : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
          rw [hsucc, _root_.zpow_add, zpow_one, _root_.zpow_add, zpow_one,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          exact congrArg (⇑σ) ih
        | pred m ih =>
          have hpred : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by ring
          rw [hpred, _root_.zpow_add, _root_.zpow_neg_one, _root_.zpow_add, _root_.zpow_neg_one,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          exact congrArg (⇑(σ⁻¹)) ih
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, (hpow n x).symm.trans (congrArg Subtype.val hn)⟩
      · rintro ⟨n, hn⟩; exact ⟨n, Subtype.ext ((hpow n x).trans hn)⟩
    have hheq : ∀ {k1 k2 : κ} (hk : k1 = k2) (x : {i : ι // g i = k1}) (y : {i : ι // g i = k2}),
        σ.SameCycle x.1 y.1 →
        HEq (Quotient.mk (Equiv.Perm.SameCycle.setoid (e ⟨σ, hσ⟩ k1)) x)
            (Quotient.mk (Equiv.Perm.SameCycle.setoid (e ⟨σ, hσ⟩ k2)) y) := by
      rintro k1 _ rfl x y h
      exact heq_of_eq (Quotient.sound ((hsame_block k1 x y).mpr h))
    let qEquiv : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
        Σ k : κ, Quotient (Equiv.Perm.SameCycle.setoid (e ⟨σ, hσ⟩ k)) :=
      { toFun := Quotient.lift (fun x => ⟨g x, Quotient.mk _ ⟨x, rfl⟩⟩) fun x y hxy =>
          Sigma.ext (hsame_g hxy) (hheq (hsame_g hxy) ⟨x, rfl⟩ ⟨y, rfl⟩ hxy)
        invFun := fun ⟨k, q⟩ =>
          Quotient.lift (fun x : {i : ι // g i = k} => Quotient.mk _ x.1)
            (fun x y h => Quotient.sound ((hsame_block k x y).mp h)) q
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun ⟨k, q⟩ => Quotient.inductionOn q fun ⟨x, hx⟩ => by
          subst hx; rfl }
    unfold permCycleCount
    rw [Fintype.card_congr qEquiv, Fintype.card_sigma]
  simp only [Matrix.of_apply]
  rw [Fintype.prod_sum (fun (k : κ) (τ : Equiv.Perm {i : ι // g i = k}) =>
    a ^ permCycleCount τ * ∏ i : {i : ι // g i = k}, A i.1 (τ i).1)]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [hcyc_add s, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  -- Partition `∏ i : ι, A i (s.1 i)` by `g i = k`.
  have hpart_prod :
      (∏ i : ι, A i (s.1 i)) =
        ∏ k : κ, ∏ i ∈ Finset.univ.filter (fun i : ι => g i = k), A i (s.1 i) :=
    (Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_subtype (p := fun i : ι => g i = k)
    (Finset.univ.filter fun i : ι => g i = k) (fun _ => by simp)]
  rfl

/-- **Eq. (27) (exact mixed-state von Neumann Laplace rule)** (reducing to Eq. (15) at `d_A = 1`):
for the computational-basis von Neumann POVM `|e_k⟩` (`k : Fin d_S`) observed with outcome sequence
`outcome : Fin N → Fin d_S` and counts `n_k = #{α | outcome α = k}`, the mixed-state posterior
(Eq. (24)) is diagonal with exact entries `(n_k + d_A) / (N + d_S d_A)`. -/
public theorem mixedPosterior_vonNeumann_basis {dS N : ℕ} (dA : ℕ) (hdA : 0 < dA)
    (outcome : Fin N → Fin dS) (i j : Fin dS) :
    let φ : Fin N → Fin dS → ℂ := fun α a => if a = outcome α then 1 else 0
    let count : Fin dS → ℕ := fun k => (Finset.univ.filter fun α : Fin N => outcome α = k).card
    mixedPosterior dA φ i j =
      if i = j then (((count i + dA : ℕ) : ℂ) / ((N + dS * dA : ℕ) : ℂ)) else 0 := by
  classical
  intro φ count
  have hgram : ∀ α β : Fin N, gramMat φ α β = if outcome α = outcome β then 1 else 0 := by
    intro α β
    unfold gramMat crossGram
    simp only [Matrix.of_apply, dotProduct, Pi.star_apply, φ]
    rw [Finset.sum_eq_single (outcome α)]
    · by_cases h : outcome α = outcome β <;> simp [h]
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hperA : alphaPermanent (dA : ℂ) (gramMat φ) =
      ∏ k : Fin dS, ∏ r ∈ Finset.range (count k), ((dA : ℂ) + (r : ℂ)) := by
    rw [alphaPermanent_blockDiag (dA : ℂ) outcome (gramMat φ) (fun α β h => by simp [hgram, h])]
    refine Finset.prod_congr rfl fun k _ => ?_
    let ek : Fin (count k) ≃ {α : Fin N // outcome α = k} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])).symm
    rw [← alphaPermanent_submatrix_equiv (dA : ℂ) _ ek]
    have hones : (Matrix.of fun α β : {α : Fin N // outcome α = k} => gramMat φ α.1 β.1).submatrix
        ek ek = onesMat (count k) := by
      ext a b
      simp [Matrix.submatrix_apply, onesMat, hgram, (ek a).2, (ek b).2]
    rw [hones, alphaPermanent_ones]
  have hperA_ne : alphaPermanent (dA : ℂ) (gramMat φ) ≠ 0 := by
    rw [hperA]
    refine Finset.prod_ne_zero_iff.mpr fun k _ =>
      Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    have hpos : (0 : ℝ) < (dA : ℝ) + (r : ℝ) := by positivity
    exact_mod_cast hpos.ne'
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mixedPosterior]
    simp only [Matrix.of_apply]
    -- Compute `per_{d_A}(borderedGram φ i i)` via `alphaPermanent_blockDiag` with `Fin.snoc outcome i`!
    let g' : Fin (N + 1) → Fin dS := Fin.snoc outcome i
    have hB_block : ∀ r c : Fin (N + 1), g' r ≠ g' c → borderedGram φ i i r c = 0 := by
      intro r c
      refine Fin.lastCases ?_ (fun α => ?_) r <;> refine Fin.lastCases ?_ (fun β => ?_) c <;> intro hne
      · exact (hne rfl).elim
      · simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at hne
        simp [borderedGram, φ, hne]
      · simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at hne
        simp [borderedGram, φ, hne.symm]
      · simp only [g', Fin.snoc_castSucc] at hne
        simp [borderedGram, hgram, hne]
    have hcount' : ∀ k : Fin dS,
        (Finset.univ.filter fun r : Fin (N + 1) => g' r = k).card =
          if k = i then count i + 1 else count k := by
      intro k
      have hcard_eq :
          (Finset.univ.filter fun r : Fin (N + 1) => g' r = k).card =
            ∑ r : Fin (N + 1), if g' r = k then 1 else 0 := by
        simp [Finset.sum_boole]
      rw [hcard_eq, Fin.sum_univ_castSucc]
      simp only [g', Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_boole]
      by_cases hki : k = i
      · subst hki; simp [count]
      · simp [count, Ne.symm hki, hki]
    have hperB : alphaPermanent (dA : ℂ) (borderedGram φ i i) =
        ((count i + dA : ℕ) : ℂ) * alphaPermanent (dA : ℂ) (gramMat φ) := by
      rw [alphaPermanent_blockDiag (dA : ℂ) g' (borderedGram φ i i) hB_block, hperA]
      have hfac : ∀ k : Fin dS,
          alphaPermanent (dA : ℂ)
            (Matrix.of fun r c : {r : Fin (N + 1) // g' r = k} => borderedGram φ i i r.1 c.1) =
          ∏ r ∈ Finset.range (if k = i then count i + 1 else count k), ((dA : ℂ) + (r : ℂ)) := by
        intro k
        let ek : Fin (if k = i then count i + 1 else count k) ≃ {r : Fin (N + 1) // g' r = k} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hcount' k])).symm
        rw [← alphaPermanent_submatrix_equiv (dA : ℂ) _ ek]
        have hones : (Matrix.of fun r c : {r : Fin (N + 1) // g' r = k} =>
            borderedGram φ i i r.1 c.1).submatrix ek ek =
            onesMat (if k = i then count i + 1 else count k) := by
          ext a b
          have ha := (ek a).2
          have hb := (ek b).2
          simp only [Matrix.submatrix_apply, Matrix.of_apply, onesMat]
          revert ha hb
          refine Fin.lastCases ?_ (fun α => ?_) (ek a).1 <;>
            refine Fin.lastCases ?_ (fun β => ?_) (ek b).1 <;> intro ha hb
          · simp [borderedGram]
          · have h2 : outcome β = i := by
              have : g' (Fin.last N) = g' β.castSucc := ha.trans hb.symm
              simpa [g'] using this.symm
            simp [borderedGram, φ, h2]
          · have h1 : outcome α = i := by
              have : g' α.castSucc = g' (Fin.last N) := ha.trans hb.symm
              simpa [g'] using this
            simp [borderedGram, φ, h1]
          · have h1 : outcome α = outcome β := by
              have : g' α.castSucc = g' β.castSucc := ha.trans hb.symm
              simpa [g'] using this
            simp [borderedGram, hgram, h1]
        rw [hones, alphaPermanent_ones]
      simp_rw [hfac]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest :
          (∏ k ∈ Finset.univ.erase i,
              ∏ r ∈ Finset.range (if k = i then count i + 1 else count k), ((dA : ℂ) + (r : ℂ))) =
            ∏ k ∈ Finset.univ.erase i, ∏ r ∈ Finset.range (count k), ((dA : ℂ) + (r : ℂ)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [hrest, ite_eq_left rfl, Finset.prod_range_succ]
      push_cast; ring
    rw [hperB]
    have hND_ne : ((N + dS * dA : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < N + dS * dA := by
        have hdS : 0 < dS := Fin.pos i
        have : 0 < dS * dA := Nat.mul_pos hdS hdA
        omega
      exact Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hperA_ne, hND_ne]
  · rw [ite_eq_right hij, mixedPosterior]
    simp only [Matrix.of_apply]
    have hperB0 : alphaPermanent (dA : ℂ) (borderedGram φ i j) = 0 := by
      unfold alphaPermanent
      refine Finset.sum_eq_zero fun σ _ => ?_
      -- Every permutation `σ` has some zero factor in `∏ r, borderedGram φ i j r (σ r)` because
      -- `i ≠ j` breaks the `outcome` block-balance at `Fin.last N`!
      have hprod0 : ∏ r : Fin (N + 1), borderedGram φ i j r (σ r) = 0 := by
        by_cases hlast : σ (Fin.last N) = Fin.last N
        · refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last N)) ?_
          simp [borderedGram, hlast, hij]
        · -- Follow the orbit of `Fin.last N` under `σ`: the first step leaves `i`, the step entering
          -- `Fin.last N` needs `j`, so some step in the cycle must change `outcome`!
          by_contra hne0
          have hnz : ∀ r : Fin (N + 1), borderedGram φ i j r (σ r) ≠ 0 := fun r =>
            fun h0 => hne0 (Finset.prod_eq_zero (Finset.mem_univ r) h0)
          -- Let `c = (σ (Fin.last N)).castPred hlast`: then `borderedGram (last) (c.castSucc) = φ c i ≠ 0`, so `outcome c = i`.
          set c : Fin N := (σ (Fin.last N)).castPred hlast
          have hc_eq : c.castSucc = σ (Fin.last N) := Fin.castSucc_castPred _ hlast
          have hc_out : outcome c = i := by
            have h := hnz (Fin.last N)
            rw [← hc_eq] at h
            simp only [borderedGram, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
              φ] at h
            by_contra hne
            exact h (ite_eq_right (Ne.symm hne))
          -- For every `α : Fin N`, if `σ α.castSucc = β.castSucc`, then `outcome β = outcome α`.
          -- Follow `σ^k (Fin.last N)` by induction until it returns to `Fin.last N` (by `orderOf σ`).
          have hstep : ∀ k : ℕ, 1 ≤ k →
              (∀ m : ℕ, 1 ≤ m → m ≤ k → (σ ^ m) (Fin.last N) ≠ Fin.last N) →
              ∀ h : (σ ^ k) (Fin.last N) ≠ Fin.last N,
                outcome (((σ ^ k) (Fin.last N)).castPred h) = i := by
            intro k
            induction k with
            | zero => intro h0; omega
            | succ m ih =>
              intro _ hno hne_last
              by_cases hm0 : m = 0
              · subst hm0
                simpa [c] using hc_out
              · have hm1 : 1 ≤ m := by omega
                have hm_ne : (σ ^ m) (Fin.last N) ≠ Fin.last N := hno m hm1 (by omega)
                have hprev := ih hm1 (fun j hj1 hjm => hno j hj1 (by omega)) hm_ne
                set α : Fin N := ((σ ^ m) (Fin.last N)).castPred hm_ne
                set β : Fin N := ((σ ^ (m + 1)) (Fin.last N)).castPred hne_last
                have hα_eq : α.castSucc = (σ ^ m) (Fin.last N) := Fin.castSucc_castPred _ hm_ne
                have hβ_eq : β.castSucc = σ α.castSucc := by
                  rw [Fin.castSucc_castPred, hα_eq, pow_succ', Equiv.Perm.mul_apply]
                have hnz_α := hnz α.castSucc
                rw [← hβ_eq] at hnz_α
                simp only [borderedGram, Matrix.of_apply, Fin.lastCases_castSucc, hgram] at hnz_α
                have hαβ : outcome α = outcome β := by
                  by_contra hdiff
                  exact hnz_α (ite_eq_right hdiff)
                exact hαβ.symm.trans hprev
          -- Find the smallest positive `k` with `(σ ^ k) (Fin.last N) = Fin.last N`.
          have hex : ∃ k : ℕ, 1 ≤ k ∧ (σ ^ k) (Fin.last N) = Fin.last N :=
            ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
          set k0 := Nat.find hex
          have hk0_spec := Nat.find_spec hex
          have hk0_gt1 : 2 ≤ k0 := by
            by_contra hle
            have hk0_1 : k0 = 1 := by omega
            have := hk0_spec.2
            change (σ ^ k0) (Fin.last N) = Fin.last N at this
            rw [hk0_1, pow_one] at this
            exact hlast this
          have hprev_ne : (σ ^ (k0 - 1)) (Fin.last N) ≠ Fin.last N := by
            intro hEq
            have hlt : k0 - 1 < k0 := by omega
            exact Nat.find_min hex hlt ⟨by omega, hEq⟩
          have hno : ∀ m : ℕ, 1 ≤ m → m ≤ k0 - 1 → (σ ^ m) (Fin.last N) ≠ Fin.last N := by
            intro m hm1 hmk hEq
            exact Nat.find_min hex (by omega) ⟨hm1, hEq⟩
          have hprev_out := hstep (k0 - 1) (by omega) hno hprev_ne
          set α : Fin N := ((σ ^ (k0 - 1)) (Fin.last N)).castPred hprev_ne
          have hα_eq : α.castSucc = (σ ^ (k0 - 1)) (Fin.last N) := Fin.castSucc_castPred _ hprev_ne
          have hσα : σ α.castSucc = Fin.last N := by
            rw [hα_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show k0 - 1 + 1 = k0 by omega]
            exact hk0_spec.2
          have hnz_α := hnz α.castSucc
          rw [hσα] at hnz_α
          simp only [borderedGram, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            φ] at hnz_α
          have hα_j : outcome α = j := by
            by_contra hdiff
            exact hnz_α (by simp [Ne.symm hdiff])
          exact hij (hprev_out.symm.trans hα_j)
      rw [hprod0, mul_zero]
    rw [hperB0, zero_div]

/-- Sec. 5 (p. 10): `O(1 / N)` asymptotic convergence of the mixed-state von Neumann Bayesian
posterior weight `(n_k + d_A) / (N + d_S d_A)` to the empirical frequency `n_k / N`, together
with the Laplace probability floor `d_A / (N + d_S d_A)`. -/
public theorem vonNeumann_posterior_asymptotic_bound {dS dA N nk : ℕ}
    (hN : 0 < N) (hnk : nk ≤ N) :
    (dA : ℝ) / ((N + dS * dA : ℕ) : ℝ) ≤ ((nk + dA : ℕ) : ℝ) / ((N + dS * dA : ℕ) : ℝ) ∧
    |((nk + dA : ℕ) : ℝ) / ((N + dS * dA : ℕ) : ℝ) - (nk : ℝ) / (N : ℝ)| ≤
      ((dS * dA + dA : ℕ) : ℝ) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < ((N + dS * dA : ℕ) : ℝ) := by
    have : 0 < N + dS * dA := by omega
    exact Nat.cast_pos.mpr this
  have hnk_le : (nk : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnk
  refine ⟨div_le_div_of_nonneg_right (by push_cast; linarith) hden.le, ?_⟩
  have hdiff :
      ((nk + dA : ℕ) : ℝ) / ((N + dS * dA : ℕ) : ℝ) - (nk : ℝ) / (N : ℝ) =
        ((dA : ℝ) * (N : ℝ) - (nk : ℝ) * ((dS * dA : ℕ) : ℝ)) /
          (((N + dS * dA : ℕ) : ℝ) * (N : ℝ)) := by
    push_cast
    field_simp [hNR.ne', hden.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hden hNR)]
  have hnum_le :
      |(dA : ℝ) * (N : ℝ) - (nk : ℝ) * ((dS * dA : ℕ) : ℝ)| ≤
        ((dS * dA + dA : ℕ) : ℝ) * ((N + dS * dA : ℕ) : ℝ) := by
    have h1 : |(dA : ℝ) * (N : ℝ) - (nk : ℝ) * ((dS * dA : ℕ) : ℝ)| ≤
        (dA : ℝ) * (N : ℝ) + (nk : ℝ) * ((dS * dA : ℕ) : ℝ) := by
      have ha : (0 : ℝ) ≤ (dA : ℝ) * (N : ℝ) := by positivity
      have hb : (0 : ℝ) ≤ (nk : ℝ) * ((dS * dA : ℕ) : ℝ) := by positivity
      have htri := abs_sub_le ((dA : ℝ) * (N : ℝ)) 0 ((nk : ℝ) * ((dS * dA : ℕ) : ℝ))
      simpa [abs_of_nonneg ha, abs_of_nonneg hb] using htri
    have hdS0 : (0 : ℝ) ≤ (dS : ℝ) := Nat.cast_nonneg dS
    have hdA0 : (0 : ℝ) ≤ (dA : ℝ) := Nat.cast_nonneg dA
    have h2 : (dA : ℝ) * (N : ℝ) + (nk : ℝ) * ((dS * dA : ℕ) : ℝ) ≤
        ((dS * dA + dA : ℕ) : ℝ) * (N : ℝ) := by
      push_cast; nlinarith [mul_nonneg hdS0 hdA0]
    have h3 : ((dS * dA + dA : ℕ) : ℝ) * (N : ℝ) ≤
        ((dS * dA + dA : ℕ) : ℝ) * ((N + dS * dA : ℕ) : ℝ) := by
      push_cast; nlinarith [mul_nonneg hdS0 hdA0]
    exact h1.trans (h2.trans h3)
  rw [div_le_div_iff₀ (mul_pos hden hNR) hNR]
  nlinarith

/-! ## Section 5: Closed-form small `α`-permanents and three confirmed source errata -/

/-- Exact `2 × 2` `α`-permanent formula: `per_a(A) = a² A₀₀ A₁₁ + a A₀₁ A₁₀`. -/
public theorem alphaPermanent_fin_two {R : Type*} [CommRing R] (a : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    alphaPermanent a A = a ^ 2 * (A 0 0 * A 1 1) + a * (A 0 1 * A 1 0) := by
  have hexp := alphaPermanent_bordered_expansion a A
  have hA0 : alphaPermanent a (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) =
      a * A 0 0 := by
    have h1 := alphaPermanent_row_expansion a
      (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) 0
    have hempty : alphaPermanent a
        (deleteRowCol (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) 0 0) = 1 := by
      unfold alphaPermanent
      rw [Fintype.sum_eq_single (1 : Equiv.Perm {i : Fin 1 // i ≠ 0}) (fun σ h => (h (Subsingleton.elim _ _)).elim)]
      rw [permCycleCount_one]
      have hIsEmpty : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun ⟨x, hx⟩ => hx (Fin.eq_zero x)⟩
      simp [Fintype.card_eq_zero]
    have hsum0 : (∑ c : Fin 1, if c ≠ 0 then
        (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) 0 c *
        alphaPermanent a (gluedMinor (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) 0 c)
        else 0) = 0 := by simp
    rw [h1, hempty, hsum0]
    simp
  have hdel0 : alphaPermanent a
      (deleteRowCol (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) 0 0) = 1 := by
    unfold alphaPermanent
    rw [Fintype.sum_eq_single (1 : Equiv.Perm {i : Fin 1 // i ≠ 0}) (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    rw [permCycleCount_one]
    have hIsEmpty : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun ⟨x, hx⟩ => hx (Fin.eq_zero x)⟩
    simp [Fintype.card_eq_zero]
  rw [hexp]
  change a * A 1 1 * alphaPermanent a (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) +
    ∑ r : Fin 1, a * A r.castSucc 1 * A 1 r.castSucc *
      alphaPermanent a (deleteRowCol (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) r r) +
    ∑ r : Fin 1, ∑ c : Fin 1,
      (if r ≠ c then A r.castSucc 1 * A 1 c.castSucc *
        alphaPermanent a (gluedMinor (Matrix.of fun (i j : Fin 1) => A i.castSucc j.castSucc) r c)
       else 0) = _
  rw [hA0]
  simp only [Fin.sum_univ_one, Fin.castSucc_zero, hdel0, ne_eq, not_true_eq_false,
    ↓reduceIte, add_zero]
  ring

/-- Exact `3 × 3` `α`-permanent formula:
`per_a(A) = a³ A₀₀ A₁₁ A₂₂ + a² (A₀₀ A₁₂ A₂₁ + A₁₁ A₀₂ A₂₀ + A₂₂ A₀₁ A₁₀) + a (A₀₁ A₁₂ A₂₀ + A₀₂ A₁₀ A₂₁)`. -/
public theorem alphaPermanent_fin_three {R : Type*} [CommRing R] (a : R)
    (A : Matrix (Fin 3) (Fin 3) R) :
    alphaPermanent a A =
      a ^ 3 * (A 0 0 * A 1 1 * A 2 2) +
      a ^ 2 * (A 0 0 * A 1 2 * A 2 1 + A 1 1 * A 0 2 * A 2 0 + A 2 2 * A 0 1 * A 1 0) +
      a * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1) := by
  have hexp := alphaPermanent_bordered_expansion a A
  set M : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => A i.castSucc j.castSucc
  have hM : alphaPermanent a M = a ^ 2 * (A 0 0 * A 1 1) + a * (A 0 1 * A 1 0) := by
    simpa [M] using alphaPermanent_fin_two a M
  have hdel0 : alphaPermanent a (deleteRowCol M 0 0) = a * A 1 1 := by
    let e : Fin 1 ≃ {i : Fin 2 // i ≠ 0} :=
      { toFun := fun _ => ⟨1, by decide⟩
        invFun := fun _ => 0
        left_inv := fun x => by fin_cases x; rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x; exact (hx rfl).elim; rfl }
    rw [← alphaPermanent_submatrix_equiv a _ e]
    unfold alphaPermanent
    rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    simp [permCycleCount_one, deleteRowCol, M, e]
  have hdel1 : alphaPermanent a (deleteRowCol M 1 1) = a * A 0 0 := by
    let e : Fin 1 ≃ {i : Fin 2 // i ≠ 1} :=
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => 0
        left_inv := fun x => by fin_cases x; rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x; rfl; exact (hx rfl).elim }
    rw [← alphaPermanent_submatrix_equiv a _ e]
    unfold alphaPermanent
    rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    simp [permCycleCount_one, deleteRowCol, M, e]
  have hglue01 : alphaPermanent a (gluedMinor M 0 1) = a * A 1 0 := by
    let e : Fin 1 ≃ {i : Fin 2 // i ≠ 0} :=
      { toFun := fun _ => ⟨1, by decide⟩
        invFun := fun _ => 0
        left_inv := fun x => by fin_cases x; rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x; exact (hx rfl).elim; rfl }
    rw [← alphaPermanent_submatrix_equiv a _ e]
    unfold alphaPermanent
    rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    simp [permCycleCount_one, gluedMinor, M, e]
  have hglue10 : alphaPermanent a (gluedMinor M 1 0) = a * A 0 1 := by
    let e : Fin 1 ≃ {i : Fin 2 // i ≠ 1} :=
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => 0
        left_inv := fun x => by fin_cases x; rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x; rfl; exact (hx rfl).elim }
    rw [← alphaPermanent_submatrix_equiv a _ e]
    unfold alphaPermanent
    rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    simp [permCycleCount_one, gluedMinor, M, e]
  rw [hexp]
  change a * A 2 2 * alphaPermanent a M +
    ∑ r : Fin 2, a * A r.castSucc 2 * A 2 r.castSucc * alphaPermanent a (deleteRowCol M r r) +
    ∑ r : Fin 2, ∑ c : Fin 2,
      (if r ≠ c then A r.castSucc 2 * A 2 c.castSucc * alphaPermanent a (gluedMinor M r c) else 0) = _
  rw [hM, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hdel0, hdel1, hglue01, hglue10, ne_eq, not_true_eq_false, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, not_false_eq_true]
  change a * A 2 2 * (a ^ 2 * (A 0 0 * A 1 1) + a * (A 0 1 * A 1 0)) +
    (a * A 0 2 * A 2 0 * (a * A 1 1) + a * A 1 2 * A 2 1 * (a * A 0 0)) +
    (0 + A 0 2 * A 2 1 * (a * A 1 0) + (A 1 2 * A 2 0 * (a * A 0 1) + 0)) = _
  ring

/-- Helper: printed Eq. (25) with the literal exponent `[d_A - 1]^{δ_{k, l}}` for distinct outcomes
(`n_k = 1` for each `k : Fin N`), where standard minor `A(l, k)` is indexed by `{i // i ≠ l}` and
`{j // j ≠ k}` via order-preserving `Fin.succAbove`. -/
public noncomputable def printedEq25Distinct {dS N : ℕ} (dA : ℕ)
    (φ : Fin (N + 1) → Fin dS → ℂ) : Matrix (Fin dS) (Fin dS) ℂ :=
  let A := gramMat φ
  Matrix.of fun i j =>
    ((dA : ℂ) * (if i = j then 1 else 0) +
      (∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        (1 + ((dA : ℂ) - 1) ^ (if k = l then (1 : ℕ) else 0)) *
          alphaPermanent (dA : ℂ) (A.submatrix l.succAbove k.succAbove) *
          φ k i * star (φ l j)) /
        alphaPermanent (dA : ℂ) A) /
      (((N + 1) + dS * dA : ℕ) : ℂ)

/-- Helper: Eq. (25) after correcting `[d_A - 1]^{δ_{k, l}}` to `(d_A - 1) δ_{k, l}`, while STILL
retaining the paper's standard order-preserving row/column deletion `A(l, k)` (Eq. (B.4)). -/
public noncomputable def fixedCoeffStandardMinorEq25 {dS N : ℕ} (dA : ℕ)
    (φ : Fin (N + 1) → Fin dS → ℂ) : Matrix (Fin dS) (Fin dS) ℂ :=
  let A := gramMat φ
  Matrix.of fun i j =>
    ((dA : ℂ) * (if i = j then 1 else 0) +
      (∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        (if k = l then (dA : ℂ) else 1) *
          alphaPermanent (dA : ℂ) (A.submatrix l.succAbove k.succAbove) *
          φ k i * star (φ l j)) /
        alphaPermanent (dA : ℂ) A) /
      (((N + 1) + dS * dA : ℕ) : ℂ)

/-- **Confirmed Erratum `e001` (arXiv:1403.5158v1, p. 8, Eq. (25))**:
In Eq. (25), the factor `n_k (n_l + [d_A - 1]^{δ_{k, l}})` evaluates for `k ≠ l` to
`n_k (n_l + (d_A - 1)^0) = n_k (n_l + 1)` instead of `n_k n_l`.
At `N = 2, d_S = 2, d_A = 2` with `φ₀ = (1, 0)` and `φ₁ = (3/5, 4/5)` (`n₀ = n₁ = 1`):
the true posterior Eq. (24) has unit trace (`Tr = 1`), whereas the printed Eq. (25) disagrees with
Eq. (24) and violates unit trace (`Tr = 62 / 59 ≠ 1`). -/
public theorem erratum_e001_eq25_exponent_counterexample :
    let φ : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![(3 / 5 : ℂ), (4 / 5 : ℂ)] ]
    (mixedPosterior 2 φ).trace = 1 ∧
    (printedEq25Distinct 2 φ).trace ≠ 1 ∧
    printedEq25Distinct 2 φ ≠ mixedPosterior 2 φ := by
  intro φ
  have hG : gramMat φ = ![![(1 : ℂ), (3 / 5 : ℂ)], ![(3 / 5 : ℂ), (1 : ℂ)]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [gramMat, crossGram, dotProduct, Fin.sum_univ_two, φ, map_div₀, map_ofNat]
    norm_num
  have hperA : alphaPermanent (2 : ℂ) (gramMat φ) = 118 / 25 := by
    rw [alphaPermanent_fin_two, hG]; norm_num
  have htr_true : (mixedPosterior 2 φ).trace = 1 :=
    mixedPosterior_trace 2 φ (by norm_num) (by rw [Nat.cast_ofNat, hperA]; norm_num)
  have hper1 : ∀ (z : ℂ), alphaPermanent (2 : ℂ) (Matrix.of fun (_ _ : Fin 1) => z) = 2 * z := by
    intro z
    unfold alphaPermanent
    rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
    simp [permCycleCount_one]
  have hsub_per : ∀ (l k : Fin 2),
      alphaPermanent (2 : ℂ) ((gramMat φ).submatrix l.succAbove k.succAbove) =
        if l = k then 2 else 6 / 5 := by
    intro l k
    have heq : (gramMat φ).submatrix l.succAbove k.succAbove =
        Matrix.of fun (_ _ : Fin 1) => gramMat φ (l.succAbove 0) (k.succAbove 0) := by
      ext a b; fin_cases a; fin_cases b; rfl
    rw [heq, hper1, hG]
    fin_cases l <;> fin_cases k <;> simp [Fin.succAbove] <;> norm_num
  have htr_printed : (printedEq25Distinct 2 φ).trace = 62 / 59 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, printedEq25Distinct, Matrix.of_apply, ite_true, mul_one,
      Nat.cast_ofNat, hperA, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [hsub_per, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Fin.succ_zero_eq_one, Complex.star_def, map_div₀, map_ofNat, map_one, map_zero]
    norm_num
  have htr_ne : (printedEq25Distinct 2 φ).trace ≠ 1 := by
    rw [htr_printed]; norm_num
  refine ⟨htr_true, htr_ne, ?_⟩
  intro hEq
  exact htr_ne (by rw [hEq, htr_true])

/-- **Confirmed Erratum `e002` (arXiv:1403.5158v1, p. 8 Eq. (25) & p. 12 Eq. (B.4))**:
Even after fixing the `[d_A - 1]^{δ_{k,l}}` typo to `(d_A - 1) δ_{k,l}`, Eq. (B.4) and Eq. (25)
remain FALSE for `d_A ≥ 2` and `N ≥ 3` non-orthogonal outcomes because standard order-preserving
minor deletion `A(l, k)` destroys the cycle gluing (`per_{d_A}` is only invariant under
simultaneous row/column permutations).
At `N = 3, d_S = 2, d_A = 2` with `φ₀ = (1, 0)`, `φ₁ = (3/5, 4/5)`, `φ₂ = (4/5, -3/5)`:
1. `per₂(A(2|0)) = 8/5 ≠ 16/5 = per₂(gluedMinor A 2 0)` (directly refuting Eq. (B.4)),
2. `Tr(mixedPosterior 2 φ) = 1` whereas `Tr(fixedCoeffStandardMinorEq25 2 φ) = 509/525 ≠ 1`,
3. `fixedCoeffStandardMinorEq25 2 φ ≠ mixedPosterior 2 φ`. -/
public theorem erratum_e002_eqB4_and_eq25_minor_counterexample :
    let φ : Fin 3 → Fin 2 → ℂ :=
      ![ ![1, 0], ![(3 / 5 : ℂ), (4 / 5 : ℂ)], ![(4 / 5 : ℂ), -(3 / 5 : ℂ)] ]
    alphaPermanent (2 : ℂ) ((gramMat φ).submatrix (2 : Fin 3).succAbove (0 : Fin 3).succAbove) ≠
      alphaPermanent (2 : ℂ) (gluedMinor (gramMat φ) 2 0) ∧
    (mixedPosterior 2 φ).trace = 1 ∧
    (fixedCoeffStandardMinorEq25 2 φ).trace ≠ 1 ∧
    fixedCoeffStandardMinorEq25 2 φ ≠ mixedPosterior 2 φ := by
  intro φ
  have hG : gramMat φ =
      ![ ![(1 : ℂ), (3 / 5 : ℂ), (4 / 5 : ℂ)],
         ![(3 / 5 : ℂ), (1 : ℂ), (0 : ℂ)],
         ![(4 / 5 : ℂ), (0 : ℂ), (1 : ℂ)] ] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [gramMat, crossGram, dotProduct, Fin.sum_univ_two, φ, map_div₀, map_ofNat] <;> norm_num
  have hperA : alphaPermanent (2 : ℂ) (gramMat φ) = 12 := by
    rw [alphaPermanent_fin_three, hG]; norm_num
  have htr_true : (mixedPosterior 2 φ).trace = 1 :=
    mixedPosterior_trace 2 φ (by norm_num) (by rw [Nat.cast_ofNat, hperA]; norm_num)
  have hstd_20 :
      alphaPermanent (2 : ℂ) ((gramMat φ).submatrix (2 : Fin 3).succAbove (0 : Fin 3).succAbove) =
        8 / 5 := by
    rw [alphaPermanent_fin_two]
    simp only [Matrix.submatrix_apply]
    rw [hG]
    simp [Fin.succAbove]
    norm_num
  have hglue_20 : alphaPermanent (2 : ℂ) (gluedMinor (gramMat φ) 2 0) = 16 / 5 := by
    let e : Fin 2 ≃ {i : Fin 3 // i ≠ 2} :=
      { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun i => i.1.castPred i.2
        left_inv := fun _ => Fin.castPred_castSucc
        right_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.castSucc_castPred i hi) }
    rw [← alphaPermanent_submatrix_equiv (2 : ℂ) _ e, alphaPermanent_fin_two]
    simp only [Matrix.submatrix_apply, gluedMinor, Matrix.of_apply, e, Equiv.coe_fn_mk, hG]
    norm_num
  have hminor_ne :
      alphaPermanent (2 : ℂ) ((gramMat φ).submatrix (2 : Fin 3).succAbove (0 : Fin 3).succAbove) ≠
        alphaPermanent (2 : ℂ) (gluedMinor (gramMat φ) 2 0) := by
    rw [hstd_20, hglue_20]; norm_num
  have hsub_eval : ∀ (l k : Fin 3),
      alphaPermanent (2 : ℂ) ((gramMat φ).submatrix l.succAbove k.succAbove) =
        match l.val, k.val with
        | 0, 0 => 4
        | 1, 1 => 132 / 25
        | 2, 2 => 118 / 25
        | 0, 1 => 12 / 5
        | 1, 0 => 12 / 5
        | 0, 2 => 8 / 5
        | 2, 0 => 8 / 5
        | 1, 2 => 24 / 25
        | 2, 1 => 24 / 25
        | _, _ => 0 := by
    intro l k
    fin_cases l <;> fin_cases k <;>
      (rw [alphaPermanent_fin_two]; simp only [Matrix.submatrix_apply]; rw [hG];
       simp [Fin.succAbove]; norm_num)
  have htr_std : (fixedCoeffStandardMinorEq25 2 φ).trace = 509 / 525 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, fixedCoeffStandardMinorEq25, Matrix.of_apply, ite_true, mul_one,
      Nat.cast_ofNat, hperA, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsub_eval, φ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      Complex.star_def, map_div₀, map_ofNat, map_one, map_zero]
    simp [map_ofNat]
    norm_num
  have htr_ne : (fixedCoeffStandardMinorEq25 2 φ).trace ≠ 1 := by
    rw [htr_std]; norm_num
  refine ⟨hminor_ne, htr_true, htr_ne, ?_⟩
  intro hEq
  exact htr_ne (by rw [hEq, htr_true])

/-- **Confirmed Erratum `e003` (arXiv:1403.5158v1, p. 9, Eq. (26))**:
Eq. (26) asserts `per_{d_A}(A) = n_k d_A per_{d_A}(A(k, k))` for an orthogonal von Neumann POVM.
By `alphaPermanent_ones`, the true recurrence for an `n × n` all-ones block is the rising
factorial `per_{d_A}(J_n) = (n + d_A - 1) per_{d_A}(J_{n-1})`.
Thus Eq. (26) fails for every `n ≥ 2` and `d_A ≥ 2`; in particular at `n = 2, d_A = 2`,
`per₂(J₂) = 6`, `per₂(J₁) = 2`, and `2 · 2 · per₂(J₁) = 8 ≠ 6`. -/
public theorem erratum_e003_eq26_rising_factorial_counterexample :
    alphaPermanent (2 : ℂ) (onesMat 2) = 6 ∧
    alphaPermanent (2 : ℂ) (onesMat 1) = 2 ∧
    alphaPermanent (2 : ℂ) (onesMat 2) ≠ 2 * 2 * alphaPermanent (2 : ℂ) (onesMat 1) ∧
    ∀ (n dA : ℕ), 2 ≤ n → 2 ≤ dA →
      alphaPermanent (dA : ℂ) (onesMat n) ≠
        (n : ℂ) * (dA : ℂ) * alphaPermanent (dA : ℂ) (onesMat (n - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [alphaPermanent_ones, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  · rw [alphaPermanent_ones, Finset.prod_range_one]; norm_num
  · rw [alphaPermanent_ones, alphaPermanent_ones, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  · intro n dA hn hdA
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1]
    rw [alphaPermanent_ones, alphaPermanent_ones, Finset.prod_range_succ]
    intro hEq
    have hprod_ne : (∏ r ∈ Finset.range (n - 1), ((dA : ℂ) + (r : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
      have hpos : (0 : ℝ) < (dA : ℝ) + (r : ℝ) := by positivity
      exact_mod_cast hpos.ne'
    have hlin : (dA : ℂ) + ((n - 1 : ℕ) : ℂ) = (n : ℂ) * (dA : ℂ) := by
      apply mul_right_cancel₀ hprod_ne
      calc
        ((dA : ℂ) + ((n - 1 : ℕ) : ℂ)) * (∏ r ∈ Finset.range (n - 1), ((dA : ℂ) + (r : ℂ)))
            = (∏ r ∈ Finset.range (n - 1), ((dA : ℂ) + (r : ℂ))) *
                ((dA : ℂ) + ((n - 1 : ℕ) : ℂ)) := by ring
        _ = (n : ℂ) * (dA : ℂ) * (∏ r ∈ Finset.range (n - 1), ((dA : ℂ) + (r : ℂ))) := hEq
    have hnat : dA + (n - 1) = n * dA := by
      have hre := congrArg Complex.re hlin
      simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
        mul_zero, sub_zero] at hre
      exact_mod_cast hre
    nlinarith

end QatlibQuantumMeasurement.Papers.BayesPost14
