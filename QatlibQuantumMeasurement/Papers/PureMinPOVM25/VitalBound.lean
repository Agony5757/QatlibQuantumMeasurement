module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pure-state quantum tomography with minimal rank-one POVMs

Formalization of the linear-algebraic core of Section 3 of
*Pure-State Quantum Tomography with Minimal Rank-One POVMs* (`2511.09505v1`).

Measurement operators `E_i` in a real operator space `V` are represented by their
pairing functionals `φ i = ⟨·, E_i⟩`.  The main result is Theorem 3.1: a vital family
has at most `Module.finrank ℝ V` outcomes, with the specializations to `n(n+1)/2` for real
symmetric matrices and `n²` for Hermitian matrices.
-/

namespace QatlibQuantumMeasurement.Papers.PureMinPOVM25

open scoped BigOperators

variable {ι V : Type*}

/-- The measurement map `Φ_E` of equations (1)–(2) in §2.2 of `2511.09505v1`,
`x ↦ (⟨x, E_i⟩)_i`, with the pairings encoded as real-linear functionals `φ i`. -/
public def measMap [AddCommMonoid V] [Module ℝ V] (φ : ι → V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] (ι → ℝ) where
  toFun x i := φ i x
  map_add' x y := by
    funext i
    exact map_add (φ i) x y
  map_smul' c x := by
    funext i
    exact map_smul (φ i) c x

/-- Definition 2.3 of `2511.09505v1`: a measurement `E` is pure-state
informationally complete (PSI-complete) on a target set `S` of pure states when the
measurement map `Φ_E` is injective on `S`. -/
public def PSIComplete [AddCommMonoid V] [Module ℝ V]
    (φ : ι → V →ₗ[ℝ] ℝ) (S : Set V) : Prop :=
  Set.InjOn (measMap φ) S

/-- The subcollection of outcomes obtained by deleting outcome `j`, used in
Definition 2.6 and Section 3.1 of `2511.09505v1`. -/
public def erase [AddCommMonoid V] [Module ℝ V] (φ : ι → V →ₗ[ℝ] ℝ) (j : ι) :
    {i : ι // i ≠ j} → V →ₗ[ℝ] ℝ :=
  fun i => φ i.1

/-- Definition 2.6 of `2511.09505v1`: a rank-one POVM is vital if it is
PSI-complete and deleting any single outcome destroys PSI-completeness. -/
public def Vital [AddCommMonoid V] [Module ℝ V]
    (φ : ι → V →ₗ[ℝ] ℝ) (S : Set V) : Prop :=
  PSIComplete φ S ∧ ∀ j : ι, ¬ PSIComplete (erase φ j) S

/-- The dropping argument in the proof of Theorem 3.1 of `2511.09505v1`: if the
`j`-th pairing functional `⟨·, E_j⟩` is a real linear combination of the remaining
functionals `⟨·, E_i⟩` (`i ≠ j`), then deleting outcome `j` preserves
PSI-completeness on `S`. -/
public theorem psiComplete_erase_of_pointwise [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℝ V] {φ : ι → V →ₗ[ℝ] ℝ} {S : Set V} {j : ι}
    (hφ : PSIComplete φ S) (c : ι → ℝ) (hcj : c j = 0)
    (hcomb : ∀ x : V, φ j x = ∑ i, c i * φ i x) :
    PSIComplete (erase φ j) S := by
  intro x hx y hy hxy
  refine hφ hx hy ?_
  funext i
  change φ i x = φ i y
  by_cases hij : i = j
  · rw [hij]
    rw [hcomb x, hcomb y]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hkj : k = j
    · rw [hkj]
      simp [hcj]
    · have hk : φ k x = φ k y := by
        have h' := congr_fun hxy ⟨k, hkj⟩
        simpa [measMap, erase] using h'
      rw [hk]
  · have h' := congr_fun hxy ⟨i, hij⟩
    simpa [measMap, erase] using h'

/-- Key step in the proof of Theorem 3.1 of `2511.09505v1` (§3.1): a vital family
of real-linear pairing functionals is linearly independent. -/
public theorem vital_linearIndependent [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (φ : ι → V →ₗ[ℝ] ℝ) (S : Set V) (h : Vital φ S) :
    LinearIndependent ℝ φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  have hj0 : c j ≠ 0 := hj
  apply h.2 j
  intro x hx y hy hxy
  refine h.1 hx hy ?_
  funext i
  change φ i x = φ i y
  by_cases hij : i = j
  · rw [hij]
    have hx0 : ∑ k, c k * φ k x = 0 := by
      have h' := congrArg (fun f : V →ₗ[ℝ] ℝ => f x) hc
      simpa [LinearMap.sum_apply, smul_eq_mul] using h'
    have hy0 : ∑ k, c k * φ k y = 0 := by
      have h' := congrArg (fun f : V →ₗ[ℝ] ℝ => f y) hc
      simpa [LinearMap.sum_apply, smul_eq_mul] using h'
    have hsub : ∑ k, c k * (φ k x - φ k y) = 0 := by
      calc ∑ k, c k * (φ k x - φ k y)
          = ∑ k, (c k * φ k x - c k * φ k y) :=
              Finset.sum_congr rfl (fun k _ => by ring)
        _ = ∑ k, c k * φ k x - ∑ k, c k * φ k y := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [hx0, hy0, sub_self]
    have hsingle : ∑ k, c k * (φ k x - φ k y) = c j * (φ j x - φ j y) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro k _ hkj
        have hk : φ k x = φ k y := by
          have h' := congr_fun hxy ⟨k, hkj⟩
          simpa [measMap, erase] using h'
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have hczero : c j * (φ j x - φ j y) = 0 := by
      rw [← hsingle, hsub]
    rcases mul_eq_zero.mp hczero with h0 | h0
    · exact absurd h0 hj0
    · exact sub_eq_zero.mp h0
  · have h' := congr_fun hxy ⟨i, hij⟩
    simpa [measMap, erase] using h'

/-- Theorem 3.1 of `2511.09505v1` (general form): a vital family of real-linear
pairing functionals on a finite-dimensional real vector space `V` has at most
`Module.finrank ℝ V` outcomes. -/
public theorem vital_card_le_finrank [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (φ : ι → V →ₗ[ℝ] ℝ) (S : Set V) (h : Vital φ S) :
    Fintype.card ι ≤ Module.finrank ℝ V := by
  have hli : LinearIndependent ℝ φ := vital_linearIndependent φ S h
  have hcard : Fintype.card ι ≤ Module.finrank ℝ (V →ₗ[ℝ] ℝ) :=
    hli.fintype_card_le_finrank
  rwa [Subspace.dual_finrank_eq] at hcard

/-- Theorem 3.1 of `2511.09505v1` (upper bound): a vital rank-one POVM with `m`
outcomes in a real operator space `V` satisfies `m ≤ dim_ℝ V`. -/
public theorem vital_fin_card_le_finrank {m : ℕ}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (φ : Fin m → V →ₗ[ℝ] ℝ) (S : Set V) (h : Vital φ S) :
    m ≤ Module.finrank ℝ V := by
  have hmain := vital_card_le_finrank φ S h
  simpa using hmain

/-- The real vector space `S_n` of real symmetric `n × n` matrices, viewed as a
submodule of all real matrices (Section 2.1 of `2511.09505v1`). -/
public def symmSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Matrix.transpose A = A}
  zero_mem' := by
    show Matrix.transpose (0 : Matrix (Fin n) (Fin n) ℝ) = 0
    ext i j
    simp [Matrix.transpose_apply]
  add_mem' := by
    intro A B hA hB
    show Matrix.transpose (A + B) = A + B
    ext i j
    have hA' : A i j = A j i := by
      have h := congr_fun (congr_fun hA j) i
      simpa [Matrix.transpose_apply] using h
    have hB' : B i j = B j i := by
      have h := congr_fun (congr_fun hB j) i
      simpa [Matrix.transpose_apply] using h
    simp [Matrix.transpose_apply, Matrix.add_apply, hA', hB']
  smul_mem' := by
    intro c A hA
    show Matrix.transpose (c • A) = c • A
    ext i j
    have hA' : A i j = A j i := by
      have h := congr_fun (congr_fun hA j) i
      simpa [Matrix.transpose_apply] using h
    simp [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hA']

/-- The Hilbert–Schmidt pairing `A ↦ ∑ i, ∑ j, A i j * E i j` with a fixed operator
`E`, which equals `Tr (A E)` for symmetric `A` and `E` (Sections 2.1–2.2 of
`2511.09505v1`). -/
public def frobenius {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun A := ∑ i, ∑ j, A i j * E i j
  map_add' A B := by
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The measurement functional `A ↦ ⟨A, E⟩` on the symmetric operator space `S_n`
associated with an operator `E ∈ S_n` (Section 2.2 of `2511.09505v1`). -/
public def symmFunctional {n : ℕ} (E : symmSubmodule n) :
    symmSubmodule n →ₗ[ℝ] ℝ :=
  (frobenius (E : Matrix (Fin n) (Fin n) ℝ)).comp (Submodule.subtype (symmSubmodule n))

/-- Theorem 3.1 of `2511.09505v1`, real case: a vital rank-one POVM in `ℝ^n` has at
most `n(n+1)/2` outcomes, the dimension of the real space `S_n` of symmetric
`n × n` matrices. -/
public theorem vital_card_le_symm {n m : ℕ} [FiniteDimensional ℝ (symmSubmodule n)]
    (E : Fin m → symmSubmodule n) (S : Set (symmSubmodule n))
    (hdim : Module.finrank ℝ (symmSubmodule n) = n * (n + 1) / 2)
    (h : Vital (fun i => symmFunctional (E i)) S) :
    m ≤ n * (n + 1) / 2 := by
  have hmain := vital_card_le_finrank (fun i => symmFunctional (E i)) S h
  simpa [hdim] using hmain

/-- Theorem 3.1 of `2511.09505v1`, complex case: a vital rank-one POVM in `ℂ^n` has
at most `n^2` outcomes, the real dimension of the space `H_n` of Hermitian `n × n`
matrices. -/
public theorem vital_card_le_hermitian {n m : ℕ}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (φ : Fin m → V →ₗ[ℝ] ℝ) (S : Set V)
    (hdim : Module.finrank ℝ V = n ^ 2) (h : Vital φ S) :
    m ≤ n ^ 2 := by
  have hmain := vital_card_le_finrank φ S h
  simpa [hdim] using hmain

end QatlibQuantumMeasurement.Papers.PureMinPOVM25
