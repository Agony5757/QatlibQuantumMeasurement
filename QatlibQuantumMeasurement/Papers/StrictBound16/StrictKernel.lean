module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Rank-`r` strict informational completeness

Formal fragments of C. H. Baldwin, I. H. Deutsch and A. Kalev, *Strictly-complete
measurements for bounded-rank quantum-state tomography*, arXiv:1605.02109v1,
Sections II--IV.

Matrices are real symmetric matrices (the realification of Hermitian matrices).  The
quadratic form of `X` is `quad X v = ∑ i, v i * (X.mulVec v) i`, `IsPSD` is positive
semidefiniteness of that form, and `matRank` is the dimension of the image of `X.mulVec`.
-/

namespace QatlibQuantumMeasurement.Papers.StrictBound16

@[expose] public section

/-! ## Measurement data, quadratic forms and rank -/

/-- Data of a measurement with outcome set `m`: one matrix per outcome. -/
public structure POVMData (d m : Type*) where
  /-- The effect attached to each outcome. -/
  effect : m → Matrix d d ℝ

/-- The quadratic form `v ⬝ᵥ X.mulVec v` of a real matrix, written as an explicit sum. -/
public def quad {d : Type*} [Fintype d] (X : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  ∑ i, v i * (X.mulVec v) i

/-- Symmetry of a real matrix, `Xᵀ = X` (the real form of hermiticity). -/
public def IsSymmMat {d : Type*} (X : Matrix d d ℝ) : Prop :=
  Matrix.transpose X = X

/-- Positive semidefiniteness: symmetry plus nonnegativity of the quadratic form. -/
public def IsPSD {d : Type*} [Fintype d] (X : Matrix d d ℝ) : Prop :=
  IsSymmMat X ∧ ∀ v : d → ℝ, 0 ≤ quad X v

/-- The measurement map `M_E[X]_μ = Tr(E_μ X)` of Sec. II. -/
public def measurementMap {d m : Type*} [Fintype d] (E : POVMData d m)
    (X : Matrix d d ℝ) : m → ℝ :=
  fun μ => (E.effect μ * X).trace

/-- A POVM: positive semidefinite effects that sum to the identity (Sec. II). -/
public def IsPOVM {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]
    (E : POVMData d m) : Prop :=
  (∀ μ, IsPSD (E.effect μ)) ∧ ∑ μ, E.effect μ = 1

/-- The kernel `Ker(E) = {X : M_E[X] = 0}` of the measurement map (Sec. II). -/
public def InKernel {d m : Type*} [Fintype d] (E : POVMData d m) (X : Matrix d d ℝ) : Prop :=
  ∀ μ, measurementMap E X μ = 0

/-- The rank of a real matrix, as the dimension of the span of the image of `X.mulVec`. -/
public noncomputable def matRank {d : Type*} [Fintype d] (X : Matrix d d ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range X.mulVec))

/-- `X` has a `k`-dimensional negative-definite subspace, i.e. `n₋(X) ≥ k` in the sense of
Carmeli et al.: there is an injective `d × k` matrix `V` on which the quadratic form of `X`
is everywhere negative. -/
public def HasNegDefSubspace {d : Type*} [Fintype d] (X : Matrix d d ℝ) (k : ℕ) : Prop :=
  ∃ V : Matrix d (Fin k) ℝ, Function.Injective V.mulVec ∧
    ∀ y : Fin k → ℝ, y ≠ 0 → quad X (V.mulVec y) < 0

/-- `X` has a `k`-dimensional positive-definite subspace, i.e. `n₊(X) ≥ k`. -/
public def HasPosDefSubspace {d : Type*} [Fintype d] (X : Matrix d d ℝ) (k : ℕ) : Prop :=
  ∃ V : Matrix d (Fin k) ℝ, Function.Injective V.mulVec ∧
    ∀ y : Fin k → ℝ, y ≠ 0 → 0 < quad X (V.mulVec y)

/-- Definition 1 of Sec. II, Eq. (1): rank-`r` completeness.  Two positive semidefinite
matrices of rank `≤ r` with the same measurement vector coincide. -/
public def IsRankRComplete {d m : Type*} [Fintype d] (E : POVMData d m) (r : ℕ) : Prop :=
  ∀ X₁ X₂ : Matrix d d ℝ, IsPSD X₁ → IsPSD X₂ → matRank X₁ ≤ r → matRank X₂ ≤ r →
    measurementMap E X₁ = measurementMap E X₂ → X₁ = X₂

/-- Definition 2 of Sec. II, Eq. (2): rank-`r` strict completeness.  A positive semidefinite
matrix of rank `≤ r` is determined among *all* positive semidefinite matrices by its
measurement vector. -/
public def IsRankRStrictlyComplete {d m : Type*} [Fintype d] (E : POVMData d m)
    (r : ℕ) : Prop :=
  ∀ X₁ X₂ : Matrix d d ℝ, IsPSD X₁ → IsPSD X₂ → matRank X₁ ≤ r →
    measurementMap E X₁ = measurementMap E X₂ → X₁ = X₂

/-- The kernel condition of Carmeli et al. (Sec. II, paragraph following Definition 2):
every nonzero symmetric element of `Ker(E)` has at least `r + 1` negative and at least
`r + 1` positive directions. -/
public def HasStrictKernelProperty {d m : Type*} [Fintype d] (E : POVMData d m)
    (r : ℕ) : Prop :=
  ∀ X : Matrix d d ℝ, IsSymmMat X → InKernel E X → X ≠ 0 →
    HasNegDefSubspace X (r + 1) ∧ HasPosDefSubspace X (r + 1)

/-- The Schur complement `M/A = C - B A⁻¹ Bᵀ` of the block matrix `[[A, Bᵀ], [B, C]]`,
Eq. (11) of Sec. IV A. -/
public noncomputable def schurComplement {d : Type*} [Fintype d] [DecidableEq d]
    (A B C : Matrix d d ℝ) : Matrix d d ℝ :=
  C - B * A⁻¹ * Matrix.transpose B

/-- The quadratic form is additive in the matrix: `quad (X - Y) v = quad X v - quad Y v`. -/
public theorem quad_sub {d : Type*} [Fintype d] (X Y : Matrix d d ℝ) (v : d → ℝ) :
    quad (X - Y) v = quad X v - quad Y v := by
  simp only [quad, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! ## Elementary structure of the measurement map -/

/-- The measurement map of Sec. II is additive on matrices:
`M_E[X - Y] = M_E[X] - M_E[Y]`. -/
public theorem measurementMap_sub {d m : Type*} [Fintype d] (E : POVMData d m)
    (X Y : Matrix d d ℝ) :
    measurementMap E (X - Y) = measurementMap E X - measurementMap E Y := by
  funext μ
  simp only [measurementMap, Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub]

/-- Equal measurement vectors define a kernel element, as in the alternative formulation of
Definition 1 in Sec. II: the difference `Δ = X - Y` lies in `Ker(E)`. -/
public theorem inKernel_sub_of_measurementMap_eq {d m : Type*} [Fintype d] (E : POVMData d m)
    {X Y : Matrix d d ℝ} (h : measurementMap E X = measurementMap E Y) :
    InKernel E (X - Y) := by
  intro μ
  have hμ : measurementMap E X μ = measurementMap E Y μ := congrFun h μ
  simpa only [measurementMap, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] using hμ

/-- Sec. II, immediately after the definition of `Ker(E)`: every element of the kernel of a
POVM is traceless, because the POVM elements sum to the identity. -/
public theorem trace_eq_zero_of_mem_kernel {d m : Type*} [Fintype d] [DecidableEq d]
    [Fintype m] (E : POVMData d m) (hE : IsPOVM E) {X : Matrix d d ℝ} (hX : InKernel E X) :
    X.trace = 0 := by
  calc X.trace = (1 * X).trace := by rw [Matrix.one_mul]
    _ = ((∑ μ, E.effect μ) * X).trace := by rw [hE.2]
    _ = (∑ μ, E.effect μ * X).trace := by rw [Finset.sum_mul]
    _ = ∑ μ, (E.effect μ * X).trace := by rw [Matrix.trace_sum]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro μ _
        exact hX μ

/-! ## Comparing the notions of completeness -/

/-- Definition 2 implies Definition 1 of Sec. II: rank-`r` strict completeness implies
rank-`r` completeness. -/
public theorem strictlyComplete_implies_complete {d m : Type*} [Fintype d]
    (E : POVMData d m) (r : ℕ) (h : IsRankRStrictlyComplete E r) : IsRankRComplete E r := by
  intro X₁ X₂ h₁ h₂ hr₁ _ hmeas
  exact h X₁ X₂ h₁ h₂ hr₁ hmeas

/-- Rank-`r` strict completeness of Definition 2 is monotone in `r`. -/
public theorem strictlyComplete_mono {d m : Type*} [Fintype d] (E : POVMData d m)
    {r r' : ℕ} (hr : r' ≤ r) (h : IsRankRStrictlyComplete E r) :
    IsRankRStrictlyComplete E r' := by
  intro X₁ X₂ h₁ h₂ hr₁ hmeas
  exact h X₁ X₂ h₁ h₂ (le_trans hr₁ hr) hmeas

/-- Corollary 1 (uniqueness), Eq. (5) of Sec. III: for a rank-`r` strictly-complete POVM the
feasible set `{X : M_E[X] = M_E[ρ], X ≥ 0}` consists of `ρ` alone, so every convex program
of the form of Eqs. (3) and (4) returns `ρ`. -/
public theorem eq_of_strictlyComplete {d m : Type*} [Fintype d] (E : POVMData d m)
    (r : ℕ) (h : IsRankRStrictlyComplete E r) {ρ X : Matrix d d ℝ}
    (hρ : IsPSD ρ) (hX : IsPSD X) (hr : matRank ρ ≤ r)
    (hmeas : measurementMap E ρ = measurementMap E X) : X = ρ := by
  exact (h ρ X hρ hX hr hmeas).symm

/-- Sec. IV A, Eqs. (16)--(19): if `P - N ∈ Ker(E)` with `P`, `N` positive semidefinite and
`matRank N ≤ r`, then a rank-`r` strictly-complete POVM forces `P = N`; the difference
`σ - ρ` of two PSD matrices with the same measurement vector has no bounded-rank negative
part. -/
public theorem eq_of_mem_kernel_of_psd_split {d m : Type*} [Fintype d] (E : POVMData d m)
    (r : ℕ) (h : IsRankRStrictlyComplete E r) {P N : Matrix d d ℝ}
    (hP : IsPSD P) (hN : IsPSD N) (hr : matRank N ≤ r) (hker : InKernel E (P - N)) :
    P = N := by
  have hzero : measurementMap E (P - N) = 0 := by
    funext μ
    exact hker μ
  have hsplit := measurementMap_sub E P N
  rw [hsplit] at hzero
  have hEq : measurementMap E P = measurementMap E N := sub_eq_zero.mp hzero
  exact (h N P hN hP hr hEq.symm).symm

/-- Sec. IV A, Eq. (18): the Schur complement of the block matrix `[[A, Bᵀ], [B, C + V]]` is
`C + V - B A⁻¹ Bᵀ = (C - B A⁻¹ Bᵀ) + V`, i.e. `σ/A = ρ/A + V`. -/
public theorem schurComplement_add_block {d : Type*} [Fintype d] [DecidableEq d]
    (A B C V : Matrix d d ℝ) :
    schurComplement A B (C + V) = schurComplement A B C + V := by
  simp only [schurComplement, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-! ## The kernel/inertia criterion -/

/-- Dimension count behind the inertia criterion of Sec. II: if the quadratic form of `X` is
positive on the image of an injective `d × k` matrix `V`, then `k ≤ matRank X`. -/
public theorem le_matRank_of_posDef_on_range {d : Type*} [Fintype d] {X : Matrix d d ℝ}
    {k : ℕ} {V : Matrix d (Fin k) ℝ} (_hVinj : Function.Injective V.mulVec)
    (hpos : ∀ y : Fin k → ℝ, y ≠ 0 → 0 < quad X (V.mulVec y)) :
    k ≤ matRank X := by
  let f : (Fin k → ℝ) →ₗ[ℝ] Submodule.span ℝ (Set.range X.mulVec) :=
    { toFun := fun y => ⟨X.mulVec (V.mulVec y), Submodule.subset_span ⟨V.mulVec y, rfl⟩⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        simp [Matrix.mulVec_add]
      map_smul' := by
        intro c y
        apply Subtype.ext
        simp [Matrix.mulVec_smul] }
  have hf : Function.Injective f := by
    intro y z hyz
    have h1 : X.mulVec (V.mulVec y) = X.mulVec (V.mulVec z) := congrArg Subtype.val hyz
    by_contra hne
    have hsub : y - z ≠ 0 := sub_ne_zero.mpr hne
    have h2 : X.mulVec (V.mulVec (y - z)) = 0 := by
      simp only [Matrix.mulVec_sub, h1, sub_self]
    have h3 : 0 < quad X (V.mulVec (y - z)) := hpos (y - z) hsub
    have h4 : quad X (V.mulVec (y - z)) = 0 := by
      simp [quad, h2]
    rw [h4] at h3
    exact lt_irrefl 0 h3
  have hfin : Module.finrank ℝ (Fin k → ℝ) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range X.mulVec)) :=
    LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hk : Module.finrank ℝ (Fin k → ℝ) = k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hk] at hfin
  simpa only [matRank] using hfin

/-- Sufficiency half of the kernel/inertia criterion of Sec. II (Carmeli et al.): if every
nonzero symmetric element of `Ker(E)` has at least `r + 1` negative directions, then `E` is
rank-`r` strictly complete in the sense of Definition 2, Eq. (2). -/
public theorem strictlyComplete_of_negDefKernel {d m : Type*} [Fintype d] (E : POVMData d m)
    (r : ℕ) (hker : ∀ X : Matrix d d ℝ, IsSymmMat X → InKernel E X → X ≠ 0 →
      HasNegDefSubspace X (r + 1)) :
    IsRankRStrictlyComplete E r := by
  intro X₁ X₂ h₁ h₂ hr₁ hmeas
  by_contra hne
  have hsymm : IsSymmMat (X₂ - X₁) := by
    show Matrix.transpose (X₂ - X₁) = X₂ - X₁
    rw [Matrix.transpose_sub, h₂.1, h₁.1]
  have hker' : InKernel E (X₂ - X₁) := inKernel_sub_of_measurementMap_eq E hmeas.symm
  have hne' : X₂ - X₁ ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp h).symm
  obtain ⟨V, hVinj, hVneg⟩ := hker (X₂ - X₁) hsymm hker' hne'
  have hpos : ∀ y : Fin (r + 1) → ℝ, y ≠ 0 → 0 < quad X₁ (V.mulVec y) := by
    intro y hy
    have hneg : quad (X₂ - X₁) (V.mulVec y) < 0 := hVneg y hy
    rw [quad_sub] at hneg
    have h₂' : 0 ≤ quad X₂ (V.mulVec y) := h₂.2 (V.mulVec y)
    linarith
  have hle : r + 1 ≤ matRank X₁ :=
    le_matRank_of_posDef_on_range (X := X₁) (k := r + 1) (V := V) hVinj hpos
  exact absurd (Nat.lt_of_succ_le (le_trans hle hr₁)) (Nat.lt_irrefl r)

/-- The two-sided kernel condition `HasStrictKernelProperty` of Sec. II implies rank-`r`
strict completeness (Definition 2): the negative-definite half already suffices. -/
public theorem strictlyComplete_of_strictKernelProperty {d m : Type*} [Fintype d]
    (E : POVMData d m) (r : ℕ) (h : HasStrictKernelProperty E r) :
    IsRankRStrictlyComplete E r := by
  apply strictlyComplete_of_negDefKernel E r
  intro X hX hker hne
  exact (h X hX hker hne).1

end

end QatlibQuantumMeasurement.Papers.StrictBound16
