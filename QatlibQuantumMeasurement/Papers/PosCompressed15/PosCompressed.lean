module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.StrictComplete

/-!
# Positivity-driven uniqueness for compressed-sensing quantum tomography

Formal companion to A. Kalev, R. L. Kosut and I. H. Deutsch, *Informationally complete
measurements from compressed sensing methodology*, arXiv:1502.00536v1, Sections II-III
(Theorem 1, Eq. (4), Lemma 2 and Appendix A).

The sensing map is a complex-linear map `A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)`,
the target `ρ₀` is positive semidefinite and `p = A ρ₀` is its measurement record.  The main
results are:

* `feasibleSet_eq_singleton_iff` : Theorem 1 in strict positive-cone form, namely
  `{ρ ≥ 0 | A ρ = A ρ₀} = {ρ₀}` if and only if `ker A` contains no nonzero deviation `Δ`
  with `ρ₀ + Δ ≥ 0`;
* `trace_eq_const_on_feasibleSet` : when `I ∈ range A*` the trace is a function of the
  record, so trace (nuclear-norm) minimisation over the positive feasible set is trivial;
* `feasibleSet_eq_singleton_of_restrictedIsometry` and
  `feasibleSet_eq_singleton_of_nullspaceProperty` : RIP / null-space stability bounds on
  positive deviations force `ρ₀` to be the unique positive semidefinite solution.
-/

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.PosCompressed15

@[expose] public section

variable {d m : ℕ}

/-- The positive feasible set of the recovery problem of arXiv:1502.00536v1, Sec. II: all
positive semidefinite matrices whose measurement record under the sensing map `A` agrees
with the record `A ρ₀` of the target. -/
public def feasibleSet (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  QatlibQuantumMeasurement.Concepts.StrictComplete.psdFeasibleSet A ρ₀

/-- The positive feasible set written in terms of the measurement record `p` (Eq. (4) of
1502.00536v1). -/
public def feasibleSetOf (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (p : Fin m → ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | Matrix.PosSemidef ρ ∧ A ρ = p}

/-- The nonzero kernel deviations of `A` that keep `ρ₀` inside the positive semidefinite
cone, i.e. the directions `Δ = ρ - ρ₀` along which a second positive solution of
`A ρ = A ρ₀` can sit (Theorem 1 of 1502.00536v1). -/
public def coneKernelDeviations (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {Δ | Δ ≠ 0 ∧ A Δ = 0 ∧ Matrix.PosSemidef (ρ₀ + Δ)}

/-- **Consistency of the two descriptions of the feasible set (1502.00536v1, Sec. II,
Eq. (4)).** For a record `p` that comes from the target, `p = A ρ₀`, the set
`{ρ ≥ 0 | A ρ = p}` coincides with `{ρ ≥ 0 | A ρ = A ρ₀}`. -/
public theorem feasibleSetOf_eq (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) {p : Fin m → ℂ} (hp : p = A ρ₀) :
    feasibleSetOf A p = feasibleSet A ρ₀ := by
  ext ρ
  simp only [feasibleSetOf, feasibleSet,
    QatlibQuantumMeasurement.Concepts.StrictComplete.psdFeasibleSet, Set.mem_ofPred_eq, hp]

/-- **Theorem 1 of 1502.00536v1, Eq. (4), strict positive-cone form.** For a positive
semidefinite target `ρ₀`, the feasible set `{ρ | ρ ≥ 0, A ρ = A ρ₀}` is the singleton
`{ρ₀}` if and only if the kernel of `A` contains no nonzero deviation `Δ` with
`ρ₀ + Δ ≥ 0`. -/
public theorem feasibleSet_eq_singleton_iff
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (hρ₀ : Matrix.PosSemidef ρ₀) :
    feasibleSet A ρ₀ = {ρ₀} ↔ coneKernelDeviations A ρ₀ = ∅ := by
  rw [feasibleSet,
    QatlibQuantumMeasurement.Concepts.StrictComplete.psdFeasibleSet_eq_singleton_iff A hρ₀,
    QatlibQuantumMeasurement.Concepts.StrictComplete.strictlyCompleteAt_iff_ker_disjoint]
  constructor
  · intro h
    ext Δ
    simp only [coneKernelDeviations, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hΔne, hΔker, hΔpsd⟩
    exact hΔne (h Δ hΔker hΔpsd)
  · intro h Δ hΔker hΔpsd
    by_contra hΔne
    have hmem : Δ ∈ coneKernelDeviations A ρ₀ := ⟨hΔne, hΔker, hΔpsd⟩
    rw [h] at hmem
    exact hmem

/-- Cone-restricted injectivity of the sensing map at `ρ₀`: every nonzero deviation that
keeps `ρ₀` inside the positive cone is detected by the measurements. This is the property
extracted from the RIP lower bound `‖A[Δ]‖₂ ≥ c ‖Δ‖_F` on positive semidefinite
differences (Theorem 1 and Lemma 2 of 1502.00536v1). -/
public def ConeInjectiveAt (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (ρ₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ Δ : Matrix (Fin d) (Fin d) ℂ, Δ ≠ 0 → Matrix.PosSemidef (ρ₀ + Δ) → A Δ ≠ 0

/-- **Theorem 1, uniqueness step (1502.00536v1, Sec. II).** If `A` is injective on the
nonzero deviations that keep `ρ₀` positive semidefinite, then `ρ₀` is the unique positive
semidefinite solution of `A ρ = A ρ₀`. -/
public theorem feasibleSet_eq_singleton_of_coneInjective
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (hρ₀ : Matrix.PosSemidef ρ₀) (h : ConeInjectiveAt A ρ₀) :
    feasibleSet A ρ₀ = {ρ₀} := by
  rw [feasibleSet_eq_singleton_iff A ρ₀ hρ₀]
  ext Δ
  simp only [coneKernelDeviations, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  constructor
  · rintro ⟨hΔne, hΔker, hΔpsd⟩
    exact h Δ hΔne hΔpsd hΔker
  · intro hf
    exact hf.elim

/-- The restricted isometry property (RIP) of 1502.00536v1, Sec. II, Eqs. (3)-(4), in the
form `(1 - δ) ‖M‖² ≤ ‖A[M]‖² ≤ (1 + δ) ‖M‖²`, stated for a Frobenius-type measure `ν` on
matrices and a norm `vecN` on measurement records. -/
public def RestrictedIsometry (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (δ : ℝ)
    (ν : Matrix (Fin d) (Fin d) ℂ → ℝ) (vecN : (Fin m → ℂ) → ℝ) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℂ,
    (1 - δ) * ν M ≤ vecN (A M) ∧ vecN (A M) ≤ (1 + δ) * ν M

/-- **RIP implies cone-restricted injectivity (1502.00536v1, Theorem 1, Sec. II and
App. A).** If `A` obeys the RIP lower bound with constant `δ < 1`, the Frobenius-type
measure `ν` is positive on nonzero matrices and the record measure vanishes at the zero
record, then no nonzero positive semidefinite deviation of `ρ₀` lies in `ker A`. -/
public theorem coneInjectiveAt_of_restrictedIsometry
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (δ : ℝ) (hδ : δ < 1) (ν : Matrix (Fin d) (Fin d) ℂ → ℝ) (vecN : (Fin m → ℂ) → ℝ)
    (hν : ∀ Δ : Matrix (Fin d) (Fin d) ℂ, Δ ≠ 0 → 0 < ν Δ) (hvec : vecN 0 = 0)
    (hRIP : RestrictedIsometry A δ ν vecN) :
    ConeInjectiveAt A ρ₀ := by
  intro Δ hΔne _hΔpsd hΔker
  have hlow : (1 - δ) * ν Δ ≤ vecN (A Δ) := (hRIP Δ).1
  have hpos : 0 < (1 - δ) * ν Δ := mul_pos (by linarith) (hν Δ hΔne)
  rw [hΔker, hvec] at hlow
  linarith

/-- **Theorem 1, Eq. (4), RIP form (1502.00536v1, Sec. II).** A sensing map satisfying the
RIP with `δ < 1`, together with positivity of the target, makes `ρ₀` the unique positive
semidefinite solution of `A ρ = A ρ₀`. -/
public theorem feasibleSet_eq_singleton_of_restrictedIsometry
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (hρ₀ : Matrix.PosSemidef ρ₀) (δ : ℝ) (hδ : δ < 1)
    (ν : Matrix (Fin d) (Fin d) ℂ → ℝ) (vecN : (Fin m → ℂ) → ℝ)
    (hν : ∀ Δ : Matrix (Fin d) (Fin d) ℂ, Δ ≠ 0 → 0 < ν Δ) (hvec : vecN 0 = 0)
    (hRIP : RestrictedIsometry A δ ν vecN) :
    feasibleSet A ρ₀ = {ρ₀} :=
  feasibleSet_eq_singleton_of_coneInjective A ρ₀ hρ₀
    (coneInjectiveAt_of_restrictedIsometry A ρ₀ δ hδ ν vecN hν hvec hRIP)

noncomputable section

/-- The squared Frobenius norm `‖M‖_F² = ∑ᵢⱼ |Mᵢⱼ|²` of a complex `d × d` matrix
(1502.00536v1, Sec. II, definition of `‖·‖_F`). -/
public def frobNormSq (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- The squared Euclidean norm `‖v‖₂² = ∑μ |vμ|²` of a measurement record
(1502.00536v1, Sec. II, definition of `‖A[M]‖₂`). -/
public def vecNormSq (v : Fin m → ℂ) : ℝ :=
  ∑ μ, ‖v μ‖ ^ 2

end

/-- The squared Frobenius norm is nonnegative (1502.00536v1, Sec. II, Eq. (3)). -/
public theorem frobNormSq_nonneg (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSq M := by
  simp only [frobNormSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The squared Frobenius norm is positive on nonzero matrices (1502.00536v1, Sec. II,
Eq. (3)). -/
public theorem frobNormSq_pos {M : Matrix (Fin d) (Fin d) ℂ} (hM : M ≠ 0) :
    0 < frobNormSq M := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin d, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (by
      ext i j
      exact h i j)
  have hterm : 0 < ‖M i j‖ ^ 2 := by
    have hne : ‖M i j‖ ≠ 0 := fun h => hij (norm_eq_zero.mp h)
    exact pow_pos (lt_of_le_of_ne (norm_nonneg (M i j)) (Ne.symm hne)) 2
  have hinner : ‖M i j‖ ^ 2 ≤ ∑ j' : Fin d, ‖M i j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have houter : (∑ j' : Fin d, ‖M i j'‖ ^ 2) ≤ frobNormSq M := by
    have hsum := Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, ‖M i' j'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    simpa only [frobNormSq] using hsum
  linarith

/-- The squared Frobenius norm does not vanish on nonzero matrices (1502.00536v1,
Sec. II, Eq. (3)). -/
public theorem frobNormSq_ne_zero {M : Matrix (Fin d) (Fin d) ℂ} (hM : M ≠ 0) :
    frobNormSq M ≠ 0 :=
  ne_of_gt (frobNormSq_pos hM)

/-- The squared Euclidean norm of the zero measurement record vanishes (1502.00536v1,
Sec. II, Eq. (3)). -/
public theorem vecNormSq_zero : vecNormSq (0 : Fin m → ℂ) = 0 := by
  simp [vecNormSq]

/-- **Theorem 1, Eq. (4), Frobenius form (1502.00536v1, Sec. II).** With `ν = ‖·‖_F²` and
`vecN = ‖·‖₂²`, the RIP `(1 - δ) ‖M‖_F² ≤ ‖A[M]‖₂² ≤ (1 + δ) ‖M‖_F²` with `δ < 1` makes
`ρ₀` the unique positive semidefinite solution of `A ρ = A ρ₀`. -/
public theorem feasibleSet_eq_singleton_of_frobenius_restrictedIsometry
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (hρ₀ : Matrix.PosSemidef ρ₀) (δ : ℝ) (hδ : δ < 1)
    (hRIP : RestrictedIsometry A δ frobNormSq vecNormSq) :
    feasibleSet A ρ₀ = {ρ₀} :=
  feasibleSet_eq_singleton_of_restrictedIsometry A ρ₀ hρ₀ δ hδ frobNormSq vecNormSq
    (fun _ h => frobNormSq_pos h) vecNormSq_zero hRIP

/-- **Null-space / RIP stability form of Theorem 1 (1502.00536v1, Sec. II-III).** Let `P` be
the linear projection onto the tangent space `T` of the (at most) rank-`r` matrices, so
that `P Δ` is the `T`-part of `Δ` and `Δ - P Δ` its `T⊥`-part. If no nonzero element of
`ker A` has its `T`-part strictly smaller than its `T⊥`-part in squared Frobenius norm,
while every nonzero positive semidefinite deviation of `ρ₀` does, then `ρ₀` is the unique
positive semidefinite solution of `A ρ = A ρ₀`. -/
public theorem feasibleSet_eq_singleton_of_nullspaceProperty
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (hρ₀ : Matrix.PosSemidef ρ₀)
    (P : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hNSP : ∀ Δ : Matrix (Fin d) (Fin d) ℂ, Δ ≠ 0 → A Δ = 0 →
      frobNormSq (P Δ) ≤ frobNormSq (Δ - P Δ))
    (hCone : ∀ Δ : Matrix (Fin d) (Fin d) ℂ, Δ ≠ 0 → Matrix.PosSemidef (ρ₀ + Δ) →
      frobNormSq (Δ - P Δ) < frobNormSq (P Δ)) :
    feasibleSet A ρ₀ = {ρ₀} := by
  refine feasibleSet_eq_singleton_of_coneInjective A ρ₀ hρ₀ ?_
  intro Δ hΔne hΔpsd hΔker
  have h1 := hNSP Δ hΔne hΔker
  have h2 := hCone Δ hΔne hΔpsd
  linarith

/-- The completeness condition `I ∈ range A*` of 1502.00536v1 (App. A), in dual-frame form:
`h` is a vector of coefficients whose measurement functionals sum to the trace functional,
`Tr M = ∑μ h μ (A M) μ` for every `M`. -/
public def HasTraceDualFrame (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ))
    (h : Fin m → ℂ) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℂ, Matrix.trace M = ∑ μ, h μ * A M μ

/-- **Lemma 2 / App. A, trace preservation (1502.00536v1).** If `I ∈ range A*` (witnessed by
the dual frame `h`), then the trace is a function of the measurement record:
`A ρ = A ρ₀` implies `Tr ρ = Tr ρ₀`. -/
public theorem trace_eq_of_measurement_eq
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ ρ : Matrix (Fin d) (Fin d) ℂ)
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h) (hA : A ρ = A ρ₀) :
    Matrix.trace ρ = Matrix.trace ρ₀ := by
  calc Matrix.trace ρ = ∑ μ, h μ * A ρ μ := hframe ρ
    _ = ∑ μ, h μ * A ρ₀ μ := by rw [hA]
    _ = Matrix.trace ρ₀ := (hframe ρ₀).symm

/-- **Lemma 2, trace-preserving uniqueness step (1502.00536v1, App. A-B).** Every positive
semidefinite solution of `A ρ = A ρ₀` carries the same trace as `ρ₀`. -/
public theorem trace_eq_of_mem_feasibleSet
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ ∈ feasibleSet A ρ₀) : Matrix.trace ρ = Matrix.trace ρ₀ :=
  trace_eq_of_measurement_eq A ρ₀ ρ hframe hρ.2

/-- On the positive feasible set the trace is constant (1502.00536v1, Lemma 2, App. B). -/
public theorem trace_eq_on_feasibleSet
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h)
    {ρ ρ' : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ ∈ feasibleSet A ρ₀)
    (hρ' : ρ' ∈ feasibleSet A ρ₀) : Matrix.trace ρ = Matrix.trace ρ' := by
  rw [trace_eq_of_mem_feasibleSet A ρ₀ hframe hρ,
    trace_eq_of_mem_feasibleSet A ρ₀ hframe hρ']

/-- **Lemma 2, triviality of trace (nuclear-norm) minimisation (1502.00536v1, App. A-B).**
When `I ∈ range A*`, the trace takes the single value `Tr ρ₀` on `{ρ ≥ 0 | A ρ = A ρ₀}`;
hence every feasible point minimises `Tr` over the positive feasible set and the trace
objective carries no information beyond the measurement record. -/
public theorem trace_eq_const_on_feasibleSet
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    {h : Fin m → ℂ} (hframe : HasTraceDualFrame A h) :
    ∃ c : ℂ, ∀ ρ ∈ feasibleSet A ρ₀, Matrix.trace ρ = c :=
  ⟨Matrix.trace ρ₀, fun _ hρ => trace_eq_of_mem_feasibleSet A ρ₀ hframe hρ⟩

/-- If the positive feasible set is the singleton `{ρ₀}` (Theorem 1 of 1502.00536v1,
Eq. (4)), then every feasible point is `ρ₀`. -/
public theorem eq_of_mem_feasibleSet_of_unique
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (huniq : feasibleSet A ρ₀ = {ρ₀}) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ ∈ feasibleSet A ρ₀) : ρ = ρ₀ := by
  have hmem : ρ ∈ ({ρ₀} : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    rw [← huniq]
    exact hρ
  simp at hmem; exact hmem

/-- **Eqs. (5)-(6) of 1502.00536v1 (Sec. II).** Once the positive feasible set is the
singleton `{ρ₀}`, every objective `C` — in particular every convex `C` of Eq. (5) and every
norm of the measurement error of Eq. (6) — attains its minimum on the feasible set only at
`ρ₀`. -/
public theorem minimiserSet_eq_singleton
    (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)) (ρ₀ : Matrix (Fin d) (Fin d) ℂ)
    (huniq : feasibleSet A ρ₀ = {ρ₀}) (C : Matrix (Fin d) (Fin d) ℂ → ℝ) :
    {ρ ∈ feasibleSet A ρ₀ | ∀ ρ' ∈ feasibleSet A ρ₀, C ρ ≤ C ρ'} = {ρ₀} := by
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ, _⟩
    exact eq_of_mem_feasibleSet_of_unique A ρ₀ huniq hρ
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [huniq]
      simp
    · intro ρ' hρ'
      rw [eq_of_mem_feasibleSet_of_unique A ρ huniq hρ']

end

end QatlibQuantumMeasurement.Papers.PosCompressed15
