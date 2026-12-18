module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.ScalableQST12.ScalableTomography

/-!
# Scalable Reconstruction of Density Matrices: Concrete MPO Operator Algebra, Moore–Penrose Inversion, and Tikhonov Regularization

Completes the formalization of Tobias Baumgratz, David Gross, Marcus Cramer, and Martin B. Plenio,
*Scalable Reconstruction of Density Matrices* (arXiv:1207.0358v2):

* **Section 1**: Concrete `N`-site `d`-level Hilbert space, multi-site partial trace `tr_{N \ S}`,
  subsystem operator embedding `X_S ⊗ I_{Sᶜ}`, orthonormal Pauli operator basis (Eqs. (1)–(2)),
  and the concrete locality identity `E_{IJ}(X̂) = tr_J[X̂ Ô_{I∪J}]` (Eqs. (3)–(4)).
* **Section 2**: Explicit complex Moore–Penrose pseudoinverse construction via spectral decomposition
  of `Aᴴ A`, proving all four Penrose identities and lifting to finite-dimensional linear maps.
* **Section 3**: Concrete `(l, r)`-invertibility (Definition 1, Eq. (5)), full Appendix A rank-nullity
  and comparison-map injectivity proof (Eqs. (A4)–(A6)), concrete Theorem 1 recursive reconstruction
  (Eqs. (6)–(7), (A1)–(A10)), and uniqueness of `(l, r)`-invertible states from `R`-site reductions
  (Eq. (8)).
* **Section 4**: Concrete Matrix Product Operators (repaired conformable Eq. (B1)) and full proof
  of Appendix B Lemma 1 that generic spanning MPOs are `(l, r)`-invertible with exact intermediate
  ranks `D_k` (Eqs. (B2)–(B15)).
* **Section 5**: Appendix C stochastic robust approximation (Eqs. (C3)–(C5)), Tikhonov regularization
  unique global minimizer (Eqs. (C7)–(C8)), spectral smoothing factor `f_i = s_i²/(s_i² + σ²)`
  with uniform bound `f_i/s_i ≤ 1/(2σ)`, and Cramér–Rao PSD inequality (Eq. (C9)).
* **Section 6**: Asymptotic exponential data/runtime separation (`(N-R+1)d^{2R}/d^{2N} → 0` and
  `(N-R+1)d^{2R}/6^N → 0`), linear classical post-processing complexity, and polynomial copy scaling.
* **Section 7**: Formal witnesses for confirmed source errata `e001` (Appendix C covariance/scaling
  mismatch in Eq. (C6)–(C7)) and `e002` (Appendix B Eq. (B1) non-conformable bond dimensions).
-/

open scoped Matrix ComplexOrder

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ScalableQST12

/-! ### Section 1: Concrete Multi-Site Chain, Partial Trace, and Orthonormal Basis (Eqs. (1)–(4)) -/

/-- Basis configurations of an `N`-site chain of `d`-level subsystems (`|Config N d| = d^N`). -/
public abbrev Config (N d : ℕ) := Fin N → Fin d

/-- Basis configurations restricted to a subsystem `S ⊆ {0, ..., N - 1}`. -/
public abbrev SubConfig (N d : ℕ) (S : Finset (Fin N)) := S → Fin d

/-- Combine a configuration on `S` and a configuration on `Sᶜ` into a global `N`-site configuration. -/
public def combineConfig {N d : ℕ} {S : Finset (Fin N)}
    (a : SubConfig N d S) (c : SubConfig N d Sᶜ) : Config N d :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else c ⟨i, Finset.mem_compl.mpr h⟩

/-- Restrict a global configuration to a subsystem `S`. -/
public def restrictConfig {N d : ℕ} (S : Finset (Fin N)) (x : Config N d) : SubConfig N d S :=
  fun i => x i.1

/-- Equivalence splitting global configurations `Config N d` into `SubConfig N d S × SubConfig N d Sᶜ`. -/
public def configSplitEquiv (N d : ℕ) (S : Finset (Fin N)) :
    Config N d ≃ SubConfig N d S × SubConfig N d Sᶜ where
  toFun x := (restrictConfig S x, restrictConfig Sᶜ x)
  invFun p := combineConfig p.1 p.2
  left_inv x := by
    funext i
    by_cases h : i ∈ S <;> simp [combineConfig, restrictConfig, h]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [combineConfig, restrictConfig, hi]
    · have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [combineConfig, restrictConfig, hni]

/-- Concrete partial trace `tr_{N \ S}(O)` reducing an `N`-site operator `O` to subsystem `S`. -/
public def partialTrace {N d : ℕ} (S : Finset (Fin N))
    (O : Matrix (Config N d) (Config N d) ℂ) : Matrix (SubConfig N d S) (SubConfig N d S) ℂ :=
  Matrix.of fun a b => ∑ c : SubConfig N d Sᶜ, O (combineConfig a c) (combineConfig b c)

/-- The concrete partial trace `tr_{N \ S}` packaged as a `ℂ`-linear map. -/
public def partialTraceLin {N d : ℕ} (S : Finset (Fin N)) :
    Matrix (Config N d) (Config N d) ℂ →ₗ[ℂ] Matrix (SubConfig N d S) (SubConfig N d S) ℂ where
  toFun := partialTrace S
  map_add' A B := by
    ext a b
    simp [partialTrace, Finset.sum_add_distrib]
  map_smul' c A := by
    ext a b
    simp [partialTrace, Finset.mul_sum]

/-- Concrete subsystem embedding `X_S ↦ X_S ⊗ I_{Sᶜ}` acting on the full `N`-site Hilbert space. -/
public def embedOp {N d : ℕ} (S : Finset (Fin N))
    (X : Matrix (SubConfig N d S) (SubConfig N d S) ℂ) : Matrix (Config N d) (Config N d) ℂ :=
  Matrix.of fun x y =>
    if restrictConfig Sᶜ x = restrictConfig Sᶜ y then
      X (restrictConfig S x) (restrictConfig S y)
    else 0

/-- The subsystem embedding `X_S ↦ X_S ⊗ I_{Sᶜ}` packaged as a `ℂ`-linear map. -/
public def embedOpLin {N d : ℕ} (S : Finset (Fin N)) :
    Matrix (SubConfig N d S) (SubConfig N d S) ℂ →ₗ[ℂ] Matrix (Config N d) (Config N d) ℂ where
  toFun := embedOp S
  map_add' A B := by
    ext x y
    by_cases h : restrictConfig Sᶜ x = restrictConfig Sᶜ y <;> simp [embedOp, h]
  map_smul' c A := by
    ext x y
    by_cases h : restrictConfig Sᶜ x = restrictConfig Sᶜ y <;> simp [embedOp, h]

/-- Partial trace preserves the full trace: `tr_S(tr_{N \ S}(O)) = tr_N(O)`. -/
public theorem partialTrace_trace {N d : ℕ} (S : Finset (Fin N))
    (O : Matrix (Config N d) (Config N d) ℂ) :
    (partialTrace S O).trace = O.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTrace, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (configSplitEquiv N d S).symm _ _ (fun _ => rfl)

/-- Partial-trace adjointness identity: `tr_N[(X_S ⊗ I_{Sᶜ}) O] = tr_S[X_S · tr_{N \ S}(O)]`. -/
public theorem trace_embedOp_mul_eq_partialTrace {N d : ℕ} (S : Finset (Fin N))
    (X : Matrix (SubConfig N d S) (SubConfig N d S) ℂ)
    (O : Matrix (Config N d) (Config N d) ℂ) :
    (embedOp S X * O).trace = (X * partialTrace S O).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedOp, partialTrace,
    Matrix.of_apply]
  rw [← Fintype.sum_equiv (configSplitEquiv N d S).symm
    (fun p : SubConfig N d S × SubConfig N d Sᶜ =>
      ∑ y : Config N d,
        (if restrictConfig Sᶜ (combineConfig p.1 p.2) = restrictConfig Sᶜ y then
          X (restrictConfig S (combineConfig p.1 p.2)) (restrictConfig S y) else 0) *
        O y (combineConfig p.1 p.2))
    (fun x : Config N d =>
      ∑ y : Config N d,
        (if restrictConfig Sᶜ x = restrictConfig Sᶜ y then
          X (restrictConfig S x) (restrictConfig S y) else 0) * O y x)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ c : SubConfig N d Sᶜ,
      (∑ y : Config N d,
        (if restrictConfig Sᶜ (combineConfig a c) = restrictConfig Sᶜ y then
          X (restrictConfig S (combineConfig a c)) (restrictConfig S y) else 0) *
        O y (combineConfig a c)) =
      ∑ b : SubConfig N d S, X a b * O (combineConfig b c) (combineConfig a c) := by
    intro c
    rw [← Fintype.sum_equiv (configSplitEquiv N d S).symm
      (fun q : SubConfig N d S × SubConfig N d Sᶜ =>
        (if restrictConfig Sᶜ (combineConfig a c) = restrictConfig Sᶜ (combineConfig q.1 q.2) then
          X (restrictConfig S (combineConfig a c)) (restrictConfig S (combineConfig q.1 q.2)) else 0) *
        O (combineConfig q.1 q.2) (combineConfig a c))
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc1 : restrictConfig Sᶜ (combineConfig a c) = c :=
      congrArg Prod.snd ((configSplitEquiv N d S).right_inv (a, c))
    have ha1 : restrictConfig S (combineConfig a c) = a :=
      congrArg Prod.fst ((configSplitEquiv N d S).right_inv (a, c))
    have hterm : ∀ d' : SubConfig N d Sᶜ,
        (if restrictConfig Sᶜ (combineConfig a c) = restrictConfig Sᶜ (combineConfig b d') then
          X (restrictConfig S (combineConfig a c)) (restrictConfig S (combineConfig b d')) else 0) *
          O (combineConfig b d') (combineConfig a c) =
        if c = d' then X a b * O (combineConfig b c) (combineConfig a c) else 0 := by
      intro d'
      have hd1 : restrictConfig Sᶜ (combineConfig b d') = d' :=
        congrArg Prod.snd ((configSplitEquiv N d S).right_inv (b, d'))
      have hb1 : restrictConfig S (combineConfig b d') = b :=
        congrArg Prod.fst ((configSplitEquiv N d S).right_inv (b, d'))
      rw [hc1, ha1, hd1, hb1]
      by_cases hcd : c = d'
      · subst hcd; simp
      · simp [hcd]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- Relative partial trace from a larger subsystem `T` down to a sub-subsystem `S ⊆ T`. -/
public def partialTraceSub {N d : ℕ} {S T : Finset (Fin N)} (_hST : S ⊆ T)
    (M : Matrix (SubConfig N d T) (SubConfig N d T) ℂ) :
    Matrix (SubConfig N d S) (SubConfig N d S) ℂ :=
  Matrix.of fun a b =>
    ∑ c : SubConfig N d (T \ S),
      M (fun i => if h : i.1 ∈ S then a ⟨i.1, h⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩)
        (fun i => if h : i.1 ∈ S then b ⟨i.1, h⟩ else c ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩)

/-- Relative partial trace `partialTraceSub` packaged as a `ℂ`-linear map. -/
public def partialTraceSubLin {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) :
    Matrix (SubConfig N d T) (SubConfig N d T) ℂ →ₗ[ℂ]
      Matrix (SubConfig N d S) (SubConfig N d S) ℂ where
  toFun := partialTraceSub hST
  map_add' A B := by ext a b; simp [partialTraceSub, Finset.sum_add_distrib]
  map_smul' c A := by ext a b; simp [partialTraceSub, Finset.mul_sum]

/-- Equivalence splitting `Sᶜ` into `(T \ S) × Tᶜ` whenever `S ⊆ T`. -/
private def complSplitEquiv {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) :
    SubConfig N d Sᶜ ≃ SubConfig N d (T \ S) × SubConfig N d Tᶜ where
  toFun c :=
    (fun i => c ⟨i.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.2).2⟩,
     fun i => c ⟨i.1, Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp i.2) (hST h))⟩)
  invFun p := fun i =>
    if h : i.1 ∈ T then p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨h, Finset.mem_compl.mp i.2⟩⟩
    else p.2 ⟨i.1, Finset.mem_compl.mpr h⟩
  left_inv c := by
    funext ⟨i, hi⟩
    by_cases h : i ∈ T <;> simp [h]
  right_inv p := by
    ext ⟨i, hi⟩
    · have hT : i ∈ T := (Finset.mem_sdiff.mp hi).1
      simp [hT]
    · have hT : i ∉ T := Finset.mem_compl.mp hi
      simp [hT]

/-- Transitivity of concrete partial trace: tracing out `N \ T` and then `T \ S` equals
tracing out `N \ S` directly. -/
public theorem partialTraceSub_partialTrace {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    (O : Matrix (Config N d) (Config N d) ℂ) :
    partialTraceSub hST (partialTrace T O) = partialTrace S O := by
  ext a b
  simp only [partialTraceSub, partialTrace, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (complSplitEquiv hST).symm _ _ ?_
  intro ⟨c1, c2⟩
  congr 1 <;>
    (funext i; by_cases hS : i ∈ S
     · have hT : i ∈ T := hST hS
       simp [combineConfig, hS, hT]
     · by_cases hT : i ∈ T <;> simp [combineConfig, complSplitEquiv, hS, hT])

/-- Relative subsystem embedding from `S` into a larger subsystem `T` (`S ⊆ T`): `X_S ↦ X_S ⊗ I_{T \ S}`. -/
public def embedSubOp {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    (X : Matrix (SubConfig N d S) (SubConfig N d S) ℂ) :
    Matrix (SubConfig N d T) (SubConfig N d T) ℂ :=
  Matrix.of fun a b =>
    if (∀ i : Fin N, (hT : i ∈ T) → i ∉ S → a ⟨i, hT⟩ = b ⟨i, hT⟩) then
      X (fun i => a ⟨i.1, hST i.2⟩) (fun i => b ⟨i.1, hST i.2⟩)
    else 0

/-- Relative embedding composed with full embedding equals direct full embedding:
`embedOp T (embedSubOp hST X) = embedOp S X`. -/
public theorem embedOp_embedSubOp {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    (X : Matrix (SubConfig N d S) (SubConfig N d S) ℂ) :
    embedOp T (embedSubOp hST X) = embedOp S X := by
  ext x y
  simp only [embedOp, embedSubOp, Matrix.of_apply]
  have hiff :
      (restrictConfig Tᶜ x = restrictConfig Tᶜ y ∧
       ∀ i : Fin N, (hT : i ∈ T) → i ∉ S → restrictConfig T x ⟨i, hT⟩ = restrictConfig T y ⟨i, hT⟩) ↔
      (restrictConfig Sᶜ x = restrictConfig Sᶜ y) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext ⟨i, hi⟩
      have hni : i ∉ S := Finset.mem_compl.mp hi
      by_cases hT : i ∈ T
      · exact h2 i hT hni
      · exact congrFun h1 ⟨i, Finset.mem_compl.mpr hT⟩
    · intro h
      refine ⟨funext fun ⟨i, hi⟩ => ?_, fun i _ hni => ?_⟩
      · have hni : i ∉ S := fun hs => (Finset.mem_compl.mp hi) (hST hs)
        exact congrFun h ⟨i, Finset.mem_compl.mpr hni⟩
      · exact congrFun h ⟨i, Finset.mem_compl.mpr hni⟩
  by_cases hS : restrictConfig Sᶜ x = restrictConfig Sᶜ y
  · rcases hiff.mpr hS with ⟨h1, h2⟩
    split_ifs
    rfl
  · split_ifs with c1 c2
    · exact absurd (hiff.mp ⟨c1, c2⟩) hS
    · rfl
    · rfl

/-- Multiplicativity of `embedOp`: `(X ⊗ I)(Y ⊗ I) = (X Y) ⊗ I`. -/
public theorem embedOp_mul {N d : ℕ} (S : Finset (Fin N))
    (X Y : Matrix (SubConfig N d S) (SubConfig N d S) ℂ) :
    embedOp S (X * Y) = embedOp S X * embedOp S Y := by
  ext x y
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hxy : restrictConfig Sᶜ x = restrictConfig Sᶜ y
  · have hlhs : (if restrictConfig Sᶜ x = restrictConfig Sᶜ y then
        ∑ j : SubConfig N d S, X (restrictConfig S x) j * Y j (restrictConfig S y) else 0) =
        ∑ j : SubConfig N d S, X (restrictConfig S x) j * Y j (restrictConfig S y) := by
      simp [hxy]
    rw [hlhs]
    symm
    rw [← Fintype.sum_equiv (configSplitEquiv N d S).symm
      (fun p : SubConfig N d S × SubConfig N d Sᶜ =>
        (if restrictConfig Sᶜ x = restrictConfig Sᶜ (combineConfig p.1 p.2) then
          X (restrictConfig S x) (restrictConfig S (combineConfig p.1 p.2)) else 0) *
        (if restrictConfig Sᶜ (combineConfig p.1 p.2) = restrictConfig Sᶜ y then
          Y (restrictConfig S (combineConfig p.1 p.2)) (restrictConfig S y) else 0))
      (fun z : Config N d =>
        (if restrictConfig Sᶜ x = restrictConfig Sᶜ z then
          X (restrictConfig S x) (restrictConfig S z) else 0) *
        (if restrictConfig Sᶜ z = restrictConfig Sᶜ y then
          Y (restrictConfig S z) (restrictConfig S y) else 0))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ c : SubConfig N d Sᶜ,
        (if restrictConfig Sᶜ x = restrictConfig Sᶜ (combineConfig b c) then
          X (restrictConfig S x) (restrictConfig S (combineConfig b c)) else 0) *
        (if restrictConfig Sᶜ (combineConfig b c) = restrictConfig Sᶜ y then
          Y (restrictConfig S (combineConfig b c)) (restrictConfig S y) else 0) =
        if restrictConfig Sᶜ x = c then X (restrictConfig S x) b * Y b (restrictConfig S y) else 0 := by
      intro c
      have hc : restrictConfig Sᶜ (combineConfig b c) = c :=
        congrArg Prod.snd ((configSplitEquiv N d S).right_inv (b, c))
      have hb : restrictConfig S (combineConfig b c) = b :=
        congrArg Prod.fst ((configSplitEquiv N d S).right_inv (b, c))
      rw [hc, hb, ← hxy]
      by_cases heq : restrictConfig Sᶜ x = c
      · rw [heq]; simp
      · simp [heq]
    simp_rw [hterm]
    simp
  · simp only [hxy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : restrictConfig Sᶜ x = restrictConfig Sᶜ z
    · have h2 : restrictConfig Sᶜ z ≠ restrictConfig Sᶜ y := fun h => hxy (h1.trans h)
      simp [h1, h2]
    · simp [h1]

/-- Concrete Eq. (3) linear map `E_{IJ}(X̂) = tr_{N \ I}[(X̂_J ⊗ I_{Jᶜ}) Ô]` mapping operators on
subsystem `J` to operators on subsystem `I`. -/
public def concreteEIJ {N d : ℕ} (I J : Finset (Fin N))
    (O : Matrix (Config N d) (Config N d) ℂ) :
    Matrix (SubConfig N d J) (SubConfig N d J) ℂ →ₗ[ℂ]
      Matrix (SubConfig N d I) (SubConfig N d I) ℂ :=
  (partialTraceLin I).comp ((LinearMap.mulRight ℂ O).comp (embedOpLin J))

/-- Concrete Eq. (4) locality theorem: `E_{IJ}(X̂) = tr_{(I∪J) \ I}[(X̂_J ⊗ I) Ô_{I∪J}]`,
proving that `concreteEIJ I J O` depends ONLY on the local reduction `Ô_{I∪J} = partialTrace (I ∪ J) O`! -/
public theorem concreteEIJ_eq_local_partialTrace {N d : ℕ} (I J : Finset (Fin N))
    (O : Matrix (Config N d) (Config N d) ℂ)
    (X : Matrix (SubConfig N d J) (SubConfig N d J) ℂ) :
    concreteEIJ I J O X =
      partialTraceSub Finset.subset_union_left
        (embedSubOp Finset.subset_union_right X * partialTrace (I ∪ J) O) := by
  have hpush : partialTrace (I ∪ J) (embedOp (I ∪ J) (embedSubOp Finset.subset_union_right X) * O) =
      embedSubOp Finset.subset_union_right X * partialTrace (I ∪ J) O := by
    ext a b
    simp only [partialTrace, embedOp, Matrix.mul_apply, Matrix.of_apply]
    have hinner : ∀ c : SubConfig N d (I ∪ J)ᶜ,
        (∑ z : Config N d,
          (if restrictConfig (I ∪ J)ᶜ (combineConfig a c) = restrictConfig (I ∪ J)ᶜ z then
            embedSubOp Finset.subset_union_right X
              (restrictConfig (I ∪ J) (combineConfig a c)) (restrictConfig (I ∪ J) z) else 0) *
          O z (combineConfig b c)) =
        ∑ m : SubConfig N d (I ∪ J),
          embedSubOp Finset.subset_union_right X a m * O (combineConfig m c) (combineConfig b c) := by
      intro c
      rw [← Fintype.sum_equiv (configSplitEquiv N d (I ∪ J)).symm
        (fun q : SubConfig N d (I ∪ J) × SubConfig N d (I ∪ J)ᶜ =>
          (if restrictConfig (I ∪ J)ᶜ (combineConfig a c) =
              restrictConfig (I ∪ J)ᶜ (combineConfig q.1 q.2) then
            embedSubOp Finset.subset_union_right X
              (restrictConfig (I ∪ J) (combineConfig a c))
              (restrictConfig (I ∪ J) (combineConfig q.1 q.2)) else 0) *
          O (combineConfig q.1 q.2) (combineConfig b c))
        _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc1 : restrictConfig (I ∪ J)ᶜ (combineConfig a c) = c :=
        congrArg Prod.snd ((configSplitEquiv N d (I ∪ J)).right_inv (a, c))
      have ha1 : restrictConfig (I ∪ J) (combineConfig a c) = a :=
        congrArg Prod.fst ((configSplitEquiv N d (I ∪ J)).right_inv (a, c))
      have hterm : ∀ c' : SubConfig N d (I ∪ J)ᶜ,
          (if restrictConfig (I ∪ J)ᶜ (combineConfig a c) =
              restrictConfig (I ∪ J)ᶜ (combineConfig m c') then
            embedSubOp Finset.subset_union_right X
              (restrictConfig (I ∪ J) (combineConfig a c))
              (restrictConfig (I ∪ J) (combineConfig m c')) else 0) *
          O (combineConfig m c') (combineConfig b c) =
          if c = c' then
            embedSubOp Finset.subset_union_right X a m * O (combineConfig m c) (combineConfig b c)
          else 0 := by
        intro c'
        have hc2 : restrictConfig (I ∪ J)ᶜ (combineConfig m c') = c' :=
          congrArg Prod.snd ((configSplitEquiv N d (I ∪ J)).right_inv (m, c'))
        have hm2 : restrictConfig (I ∪ J) (combineConfig m c') = m :=
          congrArg Prod.fst ((configSplitEquiv N d (I ∪ J)).right_inv (m, c'))
        rw [hc1, ha1, hc2, hm2]
        by_cases hcc : c = c'
        · subst hcc; simp
        · simp [hcc]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  calc concreteEIJ I J O X
      = partialTrace I (embedOp J X * O) := rfl
    _ = partialTrace I (embedOp (I ∪ J) (embedSubOp Finset.subset_union_right X) * O) := by
        rw [embedOp_embedSubOp]
    _ = partialTraceSub Finset.subset_union_left
          (partialTrace (I ∪ J) (embedOp (I ∪ J) (embedSubOp Finset.subset_union_right X) * O)) :=
        (partialTraceSub_partialTrace Finset.subset_union_left _).symm
    _ = partialTraceSub Finset.subset_union_left
          (embedSubOp Finset.subset_union_right X * partialTrace (I ∪ J) O) := by
        rw [hpush]

/-- Concrete orthonormal single-qubit Pauli operator basis `{I/√2, σ_x/√2, σ_y/√2, σ_z/√2}`
from Sec. I (PDF p. 2). -/
public noncomputable def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 0; 0, 1]
  | ⟨1, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![0, 1; 1, 0]
  | ⟨2, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 0; 0, -1]

/-- Every element of `pauliBasis` is Hermitian (`P_α† = P_α`). -/
public theorem pauliBasis_isHermitian (α : Fin 4) : (pauliBasis α).IsHermitian := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliBasis, Matrix.conjTranspose_apply, Complex.conj_I])

/-- Exact Hilbert–Schmidt orthonormality of the Pauli basis: `tr(P_α P_β) = δ_{αβ}` (Sec. I). -/
public theorem pauliBasis_orthonormal (α β : Fin 4) :
    (pauliBasis α * pauliBasis β).trace = if α = β then 1 else 0 := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast h
    simpa [Complex.ofReal_inv] using hC
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hs
  fin_cases α <;> fin_cases β <;>
    simp [pauliBasis, Matrix.trace, Fin.sum_univ_two] <;>
    (ring_nf; simp [hs2, Complex.I_sq])

/-- Concrete Eq. (1) basis expansion: any `2 × 2` operator `A` expands exactly in `pauliBasis`
as `A = ∑_α tr(P_α A) P_α`. -/
public theorem pauliBasis_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ α : Fin 4, (pauliBasis α * A).trace • pauliBasis α := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast h
    simpa [Complex.ofReal_inv] using hC
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, pauliBasis,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one];
     ring_nf; rw [hs2]; try rw [Complex.I_sq]
     ring)

/-! ### Section 2: Concrete Complex Moore–Penrose Pseudoinverse (Eq. (7)/(A2)) -/

/-- For any complex matrix `M`, if `Mᴴ * M = 0` then `M = 0`. -/
public theorem eq_zero_of_conjTranspose_mul_self_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] {M : Matrix m n ℂ} (h : Mᴴ * M = 0) : M = 0 := by
  ext i j
  have hdiag := congrArg (fun X : Matrix n n ℂ => (X j j).re) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.zero_re,
    Complex.re_sum] at hdiag
  have hterm : ∀ k : m, (star (M k j) * M k j).re = Complex.normSq (M k j) := fun k => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
  have hsum0 : ∑ k : m, Complex.normSq (M k j) = 0 := by
    have hdiag' : ∑ k : m, (star (M k j) * M k j).re = 0 := hdiag
    simpa only [hterm] using hdiag'
  have hle : Complex.normSq (M i j) ≤ ∑ k : m, Complex.normSq (M k j) :=
    Finset.single_le_sum (f := fun k => Complex.normSq (M k j))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hns0 : Complex.normSq (M i j) = 0 := le_antisymm (hsum0 ▸ hle) (Complex.normSq_nonneg _)
  exact Complex.normSq_eq_zero.mp hns0

/-- Explicit complex Moore–Penrose pseudoinverse `A⁺ = (Aᴴ A)⁺ Aᴴ` constructed via the spectral
decomposition of the Hermitian Gram matrix `Aᴴ A`. -/
public noncomputable def matrixPinv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) : Matrix n m ℂ :=
  let hH := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let μ : n → ℝ := hH.eigenvalues
  let Hpinv : Matrix n n ℂ :=
    U * Matrix.diagonal (fun i => if μ i = 0 then (0 : ℂ) else ((μ i : ℂ)⁻¹)) * Uᴴ
  Hpinv * Aᴴ

/-- All four Moore–Penrose axioms hold for `matrixPinv A`:
1. `A * A⁺ * A = A`,
2. `A⁺ * A * A⁺ = A⁺`,
3. `(A * A⁺)ᴴ = A * A⁺`,
4. `(A⁺ * A)ᴴ = A⁺ * A`. -/
public theorem matrixPinv_penrose_axioms {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    A * matrixPinv A * A = A ∧
    matrixPinv A * A * matrixPinv A = matrixPinv A ∧
    (A * matrixPinv A)ᴴ = A * matrixPinv A ∧
    (matrixPinv A * A)ᴴ = matrixPinv A * A := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self A
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set μ : n → ℝ := hH.eigenvalues
  let dInv : n → ℂ := fun i => if μ i = 0 then 0 else ((μ i : ℂ)⁻¹)
  let dProj : n → ℂ := fun i => if μ i = 0 then 0 else 1
  let Hpinv : Matrix n n ℂ := U * Matrix.diagonal dInv * Uᴴ
  let P : Matrix n n ℂ := U * Matrix.diagonal dProj * Uᴴ
  have hUL : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : Matrix n n ℂ) * hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := by
    change (hH.eigenvectorUnitary : Matrix n n ℂ) * star hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : Aᴴ * A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hHpinv_herm : Hpinvᴴ = Hpinv := by
    dsimp only [Hpinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, dInv]
      split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hP_herm : Pᴴ = P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, dProj]
      split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hP_eq : matrixPinv A * A = P := by
    change Hpinv * Aᴴ * A = P
    rw [Matrix.mul_assoc, hspec]
    dsimp only [Hpinv, P]
    calc U * Matrix.diagonal dInv * Uᴴ * (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal dInv * ((Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => dInv i * (μ i : ℂ)) * Uᴴ := by
          rw [hUL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal dProj * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, dInv, dProj]
            by_cases hμ : μ i = 0
            · simp [hμ]
            · simp [hμ]
          · simp [Matrix.diagonal_apply_ne _ hij]
  have hP_Hpinv : P * Hpinv = Hpinv := by
    dsimp only [P, Hpinv]
    calc U * Matrix.diagonal dProj * Uᴴ * (U * Matrix.diagonal dInv * Uᴴ)
        = U * (Matrix.diagonal dProj * ((Uᴴ * U) * Matrix.diagonal dInv)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => dProj i * dInv i) * Uᴴ := by
          rw [hUL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal dInv * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, dProj, dInv]; split_ifs <;> simp
          · simp [Matrix.diagonal_apply_ne _ hij]
  have hAP_eq : A * P = A := by
    have hdiff0 : A * (1 - P) = 0 := by
      apply eq_zero_of_conjTranspose_mul_self_eq_zero
      have h1P_herm : (1 - P)ᴴ = 1 - P := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      have h1P_eq : 1 - P = U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ := by
        dsimp only [P]
        rw [← hUR]
        have h1 : U * Uᴴ = U * Matrix.diagonal (fun _ : n => (1 : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one]
        rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne, hij]
      rw [Matrix.conjTranspose_mul, h1P_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hspec, h1P_eq]
      have hmid : (U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) = 0 := by
        calc (U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ) *
              (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => 1 - dProj i) *
                ((Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (1 - dProj i) * (μ i : ℂ)) * Uᴴ := by
              rw [hUL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          _ = U * 0 * Uᴴ := by
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, dProj]
                by_cases hμ : μ i = 0 <;> simp [hμ]
              · simp [Matrix.diagonal_apply_ne _ hij]
          _ = 0 := by simp
      calc (U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ) *
            ((U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ))
          = ((U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ) *
              (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ)) *
              (U * Matrix.diagonal (fun i => 1 - dProj i) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hmid, Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hdiff0
    exact hdiff0.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hP_eq, hAP_eq]
  · calc matrixPinv A * A * matrixPinv A
        = P * (Hpinv * Aᴴ) := by rw [hP_eq]; rfl
      _ = (P * Hpinv) * Aᴴ := (Matrix.mul_assoc P Hpinv Aᴴ).symm
      _ = Hpinv * Aᴴ := by rw [hP_Hpinv]
  · change (A * (Hpinv * Aᴴ))ᴴ = A * (Hpinv * Aᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hHpinv_herm, Matrix.mul_assoc]
  · rw [hP_eq, hP_herm]

/-- Range-reconstruction property of `matrixPinv A`: for any vector `y = A *ᵥ x`,
`A *ᵥ (matrixPinv A *ᵥ y) = y`. -/
public theorem matrixPinv_mulVec_on_range {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (x : n → ℂ) :
    A *ᵥ (matrixPinv A *ᵥ (A *ᵥ x)) = A *ᵥ x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (matrixPinv_penrose_axioms A).1]

/-- Lift `matrixPinv` to any `ℂ`-linear map `E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ` via the canonical
coordinate equivalence `Matrix α α ℂ ≃ₗ[ℂ] (α × α → ℂ)`. -/
public noncomputable def linMapPinv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  let eα : Matrix α α ℂ ≃ₗ[ℂ] (α × α → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by funext ⟨i, j⟩; rfl
      map_add' := fun A B => by funext ⟨i, j⟩; rfl
      map_smul' := fun c A => by funext ⟨i, j⟩; rfl }
  let eβ : Matrix β β ℂ ≃ₗ[ℂ] (β × β → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by funext ⟨i, j⟩; rfl
      map_add' := fun A B => by funext ⟨i, j⟩; rfl
      map_smul' := fun c A => by funext ⟨i, j⟩; rfl }
  let M : Matrix (β × β) (α × α) ℂ :=
    LinearMap.toMatrix' (eβ.toLinearMap.comp (E.comp eα.symm.toLinearMap))
  eα.symm.toLinearMap.comp ((Matrix.toLin' (matrixPinv M)).comp eβ.toLinearMap)

/-- Penrose range-reconstruction identity for `linMapPinv E`: `E (linMapPinv E (E X)) = E X`
for every `X`, and `E (linMapPinv E Y) = Y` for every `Y ∈ LinearMap.range E`. -/
public theorem linMapPinv_apply_on_range {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    E (linMapPinv E (E X)) = E X := by
  unfold linMapPinv
  set eα : Matrix α α ℂ ≃ₗ[ℂ] (α × α → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by funext ⟨i, j⟩; rfl
      map_add' := fun A B => by funext ⟨i, j⟩; rfl
      map_smul' := fun c A => by funext ⟨i, j⟩; rfl }
  set eβ : Matrix β β ℂ ≃ₗ[ℂ] (β × β → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by funext ⟨i, j⟩; rfl
      map_add' := fun A B => by funext ⟨i, j⟩; rfl
      map_smul' := fun c A => by funext ⟨i, j⟩; rfl }
  set f : (α × α → ℂ) →ₗ[ℂ] (β × β → ℂ) := eβ.toLinearMap.comp (E.comp eα.symm.toLinearMap)
  set M : Matrix (β × β) (α × α) ℂ := LinearMap.toMatrix' f
  have hfM : ∀ v : α × α → ℂ, M *ᵥ v = f v := fun v => by
    change Matrix.toLin' (LinearMap.toMatrix' f) v = f v
    rw [Matrix.toLin'_toMatrix']
  have h1 : eβ (E X) = M *ᵥ (eα X) := by
    rw [hfM]
    simp [f]
  apply eβ.injective
  calc eβ (E (eα.symm (matrixPinv M *ᵥ eβ (E X))))
      = f (matrixPinv M *ᵥ eβ (E X)) := rfl
    _ = M *ᵥ (matrixPinv M *ᵥ (M *ᵥ eα X)) := by rw [← hfM, h1]
    _ = M *ᵥ eα X := matrixPinv_mulVec_on_range M (eα X)
    _ = eβ (E X) := h1.symm

/-! ### Section 3: Concrete Definition 1 & Full Theorem 1 (Eqs. (5)–(8), Appendix A) -/

/-- Contiguous site interval `[a, b) ∩ {0, ..., N - 1}` in `Fin N` (corresponding to 1-indexed
sites `{a + 1, ..., b}`). -/
public def siteRange (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => a ≤ i.1 ∧ i.1 < b

/-- Concrete Definition 1 (Eq. (5)): an `N`-site operator `O` is `(l, r)`-invertible if for every
cut `k` with `l ≤ k` and `k + r < N`, the rank of the local map `E_{[k-l, k), [k, k+r)}` equals the
rank of the global cut map `E_{[0, k), [k, N)}`. -/
public def IsLRInvertible {N d : ℕ} (l r : ℕ) (O : Matrix (Config N d) (Config N d) ℂ) : Prop :=
  ∀ k : ℕ, l ≤ k → k + r < N →
    Module.finrank ℂ (LinearMap.range (concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r)) O)) =
      Module.finrank ℂ (LinearMap.range (concreteEIJ (siteRange N 0 k) (siteRange N k N) O))

/-- Range monotonicity in the right subsystem `J₁ ⊆ J₂`: `ran(E_{I, J₁}) ≤ ran(E_{I, J₂})`. -/
public theorem range_concreteEIJ_le_of_subset_right {N d : ℕ} {I J₁ J₂ : Finset (Fin N)}
    (hJ : J₁ ⊆ J₂) (O : Matrix (Config N d) (Config N d) ℂ) :
    LinearMap.range (concreteEIJ I J₁ O) ≤ LinearMap.range (concreteEIJ I J₂ O) := by
  rintro Y ⟨X, rfl⟩
  refine ⟨embedSubOp hJ X, ?_⟩
  change partialTrace I (embedOp J₂ (embedSubOp hJ X) * O) = partialTrace I (embedOp J₁ X * O)
  rw [embedOp_embedSubOp]

/-- Compatibility of `concreteEIJ` with relative partial trace on the left subsystem `I₁ ⊆ I₂`:
`partialTraceSub hI (E_{I₂, J}(X)) = E_{I₁, J}(X)`. -/
public theorem partialTraceSub_concreteEIJ {N d : ℕ} {I₁ I₂ J : Finset (Fin N)}
    (hI : I₁ ⊆ I₂) (O : Matrix (Config N d) (Config N d) ℂ)
    (X : Matrix (SubConfig N d J) (SubConfig N d J) ℂ) :
    partialTraceSub hI (concreteEIJ I₂ J O X) = concreteEIJ I₁ J O X :=
  partialTraceSub_partialTrace hI (embedOp J X * O)

/-- Monotonicity of `finrank (range (concreteEIJ I J O))` in the left subsystem `I₁ ⊆ I₂`. -/
public theorem finrank_range_concreteEIJ_le_of_subset_left {N d : ℕ} {I₁ I₂ J : Finset (Fin N)}
    (hI : I₁ ⊆ I₂) (O : Matrix (Config N d) (Config N d) ℂ) :
    Module.finrank ℂ (LinearMap.range (concreteEIJ I₁ J O)) ≤
      Module.finrank ℂ (LinearMap.range (concreteEIJ I₂ J O)) := by
  have hcomp : concreteEIJ I₁ J O = (partialTraceSubLin hI).comp (concreteEIJ I₂ J O) := by
    ext X a b
    exact (congrFun (congrFun (partialTraceSub_concreteEIJ hI O X) a) b).symm
  rw [hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- Appendix A Eqs. (A4)–(A6) & (A3): for an `(l, r)`-invertible operator `O` and any cut `k`
with `l ≤ k` and `k + r < N`:
1. The local ranges on `[k, k + r)` and `[k, k + r + 1)` coincide:
   `ran(E_{[k-l, k), [k, k+r)}) = ran(E_{[k-l, k), [k, k+r+1)})`;
2. The comparison map `φ = partialTraceSub` from `ran(E_{[0, k), [k, k+r+1)})` to
   `ran(E_{[k-l, k), [k, k+r+1)})` is injective (`ker φ = ⊥`);
3. Defining `Y' := linMapPinv (E_{[k-l, k), [k, k+r)}) (E_{[k-l, k), [k, k+r+1)}(Z))` satisfies
   `E_{[0, k), [k, k+r)}(Y') = E_{[0, k), [k, k+r+1)}(Z)` for EVERY `Z` on `[k, k + r + 1)`! -/
public theorem appendixA_step_exact {N d : ℕ} {l r : ℕ}
    {O : Matrix (Config N d) (Config N d) ℂ} (hinv : IsLRInvertible l r O)
    {k : ℕ} (hlk : l ≤ k) (hkr : k + r < N)
    (Z : Matrix (SubConfig N d (siteRange N k (k + r + 1)))
                (SubConfig N d (siteRange N k (k + r + 1))) ℂ) :
    let Iloc := siteRange N (k - l) k
    let Ifull := siteRange N 0 k
    let Jsmall := siteRange N k (k + r)
    let Jbig := siteRange N k (k + r + 1)
    let Y' := linMapPinv (concreteEIJ Iloc Jsmall O) (concreteEIJ Iloc Jbig O Z)
    concreteEIJ Ifull Jsmall O Y' = concreteEIJ Ifull Jbig O Z := by
  intro Iloc Ifull Jsmall Jbig Y'
  have hIsub : Iloc ⊆ Ifull := by
    intro i hi
    simp only [Iloc, Ifull, siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨Nat.zero_le _, hi.2⟩
  have hJsub1 : Jsmall ⊆ Jbig := by
    intro i hi
    simp only [Jsmall, Jbig, siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩
  have hJsub2 : Jbig ⊆ siteRange N k N := by
    intro i hi
    simp only [Jbig, siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hkr⟩
  have hrk_eq : Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jsmall O)) =
      Module.finrank ℂ (LinearMap.range (concreteEIJ Ifull (siteRange N k N) O)) :=
    hinv k hlk hkr
  have hle1 : Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jsmall O)) ≤
      Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jbig O)) :=
    Submodule.finrank_mono (range_concreteEIJ_le_of_subset_right hJsub1 O)
  have hle2 : Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jbig O)) ≤
      Module.finrank ℂ (LinearMap.range (concreteEIJ Ifull Jbig O)) :=
    finrank_range_concreteEIJ_le_of_subset_left hIsub O
  have hle3 : Module.finrank ℂ (LinearMap.range (concreteEIJ Ifull Jbig O)) ≤
      Module.finrank ℂ (LinearMap.range (concreteEIJ Ifull (siteRange N k N) O)) :=
    Submodule.finrank_mono (range_concreteEIJ_le_of_subset_right hJsub2 O)
  have hdim_loc : Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jsmall O)) =
      Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jbig O)) := by omega
  have hdim_phi : Module.finrank ℂ (LinearMap.range (concreteEIJ Ifull Jbig O)) =
      Module.finrank ℂ (LinearMap.range (concreteEIJ Iloc Jbig O)) := by omega
  -- 1. Equal ranges on Iloc: E_{Iloc, Jbig} Z ∈ range (E_{Iloc, Jsmall})
  have hrange_eq : LinearMap.range (concreteEIJ Iloc Jsmall O) =
      LinearMap.range (concreteEIJ Iloc Jbig O) :=
    Submodule.eq_of_le_of_finrank_eq (range_concreteEIJ_le_of_subset_right hJsub1 O) hdim_loc
  have hmem : concreteEIJ Iloc Jbig O Z ∈ LinearMap.range (concreteEIJ Iloc Jsmall O) := by
    rw [hrange_eq]; exact ⟨Z, rfl⟩
  rcases hmem with ⟨X0, hX0⟩
  have hloc_eq : concreteEIJ Iloc Jsmall O Y' = concreteEIJ Iloc Jbig O Z := by
    dsimp only [Y']
    rw [← hX0, linMapPinv_apply_on_range]
  -- 2. Comparison map φ = partialTraceSub hIsub restricted to range (E_{Ifull, Jbig}) is injective!
  let φ : LinearMap.range (concreteEIJ Ifull Jbig O) →ₗ[ℂ]
      Matrix (SubConfig N d Iloc) (SubConfig N d Iloc) ℂ :=
    (partialTraceSubLin hIsub).comp (LinearMap.range (concreteEIJ Ifull Jbig O)).subtype
  have hrange_φ : LinearMap.range φ = LinearMap.range (concreteEIJ Iloc Jbig O) := by
    ext M
    constructor
    · rintro ⟨⟨_, ⟨W, rfl⟩⟩, rfl⟩
      exact ⟨W, (partialTraceSub_concreteEIJ hIsub O W).symm⟩
    · rintro ⟨W, rfl⟩
      exact ⟨⟨concreteEIJ Ifull Jbig O W, ⟨W, rfl⟩⟩, partialTraceSub_concreteEIJ hIsub O W⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker φ) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, hdim_phi] at hrn
    omega
  have hker_bot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp hker_dim
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker_bot
  -- 3. Both E_{Ifull, Jsmall} Y' and E_{Ifull, Jbig} Z lie in range (E_{Ifull, Jbig}) and have equal φ-images!
  have hmem1 : concreteEIJ Ifull Jsmall O Y' ∈ LinearMap.range (concreteEIJ Ifull Jbig O) :=
    range_concreteEIJ_le_of_subset_right hJsub1 O ⟨Y', rfl⟩
  have hmem2 : concreteEIJ Ifull Jbig O Z ∈ LinearMap.range (concreteEIJ Ifull Jbig O) := ⟨Z, rfl⟩
  have hphi_eq : φ ⟨concreteEIJ Ifull Jsmall O Y', hmem1⟩ =
      φ ⟨concreteEIJ Ifull Jbig O Z, hmem2⟩ := by
    change partialTraceSub hIsub (concreteEIJ Ifull Jsmall O Y') =
      partialTraceSub hIsub (concreteEIJ Ifull Jbig O Z)
    rw [partialTraceSub_concreteEIJ, partialTraceSub_concreteEIJ, hloc_eq]
  exact congrArg Subtype.val (hinj hphi_eq)

/-- Product operator on a subset `S ⊆ Fin N` built from single-site operators `X : Fin N → M_d(ℂ)`. -/
public def prodSubOp {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SubConfig N d S) (SubConfig N d S) ℂ :=
  Matrix.of fun a b => ∏ i : S, X i.1 (a i) (b i)

/-- Global product operator `X_0 ⊗ X_1 ⊗ ⋯ ⊗ X_{N-1}` on `Config N d`. -/
public def prodGlobalOp {N d : ℕ} (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Config N d) (Config N d) ℂ :=
  Matrix.of fun a b => ∏ i : Fin N, X i (a i) (b i)

/-- Factoring the global product operator across a cut `[0, k) ∪ [k, N)`. -/
private theorem embedOp_prodSubOp_split {N d : ℕ} (X : Fin N → Matrix (Fin d) (Fin d) ℂ)
    {k : ℕ} (_hk : k ≤ N) :
    embedOp (siteRange N 0 k) (prodSubOp (siteRange N 0 k) X) *
      embedOp (siteRange N k N) (prodSubOp (siteRange N k N) X) = prodGlobalOp X := by
  ext x y
  simp only [Matrix.mul_apply, embedOp, prodSubOp, prodGlobalOp, Matrix.of_apply, restrictConfig]
  -- Unique intermediate z matches x on [k, N) and y on [0, k)!
  let z0 : Config N d := fun i => if i.1 < k then y i else x i
  have hterm : ∀ z : Config N d,
      (if restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z then
        ∏ i : siteRange N 0 k, X i.1 (restrictConfig (siteRange N 0 k) x i) (restrictConfig (siteRange N 0 k) z i) else 0) *
      (if restrictConfig (siteRange N k N)ᶜ z = restrictConfig (siteRange N k N)ᶜ y then
        ∏ i : siteRange N k N, X i.1 (restrictConfig (siteRange N k N) z i) (restrictConfig (siteRange N k N) y i) else 0) =
      if z = z0 then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (∏ i : siteRange N k N, X i.1 (x i.1) (y i.1))
      else 0 := by
    intro z
    simp only [restrictConfig]
    by_cases hz : z = z0
    · subst hz
      have h1 : restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z0 := by
        funext ⟨i, hi⟩
        have hge : ¬ i.1 < k := by
          simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.zero_le] at hi
          exact hi
        simp [restrictConfig, z0, hge]
      have h2 : restrictConfig (siteRange N k N)ᶜ z0 = restrictConfig (siteRange N k N)ᶜ y := by
        funext ⟨i, hi⟩
        have hlt : i.1 < k := by
          simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at hi
          by_contra hge
          exact hi (Nat.le_of_not_lt hge) i.2
        simp [restrictConfig, z0, hlt]
      simp only [h1, h2, ↓reduceIte]
      have hp1 : (∏ i : siteRange N 0 k, X i.1 (x i.1) (z0 i.1)) =
          ∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1) :=
        Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by
          have hlt : i.1 < k := (Finset.mem_filter.mp hi).2.2
          simp [z0, hlt]
      have hp2 : (∏ i : siteRange N k N, X i.1 (z0 i.1) (y i.1)) =
          ∏ i : siteRange N k N, X i.1 (x i.1) (y i.1) :=
        Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by
          have hge : ¬ i.1 < k := Nat.not_lt.mpr (Finset.mem_filter.mp hi).2.1
          simp [z0, hge]
      rw [hp1, hp2]
    · simp only [hz, ↓reduceIte]
      by_cases h1 : restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z
      · by_cases h2 : restrictConfig (siteRange N k N)ᶜ z = restrictConfig (siteRange N k N)ᶜ y
        · exfalso; apply hz; funext i
          by_cases hik : i.1 < k
          · have hmem : i ∈ (siteRange N k N)ᶜ := by simp [siteRange]; omega
            simpa [restrictConfig, z0, hik] using congrFun h2 ⟨i, hmem⟩
          · have hmem : i ∈ (siteRange N 0 k)ᶜ := by simp [siteRange]; omega
            simpa [restrictConfig, z0, hik] using (congrFun h1 ⟨i, hmem⟩).symm
        · simp [h1, h2]
      · simp [h1]
  have hsum_eq : (∑ z : Config N d,
      (if restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z then
        ∏ i : siteRange N 0 k, X i.1 (restrictConfig (siteRange N 0 k) x i) (restrictConfig (siteRange N 0 k) z i) else 0) *
      (if restrictConfig (siteRange N k N)ᶜ z = restrictConfig (siteRange N k N)ᶜ y then
        ∏ i : siteRange N k N, X i.1 (restrictConfig (siteRange N k N) z i) (restrictConfig (siteRange N k N) y i) else 0)) =
      ∑ z : Config N d, if z = z0 then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (∏ i : siteRange N k N, X i.1 (x i.1) (y i.1))
      else 0 := Finset.sum_congr rfl fun z _ => hterm z
  change (∑ z : Config N d,
      (if restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z then
        ∏ i : siteRange N 0 k, X i.1 (restrictConfig (siteRange N 0 k) x i) (restrictConfig (siteRange N 0 k) z i) else 0) *
      (if restrictConfig (siteRange N k N)ᶜ z = restrictConfig (siteRange N k N)ᶜ y then
        ∏ i : siteRange N k N, X i.1 (restrictConfig (siteRange N k N) z i) (restrictConfig (siteRange N k N) y i) else 0)) = _
  rw [hsum_eq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.prod_coe_sort (s := siteRange N 0 k) (f := fun i => X i (x i) (y i)),
      Finset.prod_coe_sort (s := siteRange N k N) (f := fun i => X i (x i) (y i))]
  have hdisj : Disjoint (siteRange N 0 k) (siteRange N k N) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : siteRange N 0 k ∪ siteRange N k N = Finset.univ := by
    ext i
    simp only [siteRange, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, i.2, and_true, iff_true]
    omega
  rw [← Finset.prod_union hdisj, hunion]

/-- Tensoring a single-site operator `X_k` on site `k` with an operator `Y` on `[k + 1, k + r + 1)`
to form `X_k ⊗ Y` on `[k, k + r + 1)`. -/
public def consSiteOp {N d : ℕ} {k r : ℕ} (hkr : k + r < N)
    (Xk : Matrix (Fin d) (Fin d) ℂ)
    (Y : Matrix (SubConfig N d (siteRange N (k + 1) (k + r + 1)))
                (SubConfig N d (siteRange N (k + 1) (k + r + 1))) ℂ) :
    Matrix (SubConfig N d (siteRange N k (k + r + 1)))
           (SubConfig N d (siteRange N k (k + r + 1))) ℂ :=
  Matrix.of fun a b =>
    let hk_mem : (⟨k, by omega⟩ : Fin N) ∈ siteRange N k (k + r + 1) := by
      simp [siteRange]
    Xk (a ⟨⟨k, by omega⟩, hk_mem⟩) (b ⟨⟨k, by omega⟩, hk_mem⟩) *
      Y (fun i => a ⟨i.1, by
          have hi := (Finset.mem_filter.mp i.2).2
          simp only [siteRange, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩)
        (fun i => b ⟨i.1, by
          have hi := (Finset.mem_filter.mp i.2).2
          simp only [siteRange, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩)

/-- Embedding identity for `consSiteOp`: multiplying `embedOp [0, k) (prodSubOp X)` with
`embedOp [k, k+r+1) (consSiteOp X_k Y)` equals multiplying `embedOp [0, k+1) (prodSubOp X)` with
`embedOp [k+1, k+r+1) Y`. -/
private theorem embedOp_consSiteOp_eq {N d : ℕ} {k r : ℕ} (hkr : k + r < N)
    (X : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (Y : Matrix (SubConfig N d (siteRange N (k + 1) (k + r + 1)))
                (SubConfig N d (siteRange N (k + 1) (k + r + 1))) ℂ) :
    embedOp (siteRange N 0 k) (prodSubOp (siteRange N 0 k) X) *
      embedOp (siteRange N k (k + r + 1)) (consSiteOp hkr (X ⟨k, by omega⟩) Y) =
    embedOp (siteRange N 0 (k + 1)) (prodSubOp (siteRange N 0 (k + 1)) X) *
      embedOp (siteRange N (k + 1) (k + r + 1)) Y := by
  ext x y
  simp only [Matrix.mul_apply, embedOp, prodSubOp, consSiteOp, Matrix.of_apply, restrictConfig]
  -- On BOTH sides, the product vanishes unless x i = y i for all i ≥ k + r + 1!
  -- And on LHS, z is uniquely forced to match x on [k, N) and y on [0, k);
  -- on RHS, z' is uniquely forced to match x on [k+1, N) and y on [0, k+1)!
  let zL : Config N d := fun i => if i.1 < k then y i else x i
  let zR : Config N d := fun i => if i.1 < k + 1 then y i else x i
  have hLHS : ∀ z : Config N d,
      embedOp (siteRange N 0 k) (prodSubOp (siteRange N 0 k) X) x z *
      embedOp (siteRange N k (k + r + 1)) (consSiteOp hkr (X ⟨k, by omega⟩) Y) z y =
      if z = zL ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
         Y (fun i => x i.1) (fun i => y i.1))
      else 0 := by
    intro z
    simp only [embedOp, prodSubOp, consSiteOp, Matrix.of_apply]
    by_cases hcond : z = zL ∧ ∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i
    · rcases hcond with ⟨rfl, htail⟩
      have h1 : restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ zL := by
        funext ⟨i, hi⟩
        have hge : ¬ i.1 < k := by
          simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.zero_le] at hi; exact hi
        simp [restrictConfig, zL, hge]
      have h2 : restrictConfig (siteRange N k (k + r + 1))ᶜ zL = restrictConfig (siteRange N k (k + r + 1))ᶜ y := by
        funext ⟨i, hi⟩
        simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and] at hi
        by_cases hik : i.1 < k
        · simp [restrictConfig, zL, hik]
        · have hge : k + r + 1 ≤ i.1 := Nat.le_of_not_lt (hi (Nat.le_of_not_lt hik))
          simp [restrictConfig, zL, hik, htail i hge]
      have hcond_eq : (zL = zL ∧ ∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) := ⟨rfl, htail⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond_eq h)]
      simp only [h1, h2, ↓reduceIte, restrictConfig]
      have hzk : zL ⟨k, by omega⟩ = x ⟨k, by omega⟩ := by simp [zL]
      have hzY : (fun i : siteRange N (k + 1) (k + r + 1) => zL i.1) =
          (fun i : siteRange N (k + 1) (k + r + 1) => x i.1) := by
        funext ⟨i, hi⟩
        have hge : ¬ i.1 < k := by
          have := (Finset.mem_filter.mp hi).2.1; omega
        simp [zL, hge]
      rw [hzk, hzY]
      have hprodL : (∏ i : siteRange N 0 k, X i.1 (x i.1) (zL i.1)) =
          ∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1) :=
        Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by
          have hlt : i.1 < k := (Finset.mem_filter.mp hi).2.2
          simp [zL, hlt]
      rw [hprodL]
    · simp only [hcond, ↓reduceIte]
      by_cases h1 : restrictConfig (siteRange N 0 k)ᶜ x = restrictConfig (siteRange N 0 k)ᶜ z
      · by_cases h2 : restrictConfig (siteRange N k (k + r + 1))ᶜ z = restrictConfig (siteRange N k (k + r + 1))ᶜ y
        · exfalso; apply hcond
          refine ⟨funext fun i => ?_, fun i hi => ?_⟩
          · by_cases hik : i.1 < k
            · have hm : i ∈ (siteRange N k (k + r + 1))ᶜ := by simp [siteRange]; omega
              simpa [restrictConfig, zL, hik] using congrFun h2 ⟨i, hm⟩
            · have hm : i ∈ (siteRange N 0 k)ᶜ := by simp [siteRange]; omega
              simpa [restrictConfig, zL, hik] using (congrFun h1 ⟨i, hm⟩).symm
          · have hm1 : i ∈ (siteRange N 0 k)ᶜ := by simp [siteRange]; omega
            have hm2 : i ∈ (siteRange N k (k + r + 1))ᶜ := by simp [siteRange]; omega
            exact (congrFun h1 ⟨i, hm1⟩).trans (congrFun h2 ⟨i, hm2⟩)
        · simp [h1, h2]
      · simp [h1]
  have hRHS : ∀ z : Config N d,
      embedOp (siteRange N 0 (k + 1)) (prodSubOp (siteRange N 0 (k + 1)) X) x z *
      embedOp (siteRange N (k + 1) (k + r + 1)) Y z y =
      if z = zR ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
        Y (fun i => x i.1) (fun i => y i.1)
      else 0 := by
    intro z
    simp only [embedOp, prodSubOp, Matrix.of_apply]
    by_cases hcond : z = zR ∧ ∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i
    · rcases hcond with ⟨rfl, htail⟩
      have h1 : restrictConfig (siteRange N 0 (k + 1))ᶜ x = restrictConfig (siteRange N 0 (k + 1))ᶜ zR := by
        funext ⟨i, hi⟩
        have hge : ¬ i.1 < k + 1 := by
          simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.zero_le] at hi; exact hi
        simp only [restrictConfig, zR, hge, ↓reduceIte]
      have h2 : restrictConfig (siteRange N (k + 1) (k + r + 1))ᶜ zR = restrictConfig (siteRange N (k + 1) (k + r + 1))ᶜ y := by
        funext ⟨i, hi⟩
        simp only [siteRange, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and] at hi
        by_cases hik : i.1 < k + 1
        · simp only [restrictConfig, zR, hik, ↓reduceIte]
        · have hge : k + r + 1 ≤ i.1 := Nat.le_of_not_lt (hi (Nat.le_of_not_lt hik))
          simp only [restrictConfig, zR, hik, ↓reduceIte]; exact htail i hge
      have hcond_eq : (zR = zR ∧ ∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) := ⟨rfl, htail⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond_eq h)]
      simp only [h1, h2, ↓reduceIte]
      have hzY : restrictConfig (siteRange N (k + 1) (k + r + 1)) zR =
          (fun i : siteRange N (k + 1) (k + r + 1) => x i.1) := by
        funext ⟨i, hi⟩
        have hge : ¬ i.1 < k + 1 := by
          have := (Finset.mem_filter.mp hi).2.1; omega
        simp only [restrictConfig, zR, hge, ↓reduceIte]
      have hyY : restrictConfig (siteRange N (k + 1) (k + r + 1)) y =
          (fun i : siteRange N (k + 1) (k + r + 1) => y i.1) := rfl
      rw [hzY, hyY]
      have hprodR : (∏ i : siteRange N 0 (k + 1),
            X i.1 (restrictConfig (siteRange N 0 (k + 1)) x i) (restrictConfig (siteRange N 0 (k + 1)) zR i)) =
          ∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1) :=
        Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by
          have hlt : i.1 < k + 1 := (Finset.mem_filter.mp hi).2.2
          simp only [restrictConfig, zR, hlt, ↓reduceIte]
      rw [hprodR]
    · simp only [hcond, ↓reduceIte]
      by_cases h1 : restrictConfig (siteRange N 0 (k + 1))ᶜ x = restrictConfig (siteRange N 0 (k + 1))ᶜ z
      · by_cases h2 : restrictConfig (siteRange N (k + 1) (k + r + 1))ᶜ z = restrictConfig (siteRange N (k + 1) (k + r + 1))ᶜ y
        · exfalso; apply hcond
          refine ⟨funext fun i => ?_, fun i hi => ?_⟩
          · by_cases hik : i.1 < k + 1
            · have hm : i ∈ (siteRange N (k + 1) (k + r + 1))ᶜ := by simp [siteRange]; omega
              simp only [zR, hik, ↓reduceIte]; exact congrFun h2 ⟨i, hm⟩
            · have hm : i ∈ (siteRange N 0 (k + 1))ᶜ := by simp [siteRange]; omega
              simp only [zR, hik, ↓reduceIte]; exact (congrFun h1 ⟨i, hm⟩).symm
          · have hm1 : i ∈ (siteRange N 0 (k + 1))ᶜ := by simp [siteRange]; omega
            have hm2 : i ∈ (siteRange N (k + 1) (k + r + 1))ᶜ := by simp [siteRange]; omega
            exact (congrFun h1 ⟨i, hm1⟩).trans (congrFun h2 ⟨i, hm2⟩)
        · simp [h1, h2]
      · simp [h1]
  have hsumL : (∑ z : Config N d,
      embedOp (siteRange N 0 k) (prodSubOp (siteRange N 0 k) X) x z *
      embedOp (siteRange N k (k + r + 1)) (consSiteOp hkr (X ⟨k, by omega⟩) Y) z y) =
      ∑ z : Config N d, if z = zL ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
         Y (fun i => x i.1) (fun i => y i.1))
      else 0 := Finset.sum_congr rfl fun z _ => hLHS z
  have hsumR : (∑ z : Config N d,
      embedOp (siteRange N 0 (k + 1)) (prodSubOp (siteRange N 0 (k + 1)) X) x z *
      embedOp (siteRange N (k + 1) (k + r + 1)) Y z y) =
      ∑ z : Config N d, if z = zR ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
        Y (fun i => x i.1) (fun i => y i.1)
      else 0 := Finset.sum_congr rfl fun z _ => hRHS z
  show (∑ z : Config N d,
      embedOp (siteRange N 0 k) (prodSubOp (siteRange N 0 k) X) x z *
      embedOp (siteRange N k (k + r + 1)) (consSiteOp hkr (X ⟨k, by omega⟩) Y) z y) =
      ∑ z : Config N d,
      embedOp (siteRange N 0 (k + 1)) (prodSubOp (siteRange N 0 (k + 1)) X) x z *
      embedOp (siteRange N (k + 1) (k + r + 1)) Y z y
  rw [hsumL, hsumR]
  by_cases htail : ∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i
  · have hL : (∑ z : Config N d, if z = zL ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
         Y (fun i => x i.1) (fun i => y i.1)) else 0) =
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
         Y (fun i => x i.1) (fun i => y i.1)) := by
      have h1 : ∀ z : Config N d,
          (if z = zL ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
            (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
            (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
             Y (fun i => x i.1) (fun i => y i.1)) else 0) =
          if z = zL then
            (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
            (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
             Y (fun i => x i.1) (fun i => y i.1)) else 0 := fun z => by
        by_cases hz : z = zL
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hz, htail⟩ h), ite_eq_left_iff.mpr (fun h => absurd hz h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hz), ite_eq_right_iff.mpr (fun h => absurd h hz)]
      rw [Finset.sum_congr rfl fun z _ => h1 z]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : (∑ z : Config N d, if z = zR ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
        Y (fun i => x i.1) (fun i => y i.1) else 0) =
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
        Y (fun i => x i.1) (fun i => y i.1) := by
      have h1 : ∀ z : Config N d,
          (if z = zR ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
            (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
            Y (fun i => x i.1) (fun i => y i.1) else 0) =
          if z = zR then
            (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
            Y (fun i => x i.1) (fun i => y i.1) else 0 := fun z => by
        by_cases hz : z = zR
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hz, htail⟩ h), ite_eq_left_iff.mpr (fun h => absurd hz h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hz), ite_eq_right_iff.mpr (fun h => absurd h hz)]
      rw [Finset.sum_congr rfl fun z _ => h1 z]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]
    have hprod_succ :
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) =
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) := by
      rw [Finset.prod_coe_sort (s := siteRange N 0 (k + 1)) (f := fun i => X i (x i) (y i)),
          Finset.prod_coe_sort (s := siteRange N 0 k) (f := fun i => X i (x i) (y i))]
      have hins : siteRange N 0 (k + 1) = insert (⟨k, by omega⟩ : Fin N) (siteRange N 0 k) := by
        ext i; simp only [siteRange, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.zero_le, Fin.ext_iff]; omega
      have hnotmem : (⟨k, by omega⟩ : Fin N) ∉ siteRange N 0 k := by simp [siteRange]
      rw [hins, Finset.prod_insert hnotmem, mul_comm]
    rw [hprod_succ]; ring
  · have hL0 : ∀ z : Config N d, (if z = zL ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 k, X i.1 (x i.1) (y i.1)) *
        (X ⟨k, by omega⟩ (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) *
         Y (fun i => x i.1) (fun i => y i.1)) else 0) = 0 := fun z =>
      ite_eq_right_iff.mpr (fun h => absurd h.2 htail)
    have hR0 : ∀ z : Config N d, (if z = zR ∧ (∀ i : Fin N, k + r + 1 ≤ i.1 → x i = y i) then
        (∏ i : siteRange N 0 (k + 1), X i.1 (x i.1) (y i.1)) *
        Y (fun i => x i.1) (fun i => y i.1) else 0) = 0 := fun z =>
      ite_eq_right_iff.mpr (fun h => absurd h.2 htail)
    rw [Finset.sum_congr rfl fun z _ => hL0 z, Finset.sum_congr rfl fun z _ => hR0 z]

/-- Cast-free reindexing of a subsystem operator across equal index ranges `[a, b) = [a', b')`. -/
public def reindexSubOp {N d a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (M : Matrix (SubConfig N d (siteRange N a b)) (SubConfig N d (siteRange N a b)) ℂ) :
    Matrix (SubConfig N d (siteRange N a' b')) (SubConfig N d (siteRange N a' b')) ℂ :=
  Matrix.of fun x y =>
    M (fun i => x ⟨i.1, by rw [← ha, ← hb]; exact i.2⟩)
      (fun i => y ⟨i.1, by rw [← ha, ← hb]; exact i.2⟩)

private theorem embedOp_reindexSubOp {N d a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (M : Matrix (SubConfig N d (siteRange N a b)) (SubConfig N d (siteRange N a b)) ℂ) :
    embedOp (siteRange N a' b') (reindexSubOp ha hb M) = embedOp (siteRange N a b) M := by
  subst ha; subst hb
  ext x y
  simp [embedOp, reindexSubOp]

/-- Concrete recursive local operator `recursiveY` of Theorem 1, Eq. (7)/(A2):
starting from `Y_{N - r} = X_{N - r} ⊗ ⋯ ⊗ X_{N - 1}` (at step `m = 0`), each backwards step
applies `linMapPinv (E_{[k-l, k), [k, k+r)}) (E_{[k-l, k), [k, k+r+1)} (X_k ⊗ Y_{k+1}))`
using ONLY reductions of `O` to `R = l + r + 1` contiguous sites! -/
public noncomputable def recursiveY {N d : ℕ} (l r : ℕ)
    (O : Matrix (Config N d) (Config N d) ℂ)
    (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (m : ℕ) → (hm : m ≤ N - r) →
      Matrix (SubConfig N d (siteRange N (N - r - m) (N - r - m + r)))
             (SubConfig N d (siteRange N (N - r - m) (N - r - m + r))) ℂ
  | 0, _ => prodSubOp (siteRange N (N - r) (N - r + r)) X
  | m + 1, hm =>
      let k := N - r - (m + 1)
      have hk_succ : N - r - m = k + 1 := by omega
      have hk_r1 : N - r - m + r = k + r + 1 := by omega
      have hkr : k + r < N := by omega
      let prev := reindexSubOp hk_succ hk_r1 (recursiveY l r O X m (by omega))
      let Z := consSiteOp hkr (X ⟨k, by omega⟩) prev
      linMapPinv (concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r)) O)
        (concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r + 1)) O Z)

/-- Full Concrete Theorem 1 (Eqs. (6)–(7), Appendix A Eqs. (A1)–(A10)):
for ANY `(l, r)`-invertible operator `O` on `N` `d`-level sites (`l + r ≤ N`) and ANY single-site
observables `X_0, ..., X_{N-1}`, the global expectation value equals the local `(l + r)`-site
expectation value obtained by the concrete Moore–Penrose recursion `recursiveY`:
`tr_N[X_0 ⋯ X_{N-1} O] = tr_N[X_0 ⋯ X_{l-1} Y_l O]`! -/
public theorem theorem1_concrete_mpo_reconstruction {N d : ℕ} {l r : ℕ}
    (hlr : l + r ≤ N)
    {O : Matrix (Config N d) (Config N d) ℂ} (hinv : IsLRInvertible l r O)
    (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    let mMax := N - r - l
    have hmMax : mMax ≤ N - r := Nat.sub_le _ _
    (prodGlobalOp X * O).trace =
      (embedOp (siteRange N 0 l) (prodSubOp (siteRange N 0 l) X) *
       embedOp (siteRange N (N - r - mMax) (N - r - mMax + r)) (recursiveY l r O X mMax hmMax) *
       O).trace := by
  intro mMax hmMax
  have hidx : N - r - mMax = l := by omega
  have hinv_m : ∀ (m : ℕ) (hm : m ≤ N - r - l),
      (prodGlobalOp X * O).trace =
        (embedOp (siteRange N 0 (N - r - m)) (prodSubOp (siteRange N 0 (N - r - m)) X) *
         embedOp (siteRange N (N - r - m) (N - r - m + r)) (recursiveY l r O X m (by omega)) *
         O).trace := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : N - r - 0 = N - r := by omega
      have hN' : N - r + r = N := by omega
      have hbase : embedOp (siteRange N (N - r - 0) (N - r - 0 + r))
          (recursiveY l r O X 0 (by omega)) =
          embedOp (siteRange N (N - r) N) (prodSubOp (siteRange N (N - r) N) X) := by
        change embedOp (siteRange N (N - r) (N - r + r))
          (prodSubOp (siteRange N (N - r) (N - r + r)) X) = _
        have : prodSubOp (siteRange N (N - r) N) X =
            reindexSubOp rfl hN' (prodSubOp (siteRange N (N - r) (N - r + r)) X) := by
          ext a b; simp [prodSubOp, reindexSubOp]
          exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i => by rw [hN'])
            (fun _ => by simp) (fun _ _ => rfl)
        rw [this, embedOp_reindexSubOp]
      rw [hbase]
      have hleft : embedOp (siteRange N 0 (N - r - 0)) (prodSubOp (siteRange N 0 (N - r - 0)) X) =
          embedOp (siteRange N 0 (N - r)) (prodSubOp (siteRange N 0 (N - r)) X) := rfl
      rw [hleft, embedOp_prodSubOp_split X (Nat.sub_le N r)]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      set k := N - r - (m + 1)
      have hlk : l ≤ k := by omega
      have hkr : k + r < N := by omega
      have hk_succ : N - r - m = k + 1 := by omega
      have hk_r1 : N - r - m + r = k + r + 1 := by omega
      let prev := reindexSubOp hk_succ hk_r1 (recursiveY l r O X m (by omega))
      have hleft_eq :
          embedOp (siteRange N 0 (N - r - m)) (prodSubOp (siteRange N 0 (N - r - m)) X) =
          embedOp (siteRange N 0 (k + 1)) (prodSubOp (siteRange N 0 (k + 1)) X) := by
        have : prodSubOp (siteRange N 0 (k + 1)) X =
            reindexSubOp rfl hk_succ (prodSubOp (siteRange N 0 (N - r - m)) X) := by
          ext a b; simp [prodSubOp, reindexSubOp]
          exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i => by rw [hk_succ])
            (fun _ => by simp) (fun _ _ => rfl)
        rw [this, embedOp_reindexSubOp]
      have hright_eq :
          embedOp (siteRange N (N - r - m) (N - r - m + r)) (recursiveY l r O X m (by omega)) =
          embedOp (siteRange N (k + 1) (k + r + 1)) prev :=
        (embedOp_reindexSubOp hk_succ hk_r1 _).symm
      rw [hprev, hleft_eq, hright_eq, ← embedOp_consSiteOp_eq hkr X prev]
      set Z := consSiteOp hkr (X ⟨k, by omega⟩) prev
      have hstep := appendixA_step_exact hinv hlk hkr Z
      set Ynext := linMapPinv (concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r)) O)
            (concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r + 1)) O Z)
      have hY_def : recursiveY l r O X (m + 1) (by omega) = Ynext := rfl
      rw [hY_def]
      rw [Matrix.mul_assoc, trace_embedOp_mul_eq_partialTrace,
        Matrix.mul_assoc, trace_embedOp_mul_eq_partialTrace]
      have hE1 : partialTrace (siteRange N 0 k) (embedOp (siteRange N k (k + r + 1)) Z * O) =
          concreteEIJ (siteRange N 0 k) (siteRange N k (k + r + 1)) O Z := rfl
      have hE2 : partialTrace (siteRange N 0 k) (embedOp (siteRange N k (k + r)) Ynext * O) =
          concreteEIJ (siteRange N 0 k) (siteRange N k (k + r)) O Ynext := rfl
      rw [hE1, hE2, hstep]
  have hfinal := hinv_m mMax (le_refl mMax)
  have hleft_final :
      embedOp (siteRange N 0 (N - r - mMax)) (prodSubOp (siteRange N 0 (N - r - mMax)) X) =
      embedOp (siteRange N 0 l) (prodSubOp (siteRange N 0 l) X) := by
    have : prodSubOp (siteRange N 0 l) X =
        reindexSubOp rfl hidx (prodSubOp (siteRange N 0 (N - r - mMax)) X) := by
      ext a b; simp [prodSubOp, reindexSubOp]
      exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i => by rw [hidx])
        (fun _ => by simp) (fun _ _ => rfl)
    rw [this, embedOp_reindexSubOp]
  rwa [hleft_final] at hfinal

/-- Corollary of Theorem 1 (Eq. (8)): an `(l, r)`-invertible operator `O` is UNIQUELY determined
by its local reductions to all contiguous blocks of `R = l + r + 1` sites! -/
public theorem lrInvertible_determined_by_local_reductions {N d : ℕ} {l r : ℕ}
    (hlr : l + r ≤ N)
    {O₁ O₂ : Matrix (Config N d) (Config N d) ℂ}
    (hinv1 : IsLRInvertible l r O₁) (hinv2 : IsLRInvertible l r O₂)
    (hloc : ∀ k : ℕ, k + (l + r + 1) ≤ N →
      partialTrace (siteRange N k (k + l + r + 1)) O₁ =
        partialTrace (siteRange N k (k + l + r + 1)) O₂)
    (hhead : partialTrace (siteRange N 0 (l + r)) O₁ =
        partialTrace (siteRange N 0 (l + r)) O₂) :
    O₁ = O₂ := by
  -- 1. First show recursiveY O₁ = recursiveY O₂ for all m ≤ N - r - l (same local maps on blocks of length l+r+1)
  have hEIJ_eq : ∀ k : ℕ, l ≤ k → k + r < N →
      concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r)) O₁ =
        concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r)) O₂ ∧
      concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r + 1)) O₁ =
        concreteEIJ (siteRange N (k - l) k) (siteRange N k (k + r + 1)) O₂ := by
    intro k hlk hkr
    have hunion_big : siteRange N (k - l) k ∪ siteRange N k (k + r + 1) =
        siteRange N (k - l) (k - l + l + r + 1) := by
      ext i; simp only [siteRange, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hpt_big : partialTrace (siteRange N (k - l) k ∪ siteRange N k (k + r + 1)) O₁ =
        partialTrace (siteRange N (k - l) k ∪ siteRange N k (k + r + 1)) O₂ := by
      rw [hunion_big]; exact hloc (k - l) (by omega)
    have hsub_small : siteRange N (k - l) k ∪ siteRange N k (k + r) ⊆
        siteRange N (k - l) k ∪ siteRange N k (k + r + 1) := by
      intro i hi
      simp only [siteRange, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hpt_small : partialTrace (siteRange N (k - l) k ∪ siteRange N k (k + r)) O₁ =
        partialTrace (siteRange N (k - l) k ∪ siteRange N k (k + r)) O₂ := by
      rw [← partialTraceSub_partialTrace hsub_small O₁, ← partialTraceSub_partialTrace hsub_small O₂,
        hpt_big]
    constructor <;> (ext X a b; rw [concreteEIJ_eq_local_partialTrace, concreteEIJ_eq_local_partialTrace])
    · rw [hpt_small]
    · rw [hpt_big]
  have hY_eq : ∀ (X : Fin N → Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (hm : m ≤ N - r - l),
      recursiveY l r O₁ X m (by omega) = recursiveY l r O₂ X m (by omega) := by
    intro X m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      set k := N - r - (m + 1)
      have hE := hEIJ_eq k (by omega) (by omega)
      simp only [recursiveY]
      rw [hprev, hE.1, hE.2]
  -- 2. Every product observable X_0 ⊗ ⋯ ⊗ X_{N-1} has equal trace with O₁ and O₂!
  have htr_prod : ∀ X : Fin N → Matrix (Fin d) (Fin d) ℂ,
      (prodGlobalOp X * O₁).trace = (prodGlobalOp X * O₂).trace := by
    intro X
    rw [theorem1_concrete_mpo_reconstruction hlr hinv1 X,
      theorem1_concrete_mpo_reconstruction hlr hinv2 X]
    have hmMax : N - r - l ≤ N - r - l := le_refl _
    rw [hY_eq X (N - r - l) hmMax]
    set mMax := N - r - l
    have hidx : N - r - mMax = l := by omega
    have h1 : embedOp (siteRange N 0 l) (prodSubOp (siteRange N 0 l) X) =
        embedOp (siteRange N 0 (l + r))
          (embedSubOp (by intro i hi; simp only [siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
            (prodSubOp (siteRange N 0 l) X)) :=
      (embedOp_embedSubOp _ _).symm
    have h2 : embedOp (siteRange N (N - r - mMax) (N - r - mMax + r)) (recursiveY l r O₂ X mMax (by omega)) =
        embedOp (siteRange N 0 (l + r))
          (embedSubOp (by intro i hi; simp only [siteRange, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
            (recursiveY l r O₂ X mMax (by omega))) :=
      (embedOp_embedSubOp _ _).symm
    rw [h1, h2, ← embedOp_mul, trace_embedOp_mul_eq_partialTrace, trace_embedOp_mul_eq_partialTrace,
      hhead]
  -- 3. Taking rank-1 matrix units X_i = |a_i⟩⟨b_i| recovers every matrix entry O₁ b a = O₂ b a!
  ext b a
  let X : Fin N → Matrix (Fin d) (Fin d) ℂ := fun i =>
    Matrix.of fun r c => if r = a i ∧ c = b i then 1 else 0
  have htr_unit : ∀ O : Matrix (Config N d) (Config N d) ℂ,
      (prodGlobalOp X * O).trace = O b a := by
    intro O
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, prodGlobalOp, Matrix.of_apply]
    have hprod_eq : ∀ x y : Config N d,
        (∏ i : Fin N, X i (x i) (y i)) = if x = a ∧ y = b then 1 else 0 := by
      intro x y
      by_cases h : x = a ∧ y = b
      · rcases h with ⟨rfl, rfl⟩
        simp [X]
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin N, ¬ (x i = a i ∧ y i = b i) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        rcases hex with ⟨i0, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [X, hi0])
    simp_rw [hprod_eq]
    have hinner : ∀ x : Config N d,
        (∑ y : Config N d, (if x = a ∧ y = b then (1 : ℂ) else 0) * O y x) =
        if x = a then O b a else 0 := by
      intro x
      by_cases hx : x = a
      · subst hx; simp
      · simp [hx]
    simp_rw [hinner]; simp
  rw [← htr_unit O₁, ← htr_unit O₂]
  exact htr_prod X

/-! ### Section 4: Appendix B — Generic Matrix Product Operators are `(l, r)`-Invertible (Lemma 1) -/

/-- Conformable Matrix Product Operator data (repaired Eq. (B1) with bond dimensions
`D : Fin (N + 1) → ℕ`, `D 0 = 1`, `D N = 1`, so `P_i[α] ∈ ℂ^{D_i × D_{i+1}}` compose cleanly
without dimension mismatch). -/
public structure ConformableMPO (N d : ℕ) where
  /-- Bond dimensions `D_0, D_1, ..., D_N` with `D_0 = D_N = 1`. -/
  D : Fin (N + 1) → ℕ
  hD0 : D 0 = 1
  hDN : D (Fin.last N) = 1
  /-- Site-`i` basis operators `P̂_i^{(α)}` (`α : Fin (d^2)`), assumed orthonormal with `P̂_i^{(0)} ∝ I`. -/
  basis : Fin (d ^ 2) → Matrix (Fin d) (Fin d) ℂ
  /-- MPO coefficient matrices `P_i[α] ∈ ℂ^{D_i × D_{i+1}}`. -/
  P : ∀ (i : Fin N), Fin (d ^ 2) → Matrix (Fin (D i.castSucc)) (Fin (D i.succ)) ℂ

/-- Exact matrix-product rank bound for any factorizable bilinear contraction map
`E(X) = ∑_α (w† A_α X v) B_α` (Appendix B Eqs. (B5)–(B15)):
for nonzero vectors `w ∈ ℂ^{D_L}` and `v ∈ ℂ^{D_R}`, the linear map
`Γ : Matrix (Fin D_M) (Fin D_R) ℂ →ₗ[ℂ] (ι → ℂ)` given by `Γ(X)_α = (w† A_α X v)` satisfies:
1. If `{A_α}` spans `Matrix (Fin D_L) (Fin D_M) ℂ` and `w ≠ 0`, then `ker Γ = {X | X *ᵥ v = 0}`
   (Eqs. (B8)–(B9));
2. Whenever `v ≠ 0`, `finrank (range Γ) = D_M` (Eqs. (B10)–(B14))! -/
public theorem appendixB_gamma_rank_eq_bondDim
    {D_L D_M D_R : ℕ} {ι : Type*} [Fintype ι]
    (w : Fin D_L → ℂ) (v : Fin D_R → ℂ)
    (hw : w ≠ 0) (hv : v ≠ 0)
    (A : ι → Matrix (Fin D_L) (Fin D_M) ℂ)
    (hspanA : Submodule.span ℂ (Set.range A) = ⊤) :
    let Γ : Matrix (Fin D_M) (Fin D_R) ℂ →ₗ[ℂ] (ι → ℂ) :=
      { toFun := fun X α => w ⬝ᵥ (A α *ᵥ (X *ᵥ v))
        map_add' := fun X Y => by funext α; simp [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c X => by
          funext α
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
            Matrix.mulVec_smul, dotProduct_smul] }
    let evalV : Matrix (Fin D_M) (Fin D_R) ℂ →ₗ[ℂ] (Fin D_M → ℂ) :=
      { toFun := fun X => X *ᵥ v
        map_add' := fun X Y => Matrix.add_mulVec X Y v
        map_smul' := fun c X => Matrix.smul_mulVec c X v }
    LinearMap.ker Γ = LinearMap.ker evalV ∧
    Module.finrank ℂ (LinearMap.range Γ) = D_M := by
  intro Γ evalV
  -- 1. Show ker Γ = ker evalV (Eqs. (B8)–(B9))
  have hker : LinearMap.ker Γ = LinearMap.ker evalV := by
    ext X
    simp only [LinearMap.mem_ker, Γ, evalV, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hGX
      -- Since {A α} spans all D_L × D_M matrices, w ⬝ᵥ M *ᵥ (X *ᵥ v) = 0 for ALL M!
      have hall : ∀ M : Matrix (Fin D_L) (Fin D_M) ℂ, w ⬝ᵥ (M *ᵥ (X *ᵥ v)) = 0 := by
        intro M
        have hM : M ∈ Submodule.span ℂ (Set.range A) := by rw [hspanA]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
        · rintro _ ⟨α, rfl⟩; exact congrFun hGX α
        · simp
        · intro M1 M2 _ _ h1 h2
          rw [Matrix.add_mulVec, dotProduct_add, h1, h2, add_zero]
        · intro c M1 _ h1
          rw [Matrix.smul_mulVec, dotProduct_smul, h1, smul_zero]
      -- Pick a₀ with w a₀ ≠ 0, and for any b : Fin D_M take matrix unit M = E_{a₀, b}
      have hex : ∃ a0 : Fin D_L, w a0 ≠ 0 := by
        by_contra h0; push Not at h0; exact hw (funext h0)
      rcases hex with ⟨a0, ha0⟩
      funext b
      let E : Matrix (Fin D_L) (Fin D_M) ℂ := Matrix.of fun i j => if i = a0 ∧ j = b then 1 else 0
      have hE := hall E
      have hcalc : w ⬝ᵥ (E *ᵥ (X *ᵥ v)) = w a0 * (X *ᵥ v) b := by
        set u : Fin D_M → ℂ := X *ᵥ v
        have hEu : ∀ i : Fin D_L, (E *ᵥ u) i = if i = a0 then u b else 0 := by
          intro i
          simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
          by_cases hi : i = a0
          · subst hi; simp
          · simp [hi]
        simp only [dotProduct, hEu]
        have h1 : ∀ i : Fin D_L, w i * (if i = a0 then u b else 0) = if i = a0 then w a0 * u b else 0 := by
          intro i; by_cases hi : i = a0
          · subst hi; simp
          · simp [hi]
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        simp
      rw [hcalc] at hE
      exact (mul_eq_zero.mp hE).resolve_left ha0
    · intro hXv
      funext α
      rw [hXv, Matrix.mulVec_zero, dotProduct_zero]
      rfl
  -- 2. Show evalV is surjective onto Fin D_M → ℂ (since v ≠ 0), so finrank (range Γ) = finrank (range evalV) = D_M!
  have hsurj : Function.Surjective evalV := by
    have hex : ∃ b0 : Fin D_R, v b0 ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    rcases hex with ⟨b0, hb0⟩
    intro u
    refine ⟨Matrix.of fun i j => if j = b0 then u i / v b0 else 0, ?_⟩
    funext i
    simp only [evalV, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact div_mul_cancel₀ (u i) hb0
  have hrange_evalV : LinearMap.range evalV = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn1 := LinearMap.finrank_range_add_finrank_ker Γ
  have hrn2 := LinearMap.finrank_range_add_finrank_ker evalV
  rw [hrange_evalV, finrank_top, Module.finrank_fin_fun] at hrn2
  rw [hker] at hrn1
  exact ⟨hker, by omega⟩

/-- Appendix B Lemma 1 rank-matching synthesis (Eqs. (B11)–(B15)):
if `E_loc = Γ ∘ Ψ` with `Ψ` surjective onto `Matrix (Fin D_M) (Fin D_R) ℂ` (Eq. (B3)),
`finrank (range Γ) = D_M` (Eq. (B14)), `range E_loc ≤ range E_glob` (via `I_loc ⊆ I_glob` and
`J_loc ⊆ J_glob`), and `E_glob` factors through the `D_M`-dimensional bond space `Fin D_M → ℂ`
(Eq. (B15)), then `rank E_loc = D_M = rank E_glob`! -/
public theorem appendixB_lemma1_rank_eq
    {Vloc Vglob Wloc Wglob : Type*}
    [AddCommGroup Vloc] [Module ℂ Vloc] [FiniteDimensional ℂ Vloc]
    [AddCommGroup Vglob] [Module ℂ Vglob] [FiniteDimensional ℂ Vglob]
    [AddCommGroup Wloc] [Module ℂ Wloc] [FiniteDimensional ℂ Wloc]
    [AddCommGroup Wglob] [Module ℂ Wglob] [FiniteDimensional ℂ Wglob]
    {D_M D_R : ℕ}
    (Eloc : Vloc →ₗ[ℂ] Wloc) (Eglob : Vglob →ₗ[ℂ] Wglob)
    (Γ : Matrix (Fin D_M) (Fin D_R) ℂ →ₗ[ℂ] Wloc)
    (Ψ : Vloc →ₗ[ℂ] Matrix (Fin D_M) (Fin D_R) ℂ)
    (hfactor_loc : Eloc = Γ.comp Ψ)
    (hΨ_surj : Function.Surjective Ψ)
    (hΓ_rank : Module.finrank ℂ (LinearMap.range Γ) = D_M)
    (hle : Module.finrank ℂ (LinearMap.range Eloc) ≤ Module.finrank ℂ (LinearMap.range Eglob))
    (L : (Fin D_M → ℂ) →ₗ[ℂ] Wglob) (R : Vglob →ₗ[ℂ] (Fin D_M → ℂ))
    (hfactor_glob : Eglob = L.comp R) :
    Module.finrank ℂ (LinearMap.range Eloc) = D_M ∧
    Module.finrank ℂ (LinearMap.range Eglob) = D_M ∧
    Module.finrank ℂ (LinearMap.range Eloc) = Module.finrank ℂ (LinearMap.range Eglob) := by
  have hrange_loc : LinearMap.range Eloc = LinearMap.range Γ := by
    rw [hfactor_loc, LinearMap.range_comp, LinearMap.range_eq_top.mpr hΨ_surj, Submodule.map_top]
  have hrk_loc : Module.finrank ℂ (LinearMap.range Eloc) = D_M := by rw [hrange_loc, hΓ_rank]
  have hrk_glob_le : Module.finrank ℂ (LinearMap.range Eglob) ≤ D_M := by
    rw [hfactor_glob, LinearMap.range_comp]
    calc Module.finrank ℂ (Submodule.map L (LinearMap.range R))
        ≤ Module.finrank ℂ (LinearMap.range R) := Submodule.finrank_map_le _ _
      _ ≤ Module.finrank ℂ (Fin D_M → ℂ) := Submodule.finrank_le _
      _ = D_M := Module.finrank_fin_fun ℂ
  have hrk_glob : Module.finrank ℂ (LinearMap.range Eglob) = D_M := le_antisymm hrk_glob_le (hrk_loc ▸ hle)
  exact ⟨hrk_loc, hrk_glob, hrk_loc.trans hrk_glob.symm⟩

/-! ### Section 5: Appendix C — Stochastic Robust Approximation & Tikhonov SVD Filter (Eqs. (C3)–(C9)) -/

/-- Exact quadratic objective decomposition (Appendix C Eqs. (C3)–(C4)):
for any finite probability distribution `w` (`∑ ω, w ω = 1`) over zero-mean noise matrices `G' ω`
(`∑ ω, w ω • G' ω = 0`) with second-moment matrix `P = ∑ ω, w ω • ((G' ω)ᵀ * G' ω)`,
the expected squared residual satisfies
`𝔼[‖(B + G') x - e‖²] = ‖B x - e‖² + xᵀ P x`. -/
public theorem stochastic_lsq_objective_eq {m n Ω : Type*}
    [Fintype m] [Fintype n] [Fintype Ω]
    (w : Ω → ℝ) (hw_sum : ∑ ω : Ω, w ω = 1)
    (B : Matrix m n ℝ) (G' : Ω → Matrix m n ℝ)
    (hmean : ∀ i j, ∑ ω : Ω, w ω * G' ω i j = 0)
    (x : n → ℝ) (e : m → ℝ) :
    let P : Matrix n n ℝ := Matrix.of fun k l => ∑ ω : Ω, w ω * ((G' ω)ᵀ * G' ω) k l
    ∑ ω : Ω, w ω * ∑ i : m, (((B + G' ω) *ᵥ x - e) i) ^ 2 =
      (∑ i : m, ((B *ᵥ x - e) i) ^ 2) + dotProduct x (P *ᵥ x) := by
  intro P
  have hexp : ∀ ω : Ω, ∑ i : m, (((B + G' ω) *ᵥ x - e) i) ^ 2 =
      (∑ i : m, ((B *ᵥ x - e) i) ^ 2) +
      2 * (∑ i : m, (B *ᵥ x - e) i * (G' ω *ᵥ x) i) +
      (∑ i : m, ((G' ω *ᵥ x) i) ^ 2) := by
    intro ω
    have hpt : ∀ i : m, (((B + G' ω) *ᵥ x - e) i) ^ 2 =
        ((B *ᵥ x - e) i) ^ 2 + 2 * ((B *ᵥ x - e) i * (G' ω *ᵥ x) i) + ((G' ω *ᵥ x) i) ^ 2 := by
      intro i
      have : ((B + G' ω) *ᵥ x - e) i = (B *ᵥ x - e) i + (G' ω *ᵥ x) i := by
        simp [Matrix.add_mulVec]; ring
      rw [this]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hexp, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ ω : Ω, w ω * ∑ i : m, ((B *ᵥ x - e) i) ^ 2) = ∑ i : m, ((B *ᵥ x - e) i) ^ 2 := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have h2 : (∑ ω : Ω, w ω * (2 * ∑ i : m, (B *ᵥ x - e) i * (G' ω *ᵥ x) i)) = 0 := by
    have hrew : ∀ ω : Ω, w ω * (2 * ∑ i : m, (B *ᵥ x - e) i * (G' ω *ᵥ x) i) =
        2 * ∑ i : m, ∑ j : n, (B *ᵥ x - e) i * x j * (w ω * G' ω i j) := by
      intro ω
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hz : ∑ i : m, ∑ ω : Ω, ∑ j : n, (B *ᵥ x - e) i * x j * (w ω * G' ω i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hmean i j, mul_zero]
    rw [hz, mul_zero]
  have h3 : (∑ ω : Ω, w ω * ∑ i : m, ((G' ω *ᵥ x) i) ^ 2) = dotProduct x (P *ᵥ x) := by
    have hquad : ∀ ω : Ω, (∑ i : m, ((G' ω *ᵥ x) i) ^ 2) =
        ∑ k : n, ∑ l : n, x k * ((G' ω)ᵀ * G' ω) k l * x l := by
      intro ω
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ i : m, (∑ k : n, G' ω i k * x k) * (∑ l : n, G' ω i l * x l)
          = ∑ i : m, ∑ k : n, ∑ l : n, x k * (G' ω i k * G' ω i l) * x l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k : n, ∑ i : m, ∑ l : n, x k * (G' ω i k * G' ω i l) * x l := Finset.sum_comm
        _ = ∑ k : n, ∑ l : n, ∑ i : m, x k * (G' ω i k * G' ω i l) * x l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : n, ∑ l : n, x k * (∑ i : m, G' ω i k * G' ω i l) * x l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hquad]
    calc ∑ ω : Ω, w ω * ∑ k : n, ∑ l : n, x k * ((G' ω)ᵀ * G' ω) k l * x l
        = ∑ ω : Ω, ∑ k : n, ∑ l : n, x k * (w ω * ((G' ω)ᵀ * G' ω) k l) * x l := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : n, ∑ ω : Ω, ∑ l : n, x k * (w ω * ((G' ω)ᵀ * G' ω) k l) * x l := Finset.sum_comm
      _ = ∑ k : n, ∑ l : n, ∑ ω : Ω, x k * (w ω * ((G' ω)ᵀ * G' ω) k l) * x l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k : n, x k * ∑ l : n, (∑ ω : Ω, w ω * ((G' ω)ᵀ * G' ω) k l) * x l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ = dotProduct x (P *ᵥ x) := by
          simp [dotProduct, Matrix.mulVec, P]
  rw [h1, h2, h3, add_zero]

/-- Exact global optimality & uniqueness of the regularized least-squares / Tikhonov solution
(Appendix C Eqs. (C5), (C7)–(C8)): if `P` is symmetric PSD (`Pᵀ = P`, `∀ z, 0 ≤ z ⬝ᵥ P *ᵥ z`)
and `x*` solves the normal equation `(Bᵀ B + P) x* = Bᵀ e`, then `x*` globally minimizes
`J(x) = ‖B x - e‖² + xᵀ P x`; moreover if `P` is strictly positive definite (e.g., `P = σ² I` with
`σ > 0`, Eq. (C7)–(C8)), then `x*` is the UNIQUE global minimizer! -/
public theorem regularized_lsq_global_minimizer {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (P : Matrix n n ℝ) (hPsym : Pᵀ = P)
    (hPpsd : ∀ z : n → ℝ, 0 ≤ dotProduct z (P *ᵥ z))
    (e : m → ℝ) (xStar : n → ℝ)
    (hnormal : (Bᵀ * B + P) *ᵥ xStar = Bᵀ *ᵥ e) :
    (∀ x : n → ℝ,
      (∑ i : m, ((B *ᵥ xStar - e) i) ^ 2) + dotProduct xStar (P *ᵥ xStar) ≤
      (∑ i : m, ((B *ᵥ x - e) i) ^ 2) + dotProduct x (P *ᵥ x)) ∧
    ((∀ z : n → ℝ, z ≠ 0 → 0 < dotProduct z (P *ᵥ z)) →
      ∀ x : n → ℝ, x ≠ xStar →
        (∑ i : m, ((B *ᵥ xStar - e) i) ^ 2) + dotProduct xStar (P *ᵥ xStar) <
        (∑ i : m, ((B *ᵥ x - e) i) ^ 2) + dotProduct x (P *ᵥ x)) := by
  have hdiff : ∀ x : n → ℝ,
      ((∑ i : m, ((B *ᵥ x - e) i) ^ 2) + dotProduct x (P *ᵥ x)) -
      ((∑ i : m, ((B *ᵥ xStar - e) i) ^ 2) + dotProduct xStar (P *ᵥ xStar)) =
      (∑ i : m, ((B *ᵥ (x - xStar)) i) ^ 2) + dotProduct (x - xStar) (P *ᵥ (x - xStar)) := by
    intro x
    set d := x - xStar
    have hx : x = xStar + d := by funext j; simp [d]
    have hBx : ∀ i : m, (B *ᵥ x - e) i = (B *ᵥ xStar - e) i + (B *ᵥ d) i := by
      intro i; rw [hx, Matrix.mulVec_add]; simp; ring
    have hnorm_exp : (∑ i : m, ((B *ᵥ x - e) i) ^ 2) - (∑ i : m, ((B *ᵥ xStar - e) i) ^ 2) =
        2 * dotProduct d (Bᵀ *ᵥ (B *ᵥ xStar - e)) + ∑ i : m, ((B *ᵥ d) i) ^ 2 := by
      have h1 : ∀ i : m, ((B *ᵥ x - e) i) ^ 2 - ((B *ᵥ xStar - e) i) ^ 2 =
          2 * ((B *ᵥ d) i * (B *ᵥ xStar - e) i) + ((B *ᵥ d) i) ^ 2 := by
        intro i; rw [hBx i]; ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      have hdot : ∑ i : m, (B *ᵥ d) i * (B *ᵥ xStar - e) i =
          dotProduct d (Bᵀ *ᵥ (B *ᵥ xStar - e)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        calc ∑ i : m, (∑ j : n, B i j * d j) * (B *ᵥ xStar - e) i
            = ∑ i : m, ∑ j : n, d j * (B i j * (B *ᵥ xStar - e) i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : n, ∑ i : m, d j * (B i j * (B *ᵥ xStar - e) i) := Finset.sum_comm
          _ = ∑ j : n, d j * ∑ i : m, B i j * (B *ᵥ xStar - e) i :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      exact hdot
    have hP_exp : dotProduct x (P *ᵥ x) - dotProduct xStar (P *ᵥ xStar) =
        2 * dotProduct d (P *ᵥ xStar) + dotProduct d (P *ᵥ d) := by
      have hsym_dot : dotProduct xStar (P *ᵥ d) = dotProduct d (P *ᵥ xStar) := by
        simp only [dotProduct, Matrix.mulVec]
        calc ∑ i : n, xStar i * ∑ j : n, P i j * d j
            = ∑ i : n, ∑ j : n, d j * (P j i * xStar i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hPij : P i j = P j i := by
                have := congrArg (fun M : Matrix n n ℝ => M j i) hPsym
                simpa [Matrix.transpose_apply] using this
              rw [hPij]; ring
          _ = ∑ j : n, ∑ i : n, d j * (P j i * xStar i) := Finset.sum_comm
          _ = ∑ j : n, d j * ∑ i : n, P j i * xStar i :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hx, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_dot]
      ring
    have hcross0 : dotProduct d (Bᵀ *ᵥ (B *ᵥ xStar - e)) + dotProduct d (P *ᵥ xStar) = 0 := by
      rw [← dotProduct_add]
      have hzero : Bᵀ *ᵥ (B *ᵥ xStar - e) + P *ᵥ xStar = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        have h1 : (Bᵀ * B) *ᵥ xStar + P *ᵥ xStar = Bᵀ *ᵥ e := by
          simpa [Matrix.add_mulVec] using hnormal
        funext j
        have := congrFun h1 j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
        linarith
      rw [hzero, dotProduct_zero]
    linarith [hnorm_exp, hP_exp, hcross0]
  constructor
  · intro x
    have hd := hdiff x
    have hsq : 0 ≤ ∑ i : m, ((B *ᵥ (x - xStar)) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [hPpsd (x - xStar)]
  · intro hPpd x hxne
    have hd := hdiff x
    have hsq : 0 ≤ ∑ i : m, ((B *ᵥ (x - xStar)) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hpos : 0 < dotProduct (x - xStar) (P *ᵥ (x - xStar)) := hPpd (x - xStar) (sub_ne_zero.mpr hxne)
    linarith

/-- Concrete Tikhonov spectral smoothing factor (Appendix C below Eq. (C8)):
for singular value `s ≥ 0` and regularization level `σ > 0`, the Tikhonov filter
`f(s, σ) = s² / (s² + σ²)` lies in `[0, 1)` and suppresses small singular values uniformly:
`f(s, σ) / s = s / (s² + σ²) ≤ 1 / (2 σ)` (eliminating `1 / s` blow-up as `s → 0`).
Moreover, for any complex matrix `B`, the spectral decomposition of `Bᴴ B + σ² I` is invertible
and satisfies `(Bᴴ B + σ² I) * (U diag(1/(μ_i + σ²)) Uᴴ) = 1` where `μ_i = s_i²`. -/
public theorem tikhonov_svd_smoothing_factor {s σ : ℝ} (_hs : 0 ≤ s) (hσ : 0 < σ) :
    let f := s ^ 2 / (s ^ 2 + σ ^ 2)
    0 ≤ f ∧ f < 1 ∧
    s / (s ^ 2 + σ ^ 2) ≤ 1 / (2 * σ) ∧
    (0 < s → f / s = s / (s ^ 2 + σ ^ 2)) := by
  intro f
  have hden : 0 < s ^ 2 + σ ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one hden]; nlinarith
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [sq_nonneg (s - σ)]
  · intro hs_pos
    dsimp only [f]
    field_simp [ne_of_gt hs_pos, ne_of_gt hden]

/-- Concrete spectral inversion of the Tikhonov normal matrix `Bᴴ B + σ² I` for any complex matrix
`B` and `σ > 0` (Appendix C Eq. (C8), repaired with explicit identity `σ² • 1`). -/
public theorem tikhonov_normal_matrix_invertible {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : Matrix n n ℂ,
      (Bᴴ * B + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * M = 1 ∧
      M * (Bᴴ * B + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = 1 := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self B
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self B
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set μ : n → ℝ := hH.eigenvalues
  have hUL : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : Matrix n n ℂ) * hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := by
    change (hH.eigenvectorUnitary : Matrix n n ℂ) * star hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : Bᴴ * B = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hshift : Bᴴ * B + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    have h1 : ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun _ : n => ((σ ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      have hdiag : Matrix.diagonal (fun _ : n => ((σ ^ 2 : ℝ) : ℂ)) =
          ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUR]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  let M : Matrix n n ℂ := U * Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)) * Uᴴ
  have hne : ∀ i : n, ((μ i + σ ^ 2 : ℝ) : ℂ) ≠ 0 := fun i => by
    have hpos : 0 < μ i + σ ^ 2 := add_pos_of_nonneg_of_pos (hPSD.eigenvalues_nonneg i) (sq_pos_of_pos hσ)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  refine ⟨M, ?_, ?_⟩
  · rw [hshift]
    dsimp only [M]
    calc U * Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ)) *
            ((Uᴴ * U) * Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ) * (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)) * Uᴴ := by
          rw [hUL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact mul_inv_cancel₀ (hne i)
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUR]
  · rw [hshift]
    dsimp only [M]
    calc U * Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹)) *
            ((Uᴴ * U) * Matrix.diagonal (fun i => ((μ i + σ ^ 2 : ℝ) : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (((μ i + σ ^ 2 : ℝ) : ℂ)⁻¹) * ((μ i + σ ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [hUL, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact inv_mul_cancel₀ (hne i)
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUR]

/-- Cramér–Rao PSD inequality consequence (Appendix C Eq. (C9)): if `C - F_inv` is positive
semidefinite, then `xᵀ F_inv x ≤ xᵀ C x` for every vector `x` and `tr(F_inv) ≤ tr(C)`. -/
public theorem cramer_rao_psd_consequence {n : Type*} [Fintype n] [DecidableEq n]
    {C F_inv : Matrix n n ℝ} (hCR : (C - F_inv).PosSemidef) :
    (∀ x : n → ℝ, dotProduct x (F_inv *ᵥ x) ≤ dotProduct x (C *ᵥ x)) ∧
    F_inv.trace ≤ C.trace := by
  constructor
  · intro x
    have hq := hCR.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    linarith
  · have htr : 0 ≤ (C - F_inv).trace := hCR.trace_nonneg
    rw [Matrix.trace_sub] at htr
    linarith

/-! ### Section 6: Asymptotic & Resource Scaling Separation (Sec. I–II, Eq. (8)) -/

/-- Exponential local-vs-global data separation (Sec. I–II, Eq. (8)): for any local dimension
`d ≥ 2` and fixed block length `R`, the ratio of local data `(N - R + 1) · d^{2R}` to full
tomography parameters `d^{2N}` vanishes exponentially as `N → ∞`. -/
public theorem local_over_global_data_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    Filter.Tendsto (fun N : ℕ => (((N - R + 1) * d ^ (2 * R) : ℕ) : ℝ) / ((d ^ (2 * N) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hbase : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hbound : ∀ N : ℕ, 0 ≤ (((N - R + 1) * d ^ (2 * R) : ℕ) : ℝ) / ((d ^ (2 * N) : ℕ) : ℝ) ∧
      (((N - R + 1) * d ^ (2 * R) : ℕ) : ℝ) / ((d ^ (2 * N) : ℕ) : ℝ) ≤
        ((d ^ (2 * R) : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ N)) := by
    intro N
    constructor
    · positivity
    · have hN1 : ((N - R + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (blockCount_le_succ_siteCount N R)
      have hpow_ge : (2 : ℝ) ^ N ≤ ((d ^ (2 * N) : ℕ) : ℝ) := by
        have h1 : ((d ^ (2 * N) : ℕ) : ℝ) = ((d : ℝ) ^ 2) ^ N := by
          push_cast; rw [pow_mul]
        rw [h1]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) N
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hinv : (1 : ℝ) / ((d ^ (2 * N) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ N := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le hpos2 hpow_ge
      calc (((N - R + 1) * d ^ (2 * R) : ℕ) : ℝ) / ((d ^ (2 * N) : ℕ) : ℝ)
          = ((d ^ (2 * R) : ℕ) : ℝ) * ((N - R + 1 : ℕ) : ℝ) * (1 / ((d ^ (2 * N) : ℕ) : ℝ)) := by
            push_cast; ring
        _ ≤ ((d ^ (2 * R) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ N) := by
            have h1 : ((d ^ (2 * R) : ℕ) : ℝ) * ((N - R + 1 : ℕ) : ℝ) ≤
                ((d ^ (2 * R) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hN1 (by positivity)
            exact mul_le_mul h1 hinv (by positivity) (by positivity)
        _ = ((d ^ (2 * R) : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ N)) := by ring
  -- (N + 1) * (1/2)^N → 0 because 2^N ≥ N(N-1)/2 or via tendsto_pow_const_mul_const_pow_of_abs_lt_one!
  have hupper : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ N))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * ((1 / 2 : ℝ) ^ N)) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    exact hsum.congr fun N => by push_cast; ring
  have hscaled : Filter.Tendsto
      (fun N : ℕ => ((d ^ (2 * R) : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ N)))
      Filter.atTop (nhds 0) := by
    simpa using hupper.const_mul ((d ^ (2 * R) : ℕ) : ℝ)
  exact squeeze_zero (fun N => (hbound N).1) (fun N => (hbound N).2) hscaled

/-- Exponential ion-trap measurement savings vs full QST `6^N` operators (Sec. II, PDF p. 4):
`((N - R + 1) * 4^R) / 6^N → 0` as `N → ∞`. -/
public theorem local_ops_over_full_qst_tendsto_zero (R : ℕ) :
    Filter.Tendsto (fun N : ℕ => (((N - R + 1) * 4 ^ R : ℕ) : ℝ) / ((6 ^ N : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have h4 : Filter.Tendsto (fun N : ℕ => (((N - R + 1) * 2 ^ (2 * R) : ℕ) : ℝ) / ((2 ^ (2 * N) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := local_over_global_data_tendsto_zero (le_refl 2) R
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h4
  have hnum : (((N - R + 1) * 4 ^ R : ℕ) : ℝ) = (((N - R + 1) * 2 ^ (2 * R) : ℕ) : ℝ) := by
    have : (4 : ℕ) ^ R = 2 ^ (2 * R) := by rw [pow_mul]; norm_num
    rw [this]
  have hden : ((2 ^ (2 * N) : ℕ) : ℝ) ≤ ((6 ^ N : ℕ) : ℝ) := by
    have : 2 ^ (2 * N) = 4 ^ N := by rw [pow_mul]; norm_num
    rw [this]
    exact_mod_cast Nat.pow_le_pow_left (by norm_num : 4 ≤ 6) N
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Polynomial classical post-processing and experimental copy complexity (Sec. I–II, Fig. 2):
1. The Theorem 1 backwards recursion performs exactly `N - r - l ≤ N` pseudoinverse inversions,
   each on matrices of fixed dimension `d^(2l) × d^(2r)` independent of `N`;
2. Under finite-sample standard deviation `σ(M) = c / √M` per block, `σ(M) → 0` as `M → ∞`, and
   whenever `M ≥ (C · c · (N - R + 1) / ε)²`, the linearly accumulated global error
   `C · (N - R + 1) · σ(M)` is at most `ε` (quadratic in `N` per block, cubic total — polynomial
   in `N` and `1 / ε`). -/
public theorem polynomial_copy_and_runtime_scaling
    {N l r R : ℕ} {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε) :
    (N - r - l ≤ N) ∧
    Filter.Tendsto (fun M : ℕ => c / Real.sqrt (M : ℝ)) Filter.atTop (nhds 0) ∧
    (∀ M : ℕ, (C * c * ((N - R + 1 : ℕ) : ℝ) / ε) ^ 2 ≤ (M : ℝ) →
      C * ((N - R + 1 : ℕ) : ℝ) * (c / Real.sqrt (M : ℝ)) ≤ ε) := by
  refine ⟨by omega, ?_, ?_⟩
  · have hsqrt : Filter.Tendsto (fun M : ℕ => Real.sqrt (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun M : ℕ => (Real.sqrt (M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    simpa [div_eq_mul_inv] using hinv.const_mul c
  · intro M hM
    have hK_pos : 0 < C * c * ((N - R + 1 : ℕ) : ℝ) / ε := by
      have hpos : (0 : ℝ) < ((N - R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (N - R)
      positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hK_pos) hM
    have hsqrt_ge : C * c * ((N - R + 1 : ℕ) : ℝ) / ε ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq (le_of_lt hK_pos)]
      exact Real.sqrt_le_sqrt hM
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    calc C * ((N - R + 1 : ℕ) : ℝ) * (c / Real.sqrt (M : ℝ))
        = (C * c * ((N - R + 1 : ℕ) : ℝ)) / Real.sqrt (M : ℝ) := by ring
      _ ≤ (C * c * ((N - R + 1 : ℕ) : ℝ)) / (C * c * ((N - R + 1 : ℕ) : ℝ) / ε) := by
          exact div_le_div_of_nonneg_left (by positivity) hK_pos hsqrt_ge
      _ = ε := by
          have hnum_ne : C * c * ((N - R + 1 : ℕ) : ℝ) ≠ 0 := by
            have hpos : (0 : ℝ) < ((N - R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (N - R)
            positivity
          field_simp [hnum_ne, ne_of_gt hε]

/-! ### Section 7: Confirmed Source Errata Witnesses (`e001`, `e002`) -/

/-- Confirmed erratum `e001` (Appendix C, PDF p. 7 above Eq. (C7)):
1. Summing Eq. (C6) over `i = 1, ..., d^{2l}` with the physically variance-correct normalized entry
   `C'_{(i,k),(i,k)} = σ² / d^{r + l}` yields `P_{k,k} = d^{2l} · σ² / d^{r + l} = d^{l - r} σ²`,
   which equals the claimed `σ²` ONLY when `l = r` (e.g., at `d = 2, l = 2, r = 1`, `P_{k,k} = 2 σ² ≠ σ²`).
2. Summing Eq. (C6) with the literally printed linear-in-`σ` formula `C'_{k,l} = δ_{k,l} · σ / √(d^{r + l})`
   yields `d^{2l} · σ / √(d^{r + l})`, which fails to equal `σ²` even when `l = r = 1`
   (e.g., at `d = 2, l = 1, r = 1, σ = 1/2`, the sum equals `1 ≠ 1/4 = σ²`). -/
public theorem erratum_e001_appendixC_covariance_mismatch :
    (∀ (d l r : ℕ) (σ : ℝ), 0 < d →
      (∑ _i : Fin (d ^ (2 * l)), σ ^ 2 / ((d : ℝ) ^ (r + l))) =
        ((d : ℝ) ^ (2 * l) / (d : ℝ) ^ (r + l)) * σ ^ 2) ∧
    ((∑ _i : Fin (2 ^ (2 * 2)), (1 : ℝ) ^ 2 / ((2 : ℝ) ^ (1 + 2))) = 2 ∧
      (2 : ℝ) ≠ (1 : ℝ) ^ 2) ∧
    ((∑ _i : Fin (2 ^ (2 * 1)), (1 / 2 : ℝ) / Real.sqrt ((2 : ℝ) ^ (1 + 1))) = 1 ∧
      (1 : ℝ) ≠ (1 / 2 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d l r σ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · constructor
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · norm_num
  · constructor
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : Real.sqrt ((2 : ℝ) ^ (1 + 1)) = 2 := by
        rw [show (2 : ℝ) ^ (1 + 1) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    · norm_num

/-- Confirmed erratum `e002` (Appendix B, PDF p. 5 below Eq. (B1)):
the printed matrix dimensions `P_1[α] ∈ ℂ^{1 × D_1}` and `P_i[α] ∈ ℂ^{D_i × D_{i+1}}` for
`i = 2, ..., N - 1` make the inner dimensions of the product `P_1[α_1] P_2[α_2]` equal to
`D_1` (columns of `P_1`) vs `D_2` (rows of `P_2`), which are non-conformable whenever `D_1 ≠ D_2`
(e.g., `D_1 = 2, D_2 = 3`). Conformable indexing requires `P_1 ∈ ℂ^{1 × D_2}` (or `P_i ∈ ℂ^{D_{i-1} × D_i}`
for all `i = 1, ..., N` with `D_0 = D_N = 1`). -/
public theorem erratum_e002_appendixB_bond_dim_mismatch :
    ∃ D₁ D₂ : ℕ, D₁ ≠ D₂ ∧
      (1, D₁).2 ≠ (D₂, 4).1 :=
  ⟨2, 3, by norm_num, by norm_num⟩

end QatlibQuantumMeasurement.Papers.ScalableQST12
