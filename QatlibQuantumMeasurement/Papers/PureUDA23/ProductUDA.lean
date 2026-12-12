module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Additivity of States Uniquely Determined by Marginals with One Pure Factor

Exact finite-dimensional formalization of the pure-marginal factorization and tensor-product
additivity results in

  Y. Shen and L. Chen,
  *The additivity of states uniquely determined by marginals*,
  arXiv:2308.11089v1, PDF pp. 2–7 (§II–§IV, Definitions 1–3, Lemmas 1–3(i), Theorem 1(i),
  Corollary 1(i)).

For any finite family of local Hilbert spaces indexed by a finite party set `ι`, we define
subset partial traces via arbitrary subsystem reorderings, density states, pure states,
`k`-UDA (uniquely determined among all states), and `k`-UDP (uniquely determined among pure
states). We prove:
* Partial-trace positivity, trace preservation, and subset transitivity (`T ⊆ S`);
* Pure-marginal factorization (Lemma 3(i)): if a bipartite positive semidefinite matrix has
  pure left (or right) reduced state `|ψ⟩⟨ψ|`, it equals the tensor product of `|ψ⟩⟨ψ|` with
  its complementary marginal;
* Basic properties of `k`-UDA states: `k`-UDA implies `k`-UDP for pure states, local-unitary
  invariance (Lemma 1), monotonicity `k`-UDA ⇒ `(k+1)`-UDA for `k + 1 ≤ |ι|` (Lemma 2), and
  the range condition `k ≤ |ι|` whenever at least two distinct density states exist;
* Disjoint-union tensor-product additivity (Theorem 1(i)) when either the left or the right
  factor is pure, together with the mixed-order extension (Corollary 1(i)) for `k = max k₁ k₂`
  with `k₁ ≤ |ι₁|` and `k₂ ≤ |ι₂|`.

Scope note: merged-subsystem Kronecker (`⊗_K`) and `K_c`-product additivity (Theorem 1(ii)–(iii)),
mixed–mixed correlation matrices (Lemmas 4–5), and genuine multipartite entanglement
constructions (Proposition 1, Example 1) are tracked separately.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PureUDA23

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Density states, pure states, and bipartite partial traces -/

/-- A finite-dimensional density operator: positive semidefinite with unit trace. -/
def IsDensityState {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Rank-one outer product `|ψ⟩⟨ψ|` on a finite computational basis `κ`. -/
def ketBra {κ : Type*} (ψ : κ → ℂ) : Matrix κ κ ℂ :=
  fun x y => ψ x * star (ψ y)

/-- A pure density state: `ρ = |ψ⟩⟨ψ|` for a normalized vector `ψ` (`⟨ψ|ψ⟩ = 1`). -/
def IsPureState {κ : Type*} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ∃ ψ : κ → ℂ, (∑ x : κ, star (ψ x) * ψ x = 1) ∧ ρ = ketBra ψ

/-- Every rank-one outer product `|ψ⟩⟨ψ|` is positive semidefinite. -/
theorem ketBra_posSemidef {κ : Type*} [Fintype κ] (ψ : κ → ℂ) :
    (ketBra ψ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext x y
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · intro u
    have hEq : star u ⬝ᵥ (ketBra ψ).mulVec u =
        star (∑ y : κ, star (ψ y) * u y) * (∑ y : κ, star (ψ y) * u y) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, ketBra, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hEq]
    exact star_mul_self_nonneg _

/-- Every pure state is a density state (`PosSemidef` and unit trace). -/
theorem isDensityState_of_isPureState {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : IsPureState ρ) : IsDensityState ρ := by
  rcases hρ with ⟨ψ, hψ, rfl⟩
  refine ⟨ketBra_posSemidef ψ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, ketBra]
  convert hψ using 1
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Partial trace over the right subsystem `B`: `(Tr_B ρ)_{a,a'} = ∑_b ρ((a,b), (a',b))`. -/
def partialTraceRight {A B : Type*} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ :=
  fun a a' => ∑ b : B, ρ (a, b) (a', b)

/-- Partial trace over the left subsystem `A`: `(Tr_A ρ)_{b,b'} = ∑_a ρ((a,b), (a,b'))`. -/
def partialTraceLeft {A B : Type*} [Fintype A] (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix B B ℂ :=
  fun b b' => ∑ a : A, ρ (a, b) (a, b')

/-- `partialTraceRight` preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceRight ρ).PosSemidef := by
  have hsum : partialTraceRight ρ =
      ∑ b : B, ρ.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext a a'
    simp [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun b _ => hρ.submatrix (fun a => (a, b))

/-- `partialTraceLeft` preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceLeft {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceLeft ρ).PosSemidef := by
  have hsum : partialTraceLeft ρ =
      ∑ a : A, ρ.submatrix (fun b => (a, b)) (fun b => (a, b)) := by
    ext b b'
    simp [partialTraceLeft, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun a _ => hρ.submatrix (fun b => (a, b))

/-- `partialTraceRight` preserves full trace. -/
theorem trace_partialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight ρ).trace = ρ.trace := by
  simp [partialTraceRight, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

/-- `partialTraceLeft` preserves full trace. -/
theorem trace_partialTraceLeft {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceLeft ρ).trace = ρ.trace := by
  simp [partialTraceLeft, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `partialTraceRight` sends density states to density states. -/
theorem isDensityState_partialTraceRight {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityState ρ) :
    IsDensityState (partialTraceRight ρ) :=
  ⟨posSemidef_partialTraceRight hρ.1, (trace_partialTraceRight ρ).trans hρ.2⟩

/-- `partialTraceLeft` sends density states to density states. -/
theorem isDensityState_partialTraceLeft {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityState ρ) :
    IsDensityState (partialTraceLeft ρ) :=
  ⟨posSemidef_partialTraceLeft hρ.1, (trace_partialTraceLeft ρ).trans hρ.2⟩

/-- Partial trace over the right factor recovers the left factor when `Tr(σ) = 1`. -/
theorem partialTraceRight_kronecker {A B : Type*} [Fintype B]
    (ρ : Matrix A A ℂ) {σ : Matrix B B ℂ} (hσ : σ.trace = 1) :
    partialTraceRight (ρ ⊗ₖ σ) = ρ := by
  ext a a'
  simp only [partialTraceRight, Matrix.kronecker_apply, ← Finset.mul_sum]
  have htr : ∑ b : B, σ b b = 1 := by simpa [Matrix.trace, Matrix.diag] using hσ
  rw [htr, mul_one]

/-- Partial trace over the left factor recovers the right factor when `Tr(ρ) = 1`. -/
theorem partialTraceLeft_kronecker {A B : Type*} [Fintype A]
    {ρ : Matrix A A ℂ} (hρ : ρ.trace = 1) (σ : Matrix B B ℂ) :
    partialTraceLeft (ρ ⊗ₖ σ) = σ := by
  ext b b'
  simp only [partialTraceLeft, Matrix.kronecker_apply, ← Finset.sum_mul]
  have htr : ∑ a : A, ρ a a = 1 := by simpa [Matrix.trace, Matrix.diag] using hρ
  rw [htr, one_mul]

/-- The Kronecker product of two density states is a density state. -/
theorem isDensityState_kronecker {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix A A ℂ} {σ : Matrix B B ℂ}
    (hρ : IsDensityState ρ) (hσ : IsDensityState σ) :
    IsDensityState (ρ ⊗ₖ σ) := by
  refine ⟨hρ.1.kronecker hσ.1, ?_⟩
  rw [← trace_partialTraceRight, partialTraceRight_kronecker ρ hσ.2, hρ.2]

/-! ## Lemma 3(i): Pure marginal forces global tensor-product factorization -/

/-- Lemma 3(i) of arXiv:2308.11089v1 (left marginal pure): if a bipartite positive semidefinite
operator `ρ` has pure left reduced state `Tr_B(ρ) = |ψ⟩⟨ψ|` with `⟨ψ|ψ⟩ = 1`, then `ρ`
factorizes uniquely as `|ψ⟩⟨ψ| ⊗ Tr_A(ρ)`. -/
theorem pure_marginal_factorizes_left {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    {ψ : A → ℂ} (hψ : ∑ a : A, star (ψ a) * ψ a = 1)
    (hmarg : partialTraceRight ρ = ketBra ψ) :
    ρ = ketBra ψ ⊗ₖ partialTraceLeft ρ := by
  -- Step 1: Any product vector `v ⊗ |b⟩` with `⟨v|ψ⟩ = 0` lies in the kernel of `ρ`.
  have hker : ∀ (v : A → ℂ), (∑ a : A, star (v a) * ψ a = 0) → ∀ (b : B),
      ρ.mulVec (fun p : A × B => if p.2 = b then v p.1 else 0) = 0 := by
    intro v hv b
    let w : B → A × B → ℂ := fun b' p => if p.2 = b' then v p.1 else 0
    have hnonneg : ∀ b' : B, (0 : ℂ) ≤ star (w b') ⬝ᵥ ρ.mulVec (w b') :=
      fun b' => hρ.dotProduct_mulVec_nonneg (w b')
    have hsum_eq : ∑ b' : B, (star (w b') ⬝ᵥ ρ.mulVec (w b')) = 0 := by
      have hterm : ∀ b' : B,
          star (w b') ⬝ᵥ ρ.mulVec (w b') =
            ∑ a : A, ∑ a' : A, star (v a) * ρ (a, b') (a', b') * v a' := by
        intro b'
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, w]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b']
        · simp only [↓reduceIte, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single b']
          · simp [mul_assoc]
          · intro b'' _ hb''; simp [hb'']
          · intro hb'; exact (hb' (Finset.mem_univ b')).elim
        · intro b'' _ hb''; simp [hb'']
        · intro hb'; exact (hb' (Finset.mem_univ b')).elim
      calc
        ∑ b' : B, (star (w b') ⬝ᵥ ρ.mulVec (w b'))
            = ∑ b' : B, ∑ a : A, ∑ a' : A, star (v a) * ρ (a, b') (a', b') * v a' :=
              Finset.sum_congr rfl fun b' _ => hterm b'
        _ = ∑ a : A, ∑ a' : A, star (v a) * (partialTraceRight ρ a a') * v a' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ => ?_
              simp only [partialTraceRight, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ a : A, ∑ a' : A, star (v a) * (ψ a * star (ψ a')) * v a' := by
              simp only [hmarg, ketBra]
        _ = (∑ a : A, star (v a) * ψ a) * (∑ a' : A, star (ψ a') * v a') := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
              ring
        _ = 0 := by rw [hv, zero_mul]
    have hzero_b : star (w b) ⬝ᵥ ρ.mulVec (w b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnonneg b')).mp hsum_eq b (Finset.mem_univ b)
    exact hρ.dotProduct_mulVec_zero_iff.mp hzero_b
  -- Step 2: Decompose `|a⟩ = ψ a * |ψ⟩ + |v_a⟩` with `⟨v_a | ψ⟩ = 0` on both sides.
  have hv_orth : ∀ a : A,
      ∑ x : A, star ((if x = a then (1 : ℂ) else 0) - star (ψ a) * ψ x) * ψ x = 0 := by
    intro a
    simp only [star_sub, star_mul', star_star, sub_mul, Finset.sum_sub_distrib,
      apply_ite star, star_one, star_zero]
    have hfirst : (∑ x : A, (if x = a then (1 : ℂ) else 0) * ψ x) = ψ a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hfact : ∑ x : A, ψ a * star (ψ x) * ψ x = ψ a * ∑ x : A, star (ψ x) * ψ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfirst, hfact, hψ, mul_one, sub_self]
  have hcol_rel : ∀ (a a' : A) (b b' : B),
      ρ (a, b) (a', b') = star (ψ a') * ∑ x : A, ρ (a, b) (x, b') * ψ x := by
    intro a a' b b'
    let v : A → ℂ := fun x => (if x = a' then (1 : ℂ) else 0) - star (ψ a') * ψ x
    have h0 := congrFun (hker v (hv_orth a') b') (a, b)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Fintype.sum_prod_type] at h0
    have hcollapse : (∑ x : A, ∑ y : B, ρ (a, b) (x, y) * (if y = b' then v x else 0)) =
        ∑ x : A, ρ (a, b) (x, b') * v x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b']
      · simp
      · intro y _ hy; simp [hy]
      · intro hb'; exact (hb' (Finset.mem_univ b')).elim
    rw [hcollapse] at h0
    simp only [v, mul_sub, Finset.sum_sub_distrib] at h0
    have hleft : (∑ x : A, ρ (a, b) (x, b') * if x = a' then (1 : ℂ) else 0) = ρ (a, b) (a', b') := by
      rw [Finset.sum_eq_single a']
      · simp
      · intro x _ hx; simp [hx]
      · intro ha'; exact (ha' (Finset.mem_univ a')).elim
    have hright : (∑ x : A, ρ (a, b) (x, b') * (star (ψ a') * ψ x)) =
        star (ψ a') * ∑ x : A, ρ (a, b) (x, b') * ψ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hleft, hright] at h0
    exact sub_eq_zero.mp h0
  -- Step 3: Apply Hermiticity to get the symmetric left-side relation and compute `σ_{b,b'}`.
  have hrow_rel : ∀ (a a' : A) (b b' : B),
      ρ (a, b) (a', b') = ψ a * ∑ x : A, star (ψ x) * ρ (x, b) (a', b') := by
    intro a a' b b'
    have hh : ∀ p q : A × B, ρ p q = star (ρ q p) := fun p q => by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hρ.isHermitian.eq p) q).symm
    calc
      ρ (a, b) (a', b') = star (ρ (a', b') (a, b)) := hh (a, b) (a', b')
      _ = star (star (ψ a) * ∑ x : A, ρ (a', b') (x, b) * ψ x) := by rw [hcol_rel a' a b' b]
      _ = ψ a * ∑ x : A, star (ρ (a', b') (x, b) * ψ x) := by
            rw [star_mul', star_star, star_sum]
      _ = ψ a * ∑ x : A, star (ψ x) * ρ (x, b) (a', b') := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [star_mul', ← hh (x, b) (a', b'), mul_comm]
  let σ : Matrix B B ℂ := fun b b' =>
    ∑ x : A, ∑ y : A, star (ψ x) * ρ (x, b) (y, b') * ψ y
  have hfact : ∀ (a a' : A) (b b' : B), ρ (a, b) (a', b') = ketBra ψ a a' * σ b b' := by
    intro a a' b b'
    rw [hrow_rel a a' b b']
    have hinner : ∀ x : A, star (ψ x) * ρ (x, b) (a', b') =
        star (ψ a') * (star (ψ x) * ∑ y : A, ρ (x, b) (y, b') * ψ y) := by
      intro x
      rw [hcol_rel x a' b b']
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    simp only [ketBra, σ]
    rw [← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hρ_eq : ρ = ketBra ψ ⊗ₖ σ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    exact hfact a a' b b'
  have htr_ψ : (ketBra ψ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, ketBra]
    convert hψ using 1
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hσ_eq : partialTraceLeft ρ = σ := by
    rw [hρ_eq, partialTraceLeft_kronecker htr_ψ σ]
  rw [hσ_eq]
  exact hρ_eq

/-- Symmetric Lemma 3(i) (right marginal pure): if `Tr_A(ρ) = |φ⟩⟨φ|` with `⟨φ|φ⟩ = 1`, then
`ρ = Tr_B(ρ) ⊗ |φ⟩⟨φ|`. -/
theorem pure_marginal_factorizes_right {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    {φ : B → ℂ} (hφ : ∑ b : B, star (φ b) * φ b = 1)
    (hmarg : partialTraceLeft ρ = ketBra φ) :
    ρ = partialTraceRight ρ ⊗ₖ ketBra φ := by
  let ρswap : Matrix (B × A) (B × A) ℂ := ρ.submatrix Prod.swap Prod.swap
  have hswap_psd : ρswap.PosSemidef := hρ.submatrix Prod.swap
  have hswap_marg : partialTraceRight ρswap = ketBra φ := by
    ext b b'
    simpa [partialTraceRight, partialTraceLeft, ρswap, Matrix.submatrix_apply] using
      congrFun (congrFun hmarg b) b'
  have hfact := pure_marginal_factorizes_left hswap_psd hφ hswap_marg
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h := congrFun (congrFun hfact (b, a)) (b', a')
  have hleft : partialTraceLeft ρswap = partialTraceRight ρ := by
    ext x y
    rfl
  simpa [ρswap, hleft, Matrix.submatrix_apply, Matrix.kronecker_apply, mul_comm] using h

/-! ## Multipartite systems, subset partial trace, and `k`-UDA / `k`-UDP -/

/-- Computational basis type of a finite multipartite system with local bases `α i`. -/
abbrev MultiBasis {ι : Type*} (α : ι → Type*) := (i : ι) → α i

private theorem trace_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : B ≃ A) (M : Matrix A A ℂ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun a => M a a)

/-- Reordering equivalence splitting a multipartite basis along an arbitrary party subset `S`. -/
def splitBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*) (S : Finset ι) :
    MultiBasis α ≃ ((i : S) → α i) × ((i : (Sᶜ : Finset ι)) → α i) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun p i :=
    if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with h <;> rfl
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i
    · simp [i.2]
    · have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
      simp [hi]

/-- Reduced density operator `ρ_S = Tr_{Sᶜ}(ρ)` obtained by tracing out the complement of `S`. -/
def reducedState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : Finset ι) (ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ) :
    Matrix ((i : S) → α i) ((i : S) → α i) ℂ :=
  partialTraceRight (ρ.submatrix (splitBasis α S).symm (splitBasis α S).symm)

/-- Reduced states of density operators are density operators. -/
theorem isDensityState_reducedState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : Finset ι) {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ} (hρ : IsDensityState ρ) :
    IsDensityState (reducedState S ρ) := by
  have hsub : IsDensityState (ρ.submatrix (splitBasis α S).symm (splitBasis α S).symm) := by
    refine ⟨hρ.1.submatrix _, ?_⟩
    rw [trace_submatrix_equiv]
    exact hρ.2
  exact isDensityState_partialTraceRight hsub

/-- Partial-trace transitivity: if two global states share the same reduced state on `S`, they
also share the same reduced state on every subset `T ⊆ S`. -/
theorem reducedState_eq_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {T S : Finset ι} (hTS : T ⊆ S)
    {σ ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    (hS : reducedState S σ = reducedState S ρ) :
    reducedState T σ = reducedState T ρ := by
  -- Express `Tᶜ` as the disjoint union `(S \ T) ∪ Sᶜ`.
  let eCompl : ((i : (Tᶜ : Finset ι)) → α i) ≃
      ((i : (S \ T : Finset ι)) → α i) × ((i : (Sᶜ : Finset ι)) → α i) :=
    { toFun := fun z =>
        (fun i => z ⟨i.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.2).2⟩,
         fun j => z ⟨j.1, Finset.mem_compl.mpr fun hT => (Finset.mem_compl.mp j.2) (hTS hT)⟩)
      invFun := fun p i =>
        if h : i.1 ∈ S then
          p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨h, Finset.mem_compl.mp i.2⟩⟩
        else
          p.2 ⟨i.1, Finset.mem_compl.mpr h⟩
      left_inv := fun z => by
        funext i
        dsimp only
        split_ifs with h <;> rfl
      right_inv := fun p => by
        rcases p with ⟨p1, p2⟩
        ext i
        · simp [(Finset.mem_sdiff.mp i.2).1]
        · have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hi] }
  let combineTS : ((i : T) → α i) → ((i : (S \ T : Finset ι)) → α i) → ((i : S) → α i) :=
    fun x u i =>
      if h : i.1 ∈ T then x ⟨i.1, h⟩ else u ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  have hcombine : ∀ (x : (i : T) → α i) (u : (i : (S \ T : Finset ι)) → α i)
      (v : (i : (Sᶜ : Finset ι)) → α i),
      (splitBasis α T).symm (x, eCompl.symm (u, v)) =
        (splitBasis α S).symm (combineTS x u, v) := by
    intro x u v
    funext i
    dsimp only [splitBasis, eCompl, combineTS, Equiv.coe_fn_symm_mk]
    by_cases hT : i ∈ T
    · have hSmem : i ∈ S := hTS hT
      simp [hT, hSmem]
    · by_cases hSmem : i ∈ S
      · simp [hT, hSmem]
      · simp [hT, hSmem]
  have hred : ∀ (M : Matrix (MultiBasis α) (MultiBasis α) ℂ) (x y : (i : T) → α i),
      reducedState T M x y =
        ∑ u : (i : (S \ T : Finset ι)) → α i,
          reducedState S M (combineTS x u) (combineTS y u) := by
    intro M x y
    unfold reducedState partialTraceRight
    rw [← eCompl.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.submatrix_apply, hcombine]
  ext x y
  rw [hred σ x y, hred ρ x y]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hS]

/-- Definition 2 of arXiv:2308.11089v1: a state `ρ` is `k`-UDA (uniquely determined among all
states) if it is a density state and no other density state shares all of its `k`-party
marginals. -/
def IsKUDA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ) : Prop :=
  IsDensityState ρ ∧
    ∀ σ : Matrix (MultiBasis α) (MultiBasis α) ℂ,
      IsDensityState σ →
      (∀ S : Finset ι, S.card = k → reducedState S σ = reducedState S ρ) →
      σ = ρ

/-- Definition 1(i) of arXiv:2308.11089v1: a pure state `ρ` is `k`-UDP (uniquely determined among
pure states) if no other pure state shares all of its `k`-party marginals. -/
def IsKUDP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ) : Prop :=
  IsPureState ρ ∧
    ∀ σ : Matrix (MultiBasis α) (MultiBasis α) ℂ,
      IsPureState σ →
      (∀ S : Finset ι, S.card = k → reducedState S σ = reducedState S ρ) →
      σ = ρ

/-- Every pure `k`-UDA state is `k`-UDP (Sec. II of arXiv:2308.11089v1). -/
theorem isKUDP_of_isKUDA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {k : ℕ} {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    (hpure : IsPureState ρ) (huda : IsKUDA k ρ) : IsKUDP k ρ :=
  ⟨hpure, fun σ hσ hmarg => huda.2 σ (isDensityState_of_isPureState hσ) hmarg⟩

/-- Effective range of `k`: if the global Hilbert space admits two distinct density states, then
any `k`-UDA state must satisfy `k ≤ |ι|` (otherwise the `k`-marginal condition is vacuous). -/
theorem le_card_of_isKUDA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {k : ℕ} {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    (huda : IsKUDA k ρ)
    (hother : ∃ σ : Matrix (MultiBasis α) (MultiBasis α) ℂ, IsDensityState σ ∧ σ ≠ ρ) :
    k ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  rcases hother with ⟨σ, hσ, hne⟩
  have hvac : ∀ S : Finset ι, S.card = k → reducedState S σ = reducedState S ρ := by
    intro S hS
    have hle : S.card ≤ Fintype.card ι := S.card_le_univ
    omega
  exact hne (huda.2 σ hσ hvac)

/-- Lemma 2 of arXiv:2308.11089v1 (exact range `k + 1 ≤ |ι|`): if `ρ` is `k`-UDA and
`k + 1 ≤ |ι|`, then `ρ` is `(k + 1)`-UDA. -/
theorem isKUDA_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ} (huda : IsKUDA k ρ) :
    IsKUDA (k + 1) ρ := by
  refine ⟨huda.1, fun σ hσ hmarg => huda.2 σ hσ fun T hT => ?_⟩
  have hcompl_pos : 0 < (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcompl_pos
  have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
  let S : Finset ι := insert j T
  have hS_card : S.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hjT, hT]
  exact reducedState_eq_of_subset (Finset.subset_insert j T) (hmarg S hS_card)

/-- Iterated Lemma 2: if `ρ` is `k₁`-UDA and `k₁ ≤ k₂ ≤ |ι|`, then `ρ` is `k₂`-UDA. -/
theorem isKUDA_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hbound : k₂ ≤ Fintype.card ι)
    {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ} (huda : IsKUDA k₁ ρ) :
    IsKUDA k₂ ρ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using huda
  | succ d ih =>
    have h1 : k₁ + d ≤ Fintype.card ι := by omega
    have h2 : k₁ + d + 1 ≤ Fintype.card ι := by omega
    exact isKUDA_succ h2 (ih (by omega) h1)

/-- Local product unitary operator `⨂_{i ∈ ι} U_i` on a multipartite system. -/
def localUnitary {ι : Type*} [Fintype ι] {α : ι → Type*}
    (U : ∀ i : ι, Matrix (α i) (α i) ℂ) :
    Matrix (MultiBasis α) (MultiBasis α) ℂ :=
  fun x y => ∏ i : ι, U i (x i) (y i)

private theorem localUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (U V : ∀ i : ι, Matrix (α i) (α i) ℂ) :
    localUnitary U * localUnitary V = localUnitary (fun i => U i * V i) := by
  ext x y
  simp only [Matrix.mul_apply, localUnitary]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => U i (x i) j * V i j (y i))).symm

private theorem localUnitary_conjTranspose {ι : Type*} [Fintype ι]
    {α : ι → Type*} (U : ∀ i : ι, Matrix (α i) (α i) ℂ) :
    (localUnitary U)ᴴ = localUnitary (fun i => (U i)ᴴ) := by
  ext x y
  simp [localUnitary, Matrix.conjTranspose_apply, star_prod]

private theorem localUnitary_one {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, DecidableEq (α i)] :
    localUnitary (fun i : ι => (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext x y
  simp only [localUnitary, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Lemma 1 of arXiv:2308.11089v1: local-unitary equivalence preserves `k`-UDA for arbitrary
(pure or mixed) states. -/
theorem isKUDA_lu_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {k : ℕ} {ρ : Matrix (MultiBasis α) (MultiBasis α) ℂ} (huda : IsKUDA k ρ)
    (U : ∀ i : ι, Matrix (α i) (α i) ℂ)
    (hU1 : ∀ i : ι, U i * (U i)ᴴ = 1) (hU2 : ∀ i : ι, (U i)ᴴ * U i = 1) :
    IsKUDA k (localUnitary U * ρ * (localUnitary U)ᴴ) := by
  have hLU1 : localUnitary U * (localUnitary U)ᴴ = 1 := by
    rw [localUnitary_conjTranspose, localUnitary_mul]
    simp_rw [hU1]
    exact localUnitary_one
  have hLU2 : (localUnitary U)ᴴ * localUnitary U = 1 := by
    rw [localUnitary_conjTranspose, localUnitary_mul]
    simp_rw [hU2]
    exact localUnitary_one
  have hconj_dens : ∀ (V : Matrix (MultiBasis α) (MultiBasis α) ℂ)
      (hV : Vᴴ * V = 1) {M : Matrix (MultiBasis α) (MultiBasis α) ℂ},
      IsDensityState M → IsDensityState (V * M * Vᴴ) := by
    intro V hV M hM
    refine ⟨hM.1.mul_mul_conjTranspose_same V, ?_⟩
    calc
      (V * M * Vᴴ).trace = (Vᴴ * (V * M)).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * V) * M).trace := by rw [Matrix.mul_assoc]
      _ = M.trace := by rw [hV, Matrix.one_mul]
      _ = 1 := hM.2
  have hred_conj : ∀ (S : Finset ι) (V : ∀ i : ι, Matrix (α i) (α i) ℂ)
      (hV2 : ∀ i : ι, (V i)ᴴ * V i = 1) (M : Matrix (MultiBasis α) (MultiBasis α) ℂ),
      reducedState S (localUnitary V * M * (localUnitary V)ᴴ) =
        localUnitary (fun i : S => V i.1) * reducedState S M *
          (localUnitary (fun i : S => V i.1))ᴴ := by
    intro S V hV2 M
    let VS : Matrix ((i : S) → α i) ((i : S) → α i) ℂ := localUnitary (fun i : S => V i.1)
    let VSc : Matrix ((i : (Sᶜ : Finset ι)) → α i) ((i : (Sᶜ : Finset ι)) → α i) ℂ :=
      localUnitary (fun i : (Sᶜ : Finset ι) => V i.1)
    have hVSc_unit : VScᴴ * VSc = 1 := by
      dsimp only [VSc]
      rw [localUnitary_conjTranspose, localUnitary_mul]
      simp_rw [hV2]
      exact localUnitary_one
    have hsplitV : (localUnitary V).submatrix (splitBasis α S).symm (splitBasis α S).symm =
        VS ⊗ₖ VSc := by
      ext ⟨x1, x2⟩ ⟨y1, y2⟩
      simp only [Matrix.submatrix_apply, localUnitary, Matrix.kronecker_apply, VS, VSc]
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [splitBasis, i.2]
      · rw [← Finset.prod_attach (Sᶜ : Finset ι)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
        simp [splitBasis, hj]
    have hsub_mul : (localUnitary V * M * (localUnitary V)ᴴ).submatrix
        (splitBasis α S).symm (splitBasis α S).symm =
        (VS ⊗ₖ VSc) * (M.submatrix (splitBasis α S).symm (splitBasis α S).symm) *
          (VSᴴ ⊗ₖ VScᴴ) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ (splitBasis α S).symm,
        ← Matrix.submatrix_mul_equiv _ _ _ (splitBasis α S).symm,
        ← Matrix.conjTranspose_submatrix, hsplitV, Matrix.conjTranspose_kronecker]
    unfold reducedState
    rw [hsub_mul]
    let M' := M.submatrix (splitBasis α S).symm (splitBasis α S).symm
    ext x y
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
    have hpull : (∑ b : (i : (Sᶜ : Finset ι)) → α i,
        ∑ p : (i : S) → α i, ∑ q : (i : (Sᶜ : Finset ι)) → α i,
          (∑ u : (i : S) → α i, ∑ v : (i : (Sᶜ : Finset ι)) → α i,
            VS x u * VSc b v * M' (u, v) (p, q)) * (VSᴴ p y * VScᴴ q b)) =
        ∑ p : (i : S) → α i, ∑ u : (i : S) → α i,
          VS x u * (∑ v : (i : (Sᶜ : Finset ι)) → α i, ∑ q : (i : (Sᶜ : Finset ι)) → α i,
            (∑ b : (i : (Sᶜ : Finset ι)) → α i, VScᴴ q b * VSc b v) * M' (u, v) (p, q)) *
            VSᴴ p y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext q
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext v
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpull]
    have hVSc_entry : ∀ q v : (i : (Sᶜ : Finset ι)) → α i,
        (∑ b : (i : (Sᶜ : Finset ι)) → α i, VScᴴ q b * VSc b v) =
          if q = v then 1 else 0 := fun q v => by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hVSc_unit q) v
    simp_rw [hVSc_entry]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single v]
    · simp [M']
    · intro q _ hqv; simp [hqv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  refine ⟨hconj_dens (localUnitary U) hLU2 huda.1, fun σ hσ hmarg => ?_⟩
  let σtilde := (localUnitary U)ᴴ * σ * localUnitary U
  have hσtilde_dens : IsDensityState σtilde := by
    have h := hconj_dens (localUnitary U)ᴴ (by simpa using hLU1) hσ
    simpa [σtilde] using h
  have hσtilde_marg : ∀ S : Finset ι, S.card = k → reducedState S σtilde = reducedState S ρ := by
    intro S hS
    have h1 : σtilde = localUnitary (fun i => (U i)ᴴ) * σ * (localUnitary (fun i => (U i)ᴴ))ᴴ := by
      simp [σtilde, localUnitary_conjTranspose]
    rw [h1, hred_conj S (fun i => (U i)ᴴ) (fun i => by simpa using hU1 i) σ, hmarg S hS,
      hred_conj S U hU2 ρ]
    have hUS : localUnitary (fun i : S => (U i.1)ᴴ) * localUnitary (fun i : S => U i.1) = 1 := by
      rw [localUnitary_mul]; simp_rw [hU2]; exact localUnitary_one
    have hUS' : (localUnitary (fun i : S => U i.1))ᴴ * (localUnitary (fun i : S => (U i.1)ᴴ))ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, localUnitary_mul]
      simp_rw [hU2]
      rw [localUnitary_one, Matrix.conjTranspose_one]
    calc
      localUnitary (fun i : S => (U i.1)ᴴ) *
          (localUnitary (fun i : S => U i.1) * reducedState S ρ *
            (localUnitary (fun i : S => U i.1))ᴴ) *
          (localUnitary (fun i : S => (U i.1)ᴴ))ᴴ
          = (localUnitary (fun i : S => (U i.1)ᴴ) * localUnitary (fun i : S => U i.1)) *
              reducedState S ρ *
              ((localUnitary (fun i : S => U i.1))ᴴ *
                (localUnitary (fun i : S => (U i.1)ᴴ))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = reducedState S ρ := by rw [hUS, hUS', Matrix.one_mul, Matrix.mul_one]
  have heq : σtilde = ρ := huda.2 σtilde hσtilde_dens hσtilde_marg
  calc
    σ = 1 * σ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (localUnitary U * (localUnitary U)ᴴ) * σ * (localUnitary U * (localUnitary U)ᴴ) := by
        rw [hLU1]
    _ = localUnitary U * σtilde * (localUnitary U)ᴴ := by simp only [σtilde, Matrix.mul_assoc]
    _ = localUnitary U * ρ * (localUnitary U)ᴴ := by rw [heq]

/-! ## Disjoint-union tensor product and Theorem 1(i) / Corollary 1(i) -/

section DisjointUnion

universe u

/-- Combined local basis family on a disjoint union `ι₁ ⊕ ι₂`. -/
def sumLocalBasis {ι₁ ι₂ : Type*} (α : ι₁ → Type u) (β : ι₂ → Type u) : ι₁ ⊕ ι₂ → Type u
  | .inl a => α a
  | .inr b => β b

instance instFintypeSumLocalBasis {ι₁ ι₂ : Type*} {α : ι₁ → Type u} {β : ι₂ → Type u}
    [∀ i, Fintype (α i)] [∀ j, Fintype (β j)] : ∀ k, Fintype (sumLocalBasis α β k)
  | .inl a => inferInstanceAs (Fintype (α a))
  | .inr b => inferInstanceAs (Fintype (β b))

instance instDecidableEqSumLocalBasis {ι₁ ι₂ : Type*} {α : ι₁ → Type u} {β : ι₂ → Type u}
    [∀ i, DecidableEq (α i)] [∀ j, DecidableEq (β j)] : ∀ k, DecidableEq (sumLocalBasis α β k)
  | .inl a => inferInstanceAs (DecidableEq (α a))
  | .inr b => inferInstanceAs (DecidableEq (β b))

/-- Canonical basis bijection splitting the disjoint-union system `ι₁ ⊕ ι₂` into the pair of
subsystem bases `MultiBasis α × MultiBasis β`. -/
def disjointEquiv {ι₁ ι₂ : Type*} (α : ι₁ → Type u) (β : ι₂ → Type u) :
    MultiBasis (sumLocalBasis α β) ≃ MultiBasis α × MultiBasis β where
  toFun x := (fun i => x (.inl i), fun j => x (.inr j))
  invFun p
    | .inl i => p.1 i
    | .inr j => p.2 j
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by rcases p with ⟨p1, p2⟩; rfl

/-- Disjoint-union tensor product `ρ_A ⊗ ρ_B` on `ι₁ ⊕ ι₂` (Definition 3(i) of arXiv:2308.11089v1). -/
def disjointTensor {ι₁ ι₂ : Type*} {α : ι₁ → Type u} {β : ι₂ → Type u}
    (ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ)
    (ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ) :
    Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ :=
  (ρA ⊗ₖ ρB).submatrix (disjointEquiv α β) (disjointEquiv α β)

/-- Left subsystem reduction of a disjoint-union global state `σ` on `ι₁ ⊕ ι₂`. -/
def leftReduction {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} {β : ι₂ → Type u} [∀ j, Fintype (β j)]
    (σ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ) :
    Matrix (MultiBasis α) (MultiBasis α) ℂ :=
  partialTraceRight (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm)

/-- Right subsystem reduction of a disjoint-union global state `σ` on `ι₁ ⊕ ι₂`. -/
def rightReduction {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {α : ι₁ → Type u} {β : ι₂ → Type u} [∀ i, Fintype (α i)]
    (σ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ) :
    Matrix (MultiBasis β) (MultiBasis β) ℂ :=
  partialTraceLeft (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm)

private theorem isDensityState_disjointTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsDensityState ρA) (hB : IsDensityState ρB) :
    IsDensityState (disjointTensor ρA ρB) := by
  have hk := isDensityState_kronecker hA hB
  refine ⟨hk.1.submatrix _, ?_⟩
  rw [disjointTensor, trace_submatrix_equiv]
  exact hk.2

private theorem isDensityState_leftReduction {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {σ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ}
    (hσ : IsDensityState σ) :
    IsDensityState (leftReduction σ) := by
  have hsub : IsDensityState (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm) := by
    refine ⟨hσ.1.submatrix _, ?_⟩
    rw [trace_submatrix_equiv]
    exact hσ.2
  exact isDensityState_partialTraceRight hsub

private theorem isDensityState_rightReduction {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {σ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ}
    (hσ : IsDensityState σ) :
    IsDensityState (rightReduction σ) := by
  have hsub : IsDensityState (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm) := by
    refine ⟨hσ.1.submatrix _, ?_⟩
    rw [trace_submatrix_equiv]
    exact hσ.2
  exact isDensityState_partialTraceLeft hsub

/-- Partial-trace compatibility for a left-subsystem marginal `S ⊆ ι₁` embedded as
`S.map inl ⊆ ι₁ ⊕ ι₂` (Eq. (9) of arXiv:2308.11089v1). -/
theorem reducedState_leftReduction_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (S : Finset ι₁)
    {σ ρ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ}
    (hmarg : reducedState (S.map Function.Embedding.inl) σ =
      reducedState (S.map Function.Embedding.inl) ρ) :
    reducedState S (leftReduction σ) = reducedState S (leftReduction ρ) := by
  let S' : Finset (ι₁ ⊕ ι₂) := S.map Function.Embedding.inl
  let eS : ((i : S) → α i) ≃ ((i : S') → sumLocalBasis α β i) :=
    { toFun := fun x i =>
        match h : i.1 with
        | .inl a => x ⟨a, by
            rcases Finset.mem_map.mp (h ▸ i.2) with ⟨a', ha', hEq⟩
            exact Sum.inl.inj hEq ▸ ha'⟩
        | .inr _ => False.elim <| by
            rcases Finset.mem_map.mp (h ▸ i.2) with ⟨_, _, hEq⟩
            simp at hEq
      invFun := fun x i => x ⟨.inl i.1, Finset.mem_map_of_mem _ i.2⟩
      left_inv := fun x => by funext i; rfl
      right_inv := fun x => by
        funext i
        rcases i with ⟨v, hv⟩
        rcases Finset.mem_map.mp hv with ⟨a, ha, rfl⟩
        rfl }
  let eC : ((i : (Sᶜ : Finset ι₁)) → α i) × MultiBasis β ≃
      ((i : (S'ᶜ : Finset (ι₁ ⊕ ι₂))) → sumLocalBasis α β i) :=
    { toFun := fun p i =>
        match h : i.1 with
        | .inl a => p.1 ⟨a, Finset.mem_compl.mpr fun ha =>
            (Finset.mem_compl.mp i.2) (by rw [h]; exact Finset.mem_map_of_mem _ ha)⟩
        | .inr b => p.2 b
      invFun := fun z =>
        (fun i => z ⟨.inl i.1, Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_map.mp hm with ⟨a, ha, hEq⟩
            exact (Finset.mem_compl.mp i.2) (Sum.inl.inj hEq ▸ ha)⟩,
         fun j => z ⟨.inr j, Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_map.mp hm with ⟨_, _, hEq⟩
            simp at hEq⟩)
      left_inv := fun p => by rcases p with ⟨p1, p2⟩; rfl
      right_inv := fun z => by
        funext i
        rcases i with ⟨v, hv⟩
        cases v <;> rfl }
  have hmatch : ∀ (x : (i : S) → α i) (u : (i : (Sᶜ : Finset ι₁)) → α i) (v : MultiBasis β),
      (disjointEquiv α β).symm ((splitBasis α S).symm (x, u), v) =
        (splitBasis (sumLocalBasis α β) S').symm (eS x, eC (u, v)) := by
    intro x u v
    funext i
    cases i with
    | inl a =>
      dsimp only [disjointEquiv, splitBasis, eS, eC, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      by_cases ha : a ∈ S
      · have ha' : Sum.inl a ∈ S' := Finset.mem_map_of_mem _ ha
        simp [ha, ha']; rfl
      · have ha' : Sum.inl a ∉ S' := fun hm => by
          rcases Finset.mem_map.mp hm with ⟨a', ha', hEq⟩
          exact ha (Sum.inl.inj hEq ▸ ha')
        simp [ha, ha']; rfl
    | inr b =>
      have hb' : Sum.inr b ∉ S' := fun hm => by
        rcases Finset.mem_map.mp hm with ⟨_, _, hEq⟩
        simp at hEq
      simp [disjointEquiv, splitBasis, eC, hb']; rfl
  have hred : ∀ (M : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ)
      (x y : (i : S) → α i),
      reducedState S (leftReduction M) x y = reducedState S' M (eS x) (eS y) := by
    intro M x y
    unfold reducedState leftReduction partialTraceRight
    simp only [Matrix.submatrix, Matrix.of_apply]
    rw [← Fintype.sum_prod_type', ← eC.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨u, v⟩
    simp only [hmatch]
  ext x y
  rw [hred σ x y, hred ρ x y, hmarg]

/-- Partial-trace compatibility for a right-subsystem marginal `T ⊆ ι₂` embedded as
`T.map inr ⊆ ι₁ ⊕ ι₂`. -/
theorem reducedState_rightReduction_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (T : Finset ι₂)
    {σ ρ : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ}
    (hmarg : reducedState (T.map Function.Embedding.inr) σ =
      reducedState (T.map Function.Embedding.inr) ρ) :
    reducedState T (rightReduction σ) = reducedState T (rightReduction ρ) := by
  let T' : Finset (ι₁ ⊕ ι₂) := T.map Function.Embedding.inr
  let eT : ((j : T) → β j) ≃ ((j : T') → sumLocalBasis α β j) :=
    { toFun := fun x j =>
        match h : j.1 with
        | .inl _ => False.elim <| by
            rcases Finset.mem_map.mp (h ▸ j.2) with ⟨_, _, hEq⟩
            simp at hEq
        | .inr b => x ⟨b, by
            rcases Finset.mem_map.mp (h ▸ j.2) with ⟨b', hb', hEq⟩
            exact Sum.inr.inj hEq ▸ hb'⟩
      invFun := fun x j => x ⟨.inr j.1, Finset.mem_map_of_mem _ j.2⟩
      left_inv := fun x => by funext j; rfl
      right_inv := fun x => by
        funext j
        rcases j with ⟨v, hv⟩
        rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
        rfl }
  let eC : ((j : (Tᶜ : Finset ι₂)) → β j) × MultiBasis α ≃
      ((j : (T'ᶜ : Finset (ι₁ ⊕ ι₂))) → sumLocalBasis α β j) :=
    { toFun := fun p j =>
        match h : j.1 with
        | .inl a => p.2 a
        | .inr b => p.1 ⟨b, Finset.mem_compl.mpr fun hb =>
            (Finset.mem_compl.mp j.2) (by rw [h]; exact Finset.mem_map_of_mem _ hb)⟩
      invFun := fun z =>
        (fun j => z ⟨.inr j.1, Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_map.mp hm with ⟨b, hb, hEq⟩
            exact (Finset.mem_compl.mp j.2) (Sum.inr.inj hEq ▸ hb)⟩,
         fun i => z ⟨.inl i, Finset.mem_compl.mpr fun hm => by
            rcases Finset.mem_map.mp hm with ⟨_, _, hEq⟩
            simp at hEq⟩)
      left_inv := fun p => by rcases p with ⟨p1, p2⟩; rfl
      right_inv := fun z => by
        funext j
        rcases j with ⟨v, hv⟩
        cases v <;> rfl }
  have hmatch : ∀ (x : (j : T) → β j) (u : (j : (Tᶜ : Finset ι₂)) → β j) (v : MultiBasis α),
      (disjointEquiv α β).symm (v, (splitBasis β T).symm (x, u)) =
        (splitBasis (sumLocalBasis α β) T').symm (eT x, eC (u, v)) := by
    intro x u v
    funext i
    cases i with
    | inl a =>
      have ha' : Sum.inl a ∉ T' := fun hm => by
        rcases Finset.mem_map.mp hm with ⟨_, _, hEq⟩
        simp at hEq
      simp [disjointEquiv, splitBasis, eC, ha']; rfl
    | inr b =>
      dsimp only [disjointEquiv, splitBasis, eT, eC, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      by_cases hb : b ∈ T
      · have hb' : Sum.inr b ∈ T' := Finset.mem_map_of_mem _ hb
        simp [hb, hb']; rfl
      · have hb' : Sum.inr b ∉ T' := fun hm => by
          rcases Finset.mem_map.mp hm with ⟨b', hb', hEq⟩
          exact hb (Sum.inr.inj hEq ▸ hb')
        simp [hb, hb']; rfl
  have hred : ∀ (M : Matrix (MultiBasis (sumLocalBasis α β)) (MultiBasis (sumLocalBasis α β)) ℂ)
      (x y : (j : T) → β j),
      reducedState T (rightReduction M) x y = reducedState T' M (eT x) (eT y) := by
    intro M x y
    unfold reducedState rightReduction partialTraceRight partialTraceLeft
    simp only [Matrix.submatrix, Matrix.of_apply]
    rw [← Fintype.sum_prod_type', ← eC.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨u, v⟩
    simp only [hmatch]
  ext x y
  rw [hred σ x y, hred ρ x y, hmarg]

private theorem leftReduction_disjointTensor {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} {β : ι₂ → Type u} [∀ j, Fintype (β j)]
    (ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ)
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ} (hB : ρB.trace = 1) :
    leftReduction (disjointTensor ρA ρB) = ρA := by
  unfold leftReduction disjointTensor
  have hsub : ((ρA ⊗ₖ ρB).submatrix (disjointEquiv α β) (disjointEquiv α β)).submatrix
      (disjointEquiv α β).symm (disjointEquiv α β).symm = ρA ⊗ₖ ρB := by
    ext p q
    simp [Matrix.submatrix_apply]
  rw [hsub]
  exact partialTraceRight_kronecker ρA hB

private theorem rightReduction_disjointTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {α : ι₁ → Type u} {β : ι₂ → Type u} [∀ i, Fintype (α i)]
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ} (hA : ρA.trace = 1)
    (ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ) :
    rightReduction (disjointTensor ρA ρB) = ρB := by
  unfold rightReduction disjointTensor
  have hsub : ((ρA ⊗ₖ ρB).submatrix (disjointEquiv α β) (disjointEquiv α β)).submatrix
      (disjointEquiv α β).symm (disjointEquiv α β).symm = ρA ⊗ₖ ρB := by
    ext p q
    simp [Matrix.submatrix_apply]
  rw [hsub]
  exact partialTraceLeft_kronecker hA ρB

/-- Theorem 1(i) of arXiv:2308.11089v1 (left factor pure): if `ρ_A` and `ρ_B` are `k`-UDA on
disjoint party sets `ι₁` and `ι₂`, and `ρ_A` is pure, then `ρ_A ⊗ ρ_B` is `k`-UDA on `ι₁ ⊕ ι₂`. -/
theorem additivity_tensor_left_pure {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k : ℕ}
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k ρA) (hB : IsKUDA k ρB) (hpure : IsPureState ρA) :
    IsKUDA k (disjointTensor ρA ρB) := by
  refine ⟨isDensityState_disjointTensor hA.1 hB.1, fun σ hσ hmarg => ?_⟩
  have hσA : leftReduction σ = ρA := by
    refine hA.2 (leftReduction σ) (isDensityState_leftReduction hσ) fun S hS => ?_
    have hS' : (S.map (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂)).card = k := by simp [hS]
    have h := reducedState_leftReduction_eq S (hmarg (S.map Function.Embedding.inl) hS')
    rwa [leftReduction_disjointTensor ρA hB.1.2] at h
  have hσB : rightReduction σ = ρB := by
    refine hB.2 (rightReduction σ) (isDensityState_rightReduction hσ) fun T hT => ?_
    have hT' : (T.map (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)).card = k := by simp [hT]
    have h := reducedState_rightReduction_eq T (hmarg (T.map Function.Embedding.inr) hT')
    rwa [rightReduction_disjointTensor hA.1.2 ρB] at h
  rcases hpure with ⟨ψ, hψ, rfl⟩
  have hsub_psd : (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm).PosSemidef :=
    hσ.1.submatrix _
  have hfact := pure_marginal_factorizes_left hsub_psd hψ hσA
  change σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm =
    ketBra ψ ⊗ₖ rightReduction σ at hfact
  rw [hσB] at hfact
  ext x y
  have h := congrFun (congrFun hfact (disjointEquiv α β x)) (disjointEquiv α β y)
  simpa [disjointTensor, Matrix.submatrix_apply] using h

/-- Theorem 1(i) of arXiv:2308.11089v1 (right factor pure): if `ρ_A` and `ρ_B` are `k`-UDA on
disjoint party sets `ι₁` and `ι₂`, and `ρ_B` is pure, then `ρ_A ⊗ ρ_B` is `k`-UDA on `ι₁ ⊕ ι₂`. -/
theorem additivity_tensor_right_pure {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k : ℕ}
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k ρA) (hB : IsKUDA k ρB) (hpure : IsPureState ρB) :
    IsKUDA k (disjointTensor ρA ρB) := by
  refine ⟨isDensityState_disjointTensor hA.1 hB.1, fun σ hσ hmarg => ?_⟩
  have hσA : leftReduction σ = ρA := by
    refine hA.2 (leftReduction σ) (isDensityState_leftReduction hσ) fun S hS => ?_
    have hS' : (S.map (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂)).card = k := by simp [hS]
    have h := reducedState_leftReduction_eq S (hmarg (S.map Function.Embedding.inl) hS')
    rwa [leftReduction_disjointTensor ρA hB.1.2] at h
  have hσB : rightReduction σ = ρB := by
    refine hB.2 (rightReduction σ) (isDensityState_rightReduction hσ) fun T hT => ?_
    have hT' : (T.map (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)).card = k := by simp [hT]
    have h := reducedState_rightReduction_eq T (hmarg (T.map Function.Embedding.inr) hT')
    rwa [rightReduction_disjointTensor hA.1.2 ρB] at h
  rcases hpure with ⟨φ, hφ, rfl⟩
  have hsub_psd : (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm).PosSemidef :=
    hσ.1.submatrix _
  have hfact := pure_marginal_factorizes_right hsub_psd hφ hσB
  change σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm =
    leftReduction σ ⊗ₖ ketBra φ at hfact
  rw [hσA] at hfact
  ext x y
  have h := congrFun (congrFun hfact (disjointEquiv α β x)) (disjointEquiv α β y)
  simpa [disjointTensor, Matrix.submatrix_apply] using h

/-- Unified Theorem 1(i) of arXiv:2308.11089v1: if `ρ_A` and `ρ_B` are `k`-UDA on disjoint
systems and at least one factor is pure, then `ρ_A ⊗ ρ_B` is `k`-UDA. -/
theorem additivity_tensor {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k : ℕ}
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k ρA) (hB : IsKUDA k ρB) (hpure : IsPureState ρA ∨ IsPureState ρB) :
    IsKUDA k (disjointTensor ρA ρB) :=
  hpure.elim (additivity_tensor_left_pure hA hB) (additivity_tensor_right_pure hA hB)

/-- Corollary 1(i) of arXiv:2308.11089v1: if `ρ_A` is `k₁`-UDA with `k₁ ≤ |ι₁|`, `ρ_B` is
`k₂`-UDA with `k₂ ≤ |ι₂|`, and at least one factor is pure, then `ρ_A ⊗ ρ_B` is
`(max k₁ k₂)`-UDA on `ι₁ ⊕ ι₂` (including when `max k₁ k₂` exceeds one factor's party count). -/
theorem additivity_tensor_max {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₁ → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {β : ι₂ → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ Fintype.card ι₁) (hk₂ : k₂ ≤ Fintype.card ι₂)
    {ρA : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {ρB : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (hA : IsKUDA k₁ ρA) (hB : IsKUDA k₂ ρB) (hpure : IsPureState ρA ∨ IsPureState ρB) :
    IsKUDA (max k₁ k₂) (disjointTensor ρA ρB) := by
  have hk_le : max k₁ k₂ ≤ Fintype.card (ι₁ ⊕ ι₂) := by
    rw [Fintype.card_sum]
    omega
  refine ⟨isDensityState_disjointTensor hA.1 hB.1, fun σ hσ hmarg => ?_⟩
  have hpad : ∀ (U : Finset (ι₁ ⊕ ι₂)), U.card ≤ max k₁ k₂ →
      reducedState U σ = reducedState U (disjointTensor ρA ρB) := by
    intro U hU
    have hrem : max k₁ k₂ - U.card ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint U W :=
      Finset.disjoint_left.mpr fun x hxU hxW => (Finset.mem_sdiff.mp (hWsub hxW)).2 hxU
    have hcard : (U ∪ W).card = max k₁ k₂ := by
      rw [Finset.card_union_of_disjoint hdisj, hWcard]
      omega
    exact reducedState_eq_of_subset Finset.subset_union_left (hmarg (U ∪ W) hcard)
  have hσA : leftReduction σ = ρA := by
    refine hA.2 (leftReduction σ) (isDensityState_leftReduction hσ) fun S hS => ?_
    have hS' : (S.map (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂)).card ≤ max k₁ k₂ := by
      simp [hS]
    have h := reducedState_leftReduction_eq S (hpad (S.map Function.Embedding.inl) hS')
    rwa [leftReduction_disjointTensor ρA hB.1.2] at h
  have hσB : rightReduction σ = ρB := by
    refine hB.2 (rightReduction σ) (isDensityState_rightReduction hσ) fun T hT => ?_
    have hT' : (T.map (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)).card ≤ max k₁ k₂ := by
      simp [hT]
    have h := reducedState_rightReduction_eq T (hpad (T.map Function.Embedding.inr) hT')
    rwa [rightReduction_disjointTensor hA.1.2 ρB] at h
  have hsub_psd : (σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm).PosSemidef :=
    hσ.1.submatrix _
  rcases hpure with ⟨ψ, hψ, rfl⟩ | ⟨φ, hφ, rfl⟩
  · have hfact := pure_marginal_factorizes_left hsub_psd hψ hσA
    change σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm =
      ketBra ψ ⊗ₖ rightReduction σ at hfact
    rw [hσB] at hfact
    ext x y
    have h := congrFun (congrFun hfact (disjointEquiv α β x)) (disjointEquiv α β y)
    simpa [disjointTensor, Matrix.submatrix_apply] using h
  · have hfact := pure_marginal_factorizes_right hsub_psd hφ hσB
    change σ.submatrix (disjointEquiv α β).symm (disjointEquiv α β).symm =
      leftReduction σ ⊗ₖ ketBra φ at hfact
    rw [hσA] at hfact
    ext x y
    have h := congrFun (congrFun hfact (disjointEquiv α β x)) (disjointEquiv α β y)
    simpa [disjointTensor, Matrix.submatrix_apply] using h

end DisjointUnion

end QatlibQuantumMeasurement.Papers.PureUDA23
