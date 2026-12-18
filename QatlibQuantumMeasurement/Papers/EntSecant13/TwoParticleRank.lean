module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import QatlibQuantumMeasurement.Papers.EntSecant13.FermionicTransport

@[expose] public section

/-!
# Absence of exceptional states in all two-particle configurations (Theorem 7.1, `EntSecant13`)

Theorem 7.1 of Sawicki–Tsanov (arXiv:1302.4459v1, PDF p. 11) shows that for the spherical
two-particle configurations (`L = 2`), rank and border rank coincide — there are no exceptional
states:

1. **Distinguishable particles (`H₁ ⊗ H₂`)**: tensors correspond to `n₁ × n₂` complex matrices,
   Segre rank coincides with matrix rank, and `{M | M.rank ≤ r}` is closed.
2. **Two bosons (`S² ℂⁿ`)**: symmetric tensors correspond to symmetric `n × n` complex matrices,
   Veronese rank coincides with matrix rank, and `{M | M.IsSymm ∧ M.rank ≤ r}` is closed.
3. **Two fermions (`Λ² ℂⁿ`)**: alternating tensors correspond to skew-symmetric `n × n` complex
   matrices, Plücker rank is half the matrix rank (`RankAtMost r ↔ Mᵀ = -M ∧ M.rank ≤ 2 * r`),
   and `{M | Mᵀ = -M ∧ M.rank ≤ 2 * r}` is closed.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Matrix Topology

/-!
### Matrix rank characterization and topological closedness
-/

/-- Subadditivity of matrix rank over `ℂ`. -/
private theorem matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  calc
    (A + B).rank ≤
        Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
      Submodule.finrank_mono hle
    _ ≤ A.rank + B.rank := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
      change Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ≤
        Module.finrank ℂ (LinearMap.range A.mulVecLin) +
          Module.finrank ℂ (LinearMap.range B.mulVecLin)
      omega

/-- Scaling a matrix does not increase its rank. -/
private theorem matrix_rank_smul_le {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Rank of a finite sum of matrices is at most the sum of their ranks. -/
private theorem matrix_rank_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (matrix_rank_add_le (f a) (∑ i ∈ s, f i)) (Nat.add_le_add_left ih _)

/-- From any finite family spanning a subspace of dimension at least `k`, one can select `k`
linearly independent members. -/
private theorem exists_linearIndependent_subfamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι] (v : ι → V) (k : ℕ)
    (hk : k ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range v))) :
    ∃ f : Fin k → ι, LinearIndependent ℂ (v ∘ f) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℂ (Set.range v)
  have hfin : s.Finite := Set.Finite.subset (Set.finite_range v) hs_sub
  let sFin : Finset V := hfin.toFinset
  have hcard : k ≤ sFin.card := by
    have hsp : Submodule.span ℂ (s : Set V) = Submodule.span ℂ (Set.range v) := by
      rw [hs_span]
    have hfr : Module.finrank ℂ (Submodule.span ℂ (s : Set V)) = sFin.card := by
      have hind' : LinearIndependent ℂ (fun x : sFin => (x : V)) := by
        refine hs_ind.comp (fun x : sFin => ⟨x.1, hfin.mem_toFinset.mp x.2⟩) ?_
        intro a b hab
        exact Subtype.ext (congrArg (Subtype.val : s → V) hab)
      have hspan_eq : Submodule.span ℂ (s : Set V) = Submodule.span ℂ (Set.range fun x : sFin => (x : V)) := by
        congr 1
        ext x
        simp [sFin]
      rw [hspan_eq, finrank_span_eq_card hind', Fintype.card_coe]
    rw [← hsp, hfr] at hk
    exact hk
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht_card])).symm
  have hmem_range (j : Fin k) : (e j : V) ∈ Set.range v := by
    have hms : (e j : V) ∈ s := hfin.mem_toFinset.mp (ht_sub (e j).2)
    exact hs_sub hms
  choose f hf using hmem_range
  refine ⟨f, ?_⟩
  have hcomp : v ∘ f = fun j : Fin k => ((⟨(e j : V), hfin.mem_toFinset.mp (ht_sub (e j).2)⟩ : s) : V) := by
    funext j
    exact hf j
  rw [hcomp]
  refine hs_ind.comp (fun j : Fin k => ⟨(e j : V), hfin.mem_toFinset.mp (ht_sub (e j).2)⟩) ?_
  intro j₁ j₂ heq
  apply e.injective
  exact Subtype.ext (congrArg (Subtype.val : s → V) heq)

/-- **Minor characterization of matrix rank:** a complex `m × n` matrix has rank at most `r` if and
only if every `(r + 1) × (r + 1)` submatrix has vanishing determinant. -/
public theorem matrix_rank_le_iff_minors_zero {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    M.rank ≤ r ↔
      ∀ (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin n), (M.submatrix I J).det = 0 := by
  constructor
  · intro hr I J
    by_contra hdet
    have hfull : (M.submatrix I J).rank = r + 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    have hle : (M.submatrix I J).rank ≤ M.rank := Matrix.rank_submatrix_le M I J
    omega
  · intro hminors
    by_contra hgt
    have hge : r + 1 ≤ M.rank := by omega
    rw [Matrix.rank_eq_finrank_span_cols] at hge
    obtain ⟨J, hJ⟩ := exists_linearIndependent_subfamily M.col (r + 1) hge
    let N : Matrix (Fin m) (Fin (r + 1)) ℂ := M.submatrix id J
    have hNrank : N.rank = r + 1 := by
      have hcol : N.col = M.col ∘ J := rfl
      rw [Matrix.rank_eq_finrank_span_cols, hcol, finrank_span_eq_card hJ, Fintype.card_fin]
    have hNrow_ge : r + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range N.row)) := by
      rw [← Matrix.rank_eq_finrank_span_row, hNrank]
    obtain ⟨I, hI⟩ := exists_linearIndependent_subfamily N.row (r + 1) hNrow_ge
    let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := M.submatrix I J
    have hSrow : S.row = N.row ∘ I := rfl
    have hSrank : S.rank = r + 1 := by
      rw [Matrix.rank_eq_finrank_span_row, hSrow, finrank_span_eq_card hI, Fintype.card_fin]
    have hSdet : S.det = 0 := hminors I J
    obtain ⟨v, hv0, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hSdet
    have hker : 1 ≤ Module.finrank ℂ (LinearMap.ker S.mulVecLin) := by
      have hne : (LinearMap.ker S.mulVecLin) ≠ ⊥ := by
        intro hbot
        have hmem : v ∈ LinearMap.ker S.mulVecLin := hSv
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv0 hmem
      exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) = r + 1 at hrn
    omega

/-- The determinant of any `(r + 1) × (r + 1)` submatrix is a continuous function of the matrix. -/
private theorem continuous_submatrix_det {m n r : ℕ}
    (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin n) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℂ => (M.submatrix I J).det) := by
  have hrew : (fun M : Matrix (Fin m) (Fin n) ℂ => (M.submatrix I J).det) =
      fun M => ∑ σ : Equiv.Perm (Fin (r + 1)),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (r + 1), M (I (σ i)) (J i) := by
    funext M
    rw [Matrix.det_apply']
    rfl
  rw [hrew]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply (J i)).comp (continuous_apply (I (σ i)))

/-- The locus `{M : Matrix (Fin m) (Fin n) ℂ | M.rank ≤ r}` is topologically closed. -/
public theorem isClosed_matrixRank_le (m n r : ℕ) :
    IsClosed {M : Matrix (Fin m) (Fin n) ℂ | M.rank ≤ r} := by
  have heq : {M : Matrix (Fin m) (Fin n) ℂ | M.rank ≤ r} =
      ⋂ (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin n),
        {M : Matrix (Fin m) (Fin n) ℂ | (M.submatrix I J).det = 0} := by
    ext M
    simp [matrix_rank_le_iff_minors_zero]
  rw [heq]
  exact isClosed_iInter fun I => isClosed_iInter fun J =>
    isClosed_eq (continuous_submatrix_det I J) continuous_const

/-!
### Case 1: Two distinguishable particles (`H₁ ⊗ H₂`)
-/

/-- Helper: `dotProduct (Pi.single i 1) (M *ᵥ Pi.single j 1) = M i j`. -/
private theorem single_dotProduct_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : dotProduct (Pi.single i 1) (M *ᵥ Pi.single j 1) = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Helper: `dotProduct (M *ᵥ a) b = dotProduct a (Mᵀ *ᵥ b)`. -/
private theorem mulVec_dotProduct_eq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n → ℂ) : dotProduct (M *ᵥ a) b = dotProduct a (Mᵀ *ᵥ b) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]
  ring

/-- Helper: `(c • A) *ᵥ v = c • (A *ᵥ v)`. -/
private theorem smul_mulVec_eq {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Linear equivalence identifying two-particle tensors `GeneralTensor ![n₁, n₂]` with `n₁ × n₂`
complex matrices. -/
public def twoPartyToMatrix (n₁ n₂ : ℕ) :
    GeneralTensor ![n₁, n₂] ≃ₗ[ℂ] Matrix (Fin n₁) (Fin n₂) ℂ where
  toFun ψ := Matrix.of fun i j => ψ (fun k => match k with | ⟨0, _⟩ => i | ⟨1, _⟩ => j)
  invFun M z := M (z 0) (z 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    funext z
    change ψ (fun k => match k with | ⟨0, _⟩ => z 0 | ⟨1, _⟩ => z 1) = ψ z
    congr 1
    funext k
    fin_cases k <;> rfl
  right_inv _ := rfl

/-- Rank bounds for two distinguishable particles coincide with matrix rank bounds. -/
public theorem rankAtMost_twoParty_iff_matrixRank_le {n₁ n₂ r : ℕ}
    (ψ : GeneralTensor ![n₁, n₂]) :
    RankAtMost (generalCone ![n₁, n₂]) r ψ ↔ (twoPartyToMatrix n₁ n₂ ψ).rank ≤ r := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hM : twoPartyToMatrix n₁ n₂ ψ = ∑ i : Fin r, twoPartyToMatrix n₁ n₂ (f i) := by
      rw [← hsum, map_sum]
    rw [hM]
    calc
      (∑ i : Fin r, twoPartyToMatrix n₁ n₂ (f i)).rank
        ≤ ∑ i : Fin r, (twoPartyToMatrix n₁ n₂ (f i)).rank := matrix_rank_sum_le _ _
      _ ≤ ∑ _i : Fin r, 1 := by
          apply Finset.sum_le_sum
          intro i _
          rcases hf i with ⟨a, ha⟩
          have hvec : twoPartyToMatrix n₁ n₂ (f i) = Matrix.vecMulVec (a 0) (a 1) := by
            ext p q
            rw [ha]
            change generalProduct a (fun k => match k with | ⟨0, _⟩ => p | ⟨1, _⟩ => q) =
              a 0 p * a 1 q
            simp [generalProduct, Fin.prod_univ_two]
          rw [hvec]
          exact Matrix.rank_vecMulVec_le (a 0) (a 1)
      _ = r := by simp
  · intro hrank
    let M := twoPartyToMatrix n₁ n₂ ψ
    let k := M.rank
    have hk : k ≤ r := hrank
    let b := Module.finBasis ℂ (LinearMap.range M.mulVecLin)
    let u : Fin k → Fin n₁ → ℂ := fun t => (b t).1
    let v : Fin k → Fin n₂ → ℂ := fun t j =>
      b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ t
    have hMsum : M = ∑ t : Fin k, Matrix.vecMulVec (u t) (v t) := by
      ext p q
      have hcol : M.mulVecLin (Pi.single q 1) = ∑ t : Fin k, v t q • u t := by
        have hrepr := b.sum_repr ⟨M.mulVecLin (Pi.single q 1), LinearMap.mem_range_self _ _⟩
        have hval := congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at hval
        exact hval.symm
      have hp := congr_fun hcol p
      have hMp : M.mulVecLin (Pi.single q 1) p = M p q := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hMp] at hp
      rw [hp, Matrix.sum_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let g : Fin r → GeneralTensor ![n₁, n₂] := fun t =>
      if ht : t.val < k then
        (twoPartyToMatrix n₁ n₂).symm (Matrix.vecMulVec (u ⟨t.val, ht⟩) (v ⟨t.val, ht⟩))
      else 0
    refine ⟨g, ?_, ?_⟩
    · intro t
      dsimp [g]
      split_ifs with ht
      · refine ⟨fun j => match j with | ⟨0, _⟩ => u ⟨t.val, ht⟩ | ⟨1, _⟩ => v ⟨t.val, ht⟩, ?_⟩
        funext z
        change u ⟨t.val, ht⟩ (z 0) * v ⟨t.val, ht⟩ (z 1) =
          generalProduct (fun j => match j with | ⟨0, _⟩ => u ⟨t.val, ht⟩ | ⟨1, _⟩ => v ⟨t.val, ht⟩) z
        simp [generalProduct, Fin.prod_univ_two]
      · refine ⟨fun _ _ => 0, ?_⟩
        funext z
        simp [generalProduct]
    · apply (twoPartyToMatrix n₁ n₂).injective
      rw [map_sum]
      change ∑ t : Fin r, twoPartyToMatrix n₁ n₂ (g t) = M
      rw [hMsum]
      have hsplit : ∑ t : Fin r, twoPartyToMatrix n₁ n₂ (g t) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < k),
            twoPartyToMatrix n₁ n₂ (g t) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro t _ ht
        have hlt : ¬ t.val < k := by simpa using ht
        simp [g, hlt]
      rw [hsplit]
      refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t₁ _ t₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
      · intro j _
        exact ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro t ht
        have hlt : t.val < k := (Finset.mem_filter.mp ht).2
        simp [g, hlt]

/-- **Theorem 7.1 (Case 1 — Distinguishable particles, `L = 2`):** no exceptional states exist in
any two-particle distinguishable system `H₁ ⊗ H₂`. -/
public theorem twoParty_no_exceptional (n₁ n₂ r : ℕ) (ψ : GeneralTensor ![n₁, n₂]) :
    ¬ ExceptionalAt (generalCone ![n₁, n₂]) r ψ := by
  intro ⟨hborder, hnotrank⟩
  have hclosed : IsClosed {φ : GeneralTensor ![n₁, n₂] | RankAtMost (generalCone ![n₁, n₂]) r φ} := by
    have hpre : {φ : GeneralTensor ![n₁, n₂] | RankAtMost (generalCone ![n₁, n₂]) r φ} =
        (twoPartyToMatrix n₁ n₂) ⁻¹' {M : Matrix (Fin n₁) (Fin n₂) ℂ | M.rank ≤ r} := by
      ext φ
      exact rankAtMost_twoParty_iff_matrixRank_le φ
    rw [hpre]
    exact (isClosed_matrixRank_le n₁ n₂ r).preimage
      (twoPartyToMatrix n₁ n₂).toLinearMap.continuous_of_finiteDimensional
  rw [BorderRankAtMost, hclosed.closure_eq] at hborder
  exact hnotrank hborder

/-!
### Case 2: Two bosons (`S² ℂⁿ`)
-/

/-- Linear equivalence identifying two-boson ambient tensors `BosonTensor 2 n` with `n × n`
complex matrices. -/
public def twoBosonToMatrix (n : ℕ) : BosonTensor 2 n ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun ψ := Matrix.of fun i j => ψ ![i, j]
  invFun M z := M (z 0) (z 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    funext z
    change ψ ![z 0, z 1] = ψ z
    have hidx : (![z 0, z 1] : Fin 2 → Fin n) = z := by
      funext k
      fin_cases k <;> rfl
    exact congrArg ψ hidx
  right_inv _ := rfl

/-- Over `ℂ`, every nonzero symmetric matrix has a non-isotropic vector `vᵀ M v ≠ 0`. -/
private theorem exists_symm_quad_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hSymm : M.IsSymm) (hM : M ≠ 0) :
    ∃ v : Fin n → ℂ, dotProduct v (M *ᵥ v) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hM
  ext i j
  have hi := hall (Pi.single i 1)
  have hj := hall (Pi.single j 1)
  have hij := hall (Pi.single i 1 + Pi.single j 1)
  have hMii : M i i = 0 := by
    rwa [single_dotProduct_mulVec_single] at hi
  have hMjj : M j j = 0 := by
    rwa [single_dotProduct_mulVec_single] at hj
  have hsum : M i i + M i j + M j i + M j j = 0 := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      single_dotProduct_mulVec_single] at hij
    linear_combination hij
  have hji : M j i = M i j := congr_fun (congr_fun hSymm.eq i) j
  rw [hMii, hMjj, hji] at hsum
  have h2 : (2 : ℂ) * M i j = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every symmetric complex matrix `M` is a sum of `M.rank` scaled rank-one symmetric matrices
`c • vecMulVec u u`. -/
private theorem symm_matrix_rank_decomp {n : ℕ} :
    ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.IsSymm → M.rank ≤ k →
      ∃ (c : Fin k → ℂ) (u : Fin k → Fin n → ℂ),
        M = ∑ t : Fin k, c t • Matrix.vecMulVec (u t) (u t)
  | 0, M, _, hrank => by
    have hM0 : M = 0 := by
      have h0 : M.rank = 0 := Nat.eq_zero_of_le_zero hrank
      have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      ext i j
      have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
        rw [← hrange]; exact LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hmem
      have hi := congr_fun hmem i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
    exact ⟨Fin.elim0, Fin.elim0, by simp [hM0]⟩
  | k + 1, M, hSymm, hrank => by
    by_cases hM0 : M = 0
    · refine ⟨fun _ => 0, fun _ _ => 0, by simp [hM0]⟩
    · obtain ⟨v, hv⟩ := exists_symm_quad_ne_zero hSymm hM0
      set α : ℂ := dotProduct v (M *ᵥ v)
      set u : Fin n → ℂ := M *ᵥ v
      set M' : Matrix (Fin n) (Fin n) ℂ := M - α⁻¹ • Matrix.vecMulVec u u
      have hSymm' : M'.IsSymm := by
        ext i j
        have hMij : M j i = M i j := congr_fun (congr_fun hSymm.eq i) j
        simp [M', Matrix.vecMulVec_apply, hMij, mul_comm]
      have hdot_u (w : Fin n → ℂ) : dotProduct u w = dotProduct v (M *ᵥ w) := by
        have h1 := mulVec_dotProduct_eq_transpose M v w
        rw [hSymm.eq] at h1
        exact h1
      have hM'v : M' *ᵥ v = 0 := by
        ext i
        have hvmv : (Matrix.vecMulVec u u *ᵥ v) i = u i * dotProduct u v := by
          simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
        have huv : dotProduct u v = α := hdot_u v
        rw [show M' *ᵥ v = M *ᵥ v - α⁻¹ • (Matrix.vecMulVec u u *ᵥ v) from by
          rw [show M' = M - α⁻¹ • Matrix.vecMulVec u u from rfl, Matrix.sub_mulVec, smul_mulVec_eq]]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hvmv, huv]
        change u i - α⁻¹ * (u i * α) = 0
        field_simp [hv]
        ring
      have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.ker M'.mulVecLin := by
        intro w hw
        have hMw : M *ᵥ w = 0 := hw
        change M' *ᵥ w = 0
        ext i
        have hvmw : (Matrix.vecMulVec u u *ᵥ w) i = u i * dotProduct u w := by
          simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
        have huw : dotProduct u w = 0 := by rw [hdot_u w, hMw, dotProduct_zero]
        rw [show M' *ᵥ w = M *ᵥ w - α⁻¹ • (Matrix.vecMulVec u u *ᵥ w) from by
          rw [show M' = M - α⁻¹ • Matrix.vecMulVec u u from rfl, Matrix.sub_mulVec, smul_mulVec_eq]]
        simp [hMw, hvmw, huw]
      have hker_lt : Module.finrank ℂ (LinearMap.ker M.mulVecLin) <
          Module.finrank ℂ (LinearMap.ker M'.mulVecLin) := by
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne hker_le ?_
        intro heq
        have hvker : v ∈ LinearMap.ker M.mulVecLin := by
          rw [heq]; exact hM'v
        have hMv : M *ᵥ v = 0 := hvker
        exact hv (by simp [α, hMv])
      have hrank' : M'.rank ≤ k := by
        have hrn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        have hrn2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
        change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = _ at hrn1
        change M'.rank + Module.finrank ℂ (LinearMap.ker M'.mulVecLin) = _ at hrn2
        omega
      obtain ⟨c', u', hM'⟩ := symm_matrix_rank_decomp k M' hSymm' hrank'
      refine ⟨Fin.cons α⁻¹ c', Fin.cons u u', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hM']
      simp [M']

/-- Rank bounds for two bosons coincide with symmetric matrix rank bounds. -/
public theorem rankAtMost_twoBoson_iff_symm_rank_le {n r : ℕ} (ψ : BosonTensor 2 n) :
    RankAtMost (bosonCone 2 n) r ψ ↔
      (twoBosonToMatrix n ψ).IsSymm ∧ (twoBosonToMatrix n ψ).rank ≤ r := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hM : twoBosonToMatrix n ψ = ∑ i : Fin r, twoBosonToMatrix n (f i) := by
      rw [← hsum, map_sum]
    have hterm (i : Fin r) :
        (twoBosonToMatrix n (f i)).IsSymm ∧ (twoBosonToMatrix n (f i)).rank ≤ 1 := by
      rcases hf i with ⟨c, a, ha⟩
      have hvec : twoBosonToMatrix n (f i) = c • Matrix.vecMulVec a a := by
        ext p q
        rw [ha]
        change c * bosonPower a ![p, q] = c * (a p * a q)
        simp [bosonPower, Fin.prod_univ_two]
      rw [hvec]
      refine ⟨?_, le_trans (matrix_rank_smul_le c _) (Matrix.rank_vecMulVec_le a a)⟩
      ext p q
      simp [Matrix.vecMulVec_apply, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [hM]
      ext p q
      simp only [Matrix.transpose_apply, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact congr_fun (congr_fun (hterm i).1.eq p) q
    · rw [hM]
      calc
        (∑ i : Fin r, twoBosonToMatrix n (f i)).rank
          ≤ ∑ i : Fin r, (twoBosonToMatrix n (f i)).rank := matrix_rank_sum_le _ _
        _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => (hterm i).2
        _ = r := by simp
  · rintro ⟨hSymm, hrank⟩
    obtain ⟨c, u, hM⟩ := symm_matrix_rank_decomp r (twoBosonToMatrix n ψ) hSymm hrank
    refine ⟨fun t => c t • bosonPower (u t), fun t => ⟨c t, u t, rfl⟩, ?_⟩
    apply (twoBosonToMatrix n).injective
    rw [map_sum, hM]
    apply Finset.sum_congr rfl
    intro t _
    ext p q
    change c t * bosonPower (u t) ![p, q] = c t * (u t p * u t q)
    simp [bosonPower, Fin.prod_univ_two]

/-- **Theorem 7.1 (Case 2 — Two bosons, `L = 2`):** no exceptional states exist in `S² ℂⁿ`. -/
public theorem twoBoson_no_exceptional (n r : ℕ) (ψ : BosonTensor 2 n) :
    ¬ ExceptionalAt (bosonCone 2 n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  have hclosedSymm : IsClosed {M : Matrix (Fin n) (Fin n) ℂ | M.IsSymm} := by
    have heq : {M : Matrix (Fin n) (Fin n) ℂ | M.IsSymm} =
        ⋂ (i : Fin n) (j : Fin n), {M : Matrix (Fin n) (Fin n) ℂ | M j i = M i j} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm]
      exact ⟨fun h i j => congr_fun (congr_fun h i) j, fun h => Matrix.ext fun i j => h i j⟩
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  have hclosed : IsClosed {φ : BosonTensor 2 n | RankAtMost (bosonCone 2 n) r φ} := by
    have hpre : {φ : BosonTensor 2 n | RankAtMost (bosonCone 2 n) r φ} =
        (twoBosonToMatrix n) ⁻¹'
          ({M : Matrix (Fin n) (Fin n) ℂ | M.IsSymm} ∩
            {M : Matrix (Fin n) (Fin n) ℂ | M.rank ≤ r}) := by
      ext φ
      exact rankAtMost_twoBoson_iff_symm_rank_le φ
    rw [hpre]
    exact (hclosedSymm.inter (isClosed_matrixRank_le n n r)).preimage
      (twoBosonToMatrix n).toLinearMap.continuous_of_finiteDimensional
  rw [BorderRankAtMost, hclosed.closure_eq] at hborder
  exact hnotrank hborder

/-!
### Case 3: Two fermions (`Λ² ℂⁿ`)
-/

/-- Linear equivalence identifying two-fermion ambient tensors `FermionTensor 2 n` with `n × n`
complex matrices. -/
public def twoFermionToMatrix (n : ℕ) : FermionTensor 2 n ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  twoBosonToMatrix n

/-- Every skew-symmetric complex matrix `M` (`Mᵀ = -M`) with `M.rank ≤ 2 * k` is a sum of `k`
scaled simple 2-forms `c • (u vᵀ - v uᵀ)`. -/
private theorem skew_matrix_rank_decomp {n : ℕ} :
    ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Mᵀ = -M → M.rank ≤ 2 * k →
      ∃ (c : Fin k → ℂ) (u v : Fin k → Fin n → ℂ),
        M = ∑ t : Fin k, c t • (Matrix.vecMulVec (u t) (v t) - Matrix.vecMulVec (v t) (u t))
  | 0, M, _, hrank => by
    have hM0 : M = 0 := by
      have h0 : M.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using hrank)
      have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      ext i j
      have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
        rw [← hrange]; exact LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hmem
      have hi := congr_fun hmem i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, by simp [hM0]⟩
  | k + 1, M, hSkew, hrank => by
    by_cases hM0 : M = 0
    · refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, by simp [hM0]⟩
    · have hex : ∃ i j : Fin n, M i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hM0 (Matrix.ext hall)
      rcases hex with ⟨i0, j0, hMij⟩
      let x : Fin n → ℂ := Pi.single i0 1
      let y : Fin n → ℂ := Pi.single j0 1
      have hxy : dotProduct x (M *ᵥ y) = M i0 j0 := single_dotProduct_mulVec_single M i0 j0
      set α : ℂ := dotProduct x (M *ᵥ y)
      have hα : α ≠ 0 := by simpa [α, hxy] using hMij
      set u : Fin n → ℂ := M *ᵥ x
      set v : Fin n → ℂ := M *ᵥ y
      set B : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u v - Matrix.vecMulVec v u
      set M' : Matrix (Fin n) (Fin n) ℂ := M - α⁻¹ • B
      have hSkew_dot (a b : Fin n → ℂ) : dotProduct (M *ᵥ a) b = -dotProduct a (M *ᵥ b) := by
        have h1 := mulVec_dotProduct_eq_transpose M a b
        rw [hSkew, Matrix.neg_mulVec, dotProduct_neg] at h1
        exact h1
      have hSkew_diag (a : Fin n → ℂ) : dotProduct a (M *ᵥ a) = 0 := by
        have h1 := hSkew_dot a a
        rw [dotProduct_comm] at h1
        have h2 : (2 : ℂ) * dotProduct a (M *ᵥ a) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hSkew' : M'ᵀ = -M' := by
        ext p q
        have hMpq : M q p = -M p q := by
          have := congr_fun (congr_fun hSkew p) q
          simpa using this
        simp [M', B, Matrix.vecMulVec_apply, hMpq]
        ring
      have hB_mulVec (w : Fin n → ℂ) :
          B *ᵥ w = (dotProduct v w) • u - (dotProduct u w) • v := by
        ext p
        simp only [B, Matrix.sub_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_mul]
        congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
      have hM'x : M' *ᵥ x = 0 := by
        have hvx : dotProduct v x = α := by
          have h2 : dotProduct x (M *ᵥ y) = dotProduct (M *ᵥ y) x := dotProduct_comm _ _
          exact h2.symm
        have hux : dotProduct u x = 0 := by
          rw [dotProduct_comm]; exact hSkew_diag x
        rw [show M' *ᵥ x = M *ᵥ x - α⁻¹ • (B *ᵥ x) from by
          rw [show M' = M - α⁻¹ • B from rfl, Matrix.sub_mulVec, smul_mulVec_eq]]
        rw [hB_mulVec, hvx, hux, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hα, one_smul]
        exact sub_self u
      have hM'y : M' *ᵥ y = 0 := by
        have hvy : dotProduct v y = 0 := by
          rw [dotProduct_comm]; exact hSkew_diag y
        have huy : dotProduct u y = -α := hSkew_dot x y
        rw [show M' *ᵥ y = M *ᵥ y - α⁻¹ • (B *ᵥ y) from by
          rw [show M' = M - α⁻¹ • B from rfl, Matrix.sub_mulVec, smul_mulVec_eq]]
        rw [hB_mulVec, hvy, huy, zero_smul, zero_sub, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ hα, one_smul]
        exact sub_self v
      have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.ker M'.mulVecLin := by
        intro w hw
        have hMw : M *ᵥ w = 0 := hw
        change M' *ᵥ w = 0
        have huw : dotProduct u w = 0 := by rw [hSkew_dot x w, hMw, dotProduct_zero, neg_zero]
        have hvw : dotProduct v w = 0 := by rw [hSkew_dot y w, hMw, dotProduct_zero, neg_zero]
        rw [show M' *ᵥ w = M *ᵥ w - α⁻¹ • (B *ᵥ w) from by
          rw [show M' = M - α⁻¹ • B from rfl, Matrix.sub_mulVec, smul_mulVec_eq]]
        rw [hB_mulVec, hMw, hvw, huw, zero_smul, zero_smul, sub_self, smul_zero, sub_self]
      let P : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ ({x, y} : Set (Fin n → ℂ))
      have hP_le : P ≤ LinearMap.ker M'.mulVecLin := by
        rw [Submodule.span_le]
        intro z hz
        rcases hz with rfl | rfl
        · exact hM'x
        · exact hM'y
      have hxy_ind : LinearIndependent ℂ ![x, y] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
        have hM0' : M *ᵥ (g 0 • x + g 1 • y) = 0 := by rw [h0, Matrix.mulVec_zero]
        have hx0 : dotProduct x (M *ᵥ (g 0 • x + g 1 • y)) = 0 := by rw [hM0', dotProduct_zero]
        have hy0 : dotProduct y (M *ᵥ (g 0 • x + g 1 • y)) = 0 := by rw [hM0', dotProduct_zero]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hSkew_diag x, hSkew_diag y, mul_zero, zero_add, add_zero] at hx0 hy0
        have hg1 : g 1 = 0 := (mul_eq_zero.mp hx0).resolve_right hα
        have hyx : dotProduct y (M *ᵥ x) = -α := by
          have := hSkew_dot x y
          rw [dotProduct_comm] at this
          exact this
        rw [hyx] at hy0
        have hg0 : g 0 = 0 := (mul_eq_zero.mp hy0).resolve_right (neg_ne_zero.mpr hα)
        intro i; fin_cases i <;> assumption
      have hP_dim : Module.finrank ℂ P = 2 := by
        have hrange : ({x, y} : Set (Fin n → ℂ)) = Set.range ![x, y] := by
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i
            · left; rfl
            · right; rfl
        rw [show P = Submodule.span ℂ (Set.range ![x, y]) by rw [← hrange]]
        rw [finrank_span_eq_card hxy_ind, Fintype.card_fin]
      have hdisj : LinearMap.ker M.mulVecLin ⊓ P = ⊥ := by
        rw [eq_bot_iff]
        intro z ⟨hzK, hzP⟩
        have hMz : M *ᵥ z = 0 := hzK
        rcases Submodule.mem_span_pair.mp hzP with ⟨g0, g1, rfl⟩
        have hx0 : dotProduct x (M *ᵥ (g0 • x + g1 • y)) = 0 := by rw [hMz, dotProduct_zero]
        have hy0 : dotProduct y (M *ᵥ (g0 • x + g1 • y)) = 0 := by rw [hMz, dotProduct_zero]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hSkew_diag x, hSkew_diag y, mul_zero, zero_add, add_zero] at hx0 hy0
        have hg1 : g1 = 0 := (mul_eq_zero.mp hx0).resolve_right hα
        have hyx : dotProduct y (M *ᵥ x) = -α := by
          have := hSkew_dot x y; rw [dotProduct_comm] at this; exact this
        rw [hyx] at hy0
        have hg0 : g0 = 0 := (mul_eq_zero.mp hy0).resolve_right (neg_ne_zero.mpr hα)
        simp [hg0, hg1]
      have hker_add : Module.finrank ℂ (LinearMap.ker M.mulVecLin) + 2 ≤
          Module.finrank ℂ (LinearMap.ker M'.mulVecLin) := by
        have hsup_le : LinearMap.ker M.mulVecLin ⊔ P ≤ LinearMap.ker M'.mulVecLin :=
          sup_le hker_le hP_le
        have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker M.mulVecLin) P
        rw [hdisj, finrank_bot, add_zero, hP_dim] at hsup_eq
        rw [← hsup_eq]
        exact Submodule.finrank_mono hsup_le
      have hrank' : M'.rank ≤ 2 * k := by
        have hrn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        have hrn2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
        change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = _ at hrn1
        change M'.rank + Module.finrank ℂ (LinearMap.ker M'.mulVecLin) = _ at hrn2
        omega
      obtain ⟨c', u', v', hM'⟩ := skew_matrix_rank_decomp k M' hSkew' hrank'
      refine ⟨Fin.cons α⁻¹ c', Fin.cons u u', Fin.cons v v', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hM']
      simp [M', B]

/-- Rank bounds for two fermions coincide with skew-symmetric matrix rank bounds
`RankAtMost (fermionCone 2 n) r ψ ↔ Mᵀ = -M ∧ M.rank ≤ 2 * r`. -/
public theorem rankAtMost_twoFermion_iff_skew_rank_le {n r : ℕ} (ψ : FermionTensor 2 n) :
    RankAtMost (fermionCone 2 n) r ψ ↔
      (twoFermionToMatrix n ψ)ᵀ = -(twoFermionToMatrix n ψ) ∧
        (twoFermionToMatrix n ψ).rank ≤ 2 * r := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hM : twoFermionToMatrix n ψ = ∑ i : Fin r, twoFermionToMatrix n (f i) := by
      rw [← hsum, map_sum]
    have hterm (i : Fin r) :
        (twoFermionToMatrix n (f i))ᵀ = -(twoFermionToMatrix n (f i)) ∧
          (twoFermionToMatrix n (f i)).rank ≤ 2 := by
      rcases hf i with ⟨c, v, hv⟩
      have hvec : twoFermionToMatrix n (f i) =
          c • (Matrix.vecMulVec (v 0) (v 1) - Matrix.vecMulVec (v 1) (v 0)) := by
        ext p q
        rw [hv]
        change c * wedgeProd v ![p, q] = c * (v 0 p * v 1 q - v 1 p * v 0 q)
        simp [wedgeProd, Matrix.det_fin_two]
      rw [hvec]
      refine ⟨?_, ?_⟩
      · ext p q
        simp [Matrix.vecMulVec_apply]
        ring
      · refine le_trans (matrix_rank_smul_le c _) ?_
        rw [sub_eq_add_neg]
        refine le_trans (matrix_rank_add_le _ _) ?_
        have h1 := Matrix.rank_vecMulVec_le (v 0) (v 1)
        have h2 : (-Matrix.vecMulVec (v 1) (v 0)).rank ≤ 1 := by
          simpa [neg_one_smul] using
            le_trans (matrix_rank_smul_le (-1 : ℂ) (Matrix.vecMulVec (v 1) (v 0)))
              (Matrix.rank_vecMulVec_le (v 1) (v 0))
        omega
    refine ⟨?_, ?_⟩
    · rw [hM]
      ext p q
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact congr_fun (congr_fun (hterm i).1 p) q
    · rw [hM]
      calc
        (∑ i : Fin r, twoFermionToMatrix n (f i)).rank
          ≤ ∑ i : Fin r, (twoFermionToMatrix n (f i)).rank := matrix_rank_sum_le _ _
        _ ≤ ∑ _i : Fin r, 2 := Finset.sum_le_sum fun i _ => (hterm i).2
        _ = 2 * r := by simp [mul_comm]
  · rintro ⟨hSkew, hrank⟩
    obtain ⟨c, u, v, hM⟩ := skew_matrix_rank_decomp r (twoFermionToMatrix n ψ) hSkew hrank
    refine ⟨fun t => c t • wedgeProd ![u t, v t], fun t => ⟨c t, ![u t, v t], rfl⟩, ?_⟩
    apply (twoFermionToMatrix n).injective
    rw [map_sum, hM]
    apply Finset.sum_congr rfl
    intro t _
    ext p q
    change c t * wedgeProd ![u t, v t] ![p, q] = c t * (u t p * v t q - v t p * u t q)
    simp [wedgeProd, Matrix.det_fin_two]

/-- **Theorem 7.1 (Case 3 — Two fermions, `L = 2`):** no exceptional states exist in `Λ² ℂⁿ`. -/
public theorem twoFermion_no_exceptional (n r : ℕ) (ψ : FermionTensor 2 n) :
    ¬ ExceptionalAt (fermionCone 2 n) r ψ := by
  intro ⟨hborder, hnotrank⟩
  have hclosedSkew : IsClosed {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M} := by
    have heq : {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M} =
        ⋂ (i : Fin n) (j : Fin n), {M : Matrix (Fin n) (Fin n) ℂ | M j i = -M i j} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => by simpa using congr_fun (congr_fun h i) j,
        fun h => Matrix.ext fun i j => by simpa using h i j⟩
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        (continuous_neg.comp ((continuous_apply j).comp (continuous_apply i)))
  have hclosed : IsClosed {φ : FermionTensor 2 n | RankAtMost (fermionCone 2 n) r φ} := by
    have hpre : {φ : FermionTensor 2 n | RankAtMost (fermionCone 2 n) r φ} =
        (twoFermionToMatrix n) ⁻¹'
          ({M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M} ∩
            {M : Matrix (Fin n) (Fin n) ℂ | M.rank ≤ 2 * r}) := by
      ext φ
      exact rankAtMost_twoFermion_iff_skew_rank_le φ
    rw [hpre]
    exact (hclosedSkew.inter (isClosed_matrixRank_le n n (2 * r))).preimage
      (twoFermionToMatrix n).toLinearMap.continuous_of_finiteDimensional
  rw [BorderRankAtMost, hclosed.closure_eq] at hborder
  exact hnotrank hborder

end QatlibQuantumMeasurement.Papers.EntSecant13
