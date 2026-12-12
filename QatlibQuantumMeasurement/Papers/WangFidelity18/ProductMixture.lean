module

public import Mathlib.Analysis.Matrix.PosDef
public import QatlibQuantumMeasurement.Concepts.RelativeEntropy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WangFidelity18

open Matrix
open scoped ComplexOrder ComplexConjugate

/-- Local eigenket coordinates indexed by site, direction representative,
direction sign, outcome label, and computational coordinate. -/
abbrev LocalKets (S D K : Type*) := S → D → Bool → K → K → ℂ

/-- An outcome in a product of bases, using one representative per direction-sign orbit. -/
abbrev Sample (S D K : Type*) := S → D × K

/-- An operator on the product of the local computational spaces. -/
abbrev Operator (S K : Type*) := Matrix (S → K) (S → K) ℂ

variable {S D K : Type*} [Fintype S]

/-- The rank-one projector associated with a local eigenket. -/
def projector (v : K → ℂ) : Matrix K K ℂ := vecMulVec v (star v)

/-- The entries of the tensor product of the local measurement projectors. -/
def productEffect (v : LocalKets S D K) (n : S → D) (c : S → Bool) (m : S → K) : Operator S K :=
  fun x y => ∏ j, projector (v j (n j) (c j) (m j)) (x j) (y j)

/-- An outcome effect is precisely the projector onto the tensor product
ket of the local measured eigenstates. -/
theorem product_effect_projector (v : LocalKets S D K) (n : S → D) (c : S → Bool) (m : S → K) :
    productEffect v n c m = projector (fun x : S → K => ∏ j, v j (n j) (c j) (m j) (x j)) := by
  ext x y
  simp only [productEffect, projector, Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_mul_distrib]
  rw [show star (∏ j, v j (n j) (c j) (m j) (y j)) =
    ∏ j, star (v j (n j) (c j) (m j) (y j)) by exact map_prod conj _ _]

variable [DecidableEq S] [Fintype K]

/-- The Born response of an outcome effect on the operator. -/
noncomputable def born (E ρ : Operator S K) : ℝ := (E * ρ).trace.re

/-- For rank-one product effects the trace is the expected quadratic form
in the product ket, as in Eq. (1). -/
theorem product_born (v : LocalKets S D K) (n : S → D) (c : S → Bool) (m : S → K) (ρ : Operator S K) :
    let u := fun x : S → K => ∏ j, v j (n j) (c j) (m j) (x j)
    born (productEffect v n c m) ρ = (star u ⬝ᵥ (ρ *ᵥ u)).re := by
  rw [born, product_effect_projector, Matrix.trace_mul_comm]
  simp only [projector, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  rw [dotProduct_comm]

/-- The product of the canonical direction projectors for one sample. -/
def canonicalEffect (v : LocalKets S D K) (z : Sample S D K) : Operator S K :=
  productEffect v (fun j => (z j).1) (fun _ => false) (fun j => (z j).2)

/-- The mass of an observed direction orbit, after summing its sign settings. -/
noncomputable def orbitWeight (f : (S → D) → (S → Bool) → ℝ) (n : S → D) : ℝ := ∑ c, f n c

/-- The probability of a recorded product eigenstate after applying the
outcome relabeling and forgetting the sampled direction signs. -/
noncomputable def outcomeLaw (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (f : (S → D) → (S → Bool) → ℝ) (ρ : Operator S K) (z : Sample S D K) : ℝ :=
  ∑ c, f (fun j => (z j).1) c *
    born (productEffect v (fun j => (z j).1) c (fun j => r j (c j) (z j).2)) ρ

/-- The local reversal and outcome-label flip preserve the eigenray.
With this source condition, the actual marginal is exactly Eq. (1). -/
theorem outcome_law_factor (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (hflip : ∀ j n c m, projector (v j n c (r j c m)) = projector (v j n false m))
    (f : (S → D) → (S → Bool) → ℝ) (ρ : Operator S K) (z : Sample S D K) :
    outcomeLaw v r f ρ z = orbitWeight f (fun j => (z j).1) * born (canonicalEffect v z) ρ := by
  rw [outcomeLaw, orbitWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hE : productEffect v (fun j => (z j).1) c (fun j => r j (c j) (z j).2) = canonicalEffect v z := by
    ext x y
    simp [productEffect, canonicalEffect, hflip]
  rw [hE]

section Completeness

variable [DecidableEq K]

omit [Fintype K] [DecidableEq S] in
private theorem product_identity (x y : S → K) :
    (∏ j, (1 : Matrix K K ℂ) (x j) (y j)) = (1 : Operator S K) x y := by
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨j, hj⟩ := not_forall.mp (fun heq => h (funext heq))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp [h]

/-- Products of complete local bases are complete as global measurements. -/
theorem product_complete (v : LocalKets S D K) (n : S → D) (c : S → Bool)
    (hcomplete : ∀ j, ∑ m, projector (v j (n j) (c j) m) = 1) :
    ∑ m, productEffect v n c m = 1 := by
  ext x y
  simp only [Matrix.sum_apply, productEffect]
  rw [← Fintype.prod_sum (fun (j : S) (k : K) => projector (v j (n j) (c j) k) (x j) (y j))]
  calc
    _ = ∏ j, (1 : Matrix K K ℂ) (x j) (y j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simpa [Matrix.sum_apply] using congrArg (fun M : Matrix K K ℂ => M (x j) (y j)) (hcomplete j)
    _ = _ := product_identity x y

/-- The finite representative model is normalized when the signed basis
choices are normalized and each canonical local basis is complete. -/
theorem outcome_law_sum [Fintype D] (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (hflip : ∀ j n c m, projector (v j n c (r j c m)) = projector (v j n false m))
    (hcomplete : ∀ j n, ∑ m, projector (v j n false m) = 1)
    (f : (S → D) → (S → Bool) → ℝ) (hf : ∑ n, ∑ c, f n c = 1)
    (ρ : Operator S K) (hρ : ρ.trace = 1) : ∑ z, outcomeLaw v r f ρ z = 1 := by
  let e := Equiv.arrowProdEquivProdArrow S (fun _ => D) (fun _ => K)
  rw [← e.symm.sum_comp (outcomeLaw v r f ρ), Fintype.sum_prod_type]
  have hBorn (n : S → D) : ∑ m, born (productEffect v n (fun _ => false) m) ρ = 1 := by
    simp only [born]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      product_complete v n _ (fun j => hcomplete j (n j)), one_mul, hρ, Complex.one_re]
  simp only [outcome_law_factor v r hflip, e, Equiv.arrowProdEquivProdArrow_symm_apply, canonicalEffect,
    ← Finset.mul_sum, hBorn, mul_one, orbitWeight, hf]

end Completeness

/-- Nonnegative signed basis masses and a positive semidefinite state
give nonnegative probabilities for the relabeled outcome. -/
theorem outcome_law_nonneg (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (f : (S → D) → (S → Bool) → ℝ) (hf : ∀ n c, 0 ≤ f n c)
    (ρ : Operator S K) (hρ : ρ.PosSemidef) (z : Sample S D K) : 0 ≤ outcomeLaw v r f ρ z := by
  unfold outcomeLaw
  exact Finset.sum_nonneg fun c _ => mul_nonneg (hf _ _) (by
    rw [product_born]
    exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1)

variable [DecidableEq K]

omit [Fintype K] [DecidableEq S] in
private theorem product_single (a b x y : S → K) :
    (∏ j, Matrix.single (a j) (b j) (1 : ℂ) (x j) (y j)) = Matrix.single a b (1 : ℂ) x y := by
  by_cases h : a = x ∧ b = y
  · simp [h]
  · have hn : ¬∀ i, a i = x i ∧ b i = y i := fun heq =>
      h ⟨funext fun i => (heq i).1, funext fun i => (heq i).2⟩
    obtain ⟨j, hj⟩ := not_forall.mp hn
    have hz : Matrix.single (a j) (b j) (1 : ℂ) (x j) (y j) = 0 := by rw [Matrix.single_apply, ite_eq_right hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
    simp [h]

variable [Fintype D]

/-- Finite local informational completeness, given as a matrix-unit
expansion for the selected orientation representatives. -/
def HasLocalExpansion (v : LocalKets S D K) : Prop :=
  ∀ (j : S) (a b : K), ∃ g : D × K → ℂ,
    Matrix.single a b (1 : ℂ) = ∑ z, g z • projector (v j z.1 false z.2)

/-- Tensoring the local expansion gives every global matrix unit from
the product effects, as in the finite version of Appendix A.2. -/
theorem tensor_matrix_unit (v : LocalKets S D K) (hspan : HasLocalExpansion v) (a b : S → K) :
    ∃ g : Sample S D K → ℂ, Matrix.single a b (1 : ℂ) = ∑ z, g z • canonicalEffect v z := by
  classical
  choose g hg using fun j => hspan j (a j) (b j)
  refine ⟨fun z => ∏ j, g j (z j), ?_⟩
  ext x y
  calc
    _ = ∏ j, Matrix.single (a j) (b j) (1 : ℂ) (x j) (y j) := (product_single a b x y).symm
    _ = ∏ j, ∑ z, g j z * projector (v j z.1 false z.2) (x j) (y j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix K K ℂ => M (x j) (y j)) (hg j)
    _ = _ := by
      rw [Fintype.prod_sum]
      simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, canonicalEffect, productEffect,
        Finset.prod_mul_distrib]

omit [DecidableEq K] in
private theorem trace_born (E ρ : Operator S K) (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    ((born E ρ : ℝ) : ℂ) = (E * ρ).trace := by
  have hconj : conj (E * ρ).trace = (E * ρ).trace := by
    change star (E * ρ).trace = (E * ρ).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq, hρ.eq, Matrix.trace_mul_comm]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp hconj
  simp [born, hx]

/-- Exact equality of the real product Born responses identifies
Hermitian operators under the finite local expansion hypothesis. -/
theorem product_born_injective (v : LocalKets S D K) (hspan : HasLocalExpansion v)
    (ρ σ : Operator S K) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hBorn : ∀ z, born (canonicalEffect v z) ρ = born (canonicalEffect v z) σ) : ρ = σ := by
  have htrace (z : Sample S D K) : (canonicalEffect v z * ρ).trace = (canonicalEffect v z * σ).trace := by
    have hE : (canonicalEffect v z).IsHermitian := by
      unfold canonicalEffect
      rw [product_effect_projector]
      exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
    rw [← trace_born _ _ hE hρ, ← trace_born _ _ hE hσ, hBorn]
  ext i j
  obtain ⟨g, hg⟩ := tensor_matrix_unit v hspan j i
  have hpair : ((Matrix.single j i (1 : ℂ)) * ρ).trace = ((Matrix.single j i (1 : ℂ)) * σ).trace := by
    simp only [hg, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, htrace]
  simpa [Matrix.trace_single_mul] using hpair

/-- Positive orientation-orbit weights preserve the information in the
product Born law after the sign marginalization of Eq. (1). -/
theorem outcome_law_injective (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (hflip : ∀ j n c m, projector (v j n c (r j c m)) = projector (v j n false m))
    (hspan : HasLocalExpansion v) (f : (S → D) → (S → Bool) → ℝ)
    (hf : ∀ n, 0 < orbitWeight f n) (ρ σ : Operator S K) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hdata : outcomeLaw v r f ρ = outcomeLaw v r f σ) : ρ = σ := by
  refine product_born_injective v hspan ρ σ hρ hσ fun z => ?_
  have hz := congrFun hdata z
  rw [outcome_law_factor v r hflip, outcome_law_factor v r hflip] at hz
  exact mul_left_cancel₀ (hf _).ne' hz

/-- Finite exact-data version of Appendix A: zero KL identifies the
state under the local expansion, positive orbit weights and positive
reference probabilities. -/
theorem zero_kl_identifies (v : LocalKets S D K) (r : S → Bool → K ≃ K)
    (hflip : ∀ j n c m, projector (v j n c (r j c m)) = projector (v j n false m))
    (hspan : HasLocalExpansion v) (hcomplete : ∀ j n, ∑ m, projector (v j n false m) = 1)
    (f : (S → D) → (S → Bool) → ℝ) (hf : ∀ n c, 0 ≤ f n c)
    (hmass : ∑ n, ∑ c, f n c = 1) (hweight : ∀ n, 0 < orbitWeight f n)
    (ρ σ : Operator S K) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htrρ : ρ.trace = 1) (htrσ : σ.trace = 1) (hpositive : ∀ z, 0 < outcomeLaw v r f σ z)
    (hKL : Concepts.RelativeEntropy.relEntropy (outcomeLaw v r f ρ) (outcomeLaw v r f σ) = 0) : ρ = σ := by
  have hsum := (outcome_law_sum v r hflip hcomplete f hmass ρ htrρ).trans
    (outcome_law_sum v r hflip hcomplete f hmass σ htrσ).symm
  have heq := Concepts.RelativeEntropy.relEntropy_eq_zero_imp (outcome_law_nonneg v r f hf ρ hρ)
    hpositive hsum hKL
  exact outcome_law_injective v r hflip hspan f hweight ρ σ hρ.isHermitian hσ.isHermitian heq

end QatlibQuantumMeasurement.Papers.WangFidelity18
