module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.FiniteEvent

@[expose] public section

/-!
# Tomography of Parametrized Quantum States: Induced Semi-Norms, RIP Recovery & Channels

Formalization of Sections II–V, VIII, and Appendix A of
F. J. Schreiber, J. Eisert, and J. J. Meyer,
*Tomography of parametrized quantum states*, arXiv:2407.12916v1
(PRX Quantum 6, 020346 (2025), DOI `10.1103/prxquantum.6.020346`):

1. **Section 1 — Vector `ℓ₁`/`ℓ₂` Norms, Operator Norm & Hermitian Spectral Bound**:
   Self-contained finite-dimensional complex `ℓ₁`/`ℓ₂` vector norms, `2 → 2` matrix
   operator norm `matOpNorm`, submultiplicativity, and spectral characterization for
   Hermitian matrices.
2. **Section 2 — Induced Semi-Norms & Parseval's Theorem (`Defs. 1, 3, 4, 6`, `Lemma 5`,
   `Eqs. 18–39`)**: Semi-norm axioms for `‖X‖_𝒪`, `|||X|||_{𝒪,1}`, `|||X|||_{𝒪,2}`,
   operator-vector submultiplicativity `|||A X|||_{𝒪,2} ≤ ‖A‖_{2→2} |||X|||_{𝒪,2}`
   (`Eq. 30`), and general measure-theoretic Parseval (`Lemma 5`, `Eqs. 32, 39`).
3. **Section 3 — RIP Equivalence, Cross-Gram, Spillover & Noise Amplification (`Def. 7`,
   `Lemmas A.1, A.2, 9, 10, 11`, `Erratum e001`, `Eqs. 45, 51, 63–69, A1–A6`)**:
   Full equivalence between quadratic RIP and submatrix Gram operator norm (`Eq. 51`),
   polarization proof of `Lemma A.1` (`Eq. A1`), pseudoinverse left-invertibility and
   spillover (`Lemma A.2`, `Eq. A2`), formal refutation and repair of `Eq. (A6)`
   (`e001`: `x/(1-x) ≤ x` fails on `(0, 1/2]`, repaired by `x/(1-x) ≤ 2x`), `Finset`-block
   proof of `Lemma 10` (`Eq. 67`), `Lemma 11` (`Eq. 68`), and measure-theoretic `Lemma 9`
   (`Eqs. 63–66`).
4. **Section 4 — Parametrized & Full Recovery Guarantees (`Theorems 12 & 13`, `Eqs. 62, 70–79`)**:
   Deterministic error decomposition (`Eq. 62`), measure-theoretic `Theorem 12` (`Eqs. 70–72`),
   full recovery `Theorem 13` (`Eqs. 73–76`, including `C = 32/3 ≤ 11`), and expectation
   prediction (`Eqs. 77–79`).
5. **Section 5 — Channel Generalization & Choi/PTM Erratum (`Sec. VIII`, `Eqs. 158–162`,
   `Erratum e004`)**: Channel induced semi-norm `‖𝒩‖_𝒯`, Parseval for channels, exact
   Choi/PTM identity `Tr[(I ⊗ 𝒜)[|Ω⟩⟨Ω|](P ⊗ Q)] = d⁻¹ Tr[Q 𝒜(Pᵀ)]`, and concrete
   single-qubit `σ_y ⊗ σ_y` counterexample refuting the untranposed `Eq. (162)` (`-1 ≠ +1`).
-/

namespace QatlibQuantumMeasurement.Papers.ParamQST24

open Matrix MeasureTheory Classical
open scoped Matrix Kronecker ComplexOrder

set_option autoImplicit false

/-! ## Section 1: Vector `ℓ₁`/`ℓ₂` Norms, `2 → 2` Operator Norm & Spectral Bounds -/

section VectorAndOperatorNorms

/-- Complex vector `ℓ₁` norm `‖v‖₁ = ∑ i, ‖v i‖`. -/
public noncomputable def vecL1Norm {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, ‖v i‖

/-- Squared complex vector `ℓ₂` norm `‖v‖₂² = ∑ i, ‖v i‖²`. -/
public noncomputable def vecL2NormSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Complex vector `ℓ₂` norm `‖v‖₂ = √(∑ i, ‖v i‖²)`. -/
public noncomputable def vecL2Norm {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  Real.sqrt (vecL2NormSq v)

/-- `2 → 2` operator norm `‖A‖_{2→2} = sup_{‖v‖₂ ≤ 1} ‖A v‖₂` (Eq. 28). -/
public noncomputable def matOpNorm {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : N → ℂ, vecL2Norm v ≤ 1 ∧ r = vecL2Norm (A.mulVec v) }

theorem vecL1Norm_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem vecL2NormSq_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ vecL2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecL2Norm_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ vecL2Norm v :=
  Real.sqrt_nonneg _

theorem vecL2Norm_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    vecL2Norm v ^ 2 = vecL2NormSq v :=
  Real.sq_sqrt (vecL2NormSq_nonneg v)

theorem vecL2NormSq_zero {I : Type*} [Fintype I] : vecL2NormSq (0 : I → ℂ) = 0 := by
  simp [vecL2NormSq]

theorem vecL2Norm_zero {I : Type*} [Fintype I] : vecL2Norm (0 : I → ℂ) = 0 := by
  simp [vecL2Norm, vecL2NormSq_zero]

theorem vecL2NormSq_eq_zero_iff {I : Type*} [Fintype I] {v : I → ℂ} :
    vecL2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hle : ‖v i‖ ^ 2 ≤ 0 := by
      rw [← h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    have h0 : ‖v i‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    exact vecL2NormSq_zero

theorem vecL2Norm_eq_zero_iff {I : Type*} [Fintype I] {v : I → ℂ} :
    vecL2Norm v = 0 ↔ v = 0 := by
  rw [vecL2Norm, Real.sqrt_eq_zero (vecL2NormSq_nonneg v), vecL2NormSq_eq_zero_iff]

theorem vecL2NormSq_smul {I : Type*} [Fintype I] (c : ℂ) (v : I → ℂ) :
    vecL2NormSq (c • v) = ‖c‖ ^ 2 * vecL2NormSq v := by
  simp [vecL2NormSq, mul_pow, Finset.mul_sum]

theorem vecL2Norm_smul {I : Type*} [Fintype I] (c : ℂ) (v : I → ℂ) :
    vecL2Norm (c • v) = ‖c‖ * vecL2Norm v := by
  rw [vecL2Norm, vecL2NormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    vecL2Norm]

theorem vecL2Norm_neg {I : Type*} [Fintype I] (v : I → ℂ) :
    vecL2Norm (-v) = vecL2Norm v := by
  simp [vecL2Norm, vecL2NormSq]

theorem vecL2NormSq_eq_re_dotProduct {I : Type*} [Fintype I] (v : I → ℂ) :
    vecL2NormSq v = (star v ⬝ᵥ v).re := by
  simp only [vecL2NormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm]
  have hmul : star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj (v i)
  rw [hmul, Complex.ofReal_re]

theorem vecL2NormSq_mulVec_eq_re_dotProduct {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) (v : N → ℂ) :
    vecL2NormSq (A.mulVec v) = (star v ⬝ᵥ (Aᴴ * A).mulVec v).re := by
  rw [vecL2NormSq_eq_re_dotProduct]
  congr 1
  conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

theorem vecL2Norm_le_vecL1Norm {I : Type*} [Fintype I] (v : I → ℂ) :
    vecL2Norm v ≤ vecL1Norm v := by
  rw [vecL2Norm, Real.sqrt_le_iff]
  refine ⟨vecL1Norm_nonneg v, ?_⟩
  unfold vecL2NormSq vecL1Norm
  have h : ∑ i : I, ‖v i‖ ^ 2 ≤ (∑ i : I, ‖v i‖) ^ 2 := by
    have hstep : ∀ s : Finset I, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : 0 ≤ ‖v a‖ := norm_nonneg _
        have h2 : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith
    exact hstep Finset.univ
  exact h

theorem abs_re_dotProduct_le {I : Type*} [Fintype I] (u v : I → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ vecL2Norm u * vecL2Norm v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i : I, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i : I, star (u i) * v i‖
        ≤ ∑ i : I, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : I, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have hcs : (∑ i : I, ‖u i‖ * ‖v i‖) ^ 2 ≤ vecL2NormSq u * vecL2NormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h2 : ∑ i : I, ‖u i‖ * ‖v i‖ ≤ vecL2Norm u * vecL2Norm v := by
    rw [vecL2Norm, vecL2Norm, ← Real.sqrt_mul (vecL2NormSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

theorem vecL2Norm_add_le {I : Type*} [Fintype I] (u v : I → ℂ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm, Real.sqrt_le_iff]
  refine ⟨add_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v), ?_⟩
  have htri : vecL2NormSq (u + v) ≤
      vecL2NormSq u + 2 * (∑ i : I, ‖u i‖ * ‖v i‖) + vecL2NormSq v := by
    unfold vecL2NormSq
    have hsum : ∑ i : I, ‖(u + v) i‖ ^ 2 ≤
        ∑ i : I, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : ‖(u + v) i‖ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
      have hn : 0 ≤ ‖(u + v) i‖ := norm_nonneg _
      nlinarith
    calc ∑ i : I, ‖(u + v) i‖ ^ 2
        ≤ ∑ i : I, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) := hsum
      _ = (∑ i : I, ‖u i‖ ^ 2) + 2 * (∑ i : I, ‖u i‖ * ‖v i‖) + ∑ i : I, ‖v i‖ ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcs : ∑ i : I, ‖u i‖ * ‖v i‖ ≤ vecL2Norm u * vecL2Norm v := by
    rw [vecL2Norm, vecL2Norm, ← Real.sqrt_mul (vecL2NormSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))
  have hu2 : vecL2Norm u ^ 2 = vecL2NormSq u := vecL2Norm_sq u
  have hv2 : vecL2Norm v ^ 2 = vecL2NormSq v := vecL2Norm_sq v
  nlinarith

theorem vecL2Norm_sum_le {ι I : Type*} [Fintype I] (s : Finset ι) (f : ι → I → ℂ) :
    vecL2Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecL2Norm (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [vecL2Norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecL2Norm_add_le (f a) (∑ b ∈ s, f b)).trans (add_le_add le_rfl ih)

private theorem matOpNorm_set_nonempty {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) :
    { r : ℝ | ∃ v : N → ℂ, vecL2Norm v ≤ 1 ∧ r = vecL2Norm (A.mulVec v) }.Nonempty :=
  ⟨0, 0, by simp [vecL2Norm_zero], by simp [Matrix.mulVec_zero, vecL2Norm_zero]⟩

private theorem vecL2Norm_mulVec_le_frob {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) (v : N → ℂ) :
    vecL2Norm (A.mulVec v) ≤ Real.sqrt (∑ i : M, ∑ j : N, ‖A i j‖ ^ 2) * vecL2Norm v := by
  rw [vecL2Norm, vecL2Norm, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold vecL2NormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(A.mulVec v) i‖ ≤ ∑ j : N, ‖A i j‖ * ‖v j‖ := by
    calc ‖∑ j : N, A i j * v j‖
        ≤ ∑ j : N, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j : N, ‖A i j‖ * ‖v j‖ := by simp
  have hnonneg : 0 ≤ ∑ j : N, ‖A i j‖ * ‖v j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : ‖(A.mulVec v) i‖ ^ 2 ≤ (∑ j : N, ‖A i j‖ * ‖v j‖) ^ 2 := by
    nlinarith [norm_nonneg ((A.mulVec v) i)]
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖))

private theorem matOpNorm_set_bddAbove {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) :
    BddAbove { r : ℝ | ∃ v : N → ℂ, vecL2Norm v ≤ 1 ∧ r = vecL2Norm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : M, ∑ j : N, ‖A i j‖ ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  calc vecL2Norm (A.mulVec v)
      ≤ Real.sqrt (∑ i : M, ∑ j : N, ‖A i j‖ ^ 2) * vecL2Norm v := vecL2Norm_mulVec_le_frob A v
    _ ≤ Real.sqrt (∑ i : M, ∑ j : N, ‖A i j‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑ i : M, ∑ j : N, ‖A i j‖ ^ 2) := mul_one _

public theorem matOpNorm_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) : 0 ≤ matOpNorm A := by
  refine le_csSup (matOpNorm_set_bddAbove A) ?_
  exact ⟨0, by simp [vecL2Norm_zero], by simp [Matrix.mulVec_zero, vecL2Norm_zero]⟩

public theorem matOpNorm_le_of_mulVec {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : N → ℂ, vecL2Norm (A.mulVec v) ≤ C * vecL2Norm v) :
    matOpNorm A ≤ C := by
  refine csSup_le (matOpNorm_set_nonempty A) ?_
  rintro r ⟨v, hv, rfl⟩
  calc vecL2Norm (A.mulVec v) ≤ C * vecL2Norm v := h v
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv hC
    _ = C := mul_one C

public theorem vecL2Norm_mulVec_le_matOpNorm {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) (v : N → ℂ) :
    vecL2Norm (A.mulVec v) ≤ matOpNorm A * vecL2Norm v := by
  by_cases hv : v = 0
  · subst hv; simp [Matrix.mulVec_zero, vecL2Norm_zero]
  · have hpos : 0 < vecL2Norm v :=
      lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hv))
    let c : ℂ := ((vecL2Norm v)⁻¹ : ℝ)
    let u : N → ℂ := c • v
    have hnorm_c : ‖c‖ = (vecL2Norm v)⁻¹ := by
      rw [show c = (((vecL2Norm v)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
    have hu : vecL2Norm u ≤ 1 := by
      rw [vecL2Norm_smul, hnorm_c, inv_mul_cancel₀ hpos.ne']
    have hmem : vecL2Norm (A.mulVec u) ≤ matOpNorm A :=
      le_csSup (matOpNorm_set_bddAbove A) ⟨u, hu, rfl⟩
    have hscale : vecL2Norm (A.mulVec u) = (vecL2Norm v)⁻¹ * vecL2Norm (A.mulVec v) := by
      rw [show A.mulVec u = c • A.mulVec v from Matrix.mulVec_smul A c v,
        vecL2Norm_smul, hnorm_c]
    rw [hscale] at hmem
    have hmul := mul_le_mul_of_nonneg_right hmem hpos.le
    have hleft : (vecL2Norm v)⁻¹ * vecL2Norm (A.mulVec v) * vecL2Norm v =
        vecL2Norm (A.mulVec v) := by
      field_simp [hpos.ne']
    linarith

public theorem matOpNorm_mul_le {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    (A : Matrix L M ℂ) (B : Matrix M N ℂ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  refine matOpNorm_le_of_mulVec (A * B)
    (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B)) fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  calc vecL2Norm (A.mulVec (B.mulVec v))
      ≤ matOpNorm A * vecL2Norm (B.mulVec v) := vecL2Norm_mulVec_le_matOpNorm A _
    _ ≤ matOpNorm A * (matOpNorm B * vecL2Norm v) :=
        mul_le_mul_of_nonneg_left (vecL2Norm_mulVec_le_matOpNorm B v) (matOpNorm_nonneg A)
    _ = (matOpNorm A * matOpNorm B) * vecL2Norm v := (mul_assoc _ _ _).symm

public theorem matOpNorm_smul {M N : Type*} [Fintype M] [Fintype N]
    (c : ℂ) (A : Matrix M N ℂ) :
    matOpNorm (c • A) = ‖c‖ * matOpNorm A := by
  apply le_antisymm
  · refine matOpNorm_le_of_mulVec (c • A) (mul_nonneg (norm_nonneg c) (matOpNorm_nonneg A)) fun v => ?_
    rw [Matrix.smul_mulVec, vecL2Norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (vecL2Norm_mulVec_le_matOpNorm A v) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [matOpNorm_nonneg]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h1 : matOpNorm A ≤ ‖c⁻¹‖ * matOpNorm (c • A) := by
        refine matOpNorm_le_of_mulVec A (mul_nonneg (norm_nonneg _) (matOpNorm_nonneg _)) fun v => ?_
        have hEq : A.mulVec v = c⁻¹ • (c • A).mulVec v := by
          rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [hEq, vecL2Norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (vecL2Norm_mulVec_le_matOpNorm (c • A) v) (norm_nonneg _)
      rw [norm_inv] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hright : ‖c‖ * (‖c‖⁻¹ * matOpNorm (c • A)) = matOpNorm (c • A) := by
        field_simp [hpos.ne']
      linarith

private theorem vecL2NormSq_unitary_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (v : I → ℂ) :
    vecL2NormSq (U.mulVec v) = vecL2NormSq v := by
  rw [vecL2NormSq_mulVec_eq_re_dotProduct, hU, Matrix.one_mulVec, ← vecL2NormSq_eq_re_dotProduct]

private theorem hermitian_spectral_quad {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) (v : I → ℂ) :
    let U : Matrix I I ℂ := (hH.eigenvectorUnitary : Matrix I I ℂ)
    let w : I → ℂ := Uᴴ.mulVec v
    vecL2NormSq w = vecL2NormSq v ∧
    (star v ⬝ᵥ H.mulVec v).re = ∑ i : I, hH.eigenvalues i * ‖w i‖ ^ 2 ∧
    vecL2NormSq (H.mulVec v) = ∑ i : I, (hH.eigenvalues i) ^ 2 * ‖w i‖ ^ 2 := by
  intro U w
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ :=
    hH.spectral_theorem
  have hw_norm : vecL2NormSq w = vecL2NormSq v := by
    simpa [w, Matrix.conjTranspose_conjTranspose] using
      vecL2NormSq_unitary_mulVec Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hU_mul) v
  have hHv : H.mulVec v = U.mulVec ((Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).mulVec w) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hquad : (star v ⬝ᵥ H.mulVec v).re = ∑ i : I, hH.eigenvalues i * ‖w i‖ ^ 2 := by
    rw [hHv]
    have hdot : star v ⬝ᵥ U.mulVec ((Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).mulVec w) =
        star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).mulVec w := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      funext j
      simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (w i) * ((hH.eigenvalues i : ℂ) * w i) =
        ((hH.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm]
      have hwc : star (w i) * w i = ((Complex.normSq (w i) : ℝ) : ℂ) := by
        simpa [mul_comm] using Complex.mul_conj (w i)
      calc star (w i) * ((hH.eigenvalues i : ℂ) * w i)
          = (hH.eigenvalues i : ℂ) * (star (w i) * w i) := by ring
        _ = (hH.eigenvalues i : ℂ) * ((Complex.normSq (w i) : ℝ) : ℂ) := by rw [hwc]
        _ = ((hH.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hnormHv : vecL2NormSq (H.mulVec v) = ∑ i : I, (hH.eigenvalues i) ^ 2 * ‖w i‖ ^ 2 := by
    rw [hHv, vecL2NormSq_unitary_mulVec U hU_mul']
    simp only [vecL2NormSq, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  exact ⟨hw_norm, hquad, hnormHv⟩

public theorem hermitian_matOpNorm_le_iff {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) {C : ℝ} (hC : 0 ≤ C) :
    matOpNorm H ≤ C ↔ ∀ v : I → ℂ, |(star v ⬝ᵥ H.mulVec v).re| ≤ C * vecL2NormSq v := by
  constructor
  · intro hle v
    have h1 : |(star v ⬝ᵥ H.mulVec v).re| ≤ ‖star v ⬝ᵥ H.mulVec v‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖star v ⬝ᵥ H.mulVec v‖ ≤ vecL2Norm v * vecL2Norm (H.mulVec v) :=
      abs_re_dotProduct_le v (H.mulVec v)
    have h3 : vecL2Norm (H.mulVec v) ≤ C * vecL2Norm v :=
      (vecL2Norm_mulVec_le_matOpNorm H v).trans (mul_le_mul_of_nonneg_right hle (vecL2Norm_nonneg v))
    calc |(star v ⬝ᵥ H.mulVec v).re|
        ≤ vecL2Norm v * vecL2Norm (H.mulVec v) := h1.trans h2
      _ ≤ vecL2Norm v * (C * vecL2Norm v) := mul_le_mul_of_nonneg_left h3 (vecL2Norm_nonneg v)
      _ = C * vecL2Norm v ^ 2 := by ring
      _ = C * vecL2NormSq v := by rw [vecL2Norm_sq]
  · intro hquad
    have heig : ∀ i : I, |hH.eigenvalues i| ≤ C := by
      intro i
      let U : Matrix I I ℂ := (hH.eigenvectorUnitary : Matrix I I ℂ)
      let e : I → ℂ := Pi.single i 1
      let v : I → ℂ := U.mulVec e
      have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hw : Uᴴ.mulVec v = e := by
        simp [v, Matrix.mulVec_mulVec, hU_mul']
      have hsp := hermitian_spectral_quad hH v
      have hqv : (star v ⬝ᵥ H.mulVec v).re = hH.eigenvalues i := by
        have h1 := hsp.2.1
        simp only [U, hw] at h1
        rw [h1]
        have hsum : ∑ j : I, hH.eigenvalues j * ‖e j‖ ^ 2 = hH.eigenvalues i := by
          rw [Finset.sum_eq_single i]
          · simp [e]
          · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hsum
      have hnv : vecL2NormSq v = 1 := by
        have h1 := hsp.1
        simp only [U, hw] at h1
        rw [← h1]
        unfold vecL2NormSq
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hbi := hquad v
      rw [hqv, hnv, mul_one] at hbi
      exact hbi
    refine matOpNorm_le_of_mulVec H hC fun v => ?_
    have hsp := hermitian_spectral_quad hH v
    rw [vecL2Norm, vecL2Norm]
    have hsq : vecL2NormSq (H.mulVec v) ≤ C ^ 2 * vecL2NormSq v := by
      rw [hsp.2.2, ← hsp.1, vecL2NormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hli : (hH.eigenvalues i) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (hH.eigenvalues i)]) (heig i)
      exact mul_le_mul_of_nonneg_right hli (sq_nonneg _)
    calc Real.sqrt (vecL2NormSq (H.mulVec v))
        ≤ Real.sqrt (C ^ 2 * vecL2NormSq v) := Real.sqrt_le_sqrt hsq
      _ = C * Real.sqrt (vecL2NormSq v) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

public theorem matOpNorm_inv_le_of_lower_bound {I : Type*} [Fintype I] [DecidableEq I]
    {G : Matrix I I ℂ} (hG : G.IsHermitian) {μ : ℝ} (hμ : 0 < μ)
    (hlow : ∀ v : I → ℂ, μ * vecL2NormSq v ≤ (star v ⬝ᵥ G.mulVec v).re) :
    G.PosDef ∧ IsUnit G.det ∧ G⁻¹ * G = 1 ∧ G * G⁻¹ = 1 ∧ matOpNorm G⁻¹ ≤ μ⁻¹ := by
  have hpd : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG, fun v hv => ?_⟩
    have hpos : 0 < vecL2NormSq v :=
      lt_of_le_of_ne (vecL2NormSq_nonneg v) (Ne.symm (mt vecL2NormSq_eq_zero_iff.mp hv))
    have hre : 0 < (star v ⬝ᵥ G.mulVec v).re :=
      lt_of_lt_of_le (mul_pos hμ hpos) (hlow v)
    have him : (star v ⬝ᵥ G.mulVec v).im = 0 := by
      have hstar : star (star v ⬝ᵥ G.mulVec v) = star v ⬝ᵥ G.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : star (G j i) = G i j := by
          have := congr_fun (congr_fun hG.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hij]; ring
      have hconj := congr_arg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    rw [Complex.lt_def]
    exact ⟨hre, him.symm⟩
  have hdet_ne : G.det ≠ 0 := by
    have hne : ∀ v : I → ℂ, v ≠ 0 → G.mulVec v ≠ 0 := by
      intro v hv hzv
      have hpos : 0 < vecL2NormSq v :=
        lt_of_le_of_ne (vecL2NormSq_nonneg v) (Ne.symm (mt vecL2NormSq_eq_zero_iff.mp hv))
      have hl := hlow v
      rw [hzv, dotProduct_zero, Complex.zero_re] at hl
      linarith [mul_pos hμ hpos]
    intro hd
    obtain ⟨v, hv, hzv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := G)).mpr hd
    exact hne v hv hzv
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hinvL : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hunit
  have hinvR : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have hop : matOpNorm G⁻¹ ≤ μ⁻¹ := by
    refine matOpNorm_le_of_mulVec G⁻¹ (inv_nonneg.mpr hμ.le) fun w => ?_
    let v : I → ℂ := G⁻¹.mulVec w
    have hGv : G.mulVec v = w := by
      simp [v, Matrix.mulVec_mulVec, hinvR]
    have h1 : μ * vecL2NormSq v ≤ (star v ⬝ᵥ w).re := by
      simpa [hGv] using hlow v
    have h2 : (star v ⬝ᵥ w).re ≤ vecL2Norm v * vecL2Norm w :=
      (Complex.re_le_norm _).trans (abs_re_dotProduct_le v w)
    have h3 : μ * vecL2Norm v ^ 2 ≤ vecL2Norm v * vecL2Norm w := by
      rw [vecL2Norm_sq]; exact h1.trans h2
    by_cases hv0 : vecL2Norm v = 0
    · simp only [v] at hv0 ⊢
      rw [hv0]
      exact mul_nonneg (inv_nonneg.mpr hμ.le) (vecL2Norm_nonneg w)
    · have hvpos : 0 < vecL2Norm v := lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm hv0)
      have hdiv : μ * vecL2Norm v ≤ vecL2Norm w := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hμ.le)
      have hleft : μ⁻¹ * (μ * vecL2Norm v) = vecL2Norm v := by field_simp [hμ.ne']
      linarith
  exact ⟨hpd, hunit, hinvL, hinvR, hop⟩

end VectorAndOperatorNorms

/-! ## Section 2: Induced Semi-Norms & Parseval's Theorem (Defs. 1, 3, 4, 6; Lemma 5) -/

section InducedSeminorms

/-- Boundedness condition on a set of observables `𝒪`: uniform entrywise bound
(satisfied by all finite sets and by `{O | ‖O‖_∞ ≤ 1}`). -/
public def IsBoundedObsSet {d : ℕ} (Observe : Set (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  Observe.Nonempty ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ O ∈ Observe, ∀ i j : Fin d, ‖O i j‖ ≤ B

/-- Induced semi-norm `‖X‖_𝒪 = sup_{O ∈ 𝒪} |Tr[O X]|` (Definition 1, Eq. 18–19). -/
public noncomputable def inducedNorm {d : ℕ} (Observe : Set (Matrix (Fin d) (Fin d) ℂ))
    (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ O ∈ Observe, r = ‖(O * X).trace‖ }

/-- Induced `ℓ₁` semi-norm `|||X|||_{𝒪,1} = sup_{O ∈ 𝒪} ∑_i |Tr[O X_i]|`
(Definition 4, Eq. 26 for `p = 1`). -/
public noncomputable def inducedVecOne {d : ℕ} {I : Type*} [Fintype I]
    (Observe : Set (Matrix (Fin d) (Fin d) ℂ)) (X : I → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ O ∈ Observe, r = vecL1Norm (fun i => (O * X i).trace) }

/-- Induced `ℓ₂` semi-norm `|||X|||_{𝒪,2} = sup_{O ∈ 𝒪} (∑_i |Tr[O X_i]|²)^{1/2}`
(Definition 4, Eq. 26–27 for `p = 2`). -/
public noncomputable def inducedVecTwo {d : ℕ} {I : Type*} [Fintype I]
    (Observe : Set (Matrix (Fin d) (Fin d) ℂ)) (X : I → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ O ∈ Observe, r = vecL2Norm (fun i => (O * X i).trace) }

/-- Induced `L²(μ)` function semi-norm `|||X(·)|||_{𝒪,2} = sup_{O ∈ 𝒪} (∫ |Tr[O X(x)]|² dμ)^{1/2}`
(Definition 3, Eqs. 23–25 for `p = 2`). -/
public noncomputable def inducedFunL2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Observe : Set (Matrix (Fin d) (Fin d) ℂ))
    (X : Ω → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ O ∈ Observe, r = Real.sqrt (∫ x, ‖(O * X x).trace‖ ^ 2 ∂μ) }

/-- Action of a scalar matrix `A` on an operator-valued vector `X`: `(AX)_i = ∑_j A_{ij} X_j`
(Eq. 29). -/
public def opVecMul {d : ℕ} {M N : Type*} [Fintype N]
    (A : Matrix M N ℂ) (X : N → Matrix (Fin d) (Fin d) ℂ) :
    M → Matrix (Fin d) (Fin d) ℂ :=
  fun i => ∑ j : N, A i j • X j

private theorem norm_trace_mul_le_of_entry_bound {d : ℕ} {O X : Matrix (Fin d) (Fin d) ℂ}
    {B : ℝ} (hO : ∀ i j, ‖O i j‖ ≤ B) :
    ‖(O * X).trace‖ ≤ B * ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ := by
  calc ‖(O * X).trace‖
      = ‖∑ i : Fin d, ∑ j : Fin d, O i j * X j i‖ := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ ≤ ∑ i : Fin d, ‖∑ j : Fin d, O i j * X j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖O i j * X j i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, B * ‖X j i‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hO i j) (norm_nonneg _)
    _ = B * ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ := by
        simp [Finset.mul_sum]

private theorem inducedNorm_bddAbove {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) (X : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { r : ℝ | ∃ O ∈ Observe, r = ‖(O * X).trace‖ } := by
  rcases hObs with ⟨_, B, _, hbound⟩
  refine ⟨B * ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖, ?_⟩
  rintro r ⟨O, hO, rfl⟩
  exact norm_trace_mul_le_of_entry_bound (hbound O hO)

private theorem inducedVecOne_bddAbove {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X : I → Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { r : ℝ | ∃ O ∈ Observe, r = vecL1Norm (fun i => (O * X i).trace) } := by
  rcases hObs with ⟨_, B, _, hbound⟩
  refine ⟨∑ k : I, B * ∑ i : Fin d, ∑ j : Fin d, ‖X k j i‖, ?_⟩
  rintro r ⟨O, hO, rfl⟩
  exact Finset.sum_le_sum fun k _ => norm_trace_mul_le_of_entry_bound (hbound O hO)

private theorem inducedVecTwo_bddAbove {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X : I → Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { r : ℝ | ∃ O ∈ Observe, r = vecL2Norm (fun i => (O * X i).trace) } := by
  rcases hObs with ⟨_, B, _, hbound⟩
  refine ⟨∑ k : I, B * ∑ i : Fin d, ∑ j : Fin d, ‖X k j i‖, ?_⟩
  rintro r ⟨O, hO, rfl⟩
  exact (vecL2Norm_le_vecL1Norm _).trans
    (Finset.sum_le_sum fun k _ => norm_trace_mul_le_of_entry_bound (hbound O hO))

public theorem inducedNorm_nonneg {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) (X : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ inducedNorm Observe X := by
  rcases hObs.1 with ⟨O, hO⟩
  exact (norm_nonneg _).trans (le_csSup (inducedNorm_bddAbove hObs X) ⟨O, hO, rfl⟩)

public theorem inducedNorm_zero {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) :
    inducedNorm Observe 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨0, O, hO, by simp⟩) ?_
    rintro r ⟨O, _, rfl⟩; simp
  · exact inducedNorm_nonneg hObs 0

public theorem inducedNorm_smul {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    inducedNorm Observe (c • X) = ‖c‖ * inducedNorm Observe X := by
  apply le_antisymm
  · refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, hO, rfl⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (inducedNorm_bddAbove hObs X) ⟨O, hO, rfl⟩) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [inducedNorm_zero hObs]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h1 : inducedNorm Observe X ≤ ‖c‖⁻¹ * inducedNorm Observe (c • X) := by
        refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
        rintro r ⟨O, hO, rfl⟩
        have hmem : ‖(O * (c • X)).trace‖ ≤ inducedNorm Observe (c • X) :=
          le_csSup (inducedNorm_bddAbove hObs (c • X)) ⟨O, hO, rfl⟩
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul] at hmem
        have hmul := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hpos.le)
        have hleft : ‖c‖⁻¹ * (‖c‖ * ‖(O * X).trace‖) = ‖(O * X).trace‖ := by
          field_simp [hpos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hright : ‖c‖ * (‖c‖⁻¹ * inducedNorm Observe (c • X)) = inducedNorm Observe (c • X) := by
        field_simp [hpos.ne']
      linarith

public theorem inducedNorm_add_le {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    inducedNorm Observe (X + Y) ≤ inducedNorm Observe X + inducedNorm Observe Y := by
  refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
  rintro r ⟨O, hO, rfl⟩
  rw [Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (le_csSup (inducedNorm_bddAbove hObs X) ⟨O, hO, rfl⟩)
    (le_csSup (inducedNorm_bddAbove hObs Y) ⟨O, hO, rfl⟩))

public theorem norm_trace_le_inducedNorm {d : ℕ} {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hObs : IsBoundedObsSet Observe) {O : Matrix (Fin d) (Fin d) ℂ} (hO : O ∈ Observe)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖(O * X).trace‖ ≤ inducedNorm Observe X :=
  le_csSup (inducedNorm_bddAbove hObs X) ⟨O, hO, rfl⟩

public theorem inducedVecOne_nonneg {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X : I → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ inducedVecOne Observe X := by
  rcases hObs.1 with ⟨O, hO⟩
  exact (vecL1Norm_nonneg _).trans (le_csSup (inducedVecOne_bddAbove hObs X) ⟨O, hO, rfl⟩)

public theorem inducedVecTwo_nonneg {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X : I → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ inducedVecTwo Observe X := by
  rcases hObs.1 with ⟨O, hO⟩
  exact (vecL2Norm_nonneg _).trans (le_csSup (inducedVecTwo_bddAbove hObs X) ⟨O, hO, rfl⟩)

public theorem inducedVecTwo_add_le {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X Y : I → Matrix (Fin d) (Fin d) ℂ) :
    inducedVecTwo Observe (X + Y) ≤ inducedVecTwo Observe X + inducedVecTwo Observe Y := by
  refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
  rintro r ⟨O, hO, rfl⟩
  have hfun : (fun i => (O * (X + Y) i).trace) =
      (fun i => (O * X i).trace) + (fun i => (O * Y i).trace) := by
    funext i; simp [Matrix.mul_add, Matrix.trace_add]
  rw [hfun]
  exact (vecL2Norm_add_le _ _).trans (add_le_add
    (le_csSup (inducedVecTwo_bddAbove hObs X) ⟨O, hO, rfl⟩)
    (le_csSup (inducedVecTwo_bddAbove hObs Y) ⟨O, hO, rfl⟩))

public theorem inducedVecTwo_neg {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)}
    (X : I → Matrix (Fin d) (Fin d) ℂ) :
    inducedVecTwo Observe (-X) = inducedVecTwo Observe X := by
  unfold inducedVecTwo
  congr 1
  ext r
  constructor <;> (rintro ⟨O, hO, rfl⟩; refine ⟨O, hO, ?_⟩)
  · have hfun : (fun i => (O * (-X) i).trace) = -(fun i => (O * X i).trace) := by
      funext i; simp [Matrix.trace_neg]
    rw [hfun, vecL2Norm_neg]
  · have hfun : (fun i => (O * (-X) i).trace) = -(fun i => (O * X i).trace) := by
      funext i; simp [Matrix.trace_neg]
    rw [hfun, vecL2Norm_neg]

public theorem inducedVecTwo_sub_le {d : ℕ} {I : Type*} [Fintype I]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (X Y : I → Matrix (Fin d) (Fin d) ℂ) :
    inducedVecTwo Observe (X - Y) ≤ inducedVecTwo Observe X + inducedVecTwo Observe Y := by
  rw [sub_eq_add_neg]
  exact (inducedVecTwo_add_le hObs X (-Y)).trans_eq (by rw [inducedVecTwo_neg])

/-- **Submultiplicativity of the induced `ℓ₂` semi-norm (Sec. III, Eq. 30, p. 6)**:
`|||A X|||_{𝒪,2} ≤ ‖A‖_{2→2} |||X|||_{𝒪,2}`. -/
public theorem inducedVecTwo_opVecMul_le {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (A : Matrix M N ℂ) (X : N → Matrix (Fin d) (Fin d) ℂ) :
    inducedVecTwo Observe (opVecMul A X) ≤ matOpNorm A * inducedVecTwo Observe X := by
  refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
  rintro r ⟨O, hO, rfl⟩
  have hlin : (fun i => (O * opVecMul A X i).trace) = A.mulVec (fun j => (O * X j).trace) := by
    funext i
    simp [opVecMul, Matrix.mulVec, dotProduct, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_smul]
  rw [hlin]
  exact (vecL2Norm_mulVec_le_matOpNorm A _).trans
    (mul_le_mul_of_nonneg_left
      (le_csSup (inducedVecTwo_bddAbove hObs X) ⟨O, hO, rfl⟩) (matOpNorm_nonneg A))

/-- **Lemma 5 (Parseval's theorem for induced norms, Sec. III, Eqs. 32 & 39, p. 6)**:
For any measure space `(Ω, μ)` and any finite `L²(μ)`-orthonormal basis `{φ_k}_{k ∈ Λ}`,
the induced `L²(μ)` function semi-norm of `X(x) = ∑_k φ_k(x) α_k` equals the induced `ℓ₂`
vector semi-norm `|||α|||_{𝒪,2}`, and truncating to `S ⊆ Λ` yields
`|||X - X_S|||_{𝒪,2} = |||α_{S̄}|||_{𝒪,2}`. -/
public theorem parseval_induced_norm_lemma5 {d : ℕ} {Ω Λ : Type*}
    [MeasurableSpace Ω] [Fintype Λ] [DecidableEq Λ]
    (μ : Measure Ω) (Observe : Set (Matrix (Fin d) (Fin d) ℂ))
    (φ : Λ → Ω → ℂ)
    (hint : ∀ j k : Λ, Integrable (fun x => star (φ j x) * φ k x) μ)
    (horth : ∀ j k : Λ, ∫ x, star (φ j x) * φ k x ∂μ = if j = k then 1 else 0)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ) (S : Finset Λ) :
    let X : Ω → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ k : Λ, φ k x • α k
    let XS : Ω → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ k ∈ S, φ k x • α k
    let αSbar : Λ → Matrix (Fin d) (Fin d) ℂ := fun k => if k ∈ S then 0 else α k
    inducedFunL2 μ Observe X = inducedVecTwo Observe α ∧
    inducedFunL2 μ Observe (fun x => X x - XS x) = inducedVecTwo Observe αSbar := by
  intro X XS αSbar
  have hparseval : ∀ (β : Λ → Matrix (Fin d) (Fin d) ℂ) (O : Matrix (Fin d) (Fin d) ℂ),
      Real.sqrt (∫ x, ‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2 ∂μ) =
        vecL2Norm (fun k => (O * β k).trace) := by
    intro β O
    let c : Λ → ℂ := fun k => (O * β k).trace
    have hpt : ∀ x : Ω, ((‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Λ, ∑ k : Λ, (star (c j) * c k) * (star (φ j x) * φ k x) := by
      intro x
      have htr : (O * ∑ k : Λ, φ k x • β k).trace = ∑ k : Λ, φ k x * c k := by
        simp [c, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul]
      rw [htr, Complex.sq_norm]
      have hsq : ((Complex.normSq (∑ k : Λ, φ k x * c k) : ℝ) : ℂ) =
          star (∑ j : Λ, φ j x * c j) * (∑ k : Λ, φ k x * c k) := by
        simpa [mul_comm] using (Complex.mul_conj (∑ k : Λ, φ k x * c k)).symm
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul']
      ring
    have hint_term : ∀ j k : Λ,
        Integrable (fun x => (star (c j) * c k) * (star (φ j x) * φ k x)) μ :=
      fun j k => (hint j k).const_mul _
    have hint_C : ∫ x, ((‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((vecL2NormSq c : ℝ) : ℂ) := by
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ (fun j _ =>
        integrable_finsetSum Finset.univ (fun k _ => hint_term j k))]
      calc ∑ j : Λ, ∫ x, ∑ k : Λ, (star (c j) * c k) * (star (φ j x) * φ k x) ∂μ
          = ∑ j : Λ, ∑ k : Λ, ∫ x, (star (c j) * c k) * (star (φ j x) * φ k x) ∂μ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact integral_finsetSum Finset.univ (fun k _ => hint_term j k)
        _ = ∑ j : Λ, ∑ k : Λ, (star (c j) * c k) * (if j = k then (1 : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [integral_const_mul, horth j k]
        _ = ∑ j : Λ, star (c j) * c j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [Ne.symm hkj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
        _ = ((vecL2NormSq c : ℝ) : ℂ) := by
              simp only [vecL2NormSq, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Complex.sq_norm]
              simpa [mul_comm] using Complex.mul_conj (c j)
    have hreal : ∫ x, ‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2 ∂μ = vecL2NormSq c := by
      have hof : ((∫ x, ‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2 ∂μ : ℝ) : ℂ) =
          ((vecL2NormSq c : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (μ := μ)
          (f := fun x => ‖(O * ∑ k : Λ, φ k x • β k).trace‖ ^ 2)).symm.trans hint_C
      exact Complex.ofReal_injective hof
    rw [hreal, vecL2Norm]
  constructor
  · unfold inducedFunL2 inducedVecTwo
    congr 1; ext r
    constructor
    · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, hparseval α O⟩
    · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, (hparseval α O).symm⟩
  · have hdiff : ∀ x : Ω, X x - XS x = ∑ k : Λ, φ k x • αSbar k := by
      intro x
      have hsum : ∑ k : Λ, φ k x • α k =
          (∑ k ∈ S, φ k x • α k) + ∑ k ∈ Sᶜ, φ k x • α k :=
        (Finset.sum_add_sum_compl S (fun k => φ k x • α k)).symm
      have hbar : ∑ k : Λ, φ k x • αSbar k = ∑ k ∈ Sᶜ, φ k x • α k := by
        rw [← Finset.sum_add_sum_compl S (fun k => φ k x • αSbar k)]
        have h1 : ∑ k ∈ S, φ k x • αSbar k = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [αSbar, hk]
        have h2 : ∑ k ∈ Sᶜ, φ k x • αSbar k = ∑ k ∈ Sᶜ, φ k x • α k :=
          Finset.sum_congr rfl fun k hk => by simp [αSbar, Finset.mem_compl.mp hk]
        rw [h1, zero_add, h2]
      dsimp only [X, XS]
      rw [hsum, hbar, add_sub_cancel_left]
    simp_rw [hdiff]
    unfold inducedFunL2 inducedVecTwo
    congr 1; ext r
    constructor
    · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, hparseval αSbar O⟩
    · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, (hparseval αSbar O).symm⟩

end InducedSeminorms

/-! ## Section 3: RIP Equivalence, Cross-Gram, Spillover & Noise Amplification -/

section RIPAndSpillover

/-- Support of a complex vector `v : Λ → ℂ`. -/
public noncomputable def vecSupport {Λ : Type*} [Fintype Λ] (v : Λ → ℂ) : Finset Λ :=
  Finset.univ.filter fun k => v k ≠ 0

/-- Restricted Isometry Property (Definition 7, Eq. 51, p. 8):
`(1 - Δ) ‖v‖₂² ≤ ‖A v‖₂² ≤ (1 + Δ) ‖v‖₂²` for all `s`-sparse vectors `v`. -/
public def HasRIP {M Λ : Type*} [Fintype M] [Fintype Λ]
    (A : Matrix M Λ ℂ) (s : ℕ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ v : Λ → ℂ, (vecSupport v).card ≤ s →
    (1 - Δ) * vecL2NormSq v ≤ vecL2NormSq (A.mulVec v) ∧
    vecL2NormSq (A.mulVec v) ≤ (1 + Δ) * vecL2NormSq v

/-- Column restriction `A_S : Matrix M S ℂ` of `A` to index subset `S`. -/
public def colRestrict {M Λ : Type*} (A : Matrix M Λ ℂ) (S : Finset Λ) : Matrix M S ℂ :=
  fun i j => A i j.1

/-- Zero-extension of a vector `u : S → ℂ` to `Λ → ℂ`. -/
public def extendByZero {Λ : Type*} [DecidableEq Λ] (S : Finset Λ) (u : S → ℂ) : Λ → ℂ :=
  fun k => if hk : k ∈ S then u ⟨k, hk⟩ else 0

/-- Left pseudoinverse `A_S^+ = (A_Sᴴ A_S)⁻¹ A_Sᴴ` (Eq. 45). -/
public noncomputable def colPinv {M Λ : Type*} [Fintype M] [DecidableEq Λ]
    (A : Matrix M Λ ℂ) (S : Finset Λ) : Matrix S M ℂ :=
  ((colRestrict A S)ᴴ * colRestrict A S)⁻¹ * (colRestrict A S)ᴴ

theorem hasRIP_mono_s {M Λ : Type*} [Fintype M] [Fintype Λ]
    {A : Matrix M Λ ℂ} {s₁ s₂ : ℕ} {Δ : ℝ} (hs : s₁ ≤ s₂) (h : HasRIP A s₂ Δ) :
    HasRIP A s₁ Δ :=
  ⟨h.1, fun v hv => h.2 v (hv.trans hs)⟩

private theorem vecL2NormSq_extendByZero {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (S : Finset Λ) (u : S → ℂ) :
    vecL2NormSq (extendByZero S u) = vecL2NormSq u := by
  unfold vecL2NormSq
  rw [← Finset.sum_add_sum_compl S]
  have hcompl : ∑ k ∈ Sᶜ, ‖extendByZero S u k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [extendByZero, Finset.mem_compl.mp hk]
  rw [hcompl, add_zero]
  rw [← Finset.sum_attach S (fun k => ‖extendByZero S u k‖ ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [extendByZero, k.2]

private theorem mulVec_extendByZero {M Λ : Type*} [Fintype M] [Fintype Λ] [DecidableEq Λ]
    (A : Matrix M Λ ℂ) (S : Finset Λ) (u : S → ℂ) :
    A.mulVec (extendByZero S u) = (colRestrict A S).mulVec u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, colRestrict]
  rw [← Finset.sum_add_sum_compl S]
  have hcompl : ∑ k ∈ Sᶜ, A i k * extendByZero S u k = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [extendByZero, Finset.mem_compl.mp hk]
  rw [hcompl, add_zero]
  rw [← Finset.sum_attach S (fun k => A i k * extendByZero S u k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [extendByZero, k.2]

private theorem vecSupport_extendByZero_subset {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (S : Finset Λ) (u : S → ℂ) :
    vecSupport (extendByZero S u) ⊆ S := by
  intro k hk
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  by_contra hnot
  exact hk (by simp [extendByZero, hnot])

/-- **Definition 7 & Eq. (51) (RIP operator-norm equivalence, p. 8)**:
`A` satisfies RIP of order `s` with constant `Δ` if and only if `0 ≤ Δ` and for every
`S ⊆ Λ` with `|S| ≤ s`, `‖I_S - A_Sᴴ A_S‖_{2→2} ≤ Δ`. -/
public theorem rip_iff_submatrix_gram_opNorm {M Λ : Type*} [Fintype M] [Fintype Λ] [DecidableEq Λ]
    (A : Matrix M Λ ℂ) (s : ℕ) (Δ : ℝ) :
    HasRIP A s Δ ↔
      0 ≤ Δ ∧ ∀ S : Finset Λ, S.card ≤ s →
        matOpNorm ((1 : Matrix S S ℂ) - (colRestrict A S)ᴴ * colRestrict A S) ≤ Δ := by
  have hquad_id : ∀ (S : Finset Λ) (u : S → ℂ),
      (star u ⬝ᵥ ((1 : Matrix S S ℂ) - (colRestrict A S)ᴴ * colRestrict A S).mulVec u).re =
        vecL2NormSq u - vecL2NormSq ((colRestrict A S).mulVec u) := by
    intro S u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      ← vecL2NormSq_eq_re_dotProduct, ← vecL2NormSq_mulVec_eq_re_dotProduct]
  have hHerm : ∀ S : Finset Λ,
      ((1 : Matrix S S ℂ) - (colRestrict A S)ᴴ * colRestrict A S).IsHermitian := by
    intro S
    exact Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  constructor
  · rintro ⟨hΔ, hrip⟩
    refine ⟨hΔ, fun S hS => ?_⟩
    rw [hermitian_matOpNorm_le_iff (hHerm S) hΔ]
    intro u
    rw [hquad_id S u]
    have hcard : (vecSupport (extendByZero S u)).card ≤ s :=
      (Finset.card_le_card (vecSupport_extendByZero_subset S u)).trans hS
    have hbounds := hrip (extendByZero S u) hcard
    rw [vecL2NormSq_extendByZero, mulVec_extendByZero] at hbounds
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨hΔ, hop⟩
    refine ⟨hΔ, fun v hv => ?_⟩
    let S : Finset Λ := vecSupport v
    let u : S → ℂ := fun k => v k.1
    have hv_eq : extendByZero S u = v := by
      funext k
      by_cases hk : k ∈ S
      · simp [extendByZero, u, hk]
      · have h0 : v k = 0 := by
          by_contra hne
          exact hk (by simp [S, vecSupport, hne])
        simp [extendByZero, hk, h0]
    have hle := (hermitian_matOpNorm_le_iff (hHerm S) hΔ).mp (hop S hv) u
    rw [hquad_id S u, abs_le] at hle
    have hnorm : vecL2NormSq v = vecL2NormSq u := by
      rw [← hv_eq, vecL2NormSq_extendByZero]
    have hmul : A.mulVec v = (colRestrict A S).mulVec u := by
      rw [← hv_eq, mulVec_extendByZero]
    rw [hnorm, hmul]
    constructor <;> linarith

/-- **Lemma A.1 (Proposition 6.3 of Foucart–Rauhut; Appendix A, Eq. A1, p. 25)**:
If `A` has RIP of order `2s` with constant `Δ` and `S, S'` are disjoint with `|S|, |S'| ≤ s`,
then `‖A_Sᴴ A_{S'}‖_{2→2} ≤ Δ`. -/
public theorem disjoint_cross_gram_opNorm_lemmaA1 {M Λ : Type*}
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {A : Matrix M Λ ℂ} {s : ℕ} {Δ : ℝ} (hRIP : HasRIP A (2 * s) Δ)
    {S S' : Finset Λ} (hdisj : Disjoint S S') (hS : S.card ≤ s) (hS' : S'.card ≤ s) :
    matOpNorm ((colRestrict A S)ᴴ * colRestrict A S') ≤ Δ := by
  refine matOpNorm_le_of_mulVec _ hRIP.1 fun w => ?_
  let B : Matrix S S' ℂ := (colRestrict A S)ᴴ * colRestrict A S'
  by_cases hBw : B.mulVec w = 0
  · rw [hBw, vecL2Norm_zero]
    exact mul_nonneg hRIP.1 (vecL2Norm_nonneg w)
  · by_cases hw0 : w = 0
    · subst hw0; simp [Matrix.mulVec_zero, vecL2Norm_zero]
    · have hw_pos : 0 < vecL2Norm w :=
        lt_of_le_of_ne (vecL2Norm_nonneg w) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hw0))
      have hBw_pos : 0 < vecL2Norm (B.mulVec w) :=
        lt_of_le_of_ne (vecL2Norm_nonneg _) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hBw))
      let u0 : S → ℂ := ((vecL2Norm (B.mulVec w))⁻¹ : ℂ) • B.mulVec w
      let w0 : S' → ℂ := ((vecL2Norm w)⁻¹ : ℂ) • w
      have hu0_sq : vecL2NormSq u0 = 1 := by
        rw [vecL2NormSq_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hBw_pos, ← vecL2Norm_sq]
        field_simp [hBw_pos.ne']
      have hw0_sq : vecL2NormSq w0 = 1 := by
        rw [vecL2NormSq_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hw_pos, ← vecL2Norm_sq]
        field_simp [hw_pos.ne']
      let x : Λ → ℂ := extendByZero S u0
      let y : Λ → ℂ := extendByZero S' w0
      have hxy_orth : ∀ k : Λ, star (x k) * y k = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hk' : k ∉ S' := Finset.disjoint_left.mp hdisj hk
          simp [x, y, extendByZero, hk']
        · simp [x, extendByZero, hk]
      have hnorm_pm : ∀ (sgn : ℂ), ‖sgn‖ = 1 →
          vecL2NormSq (x + sgn • y) = 2 := by
        intro sgn hsgn
        rw [vecL2NormSq_eq_re_dotProduct]
        have hdot : star (x + sgn • y) ⬝ᵥ (x + sgn • y) =
            (star x ⬝ᵥ x) + (star (sgn • y) ⬝ᵥ (sgn • y)) := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.star_apply, star_add,
            smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
          have hcross1 : ∑ k : Λ, star (x k) * (sgn * y k) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              calc star (x k) * (sgn * y k) = sgn * (star (x k) * y k) := by ring
                _ = 0 := by rw [hxy_orth k, mul_zero]
          have hcross2 : ∑ k : Λ, star (sgn * y k) * x k = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have hstar0 : star (y k) * x k = 0 := by
                have h := congr_arg star (hxy_orth k)
                simpa [star_mul', mul_comm] using h
              calc star (sgn * y k) * x k = star sgn * (star (y k) * x k) := by
                    rw [star_mul']; ring
                _ = 0 := by rw [hstar0, mul_zero]
          rw [hcross1, hcross2]; ring
        rw [hdot, Complex.add_re, ← vecL2NormSq_eq_re_dotProduct, ← vecL2NormSq_eq_re_dotProduct,
          vecL2NormSq_smul, hsgn, one_pow, one_mul,
          vecL2NormSq_extendByZero, vecL2NormSq_extendByZero, hu0_sq, hw0_sq]
        norm_num
      have hsupp_pm : ∀ (sgn : ℂ), (vecSupport (x + sgn • y)).card ≤ 2 * s := by
        intro sgn
        have hsub : vecSupport (x + sgn • y) ⊆ S ∪ S' := by
          intro k hk
          simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            Pi.add_apply, Pi.smul_apply] at hk
          by_contra hnot
          have h1 : k ∉ S := fun h => hnot (Finset.mem_union_left S' h)
          have h2 : k ∉ S' := fun h => hnot (Finset.mem_union_right S h)
          exact hk (by simp [x, y, extendByZero, h1, h2])
        calc (vecSupport (x + sgn • y)).card
            ≤ (S ∪ S').card := Finset.card_le_card hsub
          _ ≤ S.card + S'.card := Finset.card_union_le S S'
          _ ≤ 2 * s := by omega
      have hrip_plus := (hRIP.2 (x + (1 : ℂ) • y) (hsupp_pm 1)).2
      have hrip_minus := (hRIP.2 (x + (-1 : ℂ) • y) (hsupp_pm (-1))).1
      rw [hnorm_pm 1 (by simp)] at hrip_plus
      rw [hnorm_pm (-1) (by simp)] at hrip_minus
      have hpol : vecL2NormSq (A.mulVec (x + (1 : ℂ) • y)) -
          vecL2NormSq (A.mulVec (x + (-1 : ℂ) • y)) =
          4 * (star (A.mulVec x) ⬝ᵥ A.mulVec y).re := by
        rw [vecL2NormSq_eq_re_dotProduct, vecL2NormSq_eq_re_dotProduct]
        have h1 : A.mulVec (x + (1 : ℂ) • y) = A.mulVec x + A.mulVec y := by
          rw [Matrix.mulVec_add, one_smul]
        have h2 : A.mulVec (x + (-1 : ℂ) • y) = A.mulVec x - A.mulVec y := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, neg_one_smul, sub_eq_add_neg]
        rw [h1, h2]
        have hexp : ∀ (p q : M → ℂ),
            (star (p + q) ⬝ᵥ (p + q)).re - (star (p - q) ⬝ᵥ (p - q)).re =
              4 * (star p ⬝ᵥ q).re := by
          intro p q
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.star_apply,
            star_add, star_sub, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_mul, mul_add, sub_mul, mul_sub, Complex.add_re, Complex.sub_re,
            Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        exact hexp (A.mulVec x) (A.mulVec y)
      have hinner : (star (A.mulVec x) ⬝ᵥ A.mulVec y).re =
          vecL2Norm (B.mulVec w) / vecL2Norm w := by
        have hdot : star (A.mulVec x) ⬝ᵥ A.mulVec y = star u0 ⬝ᵥ B.mulVec w0 := by
          rw [show A.mulVec x = (colRestrict A S).mulVec u0 from mulVec_extendByZero A S u0,
            show A.mulVec y = (colRestrict A S').mulVec w0 from mulVec_extendByZero A S' w0,
            show B.mulVec w0 = (colRestrict A S)ᴴ.mulVec ((colRestrict A S').mulVec w0) from
              (Matrix.mulVec_mulVec _ _ _).symm]
          conv_rhs => rw [Matrix.dotProduct_mulVec]
          congr 1
          funext j
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        rw [hdot]
        have hval : star u0 ⬝ᵥ B.mulVec w0 =
            (((vecL2Norm (B.mulVec w) / vecL2Norm w : ℝ)) : ℂ) := by
          simp only [u0, w0, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            star_smul, smul_eq_mul, Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
          have hself : star (B.mulVec w) ⬝ᵥ B.mulVec w =
              ((vecL2NormSq (B.mulVec w) : ℝ) : ℂ) := by
            simp only [vecL2NormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.sq_norm]
            simpa [mul_comm] using Complex.mul_conj (B.mulVec w i)
          rw [hself, ← vecL2Norm_sq]
          push_cast
          field_simp [hBw_pos.ne', hw_pos.ne']
        rw [hval, Complex.ofReal_re]
      have hratio : vecL2Norm (B.mulVec w) / vecL2Norm w ≤ Δ := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hratio hw_pos.le
      rwa [div_mul_cancel₀ _ hw_pos.ne'] at hmul

/-- **Lemma A.2 (Bound to spillover, Appendix A, Eqs. A2–A3, p. 25)**:
If `A/√M` satisfies RIP of order `2s` with `Δ < 1`, then for any disjoint `S, S'` with
`|S|, |S'| ≤ s`:
1. `A_Sᴴ A_S` is positive definite and invertible, and `A_S^+ A_S = I_S`;
2. `‖A_S^+ A_{S'}‖_{2→2} ≤ Δ / (1 - Δ)`. -/
public theorem pseudoinverse_spillover_lemmaA2 {M Λ : Type*}
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {A : Matrix M Λ ℂ} {s : ℕ} {Δ : ℝ} (hM : 0 < Fintype.card M)
    (hRIP : HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A) (2 * s) Δ)
    (hΔ1 : Δ < 1)
    {S S' : Finset Λ} (hdisj : Disjoint S S') (hS : S.card ≤ s) (hS' : S'.card ≤ s) :
    ((colRestrict A S)ᴴ * colRestrict A S).PosDef ∧
    colPinv A S * colRestrict A S = 1 ∧
    matOpNorm (colPinv A S * colRestrict A S') ≤ Δ / (1 - Δ) := by
  set c : ℝ := 1 / Real.sqrt (Fintype.card M)
  have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
  set B : Matrix M Λ ℂ := (c : ℂ) • A
  have hB_S : colRestrict B S = (c : ℂ) • colRestrict A S := by ext i j; simp [B, colRestrict]
  have hB_S' : colRestrict B S' = (c : ℂ) • colRestrict A S' := by ext i j; simp [B, colRestrict]
  have hG_scale : (colRestrict B S)ᴴ * colRestrict B S =
      ((c ^ 2 : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S) := by
    rw [hB_S, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq]
  have hG_low : ∀ u : S → ℂ, (1 - Δ) * vecL2NormSq u ≤
      (star u ⬝ᵥ ((colRestrict B S)ᴴ * colRestrict B S).mulVec u).re := by
    intro u
    rw [← vecL2NormSq_mulVec_eq_re_dotProduct, ← mulVec_extendByZero]
    have hcard : (vecSupport (extendByZero S u)).card ≤ 2 * s :=
      (Finset.card_le_card (vecSupport_extendByZero_subset S u)).trans (by omega)
    simpa [vecL2NormSq_extendByZero] using (hRIP.2 (extendByZero S u) hcard).1
  have hG_inv := matOpNorm_inv_le_of_lower_bound
    (Matrix.posSemidef_conjTranspose_mul_self (colRestrict B S)).isHermitian
    (sub_pos.mpr hΔ1) hG_low
  have hGA_low : ∀ u : S → ℂ, ((1 - Δ) / c ^ 2) * vecL2NormSq u ≤
      (star u ⬝ᵥ ((colRestrict A S)ᴴ * colRestrict A S).mulVec u).re := by
    intro u
    have h1 := hG_low u
    rw [hG_scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hc2]
    linarith
  have hGA_inv := matOpNorm_inv_le_of_lower_bound
    (Matrix.posSemidef_conjTranspose_mul_self (colRestrict A S)).isHermitian
    (div_pos (sub_pos.mpr hΔ1) (sq_pos_of_pos hc_pos)) hGA_low
  have hleft : colPinv A S * colRestrict A S = 1 := by
    rw [colPinv, Matrix.mul_assoc, hGA_inv.2.2.1]
  have hcross : matOpNorm ((colRestrict B S)ᴴ * colRestrict B S') ≤ Δ :=
    disjoint_cross_gram_opNorm_lemmaA1 hRIP hdisj hS hS'
  have hcross_scale : (colRestrict B S)ᴴ * colRestrict B S' =
      ((c ^ 2 : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S') := by
    rw [hB_S, hB_S', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq]
  have hpinv_eq : colPinv A S * colRestrict A S' =
      ((colRestrict B S)ᴴ * colRestrict B S)⁻¹ * ((colRestrict B S)ᴴ * colRestrict B S') := by
    have hinv_eq : ((colRestrict B S)ᴴ * colRestrict B S)⁻¹ =
        (((c ^ 2)⁻¹ : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S)⁻¹ := by
      have hmul : (((c ^ 2)⁻¹ : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S)⁻¹ *
          ((colRestrict B S)ᴴ * colRestrict B S) = 1 := by
        rw [hG_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGA_inv.2.2.1]
        have hc2 : (c ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hc_pos).ne'
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc2, Complex.ofReal_one, one_smul]
      calc ((colRestrict B S)ᴴ * colRestrict B S)⁻¹
          = 1 * ((colRestrict B S)ᴴ * colRestrict B S)⁻¹ := (Matrix.one_mul _).symm
        _ = ((((c ^ 2)⁻¹ : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S)⁻¹ *
            ((colRestrict B S)ᴴ * colRestrict B S)) * ((colRestrict B S)ᴴ * colRestrict B S)⁻¹ := by
              rw [hmul]
        _ = (((c ^ 2)⁻¹ : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S)⁻¹ := by
              rw [Matrix.mul_assoc, hG_inv.2.2.2.1, Matrix.mul_one]
    rw [colPinv, Matrix.mul_assoc, hinv_eq, hcross_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc2 : (c ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hc_pos).ne'
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc2, Complex.ofReal_one, one_smul]
  have hbound : matOpNorm (colPinv A S * colRestrict A S') ≤ Δ / (1 - Δ) := by
    rw [hpinv_eq, div_eq_inv_mul, mul_comm]
    calc matOpNorm (((colRestrict B S)ᴴ * colRestrict B S)⁻¹ *
            ((colRestrict B S)ᴴ * colRestrict B S'))
        ≤ matOpNorm ((colRestrict B S)ᴴ * colRestrict B S)⁻¹ *
            matOpNorm ((colRestrict B S)ᴴ * colRestrict B S') := matOpNorm_mul_le _ _
      _ ≤ (1 - Δ)⁻¹ * Δ :=
          mul_le_mul hG_inv.2.2.2.2 hcross (matOpNorm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hΔ1).le)
      _ = Δ * (1 - Δ)⁻¹ := mul_comm _ _
  exact ⟨hGA_inv.1, hleft, hbound⟩

/-- **Confirmed Erratum `e001` (Appendix A, Eq. A6, p. 26 of arXiv:2407.12916v1)**:
The paper prints `x / (1 - x) ≤ x` for `x ≤ 1/2`. This inequality is strictly FALSE for every
`x ∈ (0, 1/2]` (e.g., at `x = 1/2`, `x / (1 - x) = 1 > 1/2 = x`). The valid inequality closing
Lemma 10 at `x = Δ / 2 ≤ 1/2` is `x / (1 - x) ≤ 2 x`. -/
public theorem imperfect_sparsity_erratum_eqA6 :
    (∀ x : ℝ, 0 < x → x ≤ 1 / 2 → x < x / (1 - x)) ∧
    (1 / 2 : ℝ) < (1 / 2) / (1 - 1 / 2) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → x / (1 - x) ≤ 2 * x) := by
  refine ⟨fun x hx hx2 => ?_, by norm_num, fun x hx hx2 => ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

private theorem exists_finset_partition_le {Λ : Type*} [DecidableEq Λ]
    (T : Finset Λ) {s : ℕ} (hs : 0 < s) :
    ∃ (parts : List (Finset Λ)),
      (∀ P ∈ parts, P.card ≤ s) ∧
      parts.Pairwise Disjoint ∧
      parts.foldr (· ∪ ·) ∅ = T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hle : T.card ≤ s
    · refine ⟨[T], ?_, ?_, ?_⟩
      · intro P hP; simp only [List.mem_singleton] at hP; exact hP ▸ hle
      · simp
      · simp
    · push Not at hle
      obtain ⟨P, hPT, hPcard⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
      have hcard_lt : (T \ P).card < n := by
        rw [Finset.card_sdiff_of_subset hPT, hn]
        omega
      obtain ⟨rest, hrest_card, hrest_disj, hrest_union⟩ := ih (T \ P).card hcard_lt (T \ P) rfl
      refine ⟨P :: rest, ?_, ?_, ?_⟩
      · intro Q hQ
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hQ
        · exact le_of_eq hPcard
        · exact hrest_card Q hQ
      · rw [List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, hrest_disj⟩
        have hQsub : Q ⊆ T \ P := by
          rw [← hrest_union]
          clear hrest_card hrest_disj hrest_union
          induction rest with
          | nil => simp at hQ
          | cons R rs ihr =>
            simp only [List.mem_cons] at hQ
            rcases hQ with rfl | hQ
            · exact Finset.subset_union_left
            · exact (ihr hQ).trans Finset.subset_union_right
        exact Disjoint.mono_right hQsub disjoint_sdiff_self_right
      · simp only [List.foldr_cons, hrest_union]
        exact Finset.union_sdiff_of_subset hPT

/-- **Lemma 10 (Imperfect sparsity, Sec. V Eq. 67 & Appendix A Eqs. A4–A5, pp. 10 & 25–26)**:
If `|||α_{S̄}|||_{𝒪,1} ≤ γ_{ℓ₁}` and `Δ_{2s}(A / √M) ≤ Δ / 2 ≤ 1 / 2`, then
`|||A_S^+ A_{S̄} α_{S̄}|||_{𝒪,2} ≤ (Δ_{2s} / (1 - Δ_{2s})) |||α_{S̄}|||_{𝒪,1} ≤ Δ γ_{ℓ₁}`. -/
public theorem imperfect_sparsity_lemma10 {d : ℕ} {M Λ : Type*}
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    {A : Matrix M Λ ℂ} {s : ℕ} {Δ Δ2s γ₁ : ℝ}
    (hM : 0 < Fintype.card M) (hs : 0 < s)
    (hRIP : HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A) (2 * s) Δ2s)
    (hΔ2s : Δ2s ≤ Δ / 2) (hΔhalf : Δ / 2 ≤ 1 / 2)
    (S : Finset Λ) (hS : S.card ≤ s)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ)
    (hγ₁ : inducedVecOne Observe (fun k : Λ => if k ∈ S then 0 else α k) ≤ γ₁) :
    let αSbar : (Sᶜ : Finset Λ) → Matrix (Fin d) (Fin d) ℂ := fun k => α k.1
    inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbar) ≤
      (Δ2s / (1 - Δ2s)) * inducedVecOne Observe (fun k : Λ => if k ∈ S then 0 else α k) ∧
    (Δ2s / (1 - Δ2s)) * inducedVecOne Observe (fun k : Λ => if k ∈ S then 0 else α k) ≤
      Δ * γ₁ := by
  intro αSbar
  have hΔ2s_le_half : Δ2s ≤ 1 / 2 := hΔ2s.trans hΔhalf
  have hΔ2s_lt_one : Δ2s < 1 := by linarith
  obtain ⟨parts, hparts_card, hparts_disj, hparts_union⟩ := exists_finset_partition_le Sᶜ hs
  have hpart1 : inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbar) ≤
      (Δ2s / (1 - Δ2s)) * inducedVecOne Observe (fun k : Λ => if k ∈ S then 0 else α k) := by
    refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, hO, rfl⟩
    let c : Λ → ℂ := fun k => (O * α k).trace
    have hvec_eq : (fun i : S => (O * opVecMul (colPinv A S * colRestrict A Sᶜ) αSbar i).trace) =
        (colPinv A S * colRestrict A Sᶜ).mulVec (fun k : (Sᶜ : Finset Λ) => c k.1) := by
      funext i
      simp [opVecMul, αSbar, c, Matrix.mulVec, dotProduct, Matrix.mul_sum, Matrix.trace_sum,
        Matrix.trace_smul]
    rw [hvec_eq]
    have hdisj_foldr : ∀ (P : Finset Λ) (rs : List (Finset Λ)),
        (∀ Q ∈ rs, Disjoint P Q) → Disjoint P (rs.foldr (· ∪ ·) ∅) := by
      intro P rs
      induction rs with
      | nil => intro _; simp
      | cons Q qs ihq =>
        intro hPQ
        simp only [List.foldr_cons]
        exact Finset.disjoint_union_right.mpr
          ⟨hPQ Q (by simp), ihq (fun R hR => hPQ R (by simp [hR]))⟩
    have hsplit : ∀ (ps : List (Finset Λ)) (T : Finset Λ),
        ps.Pairwise Disjoint → ps.foldr (· ∪ ·) ∅ = T →
        (colPinv A S * colRestrict A T).mulVec (fun k : T => c k.1) =
        (ps.map (fun P => (colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1))).sum := by
      intro ps
      induction ps with
      | nil =>
        intro T _ hT
        subst hT
        funext i
        simp only [List.map_nil, List.sum_nil, Pi.zero_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_empty
      | cons P rs ih =>
        intro T hpw hT
        subst hT
        rw [List.pairwise_cons] at hpw
        have hdisj_P_rest : Disjoint P (rs.foldr (· ∪ ·) ∅) := hdisj_foldr P rs hpw.1
        simp only [List.map_cons, List.sum_cons]
        rw [← ih (rs.foldr (· ∪ ·) ∅) hpw.2 rfl]
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mul_apply, colRestrict]
        have hsum_union : ∀ (U : Finset Λ),
            ∑ k : U, (∑ m : M, colPinv A S i m * A m k.1) * c k.1 =
              ∑ k ∈ U, (∑ m : M, colPinv A S i m * A m k) * c k := fun U =>
          Finset.sum_coe_sort U (fun k => (∑ m : M, colPinv A S i m * A m k) * c k)
        change ∑ k : (P ∪ rs.foldr (· ∪ ·) ∅ : Finset Λ),
            (∑ m : M, colPinv A S i m * A m k.1) * c k.1 =
          ∑ k : P, (∑ m : M, colPinv A S i m * A m k.1) * c k.1 +
          ∑ k : (rs.foldr (· ∪ ·) ∅ : Finset Λ),
            (∑ m : M, colPinv A S i m * A m k.1) * c k.1
        rw [hsum_union (P ∪ rs.foldr (· ∪ ·) ∅), hsum_union P, hsum_union (rs.foldr (· ∪ ·) ∅),
          Finset.sum_union hdisj_P_rest]
    have hbound_list : ∀ (ps : List (Finset Λ)),
        (∀ P ∈ ps, P.card ≤ s) → ps.Pairwise Disjoint →
        (∀ P ∈ ps, P ⊆ Sᶜ) →
        vecL2Norm ((ps.map (fun P => (colPinv A S * colRestrict A P).mulVec
          (fun k : P => c k.1))).sum) ≤
          (Δ2s / (1 - Δ2s)) * ∑ k ∈ ps.foldr (· ∪ ·) ∅, ‖c k‖ := by
      intro ps hcard hpw hsub
      induction ps with
      | nil => simp [vecL2Norm_zero]
      | cons P rs ih =>
        rw [List.pairwise_cons] at hpw
        have hdisj_P_rest : Disjoint P (rs.foldr (· ∪ ·) ∅) := hdisj_foldr P rs hpw.1
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        have hdisj_SP : Disjoint S P :=
          Disjoint.mono_right (hsub P (by simp)) disjoint_compl_right
        have hPsp := (pseudoinverse_spillover_lemmaA2 hM hRIP hΔ2s_lt_one hdisj_SP hS
          (hcard P (by simp))).2.2
        have hP_term : vecL2Norm ((colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1)) ≤
            (Δ2s / (1 - Δ2s)) * ∑ k ∈ P, ‖c k‖ := by
          calc vecL2Norm ((colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1))
              ≤ matOpNorm (colPinv A S * colRestrict A P) * vecL2Norm (fun k : P => c k.1) :=
                vecL2Norm_mulVec_le_matOpNorm _ _
            _ ≤ (Δ2s / (1 - Δ2s)) * vecL2Norm (fun k : P => c k.1) :=
                mul_le_mul_of_nonneg_right hPsp (vecL2Norm_nonneg _)
            _ ≤ (Δ2s / (1 - Δ2s)) * vecL1Norm (fun k : P => c k.1) :=
                mul_le_mul_of_nonneg_left (vecL2Norm_le_vecL1Norm _)
                  (div_nonneg hRIP.1 (sub_pos.mpr hΔ2s_lt_one).le)
            _ = (Δ2s / (1 - Δ2s)) * ∑ k ∈ P, ‖c k‖ := by
                rw [vecL1Norm, Finset.sum_coe_sort P (fun k => ‖c k‖)]
        have hrest := ih (fun R hR => hcard R (by simp [hR])) hpw.2
          (fun R hR => hsub R (by simp [hR]))
        calc vecL2Norm ((colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1) +
                (rs.map (fun P => (colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1))).sum)
            ≤ vecL2Norm ((colPinv A S * colRestrict A P).mulVec (fun k : P => c k.1)) +
                vecL2Norm ((rs.map (fun P => (colPinv A S * colRestrict A P).mulVec
                  (fun k : P => c k.1))).sum) := vecL2Norm_add_le _ _
          _ ≤ (Δ2s / (1 - Δ2s)) * ∑ k ∈ P, ‖c k‖ +
                (Δ2s / (1 - Δ2s)) * ∑ k ∈ rs.foldr (· ∪ ·) ∅, ‖c k‖ :=
              add_le_add hP_term hrest
          _ = (Δ2s / (1 - Δ2s)) * ∑ k ∈ P ∪ rs.foldr (· ∪ ·) ∅, ‖c k‖ := by
              rw [Finset.sum_union hdisj_P_rest, mul_add]
    have hparts_sub : ∀ P ∈ parts, P ⊆ Sᶜ := by
      intro P hP
      rw [← hparts_union]
      clear hparts_card hparts_disj hparts_union
      induction parts with
      | nil => simp at hP
      | cons Q qs ih =>
        simp only [List.mem_cons] at hP
        rcases hP with rfl | hP
        · exact Finset.subset_union_left
        · exact (ih hP).trans Finset.subset_union_right
    have hstep : vecL2Norm ((colPinv A S * colRestrict A Sᶜ).mulVec (fun k : (Sᶜ : Finset Λ) => c k.1)) ≤
        (Δ2s / (1 - Δ2s)) * ∑ k ∈ Sᶜ, ‖c k‖ := by
      have hs := hsplit parts Sᶜ hparts_disj hparts_union
      have hb := hbound_list parts hparts_card hparts_disj hparts_sub
      rw [hparts_union] at hb
      rw [hs]
      exact hb
    have hcompl_eq : ∑ k ∈ Sᶜ, ‖c k‖ = vecL1Norm (fun k : Λ => (O * (if k ∈ S then 0 else α k)).trace) := by
      unfold vecL1Norm
      rw [← Finset.sum_add_sum_compl S]
      have hS0 : ∑ k ∈ S, ‖(O * (if k ∈ S then 0 else α k)).trace‖ = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hk]
      have hSc : ∑ k ∈ Sᶜ, ‖(O * (if k ∈ S then 0 else α k)).trace‖ = ∑ k ∈ Sᶜ, ‖c k‖ :=
        Finset.sum_congr rfl fun k hk => by simp [c, Finset.mem_compl.mp hk]
      rw [hS0, zero_add, hSc]
    rw [hcompl_eq] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (le_csSup (inducedVecOne_bddAbove hObs _) ⟨O, hO, rfl⟩)
      (div_nonneg hRIP.1 (sub_pos.mpr hΔ2s_lt_one).le))
  have hpart2 : (Δ2s / (1 - Δ2s)) * inducedVecOne Observe (fun k : Λ => if k ∈ S then 0 else α k) ≤
      Δ * γ₁ := by
    have hcoeff : Δ2s / (1 - Δ2s) ≤ Δ := by
      calc Δ2s / (1 - Δ2s) ≤ 2 * Δ2s := imperfect_sparsity_erratum_eqA6.2.2 Δ2s hRIP.1 hΔ2s_le_half
        _ ≤ Δ := by linarith
    have hΔ_nonneg : 0 ≤ Δ := by linarith [hRIP.1]
    exact mul_le_mul hcoeff hγ₁ (inducedVecOne_nonneg hObs _) hΔ_nonneg
  exact ⟨hpart1, hpart2⟩

/-- **Lemma 11 (Error bound on `‖A_S^+‖_{2→2}`, Sec. V, Eqs. 68–69, p. 10)**:
If `Δ_s(A / √M) ≤ Δ ≤ 1/2`, then `‖A_S^+‖_{2→2} ≤ 1 / √(M (1 - Δ)) ≤ √(1 + Δ) / (√M (1 - Δ)) ≤ √(6 / M)`. -/
public theorem pseudoinverse_opNorm_lemma11 {M Λ : Type*}
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {A : Matrix M Λ ℂ} {s : ℕ} {Δ : ℝ} (hM : 0 < Fintype.card M)
    (hRIP : HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A) s Δ)
    (hΔhalf : Δ ≤ 1 / 2)
    (S : Finset Λ) (hS : S.card ≤ s) :
    matOpNorm (colPinv A S) ≤ 1 / Real.sqrt ((Fintype.card M : ℝ) * (1 - Δ)) ∧
    1 / Real.sqrt ((Fintype.card M : ℝ) * (1 - Δ)) ≤
      (1 / Real.sqrt (Fintype.card M : ℝ)) * (Real.sqrt (1 + Δ) / (1 - Δ)) ∧
    (1 / Real.sqrt (Fintype.card M : ℝ)) * (Real.sqrt (1 + Δ) / (1 - Δ)) ≤
      Real.sqrt (6 / (Fintype.card M : ℝ)) := by
  have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr hM
  have h1mΔ : 0 < 1 - Δ := by linarith
  have h1pΔ : 0 < 1 + Δ := by linarith [hRIP.1]
  set c : ℝ := 1 / Real.sqrt (Fintype.card M : ℝ)
  have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr hMpos)
  set B : Matrix M Λ ℂ := (c : ℂ) • A
  have hB_S : colRestrict B S = (c : ℂ) • colRestrict A S := by ext i j; simp [B, colRestrict]
  have hG_low : ∀ u : S → ℂ, (1 - Δ) * vecL2NormSq u ≤
      (star u ⬝ᵥ ((colRestrict B S)ᴴ * colRestrict B S).mulVec u).re := by
    intro u
    rw [← vecL2NormSq_mulVec_eq_re_dotProduct, ← mulVec_extendByZero]
    have hcard : (vecSupport (extendByZero S u)).card ≤ s :=
      (Finset.card_le_card (vecSupport_extendByZero_subset S u)).trans hS
    simpa [vecL2NormSq_extendByZero] using (hRIP.2 (extendByZero S u) hcard).1
  have hG_scale : (colRestrict B S)ᴴ * colRestrict B S =
      ((c ^ 2 : ℝ) : ℂ) • ((colRestrict A S)ᴴ * colRestrict A S) := by
    rw [hB_S, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq]
  have hGA_low : ∀ u : S → ℂ, ((1 - Δ) / c ^ 2) * vecL2NormSq u ≤
      (star u ⬝ᵥ ((colRestrict A S)ᴴ * colRestrict A S).mulVec u).re := by
    intro u
    have h1 := hG_low u
    rw [hG_scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc_pos)]
    linarith
  have hGA_inv := matOpNorm_inv_le_of_lower_bound
    (Matrix.posSemidef_conjTranspose_mul_self (colRestrict A S)).isHermitian
    (div_pos h1mΔ (sq_pos_of_pos hc_pos)) hGA_low
  have h1 : matOpNorm (colPinv A S) ≤ 1 / Real.sqrt ((Fintype.card M : ℝ) * (1 - Δ)) := by
    refine matOpNorm_le_of_mulVec (colPinv A S) (by positivity) fun v => ?_
    let u : S → ℂ := (colPinv A S).mulVec v
    have hG_eq : ((colRestrict A S)ᴴ * colRestrict A S).mulVec u = (colRestrict A S)ᴴ.mulVec v := by
      dsimp only [u, colPinv]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGA_inv.2.2.2.1, Matrix.one_mul]
    have hlow_u : ((Fintype.card M : ℝ) * (1 - Δ)) * vecL2NormSq u ≤
        vecL2NormSq ((colRestrict A S).mulVec u) := by
      have htmp := hGA_low u
      rw [← vecL2NormSq_mulVec_eq_re_dotProduct] at htmp
      have hc2 : (1 - Δ) / c ^ 2 = (Fintype.card M : ℝ) * (1 - Δ) := by
        simp only [c, one_div, inv_pow, div_inv_eq_mul, Real.sq_sqrt hMpos.le]
        ring
      rwa [hc2] at htmp
    have hupper_u : vecL2NormSq ((colRestrict A S).mulVec u) ≤
        vecL2Norm ((colRestrict A S).mulVec u) * vecL2Norm v := by
      have heq : vecL2NormSq ((colRestrict A S).mulVec u) =
          (star ((colRestrict A S).mulVec u) ⬝ᵥ v).re := by
        rw [vecL2NormSq_mulVec_eq_re_dotProduct, hG_eq]
        congr 1
        rw [Matrix.dotProduct_mulVec]
        congr 1
        funext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [heq]
      exact (Complex.re_le_norm _).trans (abs_re_dotProduct_le _ _)
    have hA_le_v : vecL2Norm ((colRestrict A S).mulVec u) ≤ vecL2Norm v := by
      by_cases hz : vecL2Norm ((colRestrict A S).mulVec u) = 0
      · rw [hz]; exact vecL2Norm_nonneg v
      · have hpos : 0 < vecL2Norm ((colRestrict A S).mulVec u) :=
          lt_of_le_of_ne (vecL2Norm_nonneg _) (Ne.symm hz)
        rw [← vecL2Norm_sq] at hupper_u
        nlinarith
    have hsq_bound : ((Fintype.card M : ℝ) * (1 - Δ)) * vecL2NormSq u ≤ vecL2NormSq v := by
      calc ((Fintype.card M : ℝ) * (1 - Δ)) * vecL2NormSq u
          ≤ vecL2NormSq ((colRestrict A S).mulVec u) := hlow_u
        _ = vecL2Norm ((colRestrict A S).mulVec u) ^ 2 := (vecL2Norm_sq _).symm
        _ ≤ vecL2Norm v ^ 2 := sq_le_sq' (by linarith [vecL2Norm_nonneg v, vecL2Norm_nonneg ((colRestrict A S).mulVec u)]) hA_le_v
        _ = vecL2NormSq v := vecL2Norm_sq v
    have hdiv : vecL2NormSq u ≤ vecL2NormSq v / ((Fintype.card M : ℝ) * (1 - Δ)) :=
      (le_div_iff₀ (mul_pos hMpos h1mΔ)).mpr (by linarith)
    calc vecL2Norm u = Real.sqrt (vecL2NormSq u) := rfl
      _ ≤ Real.sqrt (vecL2NormSq v / ((Fintype.card M : ℝ) * (1 - Δ))) := Real.sqrt_le_sqrt hdiv
      _ = 1 / Real.sqrt ((Fintype.card M : ℝ) * (1 - Δ)) * vecL2Norm v := by
          rw [Real.sqrt_div (vecL2NormSq_nonneg v), vecL2Norm, one_div, inv_mul_eq_div]
  have h2 : 1 / Real.sqrt ((Fintype.card M : ℝ) * (1 - Δ)) ≤
      (1 / Real.sqrt (Fintype.card M : ℝ)) * (Real.sqrt (1 + Δ) / (1 - Δ)) := by
    rw [Real.sqrt_mul hMpos.le, one_div, mul_inv, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [le_div_iff₀ h1mΔ]
    have hsq : Real.sqrt (1 - Δ) ≤ Real.sqrt (1 + Δ) := Real.sqrt_le_sqrt (by linarith [hRIP.1])
    calc (Real.sqrt (1 - Δ))⁻¹ * (1 - Δ)
        = (Real.sqrt (1 - Δ))⁻¹ * (Real.sqrt (1 - Δ) * Real.sqrt (1 - Δ)) := by
            rw [Real.mul_self_sqrt h1mΔ.le]
      _ = Real.sqrt (1 - Δ) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr h1mΔ).ne', one_mul]
      _ ≤ Real.sqrt (1 + Δ) := hsq
  have h3 : (1 / Real.sqrt (Fintype.card M : ℝ)) * (Real.sqrt (1 + Δ) / (1 - Δ)) ≤
      Real.sqrt (6 / (Fintype.card M : ℝ)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6), one_div, inv_mul_eq_div, div_eq_mul_inv]
    have hfrac : Real.sqrt (1 + Δ) / (1 - Δ) ≤ Real.sqrt 6 := by
      rw [div_le_iff₀ h1mΔ]
      have hsq : (Real.sqrt (1 + Δ)) ^ 2 ≤ (Real.sqrt 6 * (1 - Δ)) ^ 2 := by
        rw [Real.sq_sqrt h1pΔ.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        nlinarith [hRIP.1]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) h1mΔ.le)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hfrac (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact ⟨h1, h2, h3⟩

/-- **Lemma 9 (Bound on the deviations, Sec. V, Eqs. 63–66, p. 10)**:
If pointwise tomographic deviations satisfy `P(‖η_i‖_𝒪 > ε_i) ≤ δ_i` for `i ∈ M`, then
with probability at least `1 - ∑ δ_i` both `|||η|||_{𝒪,2} ≤ √(∑ ε_i²)` and
`|||η|||_{𝒪,1} ≤ ∑ ε_i`. For constant `ε_i = ε`, `|||η|||_{𝒪,2} ≤ √M · ε`, and the product
bound `1 - ∑ δ_i ≤ ∏ (1 - δ_i)` holds for all `δ_i ∈ [0, 1]`. -/
public theorem deviations_union_bound_lemma9 {d : ℕ} {Ω M : Type*}
    [MeasurableSpace Ω] [Fintype M]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (η : M → Ω → Matrix (Fin d) (Fin d) ℂ)
    (ε δ : M → ℝ)
    (hfail : ∀ i : M, μ.real {ω | ε i < inducedNorm Observe (η i ω)} ≤ δ i) :
    μ.real {ω | ¬ (inducedVecTwo Observe (fun i => η i ω) ≤ Real.sqrt (∑ i : M, ε i ^ 2) ∧
        inducedVecOne Observe (fun i => η i ω) ≤ ∑ i : M, ε i)} ≤ ∑ i : M, δ i := by
  refine QatlibQuantumMeasurement.Concepts.FiniteEvent.measureReal_le_sum_of_cover μ
    _ (fun i => {ω | ε i < inducedNorm Observe (η i ω)}) ?_ δ hfail
  intro ω hω
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
  apply hω
  constructor
  · refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, hO, rfl⟩
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hle : ‖(O * η i ω).trace‖ ≤ ε i :=
      (norm_trace_le_inducedNorm hObs hO (η i ω)).trans (hnot i)
    exact sq_le_sq' (by linarith [norm_nonneg (O * η i ω).trace]) hle
  · refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, hO, rfl⟩
    exact Finset.sum_le_sum fun i _ => (norm_trace_le_inducedNorm hObs hO (η i ω)).trans (hnot i)

/-- Constant-`ε` specialization and Bernoulli union-bound inequality of Lemma 9 (Eqs. 64 & 66). -/
public theorem deviations_const_and_prod_eq64_eq66 {M : Type*} [Fintype M]
    (ε : ℝ) (hε : 0 ≤ ε) (δ : M → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1) :
    Real.sqrt (∑ _i : M, ε ^ 2) = Real.sqrt (Fintype.card M : ℝ) * ε ∧
    1 - ∑ i : M, δ i ≤ ∏ i : M, (1 - δ i) := by
  constructor
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]
  · have hstep : ∀ s : Finset M, 1 - ∑ i ∈ s, δ i ≤ ∏ i ∈ s, (1 - δ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have h1 : 0 ≤ 1 - δ a := by linarith [hδ1 a]
        have h2 : 0 ≤ ∑ i ∈ s, δ i := Finset.sum_nonneg fun i _ => hδ0 i
        have h3 : (1 - δ a) * (1 - ∑ i ∈ s, δ i) ≤ (1 - δ a) * ∏ i ∈ s, (1 - δ i) :=
          mul_le_mul_of_nonneg_left ih h1
        have h4 : 1 - (δ a + ∑ i ∈ s, δ i) ≤ (1 - δ a) * (1 - ∑ i ∈ s, δ i) := by
          nlinarith [hδ0 a]
        exact h4.trans h3
    exact hstep Finset.univ

end RIPAndSpillover

/-! ## Section 4: Recovery Guarantees (Theorems 12 & 13, Eqs. 62, 70–79) -/

section RecoveryGuarantees

private theorem opVecMul_assoc {d : ℕ} {K N P : Type*} [Fintype N] [Fintype P]
    (B : Matrix K N ℂ) (C : Matrix N P ℂ) (X : P → Matrix (Fin d) (Fin d) ℂ) :
    opVecMul B (opVecMul C X) = opVecMul (B * C) X := by
  funext k
  simp only [opVecMul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

/-- **Deterministic error decomposition (Sec. V, Eq. 62, p. 9)**:
When `A_S^+ A_S = I_S` and observations satisfy `ρ̂_i = (A α)_i + η_i`, the pseudoinverse
estimate `α̂_S = A_S^+ ρ̂` satisfies the exact identity
`α̂_S = α_S + A_S^+ A_{S̄} α_{S̄} + A_S^+ η` and the triangle bound
`|||α - α̂_S^{ext}|||_{𝒪,2} ≤ |||α_{S̄}|||_{𝒪,2} + |||A_S^+ A_{S̄} α_{S̄}|||_{𝒪,2} + ‖A_S^+‖_{2→2} |||η|||_{𝒪,2}`. -/
public theorem recovery_error_decomposition_eq62 {d : ℕ} {M Λ : Type*}
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (A : Matrix M Λ ℂ) (S : Finset Λ)
    (hleft : colPinv A S * colRestrict A S = 1)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ) (η : M → Matrix (Fin d) (Fin d) ℂ) :
    let ρObs : M → Matrix (Fin d) (Fin d) ℂ := fun i => opVecMul A α i + η i
    let αHatS : S → Matrix (Fin d) (Fin d) ℂ := opVecMul (colPinv A S) ρObs
    let αHatExt : Λ → Matrix (Fin d) (Fin d) ℂ := fun k => if hk : k ∈ S then αHatS ⟨k, hk⟩ else 0
    let αSbar : Λ → Matrix (Fin d) (Fin d) ℂ := fun k => if k ∈ S then 0 else α k
    let αSbarSub : (Sᶜ : Finset Λ) → Matrix (Fin d) (Fin d) ℂ := fun k => α k.1
    (∀ k : S, αHatS k = α k.1 + opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub k +
        opVecMul (colPinv A S) η k) ∧
    inducedVecTwo Observe (α - αHatExt) ≤
      inducedVecTwo Observe αSbar +
      inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub) +
      matOpNorm (colPinv A S) * inducedVecTwo Observe η := by
  intro ρObs αHatS αHatExt αSbar αSbarSub
  have hρ_split : opVecMul A α =
      opVecMul (colRestrict A S) (fun k : S => α k.1) +
      opVecMul (colRestrict A Sᶜ) αSbarSub := by
    funext i
    simp only [opVecMul, Pi.add_apply, colRestrict, αSbarSub]
    rw [← Finset.sum_add_sum_compl S (fun k => A i k • α k),
      ← Finset.sum_coe_sort S (fun k => A i k • α k),
      ← Finset.sum_coe_sort Sᶜ (fun k => A i k • α k)]
  have hident : ∀ k : S, αHatS k = α k.1 +
      opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub k +
      opVecMul (colPinv A S) η k := by
    intro k
    have hadd : ∀ (X Y : M → Matrix (Fin d) (Fin d) ℂ),
        opVecMul (colPinv A S) (X + Y) = opVecMul (colPinv A S) X + opVecMul (colPinv A S) Y := by
      intro X Y; funext j; simp [opVecMul, smul_add, Finset.sum_add_distrib]
    have h1 : αHatS =
        opVecMul (colPinv A S) (opVecMul (colRestrict A S) (fun j : S => α j.1)) +
        opVecMul (colPinv A S) (opVecMul (colRestrict A Sᶜ) αSbarSub) +
        opVecMul (colPinv A S) η := by
      dsimp only [αHatS]
      have hρ : ρObs = (opVecMul (colRestrict A S) (fun j : S => α j.1) +
          opVecMul (colRestrict A Sᶜ) αSbarSub) + η := by
        funext i
        exact congr_arg (· + η i) (congr_fun hρ_split i)
      rw [hρ, hadd, hadd]
    have h2 : opVecMul (colPinv A S) (opVecMul (colRestrict A S) (fun j : S => α j.1)) k = α k.1 := by
      rw [opVecMul_assoc, hleft]
      simp [opVecMul, Matrix.one_apply]
    have h3 : opVecMul (colPinv A S) (opVecMul (colRestrict A Sᶜ) αSbarSub) k =
        opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub k := by
      rw [opVecMul_assoc]
    rw [congr_fun h1 k]; simp only [Pi.add_apply, h2, h3]
  have hdiff_bound : inducedVecTwo Observe (α - αHatExt) ≤
      inducedVecTwo Observe αSbar +
      inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub) +
      matOpNorm (colPinv A S) * inducedVecTwo Observe η := by
    let errSpill : Λ → Matrix (Fin d) (Fin d) ℂ :=
      fun k => if hk : k ∈ S then opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub ⟨k, hk⟩ else 0
    let errNoise : Λ → Matrix (Fin d) (Fin d) ℂ :=
      fun k => if hk : k ∈ S then opVecMul (colPinv A S) η ⟨k, hk⟩ else 0
    have hdecomp : α - αHatExt = αSbar - (errSpill + errNoise) := by
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, αHatExt, αSbar, errSpill, errNoise]
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceDIte, ↓reduceIte, hident ⟨k, hk⟩]
        abel
      · simp only [hk, ↓reduceDIte, ↓reduceIte, sub_zero, add_zero]
    have hext_eq : ∀ (Y : S → Matrix (Fin d) (Fin d) ℂ),
        inducedVecTwo Observe (fun k => if hk : k ∈ S then Y ⟨k, hk⟩ else 0) =
          inducedVecTwo Observe Y := by
      intro Y
      have hpt : ∀ O : Matrix (Fin d) (Fin d) ℂ,
          vecL2Norm (fun k : Λ => (O * if hk : k ∈ S then Y ⟨k, hk⟩ else 0).trace) =
            vecL2Norm (fun k : S => (O * Y k).trace) := by
        intro O
        unfold vecL2Norm vecL2NormSq
        congr 1
        rw [← Finset.sum_add_sum_compl S]
        have hc : ∑ k ∈ Sᶜ, ‖(O * if hk : k ∈ S then Y ⟨k, hk⟩ else 0).trace‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [Finset.mem_compl.mp hk]
        rw [hc, add_zero, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      unfold inducedVecTwo
      congr 1; ext r
      constructor
      · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, hpt O⟩
      · rintro ⟨O, hO, rfl⟩; exact ⟨O, hO, (hpt O).symm⟩
    rw [hdecomp]
    calc inducedVecTwo Observe (αSbar - (errSpill + errNoise))
        ≤ inducedVecTwo Observe αSbar + inducedVecTwo Observe (errSpill + errNoise) :=
          inducedVecTwo_sub_le hObs _ _
      _ ≤ inducedVecTwo Observe αSbar + (inducedVecTwo Observe errSpill + inducedVecTwo Observe errNoise) :=
          add_le_add le_rfl (inducedVecTwo_add_le hObs _ _)
      _ = inducedVecTwo Observe αSbar +
            inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub) +
            inducedVecTwo Observe (opVecMul (colPinv A S) η) := by
          rw [hext_eq, hext_eq, add_assoc]
      _ ≤ inducedVecTwo Observe αSbar +
            inducedVecTwo Observe (opVecMul (colPinv A S * colRestrict A Sᶜ) αSbarSub) +
            matOpNorm (colPinv A S) * inducedVecTwo Observe η :=
          add_le_add le_rfl (inducedVecTwo_opVecMul_le hObs _ _)
  exact ⟨hident, hdiff_bound⟩

/-- **Theorem 12 (Parametrized state recovery guarantee, Sec. V, Eqs. 70–72, p. 10)**:
Composing the random RIP event (`δ_RIP = δ / 2`) with `M` pointwise `(ε/√6, δ/(2M), n)`
tomographic estimates, Parseval (Lemma 5), Lemmas 9–11, and Eq. (62) guarantees
`P(|||ρ - ρ̂_S|||_{𝒪,2} ≤ γ_{ℓ₂} + Δ γ_{ℓ₁} + ε) ≥ 1 - δ` (equivalently, failure probability
at most `δ`) using `N = M · T(ε/√6, δ/(2M), n)` total copies. -/
public theorem parametrized_recovery_theorem12 {d : ℕ} {Ω X M Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [Fintype M] [Fintype Λ] [DecidableEq Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X)
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (φ : Λ → X → ℂ)
    (hint : ∀ j k : Λ, Integrable (fun x => star (φ j x) * φ k x) μ)
    (horth : ∀ j k : Λ, ∫ x, star (φ j x) * φ k x ∂μ = if j = k then 1 else 0)
    (A : Ω → Matrix M Λ ℂ) (η : M → Ω → Matrix (Fin d) (Fin d) ℂ)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ) (S : Finset Λ)
    {s : ℕ} {Δ γ₁ γ₂ ε δ : ℝ}
    (hM : 0 < Fintype.card M) (hs : 0 < s) (hS : S.card ≤ s)
    (hΔ1 : Δ ≤ 1) (hε0 : 0 ≤ ε)
    (hγ₁ : inducedVecOne Observe (fun k => if k ∈ S then 0 else α k) ≤ γ₁)
    (hγ₂ : inducedVecTwo Observe (fun k => if k ∈ S then 0 else α k) ≤ γ₂)
    (hRIP_prob : P.real {ω | ¬ HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A ω)
        (2 * s) (Δ / 2)} ≤ δ / 2)
    (hTomo_prob : ∀ i : M, P.real {ω | ε / Real.sqrt 6 < inducedNorm Observe (η i ω)} ≤
        δ / (2 * (Fintype.card M : ℝ))) :
    let ρ : X → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ k : Λ, φ k x • α k
    let ρHat : Ω → X → Matrix (Fin d) (Fin d) ℂ := fun ω x =>
      let ρObs := fun i => opVecMul (A ω) α i + η i ω
      let αHatS := opVecMul (colPinv (A ω) S) ρObs
      ∑ k : S, φ k.1 x • αHatS k
    P.real {ω | ¬ (inducedFunL2 μ Observe (fun x => ρ x - ρHat ω x) ≤
        γ₂ + Δ * γ₁ + ε)} ≤ δ := by
  intro ρ ρHat
  let badRIP : Set Ω := {ω | ¬ HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A ω)
    (2 * s) (Δ / 2)}
  let badNoise : Set Ω := {ω | ¬ (inducedVecTwo Observe (fun i => η i ω) ≤
    Real.sqrt (∑ _i : M, (ε / Real.sqrt 6) ^ 2) ∧
    inducedVecOne Observe (fun i => η i ω) ≤ ∑ _i : M, (ε / Real.sqrt 6))}
  have hNoise_prob : P.real badNoise ≤ δ / 2 := by
    have h9 := deviations_union_bound_lemma9 P hObs η
      (fun _ => ε / Real.sqrt 6) (fun _ => δ / (2 * (Fintype.card M : ℝ))) hTomo_prob
    have hsum : ∑ _i : M, δ / (2 * (Fintype.card M : ℝ)) = δ / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hMne : (Fintype.card M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      field_simp [hMne]
    exact h9.trans_eq hsum
  have hcover : {ω | ¬ (inducedFunL2 μ Observe (fun x => ρ x - ρHat ω x) ≤
      γ₂ + Δ * γ₁ + ε)} ⊆ badRIP ∪ badNoise := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hR, hN⟩
    simp only [badRIP, badNoise, Set.mem_ofPred_eq, not_not] at hR hN
    apply hω
    let αHatS := opVecMul (colPinv (A ω) S) (fun i => opVecMul (A ω) α i + η i ω)
    let αHatExt : Λ → Matrix (Fin d) (Fin d) ℂ := fun k => if hk : k ∈ S then αHatS ⟨k, hk⟩ else 0
    have hfun_eq : (fun x => ρ x - ρHat ω x) = fun x => ∑ k : Λ, φ k x • (α - αHatExt) k := by
      funext x
      have hsumS : ρHat ω x = ∑ k : Λ, φ k x • αHatExt k := by
        dsimp only [ρHat, αHatExt, αHatS]
        rw [← Finset.sum_add_sum_compl S]
        have hc : ∑ k ∈ Sᶜ, φ k x • (if hk : k ∈ S then opVecMul (colPinv (A ω) S)
            (fun i => opVecMul (A ω) α i + η i ω) ⟨k, hk⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [Finset.mem_compl.mp hk]
        rw [hc, add_zero, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      dsimp only [ρ]
      rw [hsumS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply, smul_sub]
    rw [hfun_eq, (parseval_induced_norm_lemma5 μ Observe φ hint horth (α - αHatExt) S).1]
    have hΔhalf : Δ / 2 ≤ 1 / 2 := by linarith
    have hleft := (pseudoinverse_spillover_lemmaA2 hM hR (by linarith)
      (Finset.disjoint_empty_right S) hS (by simp)).2.1
    have hdec := (recovery_error_decomposition_eq62 hObs (A ω) S hleft α (fun i => η i ω)).2
    have h10 := imperfect_sparsity_lemma10 hObs hM hs hR le_rfl hΔhalf S hS α hγ₁
    have hR_s : HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A ω) s (Δ / 2) :=
      hasRIP_mono_s (by omega) hR
    have h11 := pseudoinverse_opNorm_lemma11 hM hR_s hΔhalf S hS
    have hpinv : matOpNorm (colPinv (A ω) S) ≤ Real.sqrt (6 / (Fintype.card M : ℝ)) :=
      h11.1.trans (h11.2.1.trans h11.2.2)
    have hnoise_const : Real.sqrt (∑ _i : M, (ε / Real.sqrt 6) ^ 2) =
        Real.sqrt (Fintype.card M : ℝ) * (ε / Real.sqrt 6) :=
      (deviations_const_and_prod_eq64_eq66 (ε / Real.sqrt 6)
        (div_nonneg hε0 (Real.sqrt_nonneg _)) (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).1
    have hnoise_term : matOpNorm (colPinv (A ω) S) * inducedVecTwo Observe (fun i => η i ω) ≤ ε := by
      calc matOpNorm (colPinv (A ω) S) * inducedVecTwo Observe (fun i => η i ω)
          ≤ Real.sqrt (6 / (Fintype.card M : ℝ)) *
              (Real.sqrt (Fintype.card M : ℝ) * (ε / Real.sqrt 6)) :=
            mul_le_mul hpinv (hN.1.trans_eq hnoise_const) (inducedVecTwo_nonneg hObs _)
              (Real.sqrt_nonneg _)
        _ = ε := by
            have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr hM
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)]
            have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hMs : Real.sqrt (Fintype.card M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
            field_simp [h6, hMs]
    calc inducedVecTwo Observe (α - αHatExt)
        ≤ inducedVecTwo Observe (fun k => if k ∈ S then 0 else α k) +
          inducedVecTwo Observe (opVecMul (colPinv (A ω) S * colRestrict (A ω) Sᶜ) (fun k => α k.1)) +
          matOpNorm (colPinv (A ω) S) * inducedVecTwo Observe (fun i => η i ω) := hdec
      _ ≤ γ₂ + Δ * γ₁ + ε :=
          add_le_add (add_le_add hγ₂ (h10.1.trans h10.2)) hnoise_term
  calc P.real {ω | ¬ (inducedFunL2 μ Observe (fun x => ρ x - ρHat ω x) ≤ γ₂ + Δ * γ₁ + ε)}
      ≤ P.real (badRIP ∪ badNoise) := measureReal_mono hcover (measure_ne_top P _)
    _ ≤ P.real badRIP + P.real badNoise := measureReal_union_le badRIP badNoise
    _ ≤ δ / 2 + δ / 2 := add_le_add hRIP_prob hNoise_prob
    _ = δ := add_halves δ

/-- **Theorem 13 (Full recovery guarantee, Sec. V, Eqs. 73–76, p. 11)**:
When `S = Λ` (full recovery, `γ_{ℓ₁} = γ_{ℓ₂} = 0`), choosing `Δ = 1/2`, `ε' = ε/√6`,
`δ' = δ/(2M)`, and `δ_A = δ/2` yields `P(|||ρ - ρ̂|||_{𝒪,2} ≤ ε) ≥ 1 - δ`, with Eq. (76)
prefactor `(8 / 3) / (1 / 2)² = 32 / 3 ≤ 11`. -/
public theorem full_recovery_theorem13 {d : ℕ} {Ω X M Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [Fintype M] [Fintype Λ] [DecidableEq Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X)
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (φ : Λ → X → ℂ)
    (hint : ∀ j k : Λ, Integrable (fun x => star (φ j x) * φ k x) μ)
    (horth : ∀ j k : Λ, ∫ x, star (φ j x) * φ k x ∂μ = if j = k then 1 else 0)
    (A : Ω → Matrix M Λ ℂ) (η : M → Ω → Matrix (Fin d) (Fin d) ℂ)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ)
    {ε δ : ℝ} (hM : 0 < Fintype.card M) (hΛ : 0 < Fintype.card Λ) (hε0 : 0 ≤ ε)
    (hRIP_prob : P.real {ω | ¬ HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A ω)
        (2 * Fintype.card Λ) (1 / 2)} ≤ δ / 2)
    (hTomo_prob : ∀ i : M, P.real {ω | ε / Real.sqrt 6 < inducedNorm Observe (η i ω)} ≤
        δ / (2 * (Fintype.card M : ℝ))) :
    let ρ : X → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ k : Λ, φ k x • α k
    let ρHat : Ω → X → Matrix (Fin d) (Fin d) ℂ := fun ω x =>
      let ρObs := fun i => opVecMul (A ω) α i + η i ω
      let αHatS := opVecMul (colPinv (A ω) Finset.univ) ρObs
      ∑ k : (Finset.univ : Finset Λ), φ k.1 x • αHatS k
    P.real {ω | ¬ (inducedFunL2 μ Observe (fun x => ρ x - ρHat ω x) ≤ ε)} ≤ δ ∧
    (8 / 3 : ℝ) / (1 / 2 : ℝ) ^ 2 = 32 / 3 ∧
    (32 / 3 : ℝ) ≤ 11 := by
  have hzero1 : inducedVecOne Observe (fun k : Λ => if k ∈ (Finset.univ : Finset Λ) then 0 else α k) ≤ 0 := by
    refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, _, rfl⟩
    simp [vecL1Norm]
  have hzero2 : inducedVecTwo Observe (fun k : Λ => if k ∈ (Finset.univ : Finset Λ) then 0 else α k) ≤ 0 := by
    refine csSup_le (by rcases hObs.1 with ⟨O, hO⟩; exact ⟨_, O, hO, rfl⟩) ?_
    rintro r ⟨O, _, rfl⟩
    simp [vecL2Norm, vecL2NormSq]
  have h12 := parametrized_recovery_theorem12 P μ hObs φ hint horth A η α Finset.univ
    (s := Fintype.card Λ) (Δ := 1) (γ₁ := 0) (γ₂ := 0) (ε := ε) (δ := δ)
    hM hΛ (le_of_eq Finset.card_univ) le_rfl hε0 hzero1 hzero2
    (by simpa using hRIP_prob) hTomo_prob
  refine ⟨by simpa using h12, by norm_num, by norm_num⟩

/-- **Predicting expectation values (Sec. V, Eqs. 77–79, p. 11)**:
`Tr[O ρ̂(x)] = ∑_{i=1}^M m_i(x) Tr[O ρ̂(x_i)]` where `m_i(x) = ∑_{k ∈ S} (A_S^+)_{k,i} φ_k(x)`. -/
public theorem predict_expectation_values_eq78_eq79 {d : ℕ} {X M Λ : Type*}
    [Fintype M] [DecidableEq Λ]
    (A : Matrix M Λ ℂ) (S : Finset Λ) (φ : Λ → X → ℂ)
    (ρHatObs : M → Matrix (Fin d) (Fin d) ℂ)
    (O : Matrix (Fin d) (Fin d) ℂ) (x : X) :
    let αHat : S → Matrix (Fin d) (Fin d) ℂ := opVecMul (colPinv A S) ρHatObs
    let ρHat : Matrix (Fin d) (Fin d) ℂ := ∑ k : S, φ k.1 x • αHat k
    let m : M → ℂ := fun i => ∑ k : S, colPinv A S k i * φ k.1 x
    (O * ρHat).trace = ∑ i : M, m i * (O * ρHatObs i).trace := by
  intro αHat ρHat m
  dsimp only [ρHat, αHat, opVecMul, m]
  simp only [Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end RecoveryGuarantees

/-! ## Section 5: Channel Generalization & Choi/PTM Erratum (Sec. VIII, Eqs. 158–162) -/

section ChannelGeneralization

/-- Channel induced semi-norm `‖𝒩‖_𝒯 = sup_{(ρ,O) ∈ 𝒯} |Tr[(I ⊗ 𝒩)[ρ] O]|` (Sec. VIII, Eq. 160). -/
public noncomputable def channelInducedNorm {d : ℕ}
    (T : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ × Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ p ∈ T,
    r = ‖(Matrix.of (fun (a b : Fin d × Fin d) =>
      (N (Matrix.of fun r c => p.1 (a.1, r) (b.1, c))) a.2 b.2) * p.2).trace‖ }

/-- Maximally entangled projector `|Ω⟩⟨Ω|` on `ℂ^d ⊗ ℂ^d`:
`(|Ω⟩⟨Ω|)_{(i,j),(k,l)} = d⁻¹ δ_{ij} δ_{kl}`. -/
public noncomputable def maxEntProj (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun a b => if a.1 = a.2 ∧ b.1 = b.2 then ((d : ℂ)⁻¹) else 0

/-- Action of `I ⊗ 𝒜` on a bipartite matrix `ρ ∈ M_{d×d}(ℂ)`:
`((I ⊗ 𝒜)[ρ])_{(i,r),(j,s)} = (𝒜(ρ_{i,j}))_{r,s}`. -/
public def idTensorSuperop {d : ℕ}
    (𝒜 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun a b => 𝒜 (Matrix.of fun r s => ρ (a.1, r) (b.1, s)) a.2 b.2

/-- **Exact Choi / Pauli-transfer-matrix identity (Sec. VIII, corrected Eq. 162, p. 20)**:
For every `d > 0`, every linear map `𝒜 : M_d(ℂ) → M_d(ℂ)`, and all `P, Q ∈ M_d(ℂ)`,
`Tr[(I ⊗ 𝒜)[|Ω⟩⟨Ω|] · (P ⊗ Q)] = d⁻¹ Tr[Q · 𝒜(Pᵀ)]`. -/
public theorem choi_pauli_transfer_identity_corrected_eq162 {d : ℕ}
    (𝒜 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (P Q : Matrix (Fin d) (Fin d) ℂ) :
    (idTensorSuperop 𝒜 (maxEntProj d) * (P ⊗ₖ Q)).trace =
      (d : ℂ)⁻¹ * (Q * 𝒜 P.transpose).trace := by
  have hblock : ∀ i j : Fin d,
      (Matrix.of fun r s => maxEntProj d (i, r) (j, s)) =
        (d : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := by
    intro i j
    ext r s
    simp only [Matrix.of_apply, maxEntProj, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h : i = r ∧ j = s
    · simp [h]
    · simp [h]
  have hP_decomp : P.transpose = ∑ i : Fin d, ∑ j : Fin d, P j i • Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro i _ hir
      exact Finset.sum_eq_zero fun j _ => by simp [hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hLHS : (idTensorSuperop 𝒜 (maxEntProj d) * (P ⊗ₖ Q)).trace =
      ∑ i : Fin d, ∑ j : Fin d,
        (d : ℂ)⁻¹ * P j i * (Q * 𝒜 (Matrix.single i j (1 : ℂ))).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      idTensorSuperop, Matrix.of_apply, Matrix.kroneckerMap_apply]
    have hinner : ∀ i r j s : Fin d,
        𝒜 (Matrix.of fun r' s' => maxEntProj d (i, r') (j, s')) r s * (P j i * Q s r) =
          (d : ℂ)⁻¹ * P j i * (Q s r * 𝒜 (Matrix.single i j (1 : ℂ)) r s) := by
      intro i r j s
      rw [hblock i j, map_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hinner]
    calc ∑ i : Fin d, ∑ r : Fin d, ∑ j : Fin d, ∑ s : Fin d,
            (d : ℂ)⁻¹ * P j i * (Q s r * 𝒜 (Matrix.single i j (1 : ℂ)) r s)
        = ∑ i : Fin d, ∑ j : Fin d, ∑ s : Fin d, ∑ r : Fin d,
            (d : ℂ)⁻¹ * P j i * (Q s r * 𝒜 (Matrix.single i j (1 : ℂ)) r s) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d,
            (d : ℂ)⁻¹ * P j i * (Q * 𝒜 (Matrix.single i j (1 : ℂ))).trace := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  rw [hLHS, hP_decomp, map_sum]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Confirmed Erratum `e004` (Sec. VIII, Eq. 162, p. 20 of arXiv:2407.12916v1)**:
The paper prints `Tr[(I ⊗ A_k)[|Ω⟩⟨Ω|] (P ⊗ Q)] = 2^{-n} Tr[Q A_k[P]]`, dropping the transpose
on `P`. On a single qubit (`n = 1, d = 2`) with `A_k = id` and `P = Q = σ_y`, the true LHS is
`-1`, whereas the printed RHS `2⁻¹ Tr[σ_y id(σ_y)]` equals `+1 ≠ -1`. -/
public theorem choi_pauli_transfer_erratum_eq162 :
    let σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let idMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    (idTensorSuperop idMap (maxEntProj 2) * (σy ⊗ₖ σy)).trace = -1 ∧
    ((2 : ℂ)⁻¹ * (σy * idMap σy).trace) = 1 ∧
    (idTensorSuperop idMap (maxEntProj 2) * (σy ⊗ₖ σy)).trace ≠
      ((2 : ℂ)⁻¹ * (σy * idMap σy).trace) := by
  intro σy idMap
  have hσyT : σy.transpose = -σy := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σy]
  have htr : (σy * σy).trace = 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, σy, Fin.sum_univ_two]
    norm_num
  have hLHS : (idTensorSuperop idMap (maxEntProj 2) * (σy ⊗ₖ σy)).trace = -1 := by
    rw [choi_pauli_transfer_identity_corrected_eq162, LinearMap.id_apply, hσyT,
      Matrix.mul_neg, Matrix.trace_neg, htr]
    norm_num
  have hRHS : (2 : ℂ)⁻¹ * (σy * idMap σy).trace = 1 := by
    rw [LinearMap.id_apply, htr]
    norm_num
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end ChannelGeneralization

end QatlibQuantumMeasurement.Papers.ParamQST24
