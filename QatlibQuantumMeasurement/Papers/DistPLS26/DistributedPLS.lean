module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.RectTraceNorm
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Rigorous Quantum State Tomography for Distributed Quantum Computing (arXiv:2604.09775v1)

Formalizes the analytic results and confirmed errata of Mättig-Vásquez, Delgado, and Pereira,
*Rigorous quantum state tomography for distributed quantum computing* (arXiv:2604.09775v1):

1. **Sec. II (Eqs. 1–6) & Appendix A (Eqs. A1–A13)**: single-node and multi-node projective
   2-design POVMs, channel factorization `(M† M)⁻¹ = ⊗_j (M_j† M_j)⁻¹`, closed-form
   least-squares estimator `L̂`, unique global LS optimality, exact unbiasedness on arbitrary
   (entangled) states, and confirmed erratum `e002` (Eq. 6 missing outer parentheses).
2. **Appendix B (Eqs. B4–B18)**: single-shot spectral bound `R = d / N`, exact entangled
   second-moment subset expansion `E[X_k²] = ∑_S (∏_{j∈S}(d_j - 1))(∏_{j∉S} d_j) (ρ_S ⊗ I_{Sᶜ})`,
   repaired variance bound `σ² = 2^M d̃ / N`, and confirmed errata `e003` (Eq. B14 product of
   marginals fails on Bell state) and `e004` (Eqs. B9–B10 `λ_min ≥ -2/N` counterexample).
3. **Sec. III (Eqs. 8–10) & Appendix B (Proposition 1, Eqs. B19–B22)**: first-principles proof
   of Proposition 1 (`‖ρ - ρ̂‖₁ ≤ 4 r ‖ρ - L̂‖_∞` for Hilbert–Schmidt projection onto density
   matrices with `r = min(rank ρ, rank ρ̂)`), assembly with Matrix Bernstein into Theorem 1,
   Corollaries 1–2, and scaling regimes (`d̃ ≤ d`, global 2-design `M = 1`, local Pauli `3^M`).
4. **Sec. IV (Eqs. 11–14)**: sharp partial-transpose trace-norm bound
   `‖X^{T_B}‖₁ ≤ min(d_A, d_B) ‖X‖₁`, repaired negativity error bound
   `|N(ρ) - N(σ)| ≤ (min(d_A, d_B) / 2) ‖ρ - σ‖₁`, and confirmed major erratum `e001`
   (refuting Theorem 2's `|N(ρ) - N(ρ̂)| ≤ ε / 2` and trace-norm invariance of partial
   transpose on `|Φ_d⟩⟨Φ_d|` vs `(1/d) ∑_i |i,i⟩⟨i,i|` for all `d ≥ 3`).
5. **Appendix D (Eqs. D1–D3)**: spectrum and exact rank 8 of the noisy distributed GHZ state
   for `n ≥ 3` qubits (and rank 4 at `n = 2`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator Kronecker
open Matrix

namespace QatlibQuantumMeasurement.Papers.DistPLS26

/-! ### Common Helpers -/

/-- Rank-one operator `|v⟩⟨v|`. -/
public noncomputable def rankOne {α : Type*} (v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Valid density matrix: positive semidefinite with unit trace. -/
public def IsDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Index type for `M` quantum nodes of local dimensions `d : Fin M → ℕ`. -/
public abbrev TupleIdx {M : ℕ} (d : Fin M → ℕ) : Type :=
  ∀ j : Fin M, Fin (d j)

/-- Total Hilbert-space dimension `d = ∏_j d_j`. -/
public def totalDim {M : ℕ} (d : Fin M → ℕ) : ℕ :=
  ∏ j : Fin M, d j

/-- Effective dimension `d̃ = ∏_j (d_j - 1/2)` (Theorem 1, Eq. 8). -/
public noncomputable def effDim {M : ℕ} (d : Fin M → ℕ) : ℝ :=
  ∏ j : Fin M, ((d j : ℝ) - 1 / 2)

/-- `M`-fold tensor product of local operators `A j : Matrix (Fin (d j)) (Fin (d j)) ℂ`. -/
public noncomputable def tensorProd {M : ℕ} {d : Fin M → ℕ}
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  Matrix.of fun x y => ∏ j : Fin M, A j (x j) (y j)

private lemma posSemidef_sum_finset {α ι : Type*} [Fintype α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rankOne_isHermitian {α : Type*} (v : α → ℂ) : (rankOne v).IsHermitian := by
  ext i j
  simp [rankOne, mul_comm]

private lemma rankOne_posSemidef {α : Type*} [Fintype α] (v : α → ℂ) : (rankOne v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rankOne_isHermitian v, fun w => ?_⟩
  have hq : star w ⬝ᵥ (rankOne v).mulVec w =
      ((Complex.normSq (∑ i : α, star (v i) * w i) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, Pi.star_apply]
    have h1 : ∑ i : α, star (w i) * ∑ j : α, (v i * star (v j)) * w j =
        (∑ i : α, star (star (v i) * w i)) * (∑ j : α, star (v j) * w j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [star_mul, star_star]; ring
    rw [h1]
    simp_rw [Complex.star_def]
    rw [← map_sum, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
  rw [hq]
  exact Complex.nonneg_iff.mpr ⟨by simpa using Complex.normSq_nonneg _, by simp⟩

private lemma rankOne_trace {α : Type*} [Fintype α] (v : α → ℂ) :
    (rankOne v).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOne, Matrix.of_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma rankOne_mul_self {α : Type*} [Fintype α] (v : α → ℂ) (hv : star v ⬝ᵥ v = 1) :
    rankOne v * rankOne v = rankOne v := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply]
  have h1 : ∑ k : α, v i * star (v k) * (v k * star (v j)) =
      v i * star (v j) * (star v ⬝ᵥ v) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
  rw [h1, hv, mul_one]

private lemma rankOne_le_one {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ((1 : Matrix α α ℂ) - rankOne v).PosSemidef := by
  have hsq : ((1 : Matrix α α ℂ) - rankOne v)ᴴ * ((1 : Matrix α α ℂ) - rankOne v) =
      (1 : Matrix α α ℂ) - rankOne v := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (rankOne_isHermitian v).eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, rankOne_mul_self v hv]
    abel
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hale : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod s (fun _ => 1) f (fun _ _ => zero_le_one) hf

private lemma posSemidef_eq_sum_rankOne {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    A = ∑ r : α, ((hA.1.eigenvalues r : ℝ) : ℂ) •
      rankOne (fun a => (hA.1.eigenvectorBasis r).ofLp a) := by
  ext a b
  have hs := hA.1.spectral_theorem
  have hab := congrFun (congrFun hs a) b
  rw [hab]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.star_apply,
    RCLike.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma density_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    ((1 : Matrix α α ℂ) - ρ).PosSemidef := by
  rcases hρ with ⟨hρ_psd, hρ_tr⟩
  have hspec := posSemidef_eq_sum_rankOne hρ_psd
  have htr : ∑ r : α, hρ_psd.1.eigenvalues r = 1 := by
    have h1 := hρ_psd.1.sum_eigenvalues_eq_trace
    rw [hρ_tr] at h1
    exact Complex.ofReal_eq_one.mp h1
  have hle : ∀ r : α, hρ_psd.1.eigenvalues r ≤ 1 := fun r =>
    (Finset.single_le_sum (fun j _ => hρ_psd.eigenvalues_nonneg j) (Finset.mem_univ r)).trans_eq htr
  have h1 : (1 : Matrix α α ℂ) =
      ∑ r : α, rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) := by
    ext a b
    have hu : (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
        star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hρ_psd.1.eigenvectorUnitary.prop
    have hab := congrFun (congrFun hu a) b
    rw [← hab]
    simp only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.star_apply, Matrix.sum_apply, rankOne, Matrix.of_apply, Complex.star_def]
  have hsub : (1 : Matrix α α ℂ) - ρ =
      ∑ r : α, ((1 - hρ_psd.1.eigenvalues r : ℝ) : ℂ) •
        rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) := by
    calc (1 : Matrix α α ℂ) - ρ
        = (∑ r : α, rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)) -
          (∑ r : α, ((hρ_psd.1.eigenvalues r : ℝ) : ℂ) •
            rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)) :=
            congrArg₂ (· - ·) h1 hspec
      _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ext a b; simp [sub_mul]
  rw [hsub]
  exact posSemidef_sum_finset Finset.univ _ fun r _ =>
    (rankOne_posSemidef _).smul (ofReal_nonneg_complex (sub_nonneg.mpr (hle r)))

private lemma density_sq_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    (ρ * ρ).PosSemidef ∧ ((1 : Matrix α α ℂ) - ρ * ρ).PosSemidef := by
  rcases hρ with ⟨hρ_psd, hρ_tr⟩
  have hsq_psd : (ρ * ρ).PosSemidef := by
    rw [show ρ * ρ = ρᴴ * ρ by rw [hρ_psd.1.eq]]
    exact Matrix.posSemidef_conjTranspose_mul_self ρ
  refine ⟨hsq_psd, ?_⟩
  have htr : ∑ r : α, hρ_psd.1.eigenvalues r = 1 := by
    have h1 := hρ_psd.1.sum_eigenvalues_eq_trace
    rw [hρ_tr] at h1
    exact Complex.ofReal_eq_one.mp h1
  have hle : ∀ r : α, hρ_psd.1.eigenvalues r ≤ 1 := fun r =>
    (Finset.single_le_sum (fun j _ => hρ_psd.eigenvalues_nonneg j) (Finset.mem_univ r)).trans_eq htr
  have h1 : (1 : Matrix α α ℂ) =
      ∑ r : α, rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) := by
    ext a b
    have hu : (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
        star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hρ_psd.1.eigenvectorUnitary.prop
    have hab := congrFun (congrFun hu a) b
    rw [← hab]
    simp only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.star_apply, Matrix.sum_apply, rankOne, Matrix.of_apply, Complex.star_def]
  have hsq_spec : ρ * ρ =
      ∑ r : α, ((hρ_psd.1.eigenvalues r ^ 2 : ℝ) : ℂ) •
        rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) := by
    have hs := hρ_psd.1.spectral_theorem
    have hu : star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
        (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
      Unitary.coe_star_mul_self hρ_psd.1.eigenvectorUnitary
    have hmul : ρ * ρ = (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun r => ((hρ_psd.1.eigenvalues r ^ 2 : ℝ) : ℂ)) *
        star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) := by
      conv_lhs => rw [hs]
      simp only [Unitary.conjStarAlgAut_apply]
      calc (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues) *
              star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
              ((hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
                Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues) *
                star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ))
          = (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues) *
              (star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
                (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ)) *
              Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues) *
              star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) *
              (Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues) *
                Matrix.diagonal (RCLike.ofReal ∘ hρ_psd.1.eigenvalues)) *
              star (hρ_psd.1.eigenvectorUnitary : Matrix α α ℂ) := by
            rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext r; simp [sq]
    ext a b
    rw [hmul]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hsub : (1 : Matrix α α ℂ) - ρ * ρ =
      ∑ r : α, ((1 - hρ_psd.1.eigenvalues r ^ 2 : ℝ) : ℂ) •
        rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) := by
    calc (1 : Matrix α α ℂ) - ρ * ρ
        = (∑ r : α, rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)) -
          (∑ r : α, ((hρ_psd.1.eigenvalues r ^ 2 : ℝ) : ℂ) •
            rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)) :=
            congrArg₂ (· - ·) h1 hsq_spec
      _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ext a b; simp [sub_mul]
  rw [hsub]
  exact posSemidef_sum_finset Finset.univ _ fun r _ =>
    (rankOne_posSemidef _).smul (ofReal_nonneg_complex (by
      have h0 := hρ_psd.eigenvalues_nonneg r
      have hle1 := hle r
      nlinarith))

private lemma tensorProd_one {M : ℕ} {d : Fin M → ℕ} :
    tensorProd (fun j : Fin M => (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) = 1 := by
  ext x y
  simp only [tensorProd, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin M, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private lemma tensorProd_mul {M : ℕ} {d : Fin M → ℕ}
    (A B : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun j => A j * B j) := by
  ext x z
  simp only [Matrix.mul_apply, tensorProd, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => by rw [Finset.prod_mul_distrib]

private lemma tensorProd_trace {M : ℕ} {d : Fin M → ℕ}
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    (tensorProd A).trace = ∏ j : Fin M, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProd, Matrix.of_apply]
  exact (Fintype.prod_sum fun j a => A j a a).symm

private lemma tensorProd_conjTranspose {M : ℕ} {d : Fin M → ℕ}
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun j => (A j)ᴴ) := by
  ext x y
  simp [tensorProd, Matrix.conjTranspose_apply]

private lemma tensorProd_posSemidef {M : ℕ} {d : Fin M → ℕ}
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hA : ∀ j, (A j).PosSemidef) : (tensorProd A).PosSemidef := by
  have hsum : tensorProd A = ∑ r : TupleIdx d,
      ((∏ j : Fin M, (hA j).1.eigenvalues (r j) : ℝ) : ℂ) •
        rankOne (fun x : TupleIdx d => ∏ j, ((hA j).1.eigenvectorBasis (r j)).ofLp (x j)) := by
    ext x y
    simp only [tensorProd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      rankOne, Complex.star_def, map_prod]
    conv_lhs =>
      arg 2; ext j
      rw [posSemidef_eq_sum_rankOne (hA j)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply,
      Complex.star_def]
    rw [Fintype.prod_sum (fun j rj =>
      ((hA j).1.eigenvalues rj : ℂ) *
        (((hA j).1.eigenvectorBasis rj).ofLp (x j) *
          (starRingEnd ℂ) (((hA j).1.eigenvectorBasis rj).ofLp (y j))))]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hsum]
  exact posSemidef_sum_finset Finset.univ _ fun r _ =>
    (rankOne_posSemidef _).smul (ofReal_nonneg_complex
      (Finset.prod_nonneg fun j _ => (hA j).eigenvalues_nonneg (r j)))

private lemma tensorProd_add_expand {M : ℕ} {d : Fin M → ℕ}
    (A B : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    tensorProd (fun j => A j + B j) =
      ∑ S : Finset (Fin M), tensorProd (fun j => if j ∈ S then A j else B j) := by
  ext x y
  simp only [tensorProd, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin M)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hite : ∏ j : Fin M, (if j ∈ S then A j (x j) (y j) else B j (x j) (y j)) =
      (∏ j ∈ S, A j (x j) (y j)) * ∏ j ∈ Finset.univ \ S, B j (x j) (y j) := by
    rw [Finset.prod_ite]
    congr 1
    · refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
    · refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
  rw [← hite]
  refine Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl

private lemma matrix_eq_sum_tensor_units {M : ℕ} {d : Fin M → ℕ}
    (X : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    X = ∑ x : TupleIdx d, ∑ y : TupleIdx d,
      X x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ)) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorProd, Matrix.of_apply,
    Matrix.single_apply]
  have hprod : ∀ x y : TupleIdx d,
      (∏ j : Fin M, if x j = a j ∧ y j = b j then (1 : ℂ) else 0) =
        if x = a ∧ y = b then (1 : ℂ) else 0 := fun x y => by
    by_cases h : x = a ∧ y = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ j : Fin M, ¬(x j = a j ∧ y j = b j) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [hprod]
  have hinner : ∀ x : TupleIdx d,
      ∑ y : TupleIdx d, X x y * (if x = a ∧ y = b then (1 : ℂ) else 0) =
        if x = a then X x b else 0 := fun x => by
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  simp_rw [hinner]
  simp

private lemma herm_opNorm_le_of_loewner {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hhi : ((c : ℂ) • (1 : Matrix α α ℂ) - A).PosSemidef)
    (hlo : ((c : ℂ) • (1 : Matrix α α ℂ) + A).PosSemidef) : ‖A‖ ≤ c := by
  have heig : ∀ i : α, |hA.eigenvalues i| ≤ c := fun i => by
    set v : α → ℂ := fun a => (hA.eigenvectorBasis i).ofLp a
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h1
      rw [dotProduct_comm] at h1
      exact h1
    have hAv : A.mulVec v = (hA.eigenvalues i : ℂ) • v := hA.mulVec_eigenvectorBasis i
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhi).2 v
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at h1
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
        dotProduct_add, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at h2
    have h1r : 0 ≤ c - hA.eigenvalues i := by
      have := (Complex.nonneg_iff.mp h1).1; simpa using this
    have h2r : 0 ≤ c + hA.eigenvalues i := by
      have := (Complex.nonneg_iff.mp h2).1; simpa using this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hU_op : ∀ U : Matrix.unitaryGroup α ℂ, ‖U.val‖ ≤ 1 := fun U => by
    have hsq : ‖U.val‖ * ‖U.val‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self U.val]
      have h1 : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.2 |>.1
      rw [h1]
      have h1n : ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
        rw [show (1 : Matrix α α ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
          (Matrix.diagonal_one).symm, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
      exact h1n
    nlinarith [norm_nonneg U.val]
  have hspec := hA.spectral_theorem
  rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply]
  have hD : ‖Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc).mpr fun i => by
      simpa [Complex.norm_real, Real.norm_eq_abs] using heig i
  have hu := hU_op hA.eigenvectorUnitary
  have hn1 : 0 ≤ ‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ := norm_nonneg _
  have hnD : 0 ≤ ‖Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖ := norm_nonneg _
  have hstep1 : ‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ *
      ‖Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖ ≤ 1 * c :=
    mul_le_mul hu hD hnD zero_le_one
  have hstep2 : (‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ *
      ‖Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖) *
      ‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ ≤ (1 * c) * 1 :=
    mul_le_mul hstep1 hu hn1 (mul_nonneg zero_le_one hc)
  calc ‖(hA.eigenvectorUnitary : Matrix α α ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star (hA.eigenvectorUnitary : Matrix α α ℂ))‖
      ≤ ‖(hA.eigenvectorUnitary : Matrix α α ℂ) *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖ *
          ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ))‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ *
          ‖Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))‖) *
          ‖(hA.eigenvectorUnitary : Matrix α α ℂ)‖ := by
        rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * c) * 1 := hstep2
    _ = c := by ring

/-! ### Part 1: Node Projective 2-Designs, Closed-Form LS Estimator & Unbiasedness (Eqs. 1–6, App. A) -/

/-- A projective 2-design `{|v_k⟩⟨v_k|}_{k=1}^m` in `ℂ^d` (Sec. II, Eqs. 1–2), characterized by
unit vectors and the Haar second-moment operator action `(1/m) ∑_k Tr(|v_k⟩⟨v_k| X) |v_k⟩⟨v_k| =
(X + Tr(X) I) / (d (d + 1))`. -/
public def IsProjectiveTwoDesign {d m : ℕ} (v : Fin m → Fin d → ℂ) : Prop :=
  0 < d ∧ 0 < m ∧
  (∀ k : Fin m, star (v k) ⬝ᵥ v k = 1) ∧
  ∀ X : Matrix (Fin d) (Fin d) ℂ,
    ((1 : ℂ) / (m : ℂ)) • ∑ k : Fin m, (rankOne (v k) * X).trace • rankOne (v k) =
      ((1 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) • (X + X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))

/-- Node 2-design POVM element `E_k = (d / m) ⊗_j |v_{k_j}^j⟩⟨v_{k_j}^j|` (Sec. II, Eq. 3). -/
public noncomputable def nodePOVM {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (k : TupleIdx m) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  (∏ j : Fin M, ((d j : ℂ) / (m j : ℂ))) • tensorProd (fun j => rankOne (v j (k j)))

/-- Measurement linear map `M(X)_k = Tr(E_k X)` (Sec. II, Eq. 4). -/
public noncomputable def measMap {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (X : Matrix (TupleIdx d) (TupleIdx d) ℂ) (k : TupleIdx m) : ℂ :=
  (nodePOVM v k * X).trace

/-- Adjoint measurement map `M†(f) = ∑_k f_k E_k` (App. A, Eqs. A7, A11). -/
public noncomputable def measAdj {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (f : TupleIdx m → ℂ) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  ∑ k : TupleIdx m, f k • nodePOVM v k

/-- Single-shot LS snapshot `X_k = ⊗_j [(d_j + 1)|v_{k_j}^j⟩⟨v_{k_j}^j| - I_j]`
(corrected Eq. 6, App. A Eq. A13, App. B Eq. B5). -/
public noncomputable def lsSnapshot {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (k : TupleIdx m) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  tensorProd (fun j => ((d j : ℂ) + 1) • rankOne (v j (k j)) - (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ))

/-- Closed-form least-squares estimator `L̂(f) = ∑_k f_k X_k` (corrected Eq. 6, Eq. A13). -/
public noncomputable def lsEstimator {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (f : TupleIdx m → ℝ) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  ∑ k : TupleIdx m, (f k : ℂ) • lsSnapshot v k

/-- Explicit inverse `(M† M)⁻¹` on multi-node matrices (App. A, Eq. A10), extended linearly from
tensor products. -/
public noncomputable def lsInverseOp {M : ℕ} (d m : Fin M → ℕ)
    (Y : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  ∑ x : TupleIdx d, ∑ y : TupleIdx d, Y x y •
    ((∏ j : Fin M, ((m j : ℂ) / (d j : ℂ))) •
      tensorProd (fun j =>
        ((d j : ℂ) + 1) • Matrix.single (x j) (y j) (1 : ℂ) -
        (if x j = y j then (1 : ℂ) else 0) • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)))

private lemma lsInverseOp_add {M : ℕ} (d m : Fin M → ℕ)
    (Y₁ Y₂ : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    lsInverseOp d m (Y₁ + Y₂) = lsInverseOp d m Y₁ + lsInverseOp d m Y₂ := by
  simp only [lsInverseOp, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private lemma lsInverseOp_smul {M : ℕ} (d m : Fin M → ℕ) (c : ℂ)
    (Y : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    lsInverseOp d m (c • Y) = c • lsInverseOp d m Y := by
  simp only [lsInverseOp, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma lsInverseOp_sum {M : ℕ} (d m : Fin M → ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    lsInverseOp d m (∑ i ∈ s, g i) = ∑ i ∈ s, lsInverseOp d m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lsInverseOp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lsInverseOp_add, ih, Finset.sum_insert ha]

private lemma measAdj_measMap_add {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (X Y : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    measAdj v (measMap v (X + Y)) = measAdj v (measMap v X) + measAdj v (measMap v Y) := by
  simp only [measAdj, measMap, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]

private lemma measAdj_measMap_smul {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (c : ℂ)
    (X : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    measAdj v (measMap v (c • X)) = c • measAdj v (measMap v X) := by
  simp only [measAdj, measMap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul,
    Finset.smul_sum]

private lemma measAdj_measMap_sum {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    measAdj v (measMap v (∑ i ∈ s, g i)) = ∑ i ∈ s, measAdj v (measMap v (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measAdj, measMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, measAdj_measMap_add, ih, Finset.sum_insert ha]

private lemma lsInverseOp_tensorProd {M : ℕ} (d m : Fin M → ℕ)
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    lsInverseOp d m (tensorProd A) =
      (∏ j : Fin M, ((m j : ℂ) / (d j : ℂ))) •
        tensorProd (fun j => ((d j : ℂ) + 1) • A j - (A j).trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
  ext a b
  simp only [lsInverseOp, tensorProd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply, Matrix.trace,
    Matrix.diag_apply]
  have hpull : ∀ x y : TupleIdx d,
      (∏ j : Fin M, A j (x j) (y j)) *
        ((∏ j : Fin M, (m j : ℂ) / (d j : ℂ)) *
          ∏ j : Fin M, (((d j : ℂ) + 1) * (if x j = a j ∧ y j = b j then 1 else 0) -
            (if x j = y j then 1 else 0) * (if a j = b j then 1 else 0))) =
      (∏ j : Fin M, (m j : ℂ) / (d j : ℂ)) *
        ∏ j : Fin M, A j (x j) (y j) *
          (((d j : ℂ) + 1) * (if x j = a j ∧ y j = b j then 1 else 0) -
            (if x j = y j then 1 else 0) * (if a j = b j then 1 else 0)) := fun x y => by
    rw [← mul_assoc, mul_comm (∏ j, A j (x j) (y j)), mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  have h1 : ∀ x : TupleIdx d,
      ∑ y : ∀ j : Fin M, Fin (d j), ∏ j : Fin M, A j (x j) (y j) *
          (((d j : ℂ) + 1) * (if x j = a j ∧ y j = b j then 1 else 0) -
            (if x j = y j then 1 else 0) * (if a j = b j then 1 else 0)) =
      ∏ j : Fin M, ∑ yj : Fin (d j), A j (x j) yj *
          (((d j : ℂ) + 1) * (if x j = a j ∧ yj = b j then 1 else 0) -
            (if x j = yj then 1 else 0) * (if a j = b j then 1 else 0)) := fun x =>
    (Fintype.prod_sum (fun j yj => A j (x j) yj *
          (((d j : ℂ) + 1) * (if x j = a j ∧ yj = b j then 1 else 0) -
            (if x j = yj then 1 else 0) * (if a j = b j then 1 else 0)))).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j xj => ∑ yj : Fin (d j), A j xj yj *
          (((d j : ℂ) + 1) * (if xj = a j ∧ yj = b j then 1 else 0) -
            (if xj = yj then 1 else 0) * (if a j = b j then 1 else 0)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hinner : ∀ xj : Fin (d j),
      ∑ yj : Fin (d j), A j xj yj *
          (((d j : ℂ) + 1) * (if xj = a j ∧ yj = b j then 1 else 0) -
            (if xj = yj then 1 else 0) * (if a j = b j then 1 else 0)) =
      (if xj = a j then ((d j : ℂ) + 1) * A j xj (b j) else 0) -
        A j xj xj * (if a j = b j then 1 else 0) := fun xj => by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · by_cases hxa : xj = a j
      · subst hxa; simp [mul_comm]
      · simp [hxa]
    · simp [mul_comm]
  simp_rw [hinner, Finset.sum_sub_distrib]
  simp

private lemma single_node_one_design {d m : ℕ} {v : Fin m → Fin d → ℂ}
    (hv : IsProjectiveTwoDesign v) :
    ((d : ℂ) / (m : ℂ)) • ∑ k : Fin m, rankOne (v k) = 1 := by
  rcases hv with ⟨hd, hm, hunit, h2⟩
  have hI := h2 1
  have htr : ∀ k : Fin m, (rankOne (v k) * (1 : Matrix (Fin d) (Fin d) ℂ)).trace = 1 := fun k => by
    rw [Matrix.mul_one, rankOne_trace, hunit k]
  simp_rw [htr, one_smul] at hI
  have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by
    simp [Matrix.trace]
  rw [htr1] at hI
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hstep : ((d : ℂ) / (m : ℂ)) • ∑ k : Fin m, rankOne (v k) =
      (d : ℂ) • (((1 : ℂ) / (m : ℂ)) • ∑ k : Fin m, rankOne (v k)) := by
    rw [smul_smul]; congr 1; ring
  rw [hstep, hI, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · field_simp [hdne, hd1ne]; ring
  · ring

private lemma single_node_channel_action {d m : ℕ} {v : Fin m → Fin d → ℂ}
    (hv : IsProjectiveTwoDesign v) (X : Matrix (Fin d) (Fin d) ℂ) :
    ((d : ℂ) / (m : ℂ)) ^ 2 • ∑ k : Fin m, (rankOne (v k) * X).trace • rankOne (v k) =
      ((d : ℂ) / ((m : ℂ) * ((d : ℂ) + 1))) • (X + X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rcases hv with ⟨hd, hm, _, h2⟩
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd1ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hfac : ((d : ℂ) / (m : ℂ)) ^ 2 • ∑ k : Fin m, (rankOne (v k) * X).trace • rankOne (v k) =
      ((d : ℂ) ^ 2 / (m : ℂ)) • (((1 : ℂ) / (m : ℂ)) • ∑ k : Fin m, (rankOne (v k) * X).trace • rankOne (v k)) := by
    rw [smul_smul]; congr 1; field_simp [hmne]
  rw [hfac, h2 X, smul_smul]
  congr 1
  field_simp [hdne, hmne, hd1ne]

private lemma single_node_channel_inv_right {d m : ℕ} {v : Fin m → Fin d → ℂ}
    (hv : IsProjectiveTwoDesign v) (X : Matrix (Fin d) (Fin d) ℂ) :
    ((d : ℂ) / (m : ℂ)) ^ 2 • ∑ k : Fin m,
        (rankOne (v k) * (((m : ℂ) / (d : ℂ)) • (((d : ℂ) + 1) • X - X.trace • 1))).trace • rankOne (v k) = X := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.1.ne'
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.2.1.ne'
  have hd1ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  rw [single_node_channel_action hv]
  have htr : (((m : ℂ) / (d : ℂ)) • (((d : ℂ) + 1) • X - X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))).trace =
      ((m : ℂ) / (d : ℂ)) * X.trace := by
    simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  rw [htr]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hdne, hmne, hd1ne]
  ring

private lemma single_node_channel_inv_left {d m : ℕ} {v : Fin m → Fin d → ℂ}
    (hv : IsProjectiveTwoDesign v) (X : Matrix (Fin d) (Fin d) ℂ) :
    let Y := ((d : ℂ) / (m : ℂ)) ^ 2 • ∑ k : Fin m, (rankOne (v k) * X).trace • rankOne (v k)
    ((m : ℂ) / (d : ℂ)) • (((d : ℂ) + 1) • Y - Y.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) = X := by
  intro Y
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.1.ne'
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.2.1.ne'
  have hd1ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hY : Y = ((d : ℂ) / ((m : ℂ) * ((d : ℂ) + 1))) • (X + X.trace • 1) :=
    single_node_channel_action hv X
  have hYtr : Y.trace = ((d : ℂ) / (m : ℂ)) * X.trace := by
    rw [hY]
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hdne, hmne, hd1ne]
    ring
  rw [hYtr, hY]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hdne, hmne, hd1ne]
  ring

private lemma measMap_tensorProd {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) (k : TupleIdx m) :
    measMap v (tensorProd A) k =
      ∏ j : Fin M, ((d j : ℂ) / (m j : ℂ)) * (rankOne (v j (k j)) * A j).trace := by
  unfold measMap nodePOVM
  rw [Matrix.smul_mul, Matrix.trace_smul, tensorProd_mul, tensorProd_trace, smul_eq_mul,
      ← Finset.prod_mul_distrib]

private lemma measAdj_measMap_tensorProd {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    measAdj v (measMap v (tensorProd A)) =
      tensorProd (fun j =>
        ((d j : ℂ) / (m j : ℂ)) ^ 2 • ∑ kj : Fin (m j), (rankOne (v j kj) * A j).trace • rankOne (v j kj)) := by
  ext a b
  have h1 : measAdj v (measMap v (tensorProd A)) a b =
      ∑ k : TupleIdx m, (∏ j : Fin M, ((d j : ℂ) / (m j : ℂ)) * (rankOne (v j (k j)) * A j).trace) *
        ((∏ j : Fin M, (d j : ℂ) / (m j : ℂ)) * ∏ j : Fin M, rankOne (v j (k j)) (a j) (b j)) := by
    simp only [measAdj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [measMap_tensorProd]
    simp only [nodePOVM, Matrix.smul_apply, smul_eq_mul, tensorProd, Matrix.of_apply]
  rw [h1]
  have hterm : ∀ k : TupleIdx m,
      (∏ j : Fin M, ((d j : ℂ) / (m j : ℂ)) * (rankOne (v j (k j)) * A j).trace) *
        ((∏ j : Fin M, (d j : ℂ) / (m j : ℂ)) * ∏ j : Fin M, rankOne (v j (k j)) (a j) (b j)) =
      ∏ j : Fin M, (((d j : ℂ) / (m j : ℂ)) ^ 2 *
        ((rankOne (v j (k j)) * A j).trace * rankOne (v j (k j)) (a j) (b j))) := fun k => by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j kj => ((d j : ℂ) / (m j : ℂ)) ^ 2 *
      ((rankOne (v j kj) * A j).trace * rankOne (v j kj) (a j) (b j)))]
  simp only [tensorProd, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine Finset.prod_congr rfl fun j _ => by rw [← Finset.mul_sum]

/-- **Sec. II (Eqs. 3–6) & Appendix A (Eqs. A1–A13): Node 2-Design POVM, Channel Inverse,
Closed-Form LS Estimator, Unique Global Optimality & Exact Unbiasedness**:
For any `M` nodes with local projective 2-designs `v j`:
1. Every POVM element `nodePOVM v k` is PSD and `∑_k nodePOVM v k = 1` (Eq. 3);
2. Single-node inverse (Eq. A1): `(M_j† M_j) ∘ (M_j† M_j)⁻¹ = id`;
3. Multi-node channel inverse (Eqs. A6–A10): `(M† M) ∘ lsInverseOp = id` and
   `lsInverseOp ∘ (M† M) = id` on ALL matrices (including arbitrary entangled states);
4. Closed-form LS estimator (Eqs. A11–A13, fixed Eq. 6): `lsInverseOp (M† f) = lsEstimator v f`,
   which is Hermitian with trace `∑_k f_k`, and for every Hermitian `X` satisfies the exact
   Pythagorean LS decomposition `∑_k ‖f_k - M(X)_k‖² = ∑_k ‖f_k - M(L̂)_k‖² + ∑_k ‖M(X - L̂)_k‖²`
   (uniquely minimizing Eq. 5);
5. Exact unbiasedness (App. B, p. 14): `∑_k M(ρ)_k • lsSnapshot v k = ρ` for every matrix `ρ`. -/
public theorem node_two_design_ls_estimator_eq3_eq6_appA {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (hv : ∀ j : Fin M, IsProjectiveTwoDesign (v j)) :
    (∀ k : TupleIdx m, (nodePOVM v k).PosSemidef) ∧
    (∑ k : TupleIdx m, nodePOVM v k = 1) ∧
    (∀ (j : Fin M) (X : Matrix (Fin (d j)) (Fin (d j)) ℂ),
      ((d j : ℂ) / (m j : ℂ)) ^ 2 • ∑ kj : Fin (m j),
        (rankOne (v j kj) * (((m j : ℂ) / (d j : ℂ)) • (((d j : ℂ) + 1) • X - X.trace • 1))).trace •
          rankOne (v j kj) = X) ∧
    (∀ Y : Matrix (TupleIdx d) (TupleIdx d) ℂ, measAdj v (measMap v (lsInverseOp d m Y)) = Y) ∧
    (∀ X : Matrix (TupleIdx d) (TupleIdx d) ℂ, lsInverseOp d m (measAdj v (measMap v X)) = X) ∧
    (∀ f : TupleIdx m → ℝ,
      lsInverseOp d m (measAdj v (fun k => (f k : ℂ))) = lsEstimator v f ∧
      (lsEstimator v f).IsHermitian ∧
      (lsEstimator v f).trace = ((∑ k : TupleIdx m, f k : ℝ) : ℂ) ∧
      ∀ X : Matrix (TupleIdx d) (TupleIdx d) ℂ, X.IsHermitian →
        ∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v X k‖ ^ 2 =
          (∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v (lsEstimator v f) k‖ ^ 2) +
          (∑ k : TupleIdx m, ‖measMap v (X - lsEstimator v f) k‖ ^ 2)) ∧
    (∀ ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ,
      ∑ k : TupleIdx m, measMap v ρ k • lsSnapshot v k = ρ) := by
  have hpovm_psd : ∀ k : TupleIdx m, (nodePOVM v k).PosSemidef := fun k => by
    have hcoeff : 0 ≤ ∏ j : Fin M, ((d j : ℝ) / (m j : ℝ)) :=
      Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcast : (∏ j : Fin M, ((d j : ℂ) / (m j : ℂ))) =
        ((∏ j : Fin M, ((d j : ℝ) / (m j : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    unfold nodePOVM
    rw [hcast]
    exact (tensorProd_posSemidef _ fun j => rankOne_posSemidef _).smul (ofReal_nonneg_complex hcoeff)
  have hpovm_sum : ∑ k : TupleIdx m, nodePOVM v k = 1 := by
    rw [← tensorProd_one]
    ext a b
    have hlhs : (∑ k : TupleIdx m, nodePOVM v k) a b =
        ∑ k : ∀ j : Fin M, Fin (m j),
          ∏ j : Fin M, ((d j : ℂ) / (m j : ℂ)) * rankOne (v j (k j)) (a j) (b j) := by
      simp only [nodePOVM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorProd, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => (Finset.prod_mul_distrib).symm
    rw [hlhs, ← Fintype.prod_sum (fun j kj => ((d j : ℂ) / (m j : ℂ)) * rankOne (v j kj) (a j) (b j))]
    simp only [tensorProd, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    have h1 := congrFun (congrFun (single_node_one_design (hv j)) (a j)) (b j)
    simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h1
  have hsingle : ∀ (j : Fin M) (X : Matrix (Fin (d j)) (Fin (d j)) ℂ),
      ((d j : ℂ) / (m j : ℂ)) ^ 2 • ∑ kj : Fin (m j),
        (rankOne (v j kj) * (((m j : ℂ) / (d j : ℂ)) • (((d j : ℂ) + 1) • X - X.trace • 1))).trace •
          rankOne (v j kj) = X := fun j X => single_node_channel_inv_right (hv j) X
  have hright : ∀ Y : Matrix (TupleIdx d) (TupleIdx d) ℂ,
      measAdj v (measMap v (lsInverseOp d m Y)) = Y := by
    intro Y
    have htensor : ∀ A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ,
        measAdj v (measMap v (lsInverseOp d m (tensorProd A))) = tensorProd A := fun A => by
      rw [lsInverseOp_tensorProd, measAdj_measMap_smul, measAdj_measMap_tensorProd]
      have hpull : (∏ j : Fin M, (m j : ℂ) / (d j : ℂ)) •
          tensorProd (fun j =>
            ((d j : ℂ) / (m j : ℂ)) ^ 2 • ∑ kj : Fin (m j),
              (rankOne (v j kj) * (((d j : ℂ) + 1) • A j - (A j).trace • 1)).trace • rankOne (v j kj)) =
          tensorProd (fun j =>
            ((d j : ℂ) / (m j : ℂ)) ^ 2 • ∑ kj : Fin (m j),
              (rankOne (v j kj) * (((m j : ℂ) / (d j : ℂ)) • (((d j : ℂ) + 1) • A j - (A j).trace • 1))).trace •
                rankOne (v j kj)) := by
        ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, tensorProd, Matrix.of_apply,
          Matrix.mul_smul, Matrix.trace_smul, Matrix.sum_apply]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      congr 1; funext j
      exact single_node_channel_inv_right (hv j) (A j)
    have hexp := matrix_eq_sum_tensor_units Y
    calc measAdj v (measMap v (lsInverseOp d m Y))
        = measAdj v (measMap v (lsInverseOp d m (∑ x : TupleIdx d, ∑ y : TupleIdx d,
            Y x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))))) := by
            congr 3
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d,
            Y x y • measAdj v (measMap v (lsInverseOp d m (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))))) := by
            simp_rw [lsInverseOp_sum, measAdj_measMap_sum, lsInverseOp_smul, measAdj_measMap_smul]
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d,
            Y x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ)) := by
            simp_rw [htensor]
      _ = Y := hexp.symm
  have hleft : ∀ X : Matrix (TupleIdx d) (TupleIdx d) ℂ,
      lsInverseOp d m (measAdj v (measMap v X)) = X := by
    intro X
    have htensor : ∀ A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ,
        lsInverseOp d m (measAdj v (measMap v (tensorProd A))) = tensorProd A := fun A => by
      rw [measAdj_measMap_tensorProd, lsInverseOp_tensorProd]
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, tensorProd, Matrix.of_apply]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj := congrFun (congrFun (single_node_channel_inv_left (hv j) (A j)) (a j)) (b j)
      simpa [Matrix.smul_apply, smul_eq_mul] using hj
    have hexp := matrix_eq_sum_tensor_units X
    calc lsInverseOp d m (measAdj v (measMap v X))
        = lsInverseOp d m (measAdj v (measMap v (∑ x : TupleIdx d, ∑ y : TupleIdx d,
            X x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))))) := by
            congr 3
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d,
            X x y • lsInverseOp d m (measAdj v (measMap v (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))))) := by
            simp_rw [measAdj_measMap_sum, lsInverseOp_sum, measAdj_measMap_smul, lsInverseOp_smul]
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d,
            X x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ)) := by
            simp_rw [htensor]
      _ = X := hexp.symm
  have hinv_povm : ∀ k : TupleIdx m, lsInverseOp d m (nodePOVM v k) = lsSnapshot v k := fun k => by
    unfold nodePOVM lsSnapshot
    rw [lsInverseOp_smul, lsInverseOp_tensorProd, smul_smul]
    have hcancel : (∏ j : Fin M, (d j : ℂ) / (m j : ℂ)) * (∏ j : Fin M, (m j : ℂ) / (d j : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      have hdne : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hv j).1.ne'
      have hmne : (m j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hv j).2.1.ne'
      field_simp [hdne, hmne]
    rw [hcancel, one_smul]
    congr 1; funext j
    rw [rankOne_trace, (hv j).2.2.1 (k j), one_smul]
  have hsnap_herm : ∀ k : TupleIdx m, (lsSnapshot v k).IsHermitian := fun k => by
    unfold lsSnapshot
    rw [Matrix.IsHermitian, tensorProd_conjTranspose]
    congr 1; funext j
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (rankOne_isHermitian _).eq, Complex.star_def, map_add, map_natCast, map_one]
  have hsnap_tr : ∀ k : TupleIdx m, (lsSnapshot v k).trace = 1 := fun k => by
    unfold lsSnapshot
    rw [tensorProd_trace]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [Matrix.trace_sub, Matrix.trace_smul, rankOne_trace, (hv j).2.2.1 (k j),
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  have hls : ∀ f : TupleIdx m → ℝ,
      lsInverseOp d m (measAdj v (fun k => (f k : ℂ))) = lsEstimator v f ∧
      (lsEstimator v f).IsHermitian ∧
      (lsEstimator v f).trace = ((∑ k : TupleIdx m, f k : ℝ) : ℂ) ∧
      ∀ X : Matrix (TupleIdx d) (TupleIdx d) ℂ, X.IsHermitian →
        ∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v X k‖ ^ 2 =
          (∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v (lsEstimator v f) k‖ ^ 2) +
          (∑ k : TupleIdx m, ‖measMap v (X - lsEstimator v f) k‖ ^ 2) := by
    intro f
    have heq_est : lsInverseOp d m (measAdj v (fun k => (f k : ℂ))) = lsEstimator v f := by
      unfold measAdj lsEstimator
      rw [lsInverseOp_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [lsInverseOp_smul, hinv_povm k]
    have hherm : (lsEstimator v f).IsHermitian := by
      unfold lsEstimator
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hsnap_herm k).eq]
    have htr : (lsEstimator v f).trace = ((∑ k : TupleIdx m, f k : ℝ) : ℂ) := by
      unfold lsEstimator
      rw [Matrix.trace_sum]
      push_cast
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.trace_smul, hsnap_tr k, smul_eq_mul, mul_one]
    have hpyth : ∀ X : Matrix (TupleIdx d) (TupleIdx d) ℂ, X.IsHermitian →
        ∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v X k‖ ^ 2 =
          (∑ k : TupleIdx m, ‖(f k : ℂ) - measMap v (lsEstimator v f) k‖ ^ 2) +
          (∑ k : TupleIdx m, ‖measMap v (X - lsEstimator v f) k‖ ^ 2) := by
      intro X hX
      set L := lsEstimator v f
      have hnorm_eq : measAdj v (measMap v L) = measAdj v (fun k => (f k : ℂ)) := by
        rw [← heq_est, hright]
      have hreal_M : ∀ (H : Matrix (TupleIdx d) (TupleIdx d) ℂ), H.IsHermitian →
          ∀ k, star (measMap v H k) = measMap v H k := fun H hH k => by
        unfold measMap
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, (hpovm_psd k).1.eq,
            Matrix.trace_mul_comm]
      have hcross : ∑ k : TupleIdx m,
          ((f k : ℂ) - measMap v L k) * star (measMap v (X - L) k) = 0 := by
        have h1 : ∀ k : TupleIdx m,
            ((f k : ℂ) - measMap v L k) * star (measMap v (X - L) k) =
            ((((f k : ℂ) - measMap v L k) • nodePOVM v k) * (X - L)).trace := fun k => by
          rw [hreal_M (X - L) (hX.sub hherm) k]
          simp [measMap, Matrix.trace_smul]
        simp_rw [h1, ← Matrix.trace_sum, ← Matrix.sum_mul]
        have hsum0 : ∑ k : TupleIdx m, ((f k : ℂ) - measMap v L k) • nodePOVM v k = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hnorm_eq.symm
        rw [hsum0, Matrix.zero_mul, Matrix.trace_zero]
      have hexp : ∀ k : TupleIdx m,
          ‖(f k : ℂ) - measMap v X k‖ ^ 2 =
            ‖(f k : ℂ) - measMap v L k‖ ^ 2 + ‖measMap v (X - L) k‖ ^ 2 -
              2 * (((f k : ℂ) - measMap v L k) * star (measMap v (X - L) k)).re := fun k => by
        have hsub : (f k : ℂ) - measMap v X k =
            ((f k : ℂ) - measMap v L k) - measMap v (X - L) k := by
          simp [measMap, Matrix.mul_sub, Matrix.trace_sub]
        rw [hsub]
        set a : ℂ := (f k : ℂ) - measMap v L k
        set b : ℂ := measMap v (X - L) k
        have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns (a - b), hns a, hns b]
        simp [Complex.sub_re, Complex.sub_im, Complex.mul_re]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Complex.re_sum, hcross, Complex.zero_re, mul_zero, sub_zero]
    exact ⟨heq_est, hherm, htr, hpyth⟩
  have hunbiased : ∀ ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ,
      ∑ k : TupleIdx m, measMap v ρ k • lsSnapshot v k = ρ := by
    intro ρ
    calc ∑ k : TupleIdx m, measMap v ρ k • lsSnapshot v k
        = ∑ k : TupleIdx m, measMap v ρ k • lsInverseOp d m (nodePOVM v k) := by
          simp_rw [hinv_povm]
      _ = lsInverseOp d m (measAdj v (measMap v ρ)) := by
          unfold measAdj; rw [lsInverseOp_sum]; simp_rw [lsInverseOp_smul]
      _ = ρ := hleft ρ
  exact ⟨hpovm_psd, hpovm_sum, hsingle, hright, hleft, hls, hunbiased⟩

/-- **Confirmed Erratum `e002` (Sec. II, Eq. 6, p. 4)**:
Eq. (6) omits outer parentheses around `(d_j + 1)`, printing `(d_j + 1)|v⟩⟨v| - I_j/(d_j + 1)`
instead of `(d_j + 1)(|v⟩⟨v| - I_j/(d_j + 1)) = (d_j + 1)|v⟩⟨v| - I_j` (Eq. A13 / B5).
For a single qubit (`d = 2`) with `v = ![1, 0]`, the misprinted snapshot has trace `7/3 ≠ 1`,
whereas the corrected Eq. (A13)/(B5) snapshot has trace `1`. -/
public theorem erratum_e002_eq6_missing_outer_parentheses :
    let v : Fin 2 → ℂ := ![1, 0]
    let misprinted : Matrix (Fin 2) (Fin 2) ℂ :=
      (3 : ℂ) • rankOne v - ((1 : ℂ) / 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let corrected : Matrix (Fin 2) (Fin 2) ℂ :=
      (3 : ℂ) • rankOne v - (1 : Matrix (Fin 2) (Fin 2) ℂ)
    misprinted.trace = (7 : ℂ) / 3 ∧ misprinted.trace ≠ 1 ∧ corrected.trace = 1 := by
  intro v misprinted corrected
  have hv : (rankOne v).trace = 1 := by
    simp [rankOne, Matrix.trace, Fin.sum_univ_two, v]
  have h1 : misprinted.trace = (7 : ℂ) / 3 := by
    simp only [misprinted, Matrix.trace_sub, Matrix.trace_smul, hv, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    norm_num
  have h2 : corrected.trace = 1 := by
    simp only [corrected, Matrix.trace_sub, Matrix.trace_smul, hv, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num, h2⟩

/-! ### Part 2: Spectral Bound `R = d/N`, Exact Entangled Second Moment & Repaired Variance `σ²` -/

/-- Embedded reduced operator `ρ_S ⊗ I_{Sᶜ}` obtained by tracing out the complement of `S ⊆ Fin M`
and tensoring with identity on `Sᶜ`. -/
public noncomputable def partialTraceEmbed {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M))
    (ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ) : Matrix (TupleIdx d) (TupleIdx d) ℂ :=
  Matrix.of fun x y =>
    if ∀ j : Fin M, j ∉ S → x j = y j then
      ∑ z : TupleIdx d,
        if ∀ j : Fin M, j ∈ S → z j = x j then
          ρ z (fun j => if j ∈ S then y j else z j)
        else 0
    else 0

private lemma partialTraceEmbed_add {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M))
    (A B : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    partialTraceEmbed S (A + B) = partialTraceEmbed S A + partialTraceEmbed S B := by
  ext x y
  simp only [partialTraceEmbed, Matrix.of_apply, Matrix.add_apply]
  split_ifs with h
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  · ring

private lemma partialTraceEmbed_smul {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M)) (c : ℂ)
    (A : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    partialTraceEmbed S (c • A) = c • partialTraceEmbed S A := by
  ext x y
  simp only [partialTraceEmbed, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  · ring

private lemma partialTraceEmbed_sum {M : ℕ} {d : Fin M → ℕ} {ι : Type*} (S : Finset (Fin M))
    (t : Finset ι) (g : ι → Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    partialTraceEmbed S (∑ i ∈ t, g i) = ∑ i ∈ t, partialTraceEmbed S (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext x y; simp [partialTraceEmbed]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, partialTraceEmbed_add, ih, Finset.sum_insert ha]

private lemma partialTraceEmbed_tensorProd {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M))
    (A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    partialTraceEmbed S (tensorProd A) =
      tensorProd (fun j => if j ∈ S then A j else (A j).trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
  ext x y
  simp only [partialTraceEmbed, tensorProd, Matrix.of_apply]
  split_ifs with hxy
  · have hterm : ∀ z : TupleIdx d,
        (if ∀ j : Fin M, j ∈ S → z j = x j then
          ∏ j : Fin M, A j (z j) (if j ∈ S then y j else z j)
         else 0) =
        ∏ j : Fin M, (if j ∈ S then (if z j = x j then A j (z j) (y j) else 0) else A j (z j) (z j)) := fun z => by
      split_ifs with hz
      · refine Finset.prod_congr rfl fun j _ => by
          by_cases hj : j ∈ S
          · simp [hj, hz j hj]
          · simp [hj]
      · push Not at hz
        rcases hz with ⟨j₀, hj₀S, hj₀ne⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀S, hj₀ne])).symm
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun j zj => if j ∈ S then (if zj = x j then A j zj (y j) else 0) else A j zj zj)]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, hxy j hj, Matrix.trace, Matrix.diag_apply]
  · push Not at hxy
    rcases hxy with ⟨j₀, hj₀nS, hj₀ne⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀nS, hj₀ne])).symm

private lemma partialTraceEmbed_rankOne_bounds {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M))
    (ψ : TupleIdx d → ℂ) :
    (partialTraceEmbed S (rankOne ψ)).PosSemidef ∧
    ((((star ψ ⬝ᵥ ψ).re : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) -
      partialTraceEmbed S (rankOne ψ)).PosSemidef := by
  let SIdx := ∀ j : {j : Fin M // j ∈ S}, Fin (d j.1)
  let CIdx := ∀ j : {j : Fin M // j ∉ S}, Fin (d j.1)
  let join : SIdx → CIdx → TupleIdx d := fun s c j =>
    if h : j ∈ S then s ⟨j, h⟩ else c ⟨j, h⟩
  let splitE : TupleIdx d ≃ SIdx × CIdx :=
    { toFun := fun x => (fun j => x j.1, fun j => x j.1)
      invFun := fun p => join p.1 p.2
      left_inv := fun x => funext fun j => by simp only [join]; split_ifs <;> rfl
      right_inv := fun p => Prod.ext (funext fun j => by simp [join, j.2])
        (funext fun j => by simp [join, j.2]) }
  let φ : CIdx → CIdx → TupleIdx d → ℂ := fun u c x =>
    if ∀ j : {j : Fin M // j ∉ S}, x j.1 = u j then
      ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩)
    else 0
  have hrep : partialTraceEmbed S (rankOne ψ) =
      ∑ u : CIdx, ∑ c : CIdx, rankOne (φ u c) := by
    ext x y
    simp only [partialTraceEmbed, Matrix.of_apply, Matrix.sum_apply, rankOne, φ]
    have hsum_u : ∑ u : CIdx, ∑ c : CIdx,
        (if ∀ j : {j : Fin M // j ∉ S}, x j.1 = u j then
          ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩) else 0) *
        star (if ∀ j : {j : Fin M // j ∉ S}, y j.1 = u j then
          ψ (fun j => if h : j ∈ S then y j else c ⟨j, h⟩) else 0) =
        if ∀ j : Fin M, j ∉ S → x j = y j then
          ∑ c : CIdx, ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩) *
            star (ψ (fun j => if h : j ∈ S then y j else c ⟨j, h⟩))
        else 0 := by
      let ux : CIdx := fun j => x j.1
      have hu_only : ∀ u : CIdx, (∀ j : {j : Fin M // j ∉ S}, x j.1 = u j) ↔ u = ux := fun u => by
        constructor
        · intro h; funext j; exact (h j).symm
        · rintro rfl j; rfl
      have hterm_u : ∀ u : CIdx,
          (∑ c : CIdx,
            (if ∀ j : {j : Fin M // j ∉ S}, x j.1 = u j then
              ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩) else 0) *
            star (if ∀ j : {j : Fin M // j ∉ S}, y j.1 = u j then
              ψ (fun j => if h : j ∈ S then y j else c ⟨j, h⟩) else 0)) =
          if u = ux then
            if ∀ j : Fin M, j ∉ S → x j = y j then
              ∑ c : CIdx, ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩) *
                star (ψ (fun j => if h : j ∈ S then y j else c ⟨j, h⟩))
            else 0
          else 0 := fun u => by
        by_cases hu : u = ux
        · subst hu
          simp only [↓reduceIte, hu_only ux]
          by_cases h1 : ∀ j : {j : Fin M // j ∉ S}, y j.1 = ux j
          · have h2 : ∀ j : Fin M, j ∉ S → x j = y j := fun j hj => (h1 ⟨j, hj⟩).symm
            rw [ite_eq_left_iff.mpr fun hc => (hc h2).elim]
            refine Finset.sum_congr rfl fun c _ => by
              rw [ite_eq_left_iff.mpr fun hc => (hc h1).elim]
          · have h2 : ¬∀ j : Fin M, j ∉ S → x j = y j := fun h => h1 fun j => (h j.1 j.2).symm
            rw [ite_eq_right_iff.mpr fun hc => (h2 hc).elim]
            refine Finset.sum_eq_zero fun c _ => by
              rw [ite_eq_right_iff.mpr fun hc => (h1 hc).elim, star_zero, mul_zero]
        · have hx : ¬∀ j : {j : Fin M // j ∉ S}, x j.1 = u j := fun h => hu ((hu_only u).mp h)
          simp only [hu, hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      simp_rw [hterm_u]
      simp
    rw [hsum_u]
    split_ifs with hxy
    · rw [← Fintype.sum_equiv splitE.symm _ _ fun p => rfl]
      rw [Fintype.sum_prod_type]
      let sx : SIdx := fun j => x j.1
      have hterm_s : ∀ s : SIdx,
          (∑ c : CIdx, if ∀ j : Fin M, j ∈ S → splitE.symm (s, c) j = x j then
            ψ (splitE.symm (s, c)) * star (ψ (fun j => if j ∈ S then y j else splitE.symm (s, c) j)) else 0) =
          if s = sx then
            ∑ c : CIdx, ψ (fun j => if h : j ∈ S then x j else c ⟨j, h⟩) *
              star (ψ (fun j => if h : j ∈ S then y j else c ⟨j, h⟩))
          else 0 := fun s => by
        by_cases hs : s = sx
        · subst hs
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hcond
          · congr 1
            exact congrArg star (congrArg ψ (funext fun j => by by_cases hj : j ∈ S <;> simp [splitE, join, hj]))
          · exact (hcond fun j hj => by simp [splitE, join, hj, sx]).elim
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs with hcond
          · exact (hs (funext fun j => by simpa [splitE, join, j.2, sx] using hcond j.1 j.2)).elim
          · rfl
      simp_rw [hterm_s]
      simp
    · rfl
  have hpsd : (partialTraceEmbed S (rankOne ψ)).PosSemidef := by
    rw [hrep]
    exact posSemidef_sum_finset Finset.univ _ fun u _ =>
      posSemidef_sum_finset Finset.univ _ fun c _ => rankOne_posSemidef _
  refine ⟨hpsd, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsc_herm : ((((star ψ ⬝ᵥ ψ).re : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
  refine ⟨hsc_herm.sub hpsd.1, fun w => ?_⟩
  have hquad_rhs : star w ⬝ᵥ (partialTraceEmbed S (rankOne ψ)).mulVec w =
      ((∑ u : CIdx, ∑ c : CIdx,
        Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c)) : ℝ) : ℂ) := by
    rw [hrep]
    have h1 : ∀ u c : CIdx,
        star w ⬝ᵥ (rankOne (φ u c)).mulVec w =
          ((Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c)) : ℝ) : ℂ) := fun u c => by
      have hdot : star w ⬝ᵥ (rankOne (φ u c)).mulVec w =
          (∑ x : TupleIdx d, star (w x) * φ u c x) * star (∑ x : TupleIdx d, star (w x) * φ u c x) := by
        simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, Pi.star_apply,
          Complex.star_def, map_sum, map_mul, Complex.conj_conj]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hdot, Complex.star_def, Complex.mul_conj]
      congr 2
      rw [← Fintype.sum_equiv splitE.symm _ _ fun p => rfl, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hterm_u : ∀ u' : CIdx,
          (∑ s : SIdx, star (w (splitE.symm (s, u'))) * φ u c (splitE.symm (s, u'))) =
          if u' = u then ∑ s : SIdx, star (w (join s u)) * ψ (join s c) else 0 := fun u' => by
        by_cases hu : u' = u
        · subst u'
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          dsimp only [φ, splitE, Equiv.coe_fn_symm_mk]
          split_ifs with hcond
          · congr 1; funext j; by_cases hj : j ∈ S <;> simp [join, hj]
          · exact (hcond fun j => by simp [join, j.2]).elim
        · simp only [hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ => ?_
          dsimp only [φ, splitE, Equiv.coe_fn_symm_mk]
          split_ifs with hcond
          · exact (hu (funext fun j => by simpa [join, j.2] using hcond j)).elim
          · exact mul_zero _
      exact (Finset.sum_congr rfl fun u' _ => hterm_u u').trans (by simp)
    simp only [Matrix.sum_mulVec, dotProduct_sum, h1]
    push_cast; rfl
  have hnorm_sum : ∀ v : TupleIdx d → ℂ,
      (star v ⬝ᵥ v).re = ∑ u : CIdx, ∑ s : SIdx, Complex.normSq (v (join s u)) := fun v => by
    have h1 : (star v ⬝ᵥ v).re = ∑ x : TupleIdx d, Complex.normSq (v x) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.normSq_apply]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, ← Fintype.sum_equiv splitE.symm _ _ fun p => rfl, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hcs : ∀ u c : CIdx,
      Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c)) ≤
        (∑ s : SIdx, Complex.normSq (w (join s u))) * (∑ s : SIdx, Complex.normSq (ψ (join s c))) := fun u c => by
    have hnorm : Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c)) =
        ‖∑ s : SIdx, star (w (join s u)) * ψ (join s c)‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [hnorm]
    have htri : ‖∑ s : SIdx, star (w (join s u)) * ψ (join s c)‖ ≤
        ∑ s : SIdx, ‖w (join s u)‖ * ‖ψ (join s c)‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ => by rw [norm_mul, norm_star])
    have hsq1 : ‖∑ s : SIdx, star (w (join s u)) * ψ (join s c)‖ ^ 2 ≤
        (∑ s : SIdx, ‖w (join s u)‖ * ‖ψ (join s c)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset SIdx)
      (fun s => ‖w (join s u)‖) (fun s => ‖ψ (join s c)‖)
    simp_rw [← Complex.normSq_eq_norm_sq] at hsq2
    exact hsq1.trans hsq2
  have hbound : ∑ u : CIdx, ∑ c : CIdx,
      Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c)) ≤
      (star ψ ⬝ᵥ ψ).re * (star w ⬝ᵥ w).re := by
    calc ∑ u : CIdx, ∑ c : CIdx, Complex.normSq (∑ s : SIdx, star (w (join s u)) * ψ (join s c))
        ≤ ∑ u : CIdx, ∑ c : CIdx,
            (∑ s : SIdx, Complex.normSq (w (join s u))) * (∑ s : SIdx, Complex.normSq (ψ (join s c))) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun c _ => hcs u c
      _ = (∑ u : CIdx, ∑ s : SIdx, Complex.normSq (w (join s u))) *
          (∑ c : CIdx, ∑ s : SIdx, Complex.normSq (ψ (join s c))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (star ψ ⬝ᵥ ψ).re * (star w ⬝ᵥ w).re := by
          rw [← hnorm_sum w, ← hnorm_sum ψ, mul_comm]
  have hw_real : star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ) := by
    have him : (star w ⬝ᵥ w).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_eq_zero fun x _ => by ring
    exact Complex.ext rfl (by simp [him])
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hw_real, hquad_rhs]
  exact Complex.nonneg_iff.mpr ⟨by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith, by simp⟩

private lemma partialTraceEmbed_density_bounds {M : ℕ} {d : Fin M → ℕ} (S : Finset (Fin M))
    {ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ} (hρ : IsDensityMatrix ρ) :
    (partialTraceEmbed S ρ).PosSemidef ∧
    ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - partialTraceEmbed S ρ).PosSemidef := by
  rcases hρ with ⟨hρ_psd, hρ_tr⟩
  have hspec := posSemidef_eq_sum_rankOne hρ_psd
  have htr : ∑ r : TupleIdx d, hρ_psd.1.eigenvalues r = 1 := by
    have h1 := hρ_psd.1.sum_eigenvalues_eq_trace
    rw [hρ_tr] at h1
    exact Complex.ofReal_eq_one.mp h1
  have hunit : ∀ r : TupleIdx d,
      (star (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a) ⬝ᵥ
        (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)).re = 1 := fun r => by
    have h1 := orthonormal_iff_ite.mp hρ_psd.1.eigenvectorBasis.orthonormal r r
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm] at h1
    rw [h1]; simp
  have hpt : partialTraceEmbed S ρ =
      ∑ r : TupleIdx d, ((hρ_psd.1.eigenvalues r : ℝ) : ℂ) •
        partialTraceEmbed S (rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)) := by
    conv_lhs => rw [hspec]
    rw [partialTraceEmbed_sum]
    refine Finset.sum_congr rfl fun r _ => partialTraceEmbed_smul S _ _
  have hpsd : (partialTraceEmbed S ρ).PosSemidef := by
    rw [hpt]
    exact posSemidef_sum_finset Finset.univ _ fun r _ =>
      (partialTraceEmbed_rankOne_bounds S _).1.smul
        (ofReal_nonneg_complex (hρ_psd.eigenvalues_nonneg r))
  have hle1 : ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - partialTraceEmbed S ρ).PosSemidef := by
    have h1 : (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - partialTraceEmbed S ρ =
        ∑ r : TupleIdx d, ((hρ_psd.1.eigenvalues r : ℝ) : ℂ) •
          ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) -
            partialTraceEmbed S (rankOne (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a))) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hsum_c : (∑ r : TupleIdx d, ((hρ_psd.1.eigenvalues r : ℝ) : ℂ)) = 1 := by
        exact_mod_cast htr
      rw [hsum_c, one_smul, ← hpt]
    rw [h1]
    exact posSemidef_sum_finset Finset.univ _ fun r _ => by
      have hb := (partialTraceEmbed_rankOne_bounds S (fun a => (hρ_psd.1.eigenvectorBasis r).ofLp a)).2
      rw [hunit r, Complex.ofReal_one, one_smul] at hb
      exact hb.smul (ofReal_nonneg_complex (hρ_psd.eigenvalues_nonneg r))
  exact ⟨hpsd, hle1⟩

private lemma lsSnapshot_loewner_bounds {M : ℕ} {d m : Fin M → ℕ}
    (hd2 : ∀ j : Fin M, 2 ≤ d j)
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (hv : ∀ j : Fin M, IsProjectiveTwoDesign (v j))
    (k : TupleIdx m) :
    (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - lsSnapshot v k).PosSemidef ∧
    (lsSnapshot v k + ((((totalDim d : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ))).PosSemidef := by
  let P : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ := fun j => rankOne (v j (k j))
  let Q : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ := fun j => 1 - P j
  have hP_psd : ∀ j : Fin M, (P j).PosSemidef := fun j => rankOne_posSemidef _
  have hQ_psd : ∀ j : Fin M, (Q j).PosSemidef := fun j => rankOne_le_one _ ((hv j).2.2.1 (k j))
  have hE_psd : ∀ S : Finset (Fin M),
      (tensorProd (fun j => if j ∈ S then P j else Q j)).PosSemidef := fun S =>
    tensorProd_posSemidef _ fun j => by by_cases hj : j ∈ S <;> simp [hj, hP_psd, hQ_psd]
  have hone : (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) =
      ∑ S : Finset (Fin M), tensorProd (fun j => if j ∈ S then P j else Q j) := by
    rw [← tensorProd_one, ← tensorProd_add_expand P Q]
    congr 1; funext j; simp [Q]
  have hsnap : lsSnapshot v k =
      ∑ S : Finset (Fin M),
        (((∏ j ∈ S, (d j : ℝ)) * ((-1 : ℝ) ^ (Finset.univ \ S).card) : ℝ) : ℂ) •
          tensorProd (fun j => if j ∈ S then P j else Q j) := by
    have hsplit : lsSnapshot v k = tensorProd (fun j => (d j : ℂ) • P j + (-1 : ℂ) • Q j) := by
      unfold lsSnapshot
      congr 1; funext j
      ext a b; simp [P, Q]; ring
    rw [hsplit, tensorProd_add_expand]
    refine Finset.sum_congr rfl fun S _ => ?_
    ext x y
    simp only [tensorProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin M,
        (if j ∈ S then ((d j : ℂ) • P j) else ((-1 : ℂ) • Q j)) (x j) (y j) =
        (if j ∈ S then (d j : ℂ) else (-1 : ℂ)) * (if j ∈ S then P j else Q j) (x j) (y j) := fun j => by
      by_cases hj : j ∈ S <;> simp [hj]
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite]
    push_cast
    congr 1
    · refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
    · simp only [Finset.prod_const]
      congr 2; ext j; simp
  have hprod_le_tot : ∀ S : Finset (Fin M), ∏ j ∈ S, (d j : ℝ) ≤ (totalDim d : ℝ) := fun S => by
    unfold totalDim
    push_cast
    have hsplit : ∏ j : Fin M, (d j : ℝ) = (∏ j ∈ S, (d j : ℝ)) * ∏ j ∈ Finset.univ \ S, (d j : ℝ) :=
      (Finset.prod_mul_prod_compl S (fun j => (d j : ℝ))).symm
    rw [hsplit]
    have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ \ S, (d j : ℝ) :=
      real_one_le_prod _ _ fun j _ => by exact_mod_cast (by have := hd2 j; omega : 1 ≤ d j)
    have hnn : 0 ≤ ∏ j ∈ S, (d j : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    nlinarith
  have hcoeff_hi : ∀ S : Finset (Fin M),
      0 ≤ (totalDim d : ℝ) - (∏ j ∈ S, (d j : ℝ)) * (-1 : ℝ) ^ (Finset.univ \ S).card := fun S => by
    have hle := hprod_le_tot S
    have hnn : 0 ≤ ∏ j ∈ S, (d j : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    rcases neg_one_pow_eq_or ℝ (Finset.univ \ S).card with h | h <;> rw [h] <;> linarith
  have hcoeff_lo : ∀ S : Finset (Fin M),
      0 ≤ (∏ j ∈ S, (d j : ℝ)) * (-1 : ℝ) ^ (Finset.univ \ S).card + (totalDim d : ℝ) / 2 := fun S => by
    have hnn : 0 ≤ ∏ j ∈ S, (d j : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    by_cases hne : (Finset.univ \ S).Nonempty
    · rcases hne with ⟨j₀, hj₀⟩
      have hsub : S ⊆ Finset.univ.erase j₀ := fun j hj =>
        Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hj₀).2 (heq ▸ hj), Finset.mem_univ j⟩
      have htot_split : (totalDim d : ℝ) = (d j₀ : ℝ) * ∏ j ∈ Finset.univ.erase j₀, (d j : ℝ) := by
        unfold totalDim; push_cast
        exact (Finset.mul_prod_erase Finset.univ (fun j => (d j : ℝ)) (Finset.mem_univ j₀)).symm
      have hle_er : ∏ j ∈ S, (d j : ℝ) ≤ ∏ j ∈ Finset.univ.erase j₀, (d j : ℝ) := by
        have hcomp : ∏ j ∈ Finset.univ.erase j₀, (d j : ℝ) =
            (∏ j ∈ S, (d j : ℝ)) * ∏ j ∈ (Finset.univ.erase j₀) \ S, (d j : ℝ) :=
          (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
        rw [hcomp]
        have h1 : (1 : ℝ) ≤ ∏ j ∈ (Finset.univ.erase j₀) \ S, (d j : ℝ) :=
          real_one_le_prod _ _ fun j _ => by exact_mod_cast (by have := hd2 j; omega : 1 ≤ d j)
        nlinarith
      have hd0 : (2 : ℝ) ≤ (d j₀ : ℝ) := by exact_mod_cast hd2 j₀
      have hhalf : ∏ j ∈ S, (d j : ℝ) ≤ (totalDim d : ℝ) / 2 := by
        rw [htot_split]; nlinarith
      rcases neg_one_pow_eq_or ℝ (Finset.univ \ S).card with h | h <;> rw [h] <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, pow_zero, mul_one]
      have htot_nn : 0 ≤ (totalDim d : ℝ) := Nat.cast_nonneg _
      linarith
  constructor
  · have hsub : (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - lsSnapshot v k) =
        ∑ S : Finset (Fin M),
          (((totalDim d : ℝ) - (∏ j ∈ S, (d j : ℝ)) * (-1 : ℝ) ^ (Finset.univ \ S).card : ℝ) : ℂ) •
            tensorProd (fun j => if j ∈ S then P j else Q j) := by
      rw [hone, hsnap, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by rw [← sub_smul]; push_cast; rfl
    rw [hsub]
    exact posSemidef_sum_finset Finset.univ _ fun S _ =>
      (hE_psd S).smul (ofReal_nonneg_complex (hcoeff_hi S))
  · have hadd : (lsSnapshot v k + ((((totalDim d : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ))) =
        ∑ S : Finset (Fin M),
          ((((∏ j ∈ S, (d j : ℝ)) * (-1 : ℝ) ^ (Finset.univ \ S).card + (totalDim d : ℝ) / 2 : ℝ) : ℂ)) •
            tensorProd (fun j => if j ∈ S then P j else Q j) := by
      rw [hone, hsnap, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by rw [← add_smul]; push_cast; rfl
    rw [hadd]
    exact posSemidef_sum_finset Finset.univ _ fun S _ =>
      (hE_psd S).smul (ofReal_nonneg_complex (hcoeff_lo S))

private lemma secondMoment_sum_add {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (A B : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    (∑ k : TupleIdx m, measMap v (A + B) k • (lsSnapshot v k * lsSnapshot v k)) =
      (∑ k : TupleIdx m, measMap v A k • (lsSnapshot v k * lsSnapshot v k)) +
      (∑ k : TupleIdx m, measMap v B k • (lsSnapshot v k * lsSnapshot v k)) := by
  simp only [measMap, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]

private lemma secondMoment_sum_smul {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) (c : ℂ)
    (A : Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    (∑ k : TupleIdx m, measMap v (c • A) k • (lsSnapshot v k * lsSnapshot v k)) =
      c • (∑ k : TupleIdx m, measMap v A k • (lsSnapshot v k * lsSnapshot v k)) := by
  simp only [measMap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma secondMoment_sum_finset {M : ℕ} {d m : Fin M → ℕ}
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ) {ι : Type*} (t : Finset ι)
    (g : ι → Matrix (TupleIdx d) (TupleIdx d) ℂ) :
    (∑ k : TupleIdx m, measMap v (∑ i ∈ t, g i) k • (lsSnapshot v k * lsSnapshot v k)) =
      ∑ i ∈ t, ∑ k : TupleIdx m, measMap v (g i) k • (lsSnapshot v k * lsSnapshot v k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [measMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, secondMoment_sum_add, ih, Finset.sum_insert ha]

/-- **Appendix B (Eqs. B4–B18): Operator-Norm Bound `R = d / N`, Exact Entangled Second-Moment
Identity & Repaired Variance Bound `σ² = 2^M d̃ / N`**:
For any `M ≥ 1` nodes with `d_j ≥ 2`, projective 2-designs `v`, any (possibly entangled) density
matrix `ρ`, and sample size `N ≥ 1`:
1. Single-shot operator-norm bound (repaired Eqs. B6–B11):
   `‖(ρ - X_k) / N‖_∞ ≤ d / N = R`;
2. Exact entangled second-moment formula (repaired Eq. B14):
   `E[X_k²] = ∑_{S ⊆ [M]} (∏_{j∈S} (d_j - 1))(∏_{j∉S} d_j) (ρ_S ⊗ I_{Sᶜ})`;
3. Exact product identity `2^M d̃ = ∏_j (2 d_j - 1)` and variance bound (Eqs. B12–B18):
   `‖(E[X_k²] - ρ²) / N‖_∞ ≤ 2^M d̃ / N = σ²`;
4. Bernstein regime ratio `σ² / R = ∏_j (2 - 1 / d_j) ≥ (3 / 2)^M ≥ 1`. -/
public theorem single_shot_operator_norm_and_second_moment_eqB6_eqB18 {M : ℕ} (hM : 1 ≤ M)
    {d m : Fin M → ℕ} (hd2 : ∀ j : Fin M, 2 ≤ d j)
    (v : ∀ j : Fin M, Fin (m j) → Fin (d j) → ℂ)
    (hv : ∀ j : Fin M, IsProjectiveTwoDesign (v j))
    (ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ) (hρ : IsDensityMatrix ρ)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ k : TupleIdx m,
      ‖((1 : ℂ) / (N : ℂ)) • (ρ - lsSnapshot v k)‖ ≤ (totalDim d : ℝ) / (N : ℝ)) ∧
    (∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k) =
      ∑ S : Finset (Fin M),
        (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
          partialTraceEmbed S ρ) ∧
    ((2 : ℝ) ^ M * effDim d = ∏ j : Fin M, (2 * (d j : ℝ) - 1)) ∧
    ‖((1 : ℂ) / (N : ℂ)) •
      ((∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k)) - ρ * ρ)‖ ≤
      ((2 : ℝ) ^ M * effDim d) / (N : ℝ) ∧
    (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) =
      ∏ j : Fin M, (2 - 1 / (d j : ℝ)) ∧
    (3 / 2 : ℝ) ^ M ≤ ∏ j : Fin M, (2 - 1 / (d j : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (totalDim d : ℝ) := by
    have h0 : (⟨0, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have hsplit : totalDim d = d ⟨0, by omega⟩ * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, d j :=
      (Finset.mul_prod_erase Finset.univ d h0).symm
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, d j :=
      Finset.one_le_prod fun j _ => by have := hd2 j; omega
    have h2 : 2 ≤ d ⟨0, by omega⟩ := hd2 ⟨0, by omega⟩
    have htot2 : 2 ≤ totalDim d := by rw [hsplit]; nlinarith
    exact_mod_cast htot2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_bound : ∀ k : TupleIdx m,
      ‖((1 : ℂ) / (N : ℂ)) • (ρ - lsSnapshot v k)‖ ≤ (totalDim d : ℝ) / (N : ℝ) := by
    intro k
    rcases lsSnapshot_loewner_bounds hd2 v hv k with ⟨hX_hi, hX_lo⟩
    have hρ_le1 : ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - ρ).PosSemidef := density_le_one hρ
    have hdiff_lo : (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) +
        (ρ - lsSnapshot v k)).PosSemidef := by
      have heq : (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) + (ρ - lsSnapshot v k)) =
          (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - lsSnapshot v k) + ρ := by abel
      rw [heq]
      exact hX_hi.add hρ.1
    have hdiff_hi : (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) -
        (ρ - lsSnapshot v k)).PosSemidef := by
      have hgap : (0 : ℝ) ≤ (totalDim d : ℝ) / 2 - 1 := by linarith
      have heq : (((totalDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - (ρ - lsSnapshot v k)) =
          (lsSnapshot v k + ((((totalDim d : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ))) +
          ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - ρ) +
          ((((totalDim d : ℝ) / 2 - 1 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ)) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
        ring
      rw [heq]
      exact (hX_lo.add hρ_le1).add (Matrix.PosSemidef.one.smul (ofReal_nonneg_complex hgap))
    have hsnap_herm : (lsSnapshot v k).IsHermitian := by
      unfold lsSnapshot
      rw [Matrix.IsHermitian, tensorProd_conjTranspose]
      congr 1; funext j
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        (rankOne_isHermitian _).eq, Complex.star_def, map_add, map_natCast, map_one]
    have hnorm_diff : ‖ρ - lsSnapshot v k‖ ≤ (totalDim d : ℝ) :=
      herm_opNorm_le_of_loewner (hρ.1.1.sub hsnap_herm) (Nat.cast_nonneg _) hdiff_hi hdiff_lo
    rw [norm_smul]
    have h1N : ‖(1 : ℂ) / (N : ℂ)‖ = 1 / (N : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1N]
    calc (1 / (N : ℝ)) * ‖ρ - lsSnapshot v k‖
        ≤ (1 / (N : ℝ)) * (totalDim d : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
      _ = (totalDim d : ℝ) / (N : ℝ) := by ring
  have h2mom : ∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k) =
      ∑ S : Finset (Fin M),
        (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
          partialTraceEmbed S ρ := by
    have hsnap_sq : ∀ k : TupleIdx m,
        lsSnapshot v k * lsSnapshot v k =
          tensorProd (fun j => (((d j : ℂ) ^ 2 - 1)) • rankOne (v j (k j)) + 1) := fun k => by
      unfold lsSnapshot
      rw [tensorProd_mul]
      congr 1; funext j
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.one_mul, rankOne_mul_self _ ((hv j).2.2.1 (k j))]
      ext a b; simp; ring
    have hsingle_2mom : ∀ (j : Fin M) (Aj : Matrix (Fin (d j)) (Fin (d j)) ℂ),
        ∑ kj : Fin (m j), (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * Aj).trace) •
            ((((d j : ℂ) ^ 2 - 1) • rankOne (v j kj)) + 1) =
          ((d j : ℂ) - 1) • Aj + (d j : ℂ) • (Aj.trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := fun j Aj => by
      have hdne : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hv j).1.ne'
      have hd1ne : (d j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (d j))
      simp_rw [smul_add, Finset.sum_add_distrib]
      have hterm1 : ∑ kj : Fin (m j), (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * Aj).trace) •
            (((d j : ℂ) ^ 2 - 1) • rankOne (v j kj)) =
          ((d j : ℂ) - 1) • (Aj + Aj.trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
        have hpull : ∑ kj : Fin (m j), (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * Aj).trace) •
              (((d j : ℂ) ^ 2 - 1) • rankOne (v j kj)) =
            ((d j : ℂ) * ((d j : ℂ) ^ 2 - 1)) •
              (((1 : ℂ) / (m j : ℂ)) • ∑ kj : Fin (m j), (rankOne (v j kj) * Aj).trace • rankOne (v j kj)) := by
          rw [smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun kj _ => by
            rw [smul_smul, smul_smul]; congr 1; ring
        rw [hpull, (hv j).2.2.2 Aj, smul_smul]
        congr 1
        field_simp [hdne, hd1ne]
        ring
      have hterm2 : ∑ kj : Fin (m j), (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * Aj).trace) •
            (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) = Aj.trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) := by
        rw [← Finset.sum_smul]
        congr 1
        calc ∑ kj : Fin (m j), ((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * Aj).trace
            = ((((d j : ℂ) / (m j : ℂ)) • ∑ kj : Fin (m j), rankOne (v j kj)) * Aj).trace := by
              rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
                  smul_eq_mul, Finset.mul_sum]
          _ = Aj.trace := by rw [single_node_one_design (hv j), Matrix.one_mul]
      rw [hterm1, hterm2, smul_add, smul_smul]
      ext a b; simp; ring
    have htensor : ∀ A : ∀ j : Fin M, Matrix (Fin (d j)) (Fin (d j)) ℂ,
        ∑ k : TupleIdx m, measMap v (tensorProd A) k • (lsSnapshot v k * lsSnapshot v k) =
          ∑ S : Finset (Fin M),
            (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
              partialTraceEmbed S (tensorProd A) := fun A => by
      have hstep1 : ∑ k : TupleIdx m, measMap v (tensorProd A) k • (lsSnapshot v k * lsSnapshot v k) =
          tensorProd (fun j =>
            ((d j : ℂ) - 1) • A j + (d j : ℂ) • ((A j).trace • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ))) := by
        ext a b
        have hlhs : (∑ k : TupleIdx m, measMap v (tensorProd A) k • (lsSnapshot v k * lsSnapshot v k)) a b =
            ∑ k : ∀ j : Fin M, Fin (m j),
              ∏ j : Fin M, (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j (k j)) * A j).trace) *
                ((((d j : ℂ) ^ 2 - 1) • rankOne (v j (k j)) + (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) (a j) (b j)) := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [measMap_tensorProd, hsnap_sq]
          simp only [tensorProd, Matrix.of_apply]
          exact (Finset.prod_mul_distrib).symm
        rw [hlhs, ← Fintype.prod_sum (fun j kj =>
            (((d j : ℂ) / (m j : ℂ)) * (rankOne (v j kj) * A j).trace) *
              ((((d j : ℂ) ^ 2 - 1) • rankOne (v j kj) + (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) (a j) (b j)))]
        simp only [tensorProd, Matrix.of_apply]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj := congrFun (congrFun (hsingle_2mom j (A j)) (a j)) (b j)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_add] using hj
      rw [hstep1, tensorProd_add_expand]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [partialTraceEmbed_tensorProd]
      ext a b
      simp only [tensorProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hfac : ∀ j : Fin M,
          (if j ∈ S then ((d j : ℂ) - 1) • A j else (d j : ℂ) • ((A j).trace • 1)) (a j) (b j) =
          (if j ∈ S then ((d j : ℂ) - 1) else (d j : ℂ)) *
            (if j ∈ S then A j else (A j).trace • 1) (a j) (b j) := fun j => by
        by_cases hj : j ∈ S <;> simp [hj]
      simp_rw [hfac, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite]
      push_cast
      congr 1
      · refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
      · refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
    have hexp := matrix_eq_sum_tensor_units ρ
    calc ∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k)
        = ∑ k : TupleIdx m, measMap v (∑ x : TupleIdx d, ∑ y : TupleIdx d,
            ρ x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))) k •
              (lsSnapshot v k * lsSnapshot v k) := by
          congr 1; funext k; congr 2
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d, ρ x y •
            ∑ k : TupleIdx m, measMap v (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))) k •
              (lsSnapshot v k * lsSnapshot v k) := by
          simp_rw [secondMoment_sum_finset, secondMoment_sum_smul]
      _ = ∑ x : TupleIdx d, ∑ y : TupleIdx d, ρ x y •
            ∑ S : Finset (Fin M),
              (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
                partialTraceEmbed S (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))) := by
          simp_rw [htensor]
      _ = ∑ S : Finset (Fin M),
            (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
              partialTraceEmbed S (∑ x : TupleIdx d, ∑ y : TupleIdx d,
                ρ x y • tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))) := by
          simp_rw [partialTraceEmbed_sum, partialTraceEmbed_smul, Finset.smul_sum]
          have h1 : ∀ x : TupleIdx d,
              ∑ y : TupleIdx d, ∑ S : Finset (Fin M),
                ρ x y • ((((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
                  partialTraceEmbed S (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ)))) =
              ∑ S : Finset (Fin M), ∑ y : TupleIdx d,
                ((((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
                  (ρ x y • partialTraceEmbed S (tensorProd (fun j => Matrix.single (x j) (y j) (1 : ℂ))))) := fun x => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => smul_comm _ _ _
          simp_rw [h1]
          rw [Finset.sum_comm]
      _ = ∑ S : Finset (Fin M),
            (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
              partialTraceEmbed S ρ := by
          congr 1; funext S; congr 2; exact hexp.symm
  have heff_id : (2 : ℝ) ^ M * effDim d = ∏ j : Fin M, (2 * (d j : ℝ) - 1) := by
    unfold effDim
    have h2 : (2 : ℝ) ^ M = ∏ _j : Fin M, (2 : ℝ) := by simp
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hsum_coeff : ∑ S : Finset (Fin M),
      (∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) = ∏ j : Fin M, (2 * (d j : ℝ) - 1) := by
    have h1 : ∏ j : Fin M, (((d j : ℝ) - 1) + (d j : ℝ)) = ∏ j : Fin M, (2 * (d j : ℝ) - 1) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [← h1, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin M)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => by
      congr 1
  have hvar_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M * effDim d := by
    rw [heff_id]
    exact real_one_le_prod _ _ fun j _ => by
      have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
      linarith
  have hvar_bound : ‖((1 : ℂ) / (N : ℂ)) •
      ((∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k)) - ρ * ρ)‖ ≤
      ((2 : ℝ) ^ M * effDim d) / (N : ℝ) := by
    set E2 := ∑ k : TupleIdx m, measMap v ρ k • (lsSnapshot v k * lsSnapshot v k)
    have hcoeff_nn : ∀ S : Finset (Fin M),
        0 ≤ (∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) := fun S =>
      mul_nonneg
        (Finset.prod_nonneg fun j _ => by
          have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
          linarith)
        (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
    have hE2_psd : E2.PosSemidef := by
      rw [h2mom]
      exact posSemidef_sum_finset Finset.univ _ fun S _ =>
        (partialTraceEmbed_density_bounds S hρ).1.smul (ofReal_nonneg_complex (hcoeff_nn S))
    have hE2_le : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - E2).PosSemidef := by
      have hdiff : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - E2) =
          ∑ S : Finset (Fin M),
            (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
              ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - partialTraceEmbed S ρ) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← h2mom]
        congr 2
        rw [heff_id, ← hsum_coeff]
        push_cast; rfl
      rw [hdiff]
      exact posSemidef_sum_finset Finset.univ _ fun S _ =>
        (partialTraceEmbed_density_bounds S hρ).2.smul (ofReal_nonneg_complex (hcoeff_nn S))
    rcases density_sq_le_one hρ with ⟨hρ2_psd, hρ2_le1⟩
    have hhi : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - (E2 - ρ * ρ)).PosSemidef := by
      have heq : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - (E2 - ρ * ρ)) =
          ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - E2) + ρ * ρ := by abel
      rw [heq]; exact hE2_le.add hρ2_psd
    have hlo : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) + (E2 - ρ * ρ)).PosSemidef := by
      have heq : ((((2 : ℝ) ^ M * effDim d : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) + (E2 - ρ * ρ)) =
          E2 + ((1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) - ρ * ρ) +
          ((((2 : ℝ) ^ M * effDim d - 1 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ)) := by
        ext a b; simp; ring
      rw [heq]
      exact (hE2_psd.add hρ2_le1).add
        (Matrix.PosSemidef.one.smul (ofReal_nonneg_complex (by linarith)))
    have hnorm : ‖E2 - ρ * ρ‖ ≤ (2 : ℝ) ^ M * effDim d :=
      herm_opNorm_le_of_loewner (hE2_psd.1.sub hρ2_psd.1) (by linarith) hhi hlo
    rw [norm_smul]
    have h1N : ‖(1 : ℂ) / (N : ℂ)‖ = 1 / (N : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1N]
    calc (1 / (N : ℝ)) * ‖E2 - ρ * ρ‖
        ≤ (1 / (N : ℝ)) * ((2 : ℝ) ^ M * effDim d) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ((2 : ℝ) ^ M * effDim d) / (N : ℝ) := by ring
  have hratio : (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) =
      ∏ j : Fin M, (2 - 1 / (d j : ℝ)) := by
    rw [div_div_div_cancel_right₀ hNpos.ne', heff_id]
    unfold totalDim
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hdj : (d j : ℝ) ≠ 0 := by exact_mod_cast (by have := hd2 j; omega : d j ≠ 0)
    field_simp [hdj]
  have hratio_ge : (3 / 2 : ℝ) ^ M ≤ ∏ j : Fin M, (2 - 1 / (d j : ℝ)) := by
    have h32 : (3 / 2 : ℝ) ^ M = ∏ _j : Fin M, (3 / 2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h32]
    exact real_prod_le_prod Finset.univ _ _ (fun _ _ => by norm_num) fun j _ => by
      have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
      have hinv : 1 / (d j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdj
      linarith
  exact ⟨hR_bound, h2mom, heff_id, hvar_bound, hratio, hratio_ge⟩

/-- **Confirmed Erratum `e003` (App. B, Eq. B14, p. 15)**:
Eq. (B14) writes the second moment as a product of single-node marginals
`E[X_k²] = ⊗_j [(d_j - 1)(I_j + ρ_j) + I_j]`, which ignores correlations between nodes.
For two qubits (`M = 2, d = ![2, 2]`) in the maximally entangled Bell state
`|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` (whose marginals are `ρ₁ = ρ₂ = (1/2) I₂`), the exact second-moment
subset formula yields `E[X_k²] = ρ + 6 I₄` with `⟨Φ⁺ | E[X_k²] | Φ⁺⟩ = 7`, whereas Eq. (B14)'s
product-of-marginals RHS equals `(25/4) I₄` with `⟨Φ⁺ | RHS | Φ⁺⟩ = 25/4 ≠ 7`. -/
public theorem erratum_e003_eqB14_entangled_second_moment_counterexample :
    let d : Fin 2 → ℕ := fun _ => 2
    let bell : TupleIdx d → ℂ := fun x =>
      if x 0 = x 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    let ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ := rankOne bell
    let exactSecondMoment : Matrix (TupleIdx d) (TupleIdx d) ℂ :=
      ∑ S : Finset (Fin 2),
        (((∏ j ∈ S, ((d j : ℝ) - 1)) * (∏ j ∈ Sᶜ, (d j : ℝ)) : ℝ) : ℂ) •
          partialTraceEmbed S ρ
    let marginal : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let paperB14RHS : Matrix (TupleIdx d) (TupleIdx d) ℂ :=
      tensorProd (fun j : Fin 2 =>
        (((d j : ℝ) - 1 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + marginal) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ))
    IsDensityMatrix ρ ∧
    star bell ⬝ᵥ exactSecondMoment.mulVec bell = (7 : ℂ) ∧
    star bell ⬝ᵥ paperB14RHS.mulVec bell = ((25 / 4 : ℝ) : ℂ) ∧
    exactSecondMoment ≠ paperB14RHS := by
  intro d bell ρ exactSecondMoment marginal paperB14RHS
  let e : TupleIdx d ≃ Fin 2 × Fin 2 :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p j => match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun x => funext fun j => by fin_cases j <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    push_cast
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]; rw [sq]; exact h2.symm
  have hbell_norm : star bell ⬝ᵥ bell = 1 := by
    unfold dotProduct
    rw [← Fintype.sum_equiv e.symm _ _ fun p => rfl, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk, Pi.star_apply, bell, ↓reduceIte,
      Fin.reduceEq, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    rw [hsq2]; norm_num
  have hρ_dm : IsDensityMatrix ρ := ⟨rankOne_posSemidef bell, by rw [rankOne_trace, hbell_norm]⟩
  have hpt_univ : partialTraceEmbed (Finset.univ : Finset (Fin 2)) ρ = ρ := by
    ext x y
    simp only [partialTraceEmbed, Matrix.of_apply, Finset.mem_univ, not_true_eq_false,
      IsEmpty.forall_iff, ↓reduceIte, forall_const]
    have hterm : ∀ z : TupleIdx d,
        (if ∀ j : Fin 2, z j = x j then ρ z (fun j => y j) else 0) =
        if z = x then ρ x y else 0 := fun z => by
      by_cases hz : z = x
      · subst hz; simp
      · have hnot : ¬∀ j : Fin 2, z j = x j := fun h => hz (funext h)
        simp [hz, hnot]
    simp_rw [hterm]
    simp
  have hpt_empty : partialTraceEmbed (∅ : Finset (Fin 2)) ρ = 1 := by
    ext x y
    simp only [partialTraceEmbed, Matrix.of_apply, Finset.notMem_empty, not_false_eq_true,
      forall_const, IsEmpty.forall_iff, ↓reduceIte, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      exact hρ_dm.2
    · have hnot : ¬∀ j : Fin 2, x j = y j := fun h => hxy (funext h)
      simp [hxy, hnot]
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    simpa [one_div] using hsq2
  have hpt_zero : partialTraceEmbed ({0} : Finset (Fin 2)) ρ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    ext x y
    simp only [partialTraceEmbed, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Finset.mem_singleton]
    by_cases h1 : x 1 = y 1
    · have hcond : ∀ j : Fin 2, j ≠ 0 → x j = y j := fun j hj => by
        fin_cases j
        · exact (hj rfl).elim
        · exact h1
      rw [ite_eq_left_iff.mpr fun hc => (hc hcond).elim]
      rw [← Fintype.sum_equiv e.symm _ _ fun p => rfl, Fintype.sum_prod_type]
      have hx0' : x 0 = 0 ∨ x 0 = 1 := hfin2 (x 0)
      have hy0' : y 0 = 0 ∨ y 0 = 1 := hfin2 (y 0)
      by_cases h0 : x 0 = y 0
      · have hxy : x = y := funext fun j => by fin_cases j <;> assumption
        simp only [hxy, ↓reduceIte, mul_one]
        rcases hx0' with h | h <;>
          simp [e, ρ, rankOne, bell, hinv2]
      · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
        simp only [hxy, ↓reduceIte, mul_zero]
        rcases hx0' with hx | hx <;> rcases hy0' with hy | hy
        · exact (h0 (hx.trans hy.symm)).elim
        · simp [e, ρ, rankOne, bell, hx, hy]
        · simp [e, ρ, rankOne, bell, hx, hy]
        · exact (h0 (hx.trans hy.symm)).elim
    · have hcond : ¬∀ j : Fin 2, j ≠ 0 → x j = y j := fun hc => h1 (hc 1 (by decide))
      have hxy : x ≠ y := fun h => h1 (congrFun h 1)
      simp [hcond, hxy]
  have hpt_one : partialTraceEmbed ({1} : Finset (Fin 2)) ρ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    ext x y
    simp only [partialTraceEmbed, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Finset.mem_singleton]
    by_cases h0 : x 0 = y 0
    · have hcond : ∀ j : Fin 2, j ≠ 1 → x j = y j := fun j hj => by
        fin_cases j
        · exact h0
        · exact (hj rfl).elim
      rw [ite_eq_left_iff.mpr fun hc => (hc hcond).elim]
      rw [← Fintype.sum_equiv e.symm _ _ fun p => rfl, Fintype.sum_prod_type]
      have hx1' : x 1 = 0 ∨ x 1 = 1 := hfin2 (x 1)
      have hy1' : y 1 = 0 ∨ y 1 = 1 := hfin2 (y 1)
      by_cases h1 : x 1 = y 1
      · have hxy : x = y := funext fun j => by fin_cases j <;> assumption
        simp only [hxy, ↓reduceIte, mul_one]
        rcases hx1' with h | h <;>
          simp [e, ρ, rankOne, bell, hinv2]
      · have hxy : x ≠ y := fun h => h1 (congrFun h 1)
        simp only [hxy, ↓reduceIte, mul_zero]
        rcases hx1' with hx | hx <;> rcases hy1' with hy | hy
        · exact (h1 (hx.trans hy.symm)).elim
        · simp [e, ρ, rankOne, bell, hx, hy]
        · simp [e, ρ, rankOne, bell, hx, hy]
        · exact (h1 (hx.trans hy.symm)).elim
    · have hcond : ¬∀ j : Fin 2, j ≠ 1 → x j = y j := fun hc => h0 (hc 0 (by decide))
      have hxy : x ≠ y := fun h => h0 (congrFun h 0)
      simp [hcond, hxy]
  have hexact_eq : exactSecondMoment = ρ + (6 : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext j; fin_cases j <;> simp [h0, h1]
      · right; left; ext j; fin_cases j <;> simp [h0, h1]
      · right; right; left; ext j; fin_cases j <;> simp [h0, h1]
      · left; ext j; fin_cases j <;> simp [h0, h1]
    change ∑ S ∈ (Finset.univ : Finset (Finset (Fin 2))), _ = _
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc_emp : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    have hc_0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc_1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have hc_u : (Finset.univ : Finset (Fin 2))ᶜ = ∅ := by decide
    rw [hc_emp, hc_0, hc_1, hc_u, hpt_empty, hpt_zero, hpt_one, hpt_univ]
    ext a b
    simp only [Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Fin.prod_univ_two, d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    push_cast; ring
  have hrhs_eq : paperB14RHS = ((25 / 4 : ℝ) : ℂ) • (1 : Matrix (TupleIdx d) (TupleIdx d) ℂ) := by
    ext x y
    simp only [paperB14RHS, tensorProd, Matrix.of_apply, Fin.prod_univ_two, marginal, d,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; norm_num
    · have hex : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
        by_contra h; push Not at h
        exact hxy (funext fun j => by fin_cases j; exact h.1; exact h.2)
      rcases hex with h0 | h1
      · simp [hxy, h0]
      · simp [hxy, h1]
  have hval_exact : star bell ⬝ᵥ exactSecondMoment.mulVec bell = (7 : ℂ) := by
    rw [hexact_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hbell_norm]
    have hρb : star bell ⬝ᵥ ρ.mulVec bell = 1 := by
      have h1 : ρ.mulVec bell = (star bell ⬝ᵥ bell) • bell := by
        ext x; simp only [Matrix.mulVec, dotProduct, ρ, rankOne, Matrix.of_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, hbell_norm, one_smul, hbell_norm]
    rw [hρb]; norm_num
  have hval_rhs : star bell ⬝ᵥ paperB14RHS.mulVec bell = ((25 / 4 : ℝ) : ℂ) := by
    rw [hrhs_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hbell_norm, mul_one]
  refine ⟨hρ_dm, hval_exact, hval_rhs, fun h => ?_⟩
  have hcon := congrArg (fun M => star bell ⬝ᵥ M.mulVec bell) h
  rw [hval_exact, hval_rhs] at hcon
  norm_num at hcon

/-- **Confirmed Erratum `e004` (App. B, Eqs. B9–B10, p. 15)**:
Eqs. (B9)–(B10) assert `⟨ψ | A_j | ψ⟩ ≥ -2/N` (i.e. `λ_min ≥ -2/N`) for `A_j = (X_k - ρ)/N`.
Already on two qubits (`M = 2, d = fun _ => 2`), with outcome vectors `v₁ = v₂ = |0⟩` and state
`|ψ⟩ = |0⟩ ⊗ |1⟩`, `X_k |ψ⟩ = -2 |ψ⟩` so for `ρ = |ψ⟩⟨ψ|` we obtain
`⟨ψ | (X_k - ρ)/N | ψ⟩ = -3 / N < -2 / N` (for every `N ≥ 1`). -/
public theorem erratum_e004_eqB9_min_eigenvalue_counterexample {N : ℕ} (hN : 1 ≤ N) :
    let d : Fin 2 → ℕ := fun _ => 2
    let m : Fin 2 → ℕ := fun _ => 1
    let v : ∀ j : Fin 2, Fin (m j) → Fin (d j) → ℂ := fun _ _ => ![1, 0]
    let k0 : TupleIdx m := fun _ => 0
    let ψ : TupleIdx d → ℂ := fun x => if x 0 = 0 ∧ x 1 = 1 then 1 else 0
    let ρ : Matrix (TupleIdx d) (TupleIdx d) ℂ := rankOne ψ
    IsDensityMatrix ρ ∧
    (star ψ ⬝ᵥ (((1 : ℂ) / (N : ℂ)) • (lsSnapshot v k0 - ρ)).mulVec ψ) =
      ((-(3 : ℝ) / (N : ℝ) : ℝ) : ℂ) ∧
    -(3 : ℝ) / (N : ℝ) < -(2 : ℝ) / (N : ℝ) := by
  intro d m v k0 ψ ρ
  let p0 : TupleIdx d := fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  have hψ_single : ∀ x : TupleIdx d, ψ x = if x = p0 then 1 else 0 := fun x => by
    dsimp only [ψ]
    by_cases hx : x = p0
    · subst hx; simp [p0]
    · have hnot : ¬(x 0 = 0 ∧ x 1 = 1) := fun ⟨h0, h1⟩ =>
        hx (funext fun j => by fin_cases j; exact h0; exact h1)
      simp [hx, hnot]
  have hψ_norm : star ψ ⬝ᵥ ψ = 1 := by
    simp [dotProduct, Pi.star_apply, hψ_single]
  have hρ_dm : IsDensityMatrix ρ := ⟨rankOne_posSemidef ψ, by rw [rankOne_trace, hψ_norm]⟩
  have hρ_act : star ψ ⬝ᵥ ρ.mulVec ψ = 1 := by
    have h1 : ρ.mulVec ψ = (star ψ ⬝ᵥ ψ) • ψ := by
      ext x; simp only [Matrix.mulVec, dotProduct, ρ, rankOne, Matrix.of_apply, Pi.smul_apply,
        Pi.star_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hψ_norm, one_smul, hψ_norm]
  have hsnap_act : star ψ ⬝ᵥ (lsSnapshot v k0).mulVec ψ = (-2 : ℂ) := by
    have hmul : (lsSnapshot v k0).mulVec ψ = fun x => lsSnapshot v k0 x p0 := by
      ext x; simp [Matrix.mulVec, dotProduct, hψ_single]
    rw [hmul]
    simp only [dotProduct, Pi.star_apply, hψ_single]
    have hsum : (∑ x : TupleIdx d, star (if x = p0 then (1 : ℂ) else 0) * lsSnapshot v k0 x p0) =
        lsSnapshot v k0 p0 p0 := by
      have hterm : ∀ x : TupleIdx d,
          star (if x = p0 then (1 : ℂ) else 0) * lsSnapshot v k0 x p0 =
          if x = p0 then lsSnapshot v k0 p0 p0 else 0 := fun x => by
        by_cases hx : x = p0
        · subst hx; simp
        · simp [hx]
      simp_rw [hterm]; simp
    rw [hsum]
    simp only [lsSnapshot, tensorProd, Matrix.of_apply, Fin.prod_univ_two, p0, v, rankOne,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d]
    norm_num
  have hval : star ψ ⬝ᵥ (((1 : ℂ) / (N : ℂ)) • (lsSnapshot v k0 - ρ)).mulVec ψ =
      ((-(3 : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        hsnap_act, hρ_act, smul_eq_mul]
    push_cast; ring
  have hlt : -(3 : ℝ) / (N : ℝ) < -(2 : ℝ) / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_lt_div_of_pos_right (by norm_num) hNpos
  exact ⟨hρ_dm, hval, hlt⟩

/-! ### Part 3: Proposition 1, Theorem 1, Corollaries 1–2 & Scaling Regimes (Sec. III, App. B) -/

/-- Variational optimality characterization of the Hilbert–Schmidt projection `ρ̂ = argmin_{σ ∈ P} ‖L - σ‖₂`
onto the convex set `P` of density matrices (Sec. II, Eq. 7): `Re Tr((σ - ρ̂)(L - ρ̂)) ≤ 0` for all
density matrices `σ`. -/
public def IsHSProjection {α : Type*} [Fintype α] [DecidableEq α]
    (ρHat L : Matrix α α ℂ) : Prop :=
  IsDensityMatrix ρHat ∧ ∀ σ : Matrix α α ℂ, IsDensityMatrix σ → ((σ - ρHat) * (L - ρHat)).trace.re ≤ 0

private lemma pos_eigs_card_le_rank {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    let hΔ : (A - B).IsHermitian := hA.sub hB.1
    (Finset.univ.filter fun i : α => 0 < hΔ.eigenvalues i).card ≤
      Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
  intro hΔ
  set S : Finset α := Finset.univ.filter fun i : α => 0 < hΔ.eigenvalues i
  let f : {i : α // i ∈ S} → (α → ℂ) := fun i => (hΔ.eigenvectorBasis i.1).ofLp
  have hf_li : LinearIndependent ℂ f := by
    have h1 : LinearIndependent ℂ (fun i : {i : α // i ∈ S} => hΔ.eigenvectorBasis i.1) :=
      hΔ.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have h2 : LinearIndependent ℂ (fun i : {i : α // i ∈ S} =>
        (WithLp.linearEquiv 2 ℂ (α → ℂ)) (hΔ.eigenvectorBasis i.1)) :=
      h1.map' (WithLp.linearEquiv 2 ℂ (α → ℂ)).toLinearMap (LinearEquiv.ker _)
    exact h2
  set V : Submodule ℂ (α → ℂ) := Submodule.span ℂ (Set.range f)
  have hV_dim : Module.finrank ℂ V = S.card := by
    rw [finrank_span_eq_card hf_li, Fintype.card_coe]
  have hdisj : V ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvV, hvker⟩
    by_contra hv0
    have hvA : A.mulVec v = 0 := by simpa [LinearMap.mem_ker] using hvker
    have hvV' : v ∈ Submodule.span ℂ (Set.range f) := hvV
    rw [Submodule.mem_span_range_iff_exists_fun] at hvV'
    rcases hvV' with ⟨c, hc⟩
    have hne_c : ∃ i : {i : α // i ∈ S}, c i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv0
      rw [← hc]
      simp [hall]
    have hquad_pos : 0 < (star v ⬝ᵥ (A - B).mulVec v).re := by
      have hmul : (A - B).mulVec v =
          ∑ i : {i : α // i ∈ S}, (c i * (hΔ.eigenvalues i.1 : ℂ)) • f i := by
        rw [← hc, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hΔ.mulVec_eigenvectorBasis i.1, RCLike.real_smul_eq_coe_smul (K := ℂ),
            smul_smul]
        rfl
      have horth : ∀ i j : {i : α // i ∈ S}, star (f i) ⬝ᵥ f j = if i = j then 1 else 0 := fun i j => by
        have h1 := orthonormal_iff_ite.mp hΔ.eigenvectorBasis.orthonormal i.1 j.1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        by_cases hij : i = j
        · subst hij; simpa using h1
        · have hvne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          simpa [hij, hvne] using h1
      have hdot : star v ⬝ᵥ (A - B).mulVec v =
          ∑ i : {i : α // i ∈ S}, ((hΔ.eigenvalues i.1 * Complex.normSq (c i) : ℝ) : ℂ) := by
        rw [hmul, ← hc]
        have hstar : star (∑ i : {i : α // i ∈ S}, c i • f i) =
            ∑ i : {i : α // i ∈ S}, star (c i) • star (f i) := by
          ext a; simp [Pi.star_apply]
        rw [hstar, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_sum]
        have hinner : ∀ j : {i : α // i ∈ S},
            (star (c i) • star (f i)) ⬝ᵥ ((c j * (hΔ.eigenvalues j.1 : ℂ)) • f j) =
            if i = j then ((hΔ.eigenvalues i.1 * Complex.normSq (c i) : ℝ) : ℂ) else 0 := fun j => by
          rw [smul_dotProduct, dotProduct_smul, horth i j, smul_eq_mul, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, mul_one, Complex.star_def]
            rw [Complex.ofReal_mul, ← Complex.mul_conj]
            ring
          · simp [hij]
        simp_rw [hinner]
        simp
      rw [hdot, Complex.re_sum]
      simp only [Complex.ofReal_re]
      rcases hne_c with ⟨i₀, hi₀⟩
      have hterm_nn : ∀ i : {i : α // i ∈ S}, 0 ≤ hΔ.eigenvalues i.1 * Complex.normSq (c i) := fun i =>
        mul_nonneg (Finset.mem_filter.mp i.2).2.le (Complex.normSq_nonneg _)
      have hterm_pos : 0 < hΔ.eigenvalues i₀.1 * Complex.normSq (c i₀) :=
        mul_pos (Finset.mem_filter.mp i₀.2).2 (Complex.normSq_pos.mpr hi₀)
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
    have hquad_nonpos : (star v ⬝ᵥ (A - B).mulVec v).re ≤ 0 := by
      rw [Matrix.sub_mulVec, hvA, zero_sub, dotProduct_neg, Complex.neg_re]
      have hBnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v)).1
      linarith
    linarith
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker A.mulVecLin)
  rw [hV_dim, hdisj, finrank_bot, add_zero] at hdim_sum
  have hle_total : Module.finrank ℂ ↥(V ⊔ LinearMap.ker A.mulVecLin) ≤ Module.finrank ℂ (α → ℂ) :=
    Submodule.finrank_le (V ⊔ LinearMap.ker A.mulVecLin)
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  omega

/-- **Appendix B, Proposition 1 (Eq. B20, Guță et al. [25])**:
For any density matrix `ρ`, Hermitian LS estimator `L`, Hilbert–Schmidt projection `ρ̂` of `L`
onto the set of density matrices, and `r : ℕ` with `rank(ρ) ≤ r` or `rank(ρ̂) ≤ r`,
`‖ρ - ρ̂‖₁ ≤ 4 r ‖ρ - L‖_∞`.
(Also proves that any global minimizer of Hilbert–Schmidt squared distance over density matrices
satisfies `IsHSProjection ρ̂ L`.) -/
public theorem pls_projection_traceNorm_le_four_r_opNorm_prop1 {α : Type*} [Fintype α] [DecidableEq α]
    (ρ ρHat L : Matrix α α ℂ) (hρ : IsDensityMatrix ρ) (_hL : L.IsHermitian)
    (hproj : IsHSProjection ρHat L) {r : ℕ}
    (hr : Module.finrank ℂ (LinearMap.range ρ.mulVecLin) ≤ r ∨
          Module.finrank ℂ (LinearMap.range ρHat.mulVecLin) ≤ r) :
    (ρ - ρHat).traceNorm ≤ 4 * (r : ℝ) * ‖ρ - L‖ := by
  have hcore : ∀ (A B : Matrix α α ℂ), IsDensityMatrix A → IsDensityMatrix B →
      ((A - B) * (A - B)).trace.re ≤ (A - B).traceNorm * ‖ρ - L‖ →
      Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ r →
      (A - B).traceNorm ≤ 4 * (r : ℝ) * ‖ρ - L‖ := by
    intro A B hA hB hfrob hrA
    set Δ := A - B
    have hΔ : Δ.IsHermitian := hA.1.1.sub hB.1.1
    set S : Finset α := Finset.univ.filter fun i : α => 0 < hΔ.eigenvalues i
    have hScard : S.card ≤ r := (pos_eigs_card_le_rank hA.1.1 hB.1).trans hrA
    have hsum_zero : ∑ i : α, hΔ.eigenvalues i = 0 := by
      have htr : Δ.trace = 0 := by simp [Δ, Matrix.trace_sub, hA.2, hB.2]
      have h1 := hΔ.sum_eigenvalues_eq_trace
      rw [htr] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have hsplit : ∑ i : α, hΔ.eigenvalues i =
        (∑ i ∈ S, hΔ.eigenvalues i) + (∑ i ∈ Sᶜ, hΔ.eigenvalues i) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have htn_eq : Δ.traceNorm = 2 * ∑ i ∈ S, hΔ.eigenvalues i := by
      rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hΔ]
      have hsplit_abs : ∑ i : α, abs (hΔ.eigenvalues i) =
          (∑ i ∈ S, abs (hΔ.eigenvalues i)) + (∑ i ∈ Sᶜ, abs (hΔ.eigenvalues i)) :=
        (Finset.sum_add_sum_compl S (fun i => abs (hΔ.eigenvalues i))).symm
      calc ∑ i : α, abs (hΔ.eigenvalues i)
          = (∑ i ∈ S, abs (hΔ.eigenvalues i)) + (∑ i ∈ Sᶜ, abs (hΔ.eigenvalues i)) := hsplit_abs
        _ = (∑ i ∈ S, hΔ.eigenvalues i) + (-(∑ i ∈ Sᶜ, hΔ.eigenvalues i)) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => abs_of_pos (Finset.mem_filter.mp hi).2
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hle : hΔ.eigenvalues i ≤ 0 := by
                have hnot : ¬0 < hΔ.eigenvalues i := fun hp =>
                  (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
                linarith
              exact abs_of_nonpos hle
        _ = 2 * ∑ i ∈ S, hΔ.eigenvalues i := by linarith
    have hcs : (∑ i ∈ S, hΔ.eigenvalues i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, hΔ.eigenvalues i ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => hΔ.eigenvalues i)
      simpa using h1
    have hsq_le : ∑ i ∈ S, hΔ.eigenvalues i ^ 2 ≤ (Δ * Δ).trace.re := by
      have htr_sq : (Δ * Δ).trace.re = ∑ i : α, hΔ.eigenvalues i ^ 2 := by
        have hs := hΔ.spectral_theorem
        have hu : star (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
            (hΔ.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
          Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
        have hmul : Δ * Δ = (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
            Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) *
            star (hΔ.eigenvectorUnitary : Matrix α α ℂ) := by
          conv_lhs => rw [hs]
          simp only [Unitary.conjStarAlgAut_apply]
          calc (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                  Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *
                  star (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                  ((hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                    Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *
                    star (hΔ.eigenvectorUnitary : Matrix α α ℂ))
              = (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                  Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *
                  (star (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                    (hΔ.eigenvectorUnitary : Matrix α α ℂ)) *
                  Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *
                  star (hΔ.eigenvectorUnitary : Matrix α α ℂ) := by simp only [Matrix.mul_assoc]
            _ = (hΔ.eigenvectorUnitary : Matrix α α ℂ) *
                  (Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *
                    Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues)) *
                  star (hΔ.eigenvectorUnitary : Matrix α α ℂ) := by
                rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]
                congr 1; funext i; simp [sq]
        have htrc : (Δ * Δ).trace = ((∑ i : α, hΔ.eigenvalues i ^ 2 : ℝ) : ℂ) := by
          rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul,
              Matrix.trace_diagonal]
          push_cast; rfl
        rw [htrc]; exact Complex.ofReal_re _
      rw [htr_sq]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    have hsq_tn : Δ.traceNorm ^ 2 ≤ 4 * (r : ℝ) * (Δ.traceNorm * ‖ρ - L‖) := by
      have hSc : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hScard
      have hss_nn : 0 ≤ ∑ i ∈ S, hΔ.eigenvalues i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have h1 : (∑ i ∈ S, hΔ.eigenvalues i) ^ 2 ≤ (r : ℝ) * (Δ * Δ).trace.re :=
        calc (∑ i ∈ S, hΔ.eigenvalues i) ^ 2
            ≤ (S.card : ℝ) * ∑ i ∈ S, hΔ.eigenvalues i ^ 2 := hcs
          _ ≤ (r : ℝ) * ∑ i ∈ S, hΔ.eigenvalues i ^ 2 := mul_le_mul_of_nonneg_right hSc hss_nn
          _ ≤ (r : ℝ) * (Δ * Δ).trace.re := mul_le_mul_of_nonneg_left hsq_le hr_nn
      have h2 : (r : ℝ) * (Δ * Δ).trace.re ≤ (r : ℝ) * (Δ.traceNorm * ‖ρ - L‖) :=
        mul_le_mul_of_nonneg_left hfrob hr_nn
      have h12 : (∑ i ∈ S, hΔ.eigenvalues i) ^ 2 ≤ (r : ℝ) * (Δ.traceNorm * ‖ρ - L‖) := h1.trans h2
      have h4 : (2 * ∑ i ∈ S, hΔ.eigenvalues i) ^ 2 ≤ 4 * (r : ℝ) * (Δ.traceNorm * ‖ρ - L‖) := by
        nlinarith
      rwa [← htn_eq] at h4
    by_cases h0 : Δ.traceNorm = 0
    · rw [h0]; positivity
    · have hpos : 0 < Δ.traceNorm := lt_of_le_of_ne (Matrix.traceNorm_nonneg Δ) (Ne.symm h0)
      nlinarith
  have hfrob_main : ((ρ - ρHat) * (ρ - ρHat)).trace.re ≤ (ρ - ρHat).traceNorm * ‖ρ - L‖ := by
    have hdecomp : (ρ - ρHat) * (ρ - ρHat) = (ρ - ρHat) * (ρ - L) + (ρ - ρHat) * (L - ρHat) := by
      rw [← Matrix.mul_add]; congr 1; abel
    have hopt := hproj.2 ρ hρ
    have hle1 : ((ρ - ρHat) * (ρ - ρHat)).trace.re ≤ ((ρ - ρHat) * (ρ - L)).trace.re := by
      rw [hdecomp, Matrix.trace_add, Complex.add_re]; linarith
    have hle2 : ((ρ - ρHat) * (ρ - L)).trace.re ≤ ((ρ - ρHat) * (ρ - L)).traceNorm :=
      (Complex.re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
    have hle3 : ((ρ - ρHat) * (ρ - L)).traceNorm ≤ (ρ - ρHat).traceNorm * ‖ρ - L‖ :=
      Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    exact hle1.trans (hle2.trans hle3)
  rcases hr with hrρ | hrHat
  · exact hcore ρ ρHat hρ hproj.1 hfrob_main hrρ
  · have hsym : (ρ - ρHat).traceNorm = (ρHat - ρ).traceNorm := by
      rw [show ρHat - ρ = -(ρ - ρHat) by abel, Matrix.traceNorm_neg]
    rw [hsym]
    have hfrob_neg : ((ρHat - ρ) * (ρHat - ρ)).trace.re ≤ (ρHat - ρ).traceNorm * ‖ρ - L‖ := by
      rw [show ρHat - ρ = -(ρ - ρHat) by abel, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.traceNorm_neg]
      exact hfrob_main
    exact hcore ρHat ρ hproj.1 hρ hfrob_neg hrHat

/-- **Sec. III, Theorem 1 (Eq. 8), Corollaries 1–2 (Eqs. 9–10) & Scaling Regimes**:
Given the Matrix Bernstein operator-norm tail (Theorem 3, Eq. B2) applied with our proved
parameters `R = d / N` and `σ² = 2^M d̃ / N`, together with Proposition 1 (`‖ρ - ρ̂‖₁ ≤ 4 r ‖ρ - L̂‖_∞`):
1. **Theorem 1 (Eq. 8)**: for any `0 < ε ≤ 1` and `1 ≤ r`, the quadratic regime `ε / (4r) ≤ σ² / R`
   holds automatically and the trace-norm tail satisfies
   `P[‖ρ - ρ̂‖₁ ≥ ε] ≤ d * exp(- 3 ε² N / (128 * 2^M * r² * d̃))`;
2. **Corollary 1 (Eq. 9)**: for `0 < δ < 1` and `N ≥ (128 * 2^M * r² * d̃ / 3) * log(d / δ)`,
   setting `ε₀ = √((128 * 2^M * r² * d̃ / (3 N)) * log(d / δ))` gives `ε₀ ≤ 1` and failure
   probability at most `δ`;
3. **Corollary 2 (Eq. 10)**: for `0 < ε ≤ 1` and `0 < δ < 1`, any
   `N ≥ (128 * 2^M * r² * d̃ / (3 ε²)) * log(d / δ)` yields `d * exp(- 3 ε² N / (128 * 2^M * r² * d̃)) ≤ δ`;
4. **Effective dimension & extreme regimes (pp. 5, 16)**: `d̃ ≤ d`, for `M = 1` we have
   `2^1 d̃ = 2 d₀ - 1`, and for local Pauli tomography (`∀ j, d_j = 2`) we have `2^M d̃ = 3^M`. -/
public theorem distributed_pls_concentration_thm1_cor1_cor2 {M : ℕ} (hM : 1 ≤ M)
    {d : Fin M → ℕ} (hd2 : ∀ j : Fin M, 2 ≤ d j)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (tailOp tailTr : ℝ → ℝ)
    (hmon : ∀ t : ℝ, 0 < t → tailTr (4 * (r : ℝ) * t) ≤ tailOp t)
    (hbern : ∀ t : ℝ, 0 < t → t ≤ (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) →
      tailOp t ≤ (totalDim d : ℝ) * Real.exp (- 3 * t ^ 2 / (8 * (((2 : ℝ) ^ M * effDim d) / (N : ℝ))))) :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      tailTr ε ≤ (totalDim d : ℝ) *
        Real.exp (- 3 * ε ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d))) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / 3) * Real.log ((totalDim d : ℝ) / δ) ≤ (N : ℝ) →
      let ε0 := Real.sqrt ((128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
        Real.log ((totalDim d : ℝ) / δ))
      ε0 ≤ 1 ∧ tailTr ε0 ≤ δ) ∧
    (∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * ε ^ 2)) * Real.log ((totalDim d : ℝ) / δ) ≤ (N : ℝ) →
      tailTr ε ≤ δ) ∧
    effDim d ≤ (totalDim d : ℝ) ∧
    ((∀ j : Fin M, d j = 2) → (2 : ℝ) ^ M * effDim d = (3 : ℝ) ^ M) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (totalDim d : ℝ) := by
    have h0 : (⟨0, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have hsplit : totalDim d = d ⟨0, by omega⟩ * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, d j :=
      (Finset.mul_prod_erase Finset.univ d h0).symm
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, d j :=
      Finset.one_le_prod fun j _ => by have := hd2 j; omega
    have h2 : 2 ≤ d ⟨0, by omega⟩ := hd2 ⟨0, by omega⟩
    have htot2 : 2 ≤ totalDim d := by rw [hsplit]; nlinarith
    exact_mod_cast htot2
  have hdpos : (0 : ℝ) < (totalDim d : ℝ) := by linarith
  have heff_id : (2 : ℝ) ^ M * effDim d = ∏ j : Fin M, (2 * (d j : ℝ) - 1) := by
    unfold effDim
    have h2 : (2 : ℝ) ^ M = ∏ _j : Fin M, (2 : ℝ) := by simp
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hvar_pos : 0 < (2 : ℝ) ^ M * effDim d := by
    rw [heff_id]
    exact Finset.prod_pos fun j _ => by
      have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
      linarith
  have heff_pos : 0 < effDim d := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    nlinarith
  have hratio_ge1 : (1 : ℝ) ≤ (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) := by
    rw [div_div_div_cancel_right₀ hNpos.ne', heff_id]
    unfold totalDim; push_cast
    rw [← Finset.prod_div_distrib]
    exact real_one_le_prod Finset.univ _ fun j _ => by
      have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
      have hdj_pos : (0 : ℝ) < (d j : ℝ) := by linarith
      rw [one_le_div hdj_pos]; linarith
  have hthm1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      tailTr ε ≤ (totalDim d : ℝ) *
        Real.exp (- 3 * ε ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d)) := by
    intro ε hε0 hε1
    set t : ℝ := ε / (4 * (r : ℝ))
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ (((2 : ℝ) ^ M * effDim d) / (N : ℝ)) / ((totalDim d : ℝ) / (N : ℝ)) := by
      have ht1 : t ≤ 1 := by
        dsimp only [t]
        rw [div_le_one (by positivity)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      exact ht1.trans hratio_ge1
    have h4rt : 4 * (r : ℝ) * t = ε := by
      dsimp only [t]; field_simp [hrpos.ne']
    have h1 := hmon t ht_pos
    rw [h4rt] at h1
    have h2 := hbern t ht_pos ht_le
    refine h1.trans (h2.trans_eq ?_)
    congr 2
    dsimp only [t]
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp [hNpos.ne', hrpos.ne', heff_pos.ne', h2M]
    ring
  have hcor1 : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / 3) * Real.log ((totalDim d : ℝ) / δ) ≤ (N : ℝ) →
      let ε0 := Real.sqrt ((128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
        Real.log ((totalDim d : ℝ) / δ))
      ε0 ≤ 1 ∧ tailTr ε0 ≤ δ := by
    intro δ hδ0 hδ1 hNge ε0
    have hlog_pos : 0 < Real.log ((totalDim d : ℝ) / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have harg_pos : 0 < (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
        Real.log ((totalDim d : ℝ) / δ) := by positivity
    have harg_le1 : (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
        Real.log ((totalDim d : ℝ) / δ) ≤ 1 := by
      have h1 : (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
          Real.log ((totalDim d : ℝ) / δ) =
        ((128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / 3) * Real.log ((totalDim d : ℝ) / δ)) / (N : ℝ) := by
        ring
      rw [h1, div_le_one hNpos]
      exact hNge
    have hε0_pos : 0 < ε0 := Real.sqrt_pos.mpr harg_pos
    have hε0_le1 : ε0 ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt harg_le1
      simpa only [Real.sqrt_one] using hsq
    refine ⟨hε0_le1, ?_⟩
    have ht1 := hthm1 ε0 hε0_pos hε0_le1
    have hsq : ε0 ^ 2 = (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * (N : ℝ))) *
        Real.log ((totalDim d : ℝ) / δ) := Real.sq_sqrt harg_pos.le
    have hexp_eq : - 3 * ε0 ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d) =
        - Real.log ((totalDim d : ℝ) / δ) := by
      rw [hsq]
      have hden : (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d) ≠ 0 := by positivity
      field_simp [hNpos.ne', hden]
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos hdpos hδ0)] at ht1
    have hsimp : (totalDim d : ℝ) * ((totalDim d : ℝ) / δ)⁻¹ = δ := by
      field_simp [hdpos.ne', hδ0.ne']
    rwa [hsimp] at ht1
  have hcor2 : ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * ε ^ 2)) * Real.log ((totalDim d : ℝ) / δ) ≤ (N : ℝ) →
      tailTr ε ≤ δ := by
    intro ε δ hε0 hε1 hδ0 hδ1 hNge
    have ht1 := hthm1 ε hε0 hε1
    have hden_pos : 0 < 128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d := by positivity
    have hexp_le : - 3 * ε ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d) ≤
        - Real.log ((totalDim d : ℝ) / δ) := by
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hNge (show (0 : ℝ) ≤ 3 * ε ^ 2 by positivity)
      have hsimp : 3 * ε ^ 2 * ((128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d / (3 * ε ^ 2)) *
          Real.log ((totalDim d : ℝ) / δ)) =
        (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d) * Real.log ((totalDim d : ℝ) / δ) := by
        field_simp [hε0.ne']
      linarith
    have hbound : (totalDim d : ℝ) * Real.exp (- 3 * ε ^ 2 * (N : ℝ) / (128 * (2 : ℝ) ^ M * (r : ℝ) ^ 2 * effDim d)) ≤
        (totalDim d : ℝ) * Real.exp (- Real.log ((totalDim d : ℝ) / δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hdpos.le
    rw [Real.exp_neg, Real.exp_log (div_pos hdpos hδ0)] at hbound
    have hsimp : (totalDim d : ℝ) * ((totalDim d : ℝ) / δ)⁻¹ = δ := by
      field_simp [hdpos.ne', hδ0.ne']
    rw [hsimp] at hbound
    exact ht1.trans hbound
  have heff_le : effDim d ≤ (totalDim d : ℝ) := by
    unfold effDim totalDim
    push_cast
    exact real_prod_le_prod Finset.univ _ _
      (fun j _ => by
        have hdj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
        linarith)
      (fun j _ => by linarith)
  have hpauli : (∀ j : Fin M, d j = 2) → (2 : ℝ) ^ M * effDim d = (3 : ℝ) ^ M := by
    intro hd2eq
    rw [heff_id]
    have h3 : ∏ j : Fin M, (2 * (d j : ℝ) - 1) = ∏ _j : Fin M, (3 : ℝ) :=
      Finset.prod_congr rfl fun j _ => by rw [hd2eq j]; norm_num
    rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨hthm1, hcor1, hcor2, heff_le, hpauli⟩

/-! ### Part 4: Entanglement Negativity — Sharp Partial-Transpose Bound, Repaired Thm. 2 & Erratum `e001` -/

/-- Partial transpose with respect to the second subsystem `B` (Sec. IV, Eq. 11). -/
public def partialTransposeB {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  Matrix.of fun p q => X (p.1, q.2) (q.1, p.2)

/-- Entanglement negativity `N(ρ) = (‖ρ^{T_B}‖₁ - 1) / 2` (Sec. IV, Eq. 11). -/
public noncomputable def negativity {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : ℝ :=
  ((partialTransposeB ρ).traceNorm - 1) / 2

private lemma partialTransposeB_add {dA dB : ℕ}
    (X Y : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeB (X + Y) = partialTransposeB X + partialTransposeB Y := by
  ext p q; rfl

private lemma partialTransposeB_smul {dA dB : ℕ} (c : ℂ)
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeB (c • X) = c • partialTransposeB X := by
  ext p q; rfl

private lemma partialTransposeB_sum {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeB (∑ i ∈ s, g i) = ∑ i ∈ s, partialTransposeB (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [partialTransposeB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, partialTransposeB_add, ih, Finset.sum_insert ha]

private lemma traceNorm_sum_le {α ι : Type*} [Fintype α] [DecidableEq α] (s : Finset ι)
    (g : ι → Matrix α α ℂ) :
    (∑ i ∈ s, g i).traceNorm ≤ ∑ i ∈ s, (g i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma rect_traceNorm_le_sqrt_col_frob {dA dB : ℕ} (W : Matrix (Fin dA) (Fin dB) ℂ) :
    W.traceNorm ≤ Real.sqrt (dB : ℝ) * Real.sqrt (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b)) := by
  have hB : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  have htn : W.traceNorm = ∑ b : Fin dB, Real.sqrt (hB.1.eigenvalues b) := by
    open MatrixOrder in
    unfold Matrix.traceNorm
    rw [CFC.sqrt_eq_real_sqrt (Wᴴ * W) (Matrix.nonneg_iff_posSemidef.mpr hB),
        cfcₙ_eq_cfc, Matrix.IsHermitian.cfc_eq hB.1, Matrix.IsHermitian.cfc]
    simp [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have htr : ∑ b : Fin dB, hB.1.eigenvalues b =
      ∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b) := by
    have h1 : ((∑ b : Fin dB, hB.1.eigenvalues b : ℝ) : ℂ) = (Wᴴ * W).trace :=
      hB.1.sum_eigenvalues_eq_trace
    have h2 : (Wᴴ * W).trace = ((∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, Complex.mul_conj]
    rw [h2] at h1
    exact Complex.ofReal_inj.mp h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin dB))
    (fun _ => (1 : ℝ)) (fun b => Real.sqrt (hB.1.eigenvalues b))
  have hsq_sum : ∑ b : Fin dB, Real.sqrt (hB.1.eigenvalues b) ^ 2 =
      ∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b) := by
    rw [← htr]
    refine Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hB.eigenvalues_nonneg b)
  rw [htn]
  have hle_sq : (∑ b : Fin dB, Real.sqrt (hB.1.eigenvalues b)) ^ 2 ≤
      (dB : ℝ) * (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b)) := by
    simpa [hsq_sum] using hcs
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun b _ => Real.sqrt_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg dB)] at hsqrt
  exact hsqrt

private lemma rect_traceNorm_le_sqrt_min_frob {dA dB : ℕ} (W : Matrix (Fin dA) (Fin dB) ℂ) :
    W.traceNorm ≤ Real.sqrt (min dA dB : ℝ) *
      Real.sqrt (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b)) := by
  have hcol := rect_traceNorm_le_sqrt_col_frob W
  have hrow : W.traceNorm ≤ Real.sqrt (dA : ℝ) *
      Real.sqrt (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b)) := by
    rw [← QatlibQuantumMeasurement.Concepts.RectTraceNorm.traceNorm_rect_adjoint W]
    have h1 := rect_traceNorm_le_sqrt_col_frob Wᴴ
    have hns : (∑ b : Fin dB, ∑ a : Fin dA, Complex.normSq (Wᴴ b a)) =
        ∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (W a b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
    rwa [hns] at h1
  by_cases hle : dA ≤ dB
  · have hm : (min dA dB : ℝ) = (dA : ℝ) := by exact_mod_cast Nat.min_eq_left hle
    rwa [hm]
  · have hm : (min dA dB : ℝ) = (dB : ℝ) := by exact_mod_cast Nat.min_eq_right (le_of_not_ge hle)
    rwa [hm]

private lemma partialTransposeB_rankOne_traceNorm_le {dA dB : ℕ}
    (u v : Fin dA × Fin dB → ℂ) :
    (partialTransposeB (Matrix.of fun p q => u p * star (v q))).traceNorm ≤
      (min dA dB : ℝ) *
        Real.sqrt (∑ p : Fin dA × Fin dB, Complex.normSq (u p)) *
        Real.sqrt (∑ p : Fin dA × Fin dB, Complex.normSq (v p)) := by
  set M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    partialTransposeB (Matrix.of fun p q => u p * star (v q))
  set U : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => u (a, b)
  set V : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => v (a, b)
  have hMM : Mᴴ * M = (V * Vᴴ) ⊗ₖ (Uᴴ * U) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      M, partialTransposeB, U, V, Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_conj,
      Fintype.sum_prod_type]
    have hfact : ∑ a : Fin dA, ∑ b : Fin dB,
        ((starRingEnd ℂ) (u (a, b₁)) * v (a₁, b)) * (u (a, b₂) * (starRingEnd ℂ) (v (a₂, b))) =
        (∑ b : Fin dB, v (a₁, b) * (starRingEnd ℂ) (v (a₂, b))) *
        (∑ a : Fin dA, (starRingEnd ℂ) (u (a, b₁)) * u (a, b₂)) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    exact hfact
  have hM_tn : M.traceNorm = V.traceNorm * U.traceNorm := by
    open MatrixOrder in
    set A : Matrix (Fin dA) (Fin dA) ℂ := V * Vᴴ
    set B : Matrix (Fin dB) (Fin dB) ℂ := Uᴴ * U
    have hA_psd : A.PosSemidef := by
      simpa [A] using Matrix.posSemidef_conjTranspose_mul_self Vᴴ
    have hB_psd : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
    set sA := CFC.sqrt A
    set sB := CFC.sqrt B
    have hsA_psd : sA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hsB_psd : sB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    have hkron_nn : (0 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) ≤ sA ⊗ₖ sB :=
      Matrix.nonneg_iff_posSemidef.mpr (hsA_psd.kronecker hsB_psd)
    have hkron_sq : (sA ⊗ₖ sB) * (sA ⊗ₖ sB) = Mᴴ * M := by
      rw [hMM, ← Matrix.mul_kronecker_mul,
          CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA_psd),
          CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB_psd)]
    have hsqrt_eq : CFC.sqrt (Mᴴ * M) = sA ⊗ₖ sB :=
      CFC.sqrt_unique hkron_sq hkron_nn
    have htr_re : (sA ⊗ₖ sB).trace.re = sA.trace.re * sB.trace.re := by
      have htk : (sA ⊗ₖ sB).trace = sA.trace * sB.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      have himA : sA.trace.im = 0 := by
        have h := hsA_psd.1.re_trace_eq_trace
        have := congrArg Complex.im h
        simpa using this.symm
      have himB : sB.trace.im = 0 := by
        have h := hsB_psd.1.re_trace_eq_trace
        have := congrArg Complex.im h
        simpa using this.symm
      rw [htk, Complex.mul_re, himA, himB]; ring
    have hV_eq : sA.trace.re = V.traceNorm := by
      rw [← QatlibQuantumMeasurement.Concepts.RectTraceNorm.traceNorm_rect_adjoint V]
      unfold Matrix.traceNorm
      simp [sA, A]
    have hU_eq : sB.trace.re = U.traceNorm := rfl
    calc M.traceNorm = (sA ⊗ₖ sB).trace.re := by
          unfold Matrix.traceNorm; rw [hsqrt_eq]; rfl
      _ = sA.trace.re * sB.trace.re := htr_re
      _ = V.traceNorm * U.traceNorm := by rw [hV_eq, hU_eq]
  have hU_le := rect_traceNorm_le_sqrt_min_frob U
  have hV_le := rect_traceNorm_le_sqrt_min_frob V
  have hsumU : (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (U a b)) =
      ∑ p : Fin dA × Fin dB, Complex.normSq (u p) :=
    (Fintype.sum_prod_type (fun p : Fin dA × Fin dB => Complex.normSq (u p))).symm
  have hsumV : (∑ a : Fin dA, ∑ b : Fin dB, Complex.normSq (V a b)) =
      ∑ p : Fin dA × Fin dB, Complex.normSq (v p) :=
    (Fintype.sum_prod_type (fun p : Fin dA × Fin dB => Complex.normSq (v p))).symm
  rw [hsumU] at hU_le
  rw [hsumV] at hV_le
  rw [hM_tn]
  have hmul := mul_le_mul hV_le hU_le (Matrix.traceNorm_nonneg U) (by positivity)
  have hsq : Real.sqrt (min dA dB : ℝ) * Real.sqrt (min dA dB : ℝ) = (min dA dB : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc V.traceNorm * U.traceNorm
      ≤ (Real.sqrt (min dA dB : ℝ) * Real.sqrt (∑ p, Complex.normSq (v p))) *
        (Real.sqrt (min dA dB : ℝ) * Real.sqrt (∑ p, Complex.normSq (u p))) := hmul
    _ = (Real.sqrt (min dA dB : ℝ) * Real.sqrt (min dA dB : ℝ)) *
        Real.sqrt (∑ p, Complex.normSq (u p)) * Real.sqrt (∑ p, Complex.normSq (v p)) := by ring
    _ = (min dA dB : ℝ) * Real.sqrt (∑ p, Complex.normSq (u p)) *
        Real.sqrt (∑ p, Complex.normSq (v p)) := by rw [hsq]

/-- **Sharp Partial-Transpose Trace-Norm Bound (`‖(id_A ⊗ T_B)‖_{1→1} ≤ min(d_A, d_B)`)**:
For every bipartite matrix `X` on `ℂ^{d_A} ⊗ ℂ^{d_B}`,
`‖X^{T_B}‖₁ ≤ min(d_A, d_B) * ‖X‖₁`. -/
public theorem partialTransposeB_traceNorm_le {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTransposeB X).traceNorm ≤ (min dA dB : ℝ) * X.traceNorm := by
  obtain ⟨V, W, hSVD⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  have hX_sum : X = ∑ k : Fin dA × Fin dB,
      ((singularValues X k : ℝ) : ℂ) •
        Matrix.of (fun p q => V.val p k * star (W.val q k)) := by
    ext p q
    have hpq := congrFun (congrFun hSVD p) q
    rw [hpq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, singularValues]
    refine Finset.sum_congr rfl fun k _ => by
      rw [mul_right_comm, mul_comm]
      convert rfl
      exact Matrix.conjTranspose_conjTranspose X
  have hcol_norm : ∀ (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (k : Fin dA × Fin dB),
      ∑ p : Fin dA × Fin dB, Complex.normSq (U.val p k) = 1 := fun U k => by
    have h1 : (U.valᴴ * U.val) k k = 1 := by
      have hu : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.2 |>.1
      simp [hu]
    have h2 : (U.valᴴ * U.val) k k = ((∑ p : Fin dA × Fin dB, Complex.normSq (U.val p k) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      push_cast
      refine Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj]
    rw [h2] at h1
    exact Complex.ofReal_eq_one.mp h1
  calc (partialTransposeB X).traceNorm
      = (∑ k : Fin dA × Fin dB,
          ((singularValues X k : ℝ) : ℂ) •
            partialTransposeB (Matrix.of fun p q => V.val p k * star (W.val q k))).traceNorm := by
        conv_lhs => rw [hX_sum]
        rw [partialTransposeB_sum]
        simp_rw [partialTransposeB_smul]
    _ ≤ ∑ k : Fin dA × Fin dB,
          (((singularValues X k : ℝ) : ℂ) •
            partialTransposeB (Matrix.of fun p q => V.val p k * star (W.val q k))).traceNorm :=
        traceNorm_sum_le _ _
    _ ≤ ∑ k : Fin dA × Fin dB, singularValues X k * (min dA dB : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (singularValues_nonneg X k)]
        have h1 := partialTransposeB_rankOne_traceNorm_le (fun p => V.val p k) (fun q => W.val q k)
        rw [hcol_norm V k, hcol_norm W k, Real.sqrt_one, mul_one, mul_one] at h1
        exact mul_le_mul_of_nonneg_left h1 (singularValues_nonneg X k)
    _ = (min dA dB : ℝ) * ∑ k : Fin dA × Fin dB, singularValues X k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = (min dA dB : ℝ) * X.traceNorm := by rw [Matrix.traceNorm_eq_sum_singularValues]

/-- **Repaired Sec. IV, Theorem 2 & Eq. (14): Certified Negativity Error Bound**:
For any two bipartite matrices `ρ, σ` on `ℂ^{d_A} ⊗ ℂ^{d_B}`,
1. `|N(ρ) - N(σ)| ≤ (1/2) ‖(ρ - σ)^{T_B}‖₁` (exact reverse triangle inequality, Eq. 13);
2. **Repaired Theorem 2**: `|N(ρ) - N(σ)| ≤ (min(d_A, d_B) / 2) ‖ρ - σ‖₁` (fixing the missing
   `min(d_A, d_B)` factor in Eq. 12);
3. **Repaired Eq. (14)**: whenever `‖ρ - ρ̂‖₁² ≤ (128 * 2^M * r² * d̃ / (3 N)) log(d / δ)`,
   `|N(ρ) - N(ρ̂)|² ≤ (min(d_A, d_B))² * (32 * r² * 2^M * d̃ / (3 N)) log(d / δ)`. -/
public theorem negativity_lip_repaired_thm2 {dA dB : ℕ}
    (ρ σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    |negativity ρ - negativity σ| ≤ (1 / 2 : ℝ) * (partialTransposeB (ρ - σ)).traceNorm ∧
    |negativity ρ - negativity σ| ≤ ((min dA dB : ℝ) / 2) * (ρ - σ).traceNorm ∧
    ∀ {B : ℝ}, (ρ - σ).traceNorm ^ 2 ≤ B →
      |negativity ρ - negativity σ| ^ 2 ≤ ((min dA dB : ℝ) ^ 2 / 4) * B := by
  have hlin_sub : partialTransposeB (ρ - σ) = partialTransposeB ρ - partialTransposeB σ := by
    ext p q; rfl
  have hrev1 : (partialTransposeB ρ).traceNorm - (partialTransposeB σ).traceNorm ≤
      (partialTransposeB (ρ - σ)).traceNorm := by
    have h1 := Matrix.traceNorm_add_le (partialTransposeB (ρ - σ)) (partialTransposeB σ)
    have hadd : partialTransposeB (ρ - σ) + partialTransposeB σ = partialTransposeB ρ := by
      rw [hlin_sub, sub_add_cancel]
    rw [hadd] at h1
    linarith
  have hrev2 : (partialTransposeB σ).traceNorm - (partialTransposeB ρ).traceNorm ≤
      (partialTransposeB (ρ - σ)).traceNorm := by
    have h1 := Matrix.traceNorm_add_le (partialTransposeB (σ - ρ)) (partialTransposeB ρ)
    have hneg : partialTransposeB (σ - ρ) = -(partialTransposeB (ρ - σ)) := by ext p q; simp [partialTransposeB]
    rw [hneg, Matrix.traceNorm_neg] at h1
    have hcancel : (-(partialTransposeB (ρ - σ)) + partialTransposeB ρ) = partialTransposeB σ := by
      rw [hlin_sub]; abel
    rw [hcancel] at h1
    linarith
  have h1 : |negativity ρ - negativity σ| ≤ (1 / 2 : ℝ) * (partialTransposeB (ρ - σ)).traceNorm := by
    unfold negativity
    rw [show ((partialTransposeB ρ).traceNorm - 1) / 2 - ((partialTransposeB σ).traceNorm - 1) / 2 =
        (1 / 2 : ℝ) * ((partialTransposeB ρ).traceNorm - (partialTransposeB σ).traceNorm) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hrev1⟩) (by norm_num)
  have h2 : |negativity ρ - negativity σ| ≤ ((min dA dB : ℝ) / 2) * (ρ - σ).traceNorm := by
    calc |negativity ρ - negativity σ|
        ≤ (1 / 2 : ℝ) * (partialTransposeB (ρ - σ)).traceNorm := h1
      _ ≤ (1 / 2 : ℝ) * ((min dA dB : ℝ) * (ρ - σ).traceNorm) :=
          mul_le_mul_of_nonneg_left (partialTransposeB_traceNorm_le (ρ - σ)) (by norm_num)
      _ = ((min dA dB : ℝ) / 2) * (ρ - σ).traceNorm := by ring
  refine ⟨h1, h2, fun {B} hB => ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc |negativity ρ - negativity σ| ^ 2
      ≤ (((min dA dB : ℝ) / 2) * (ρ - σ).traceNorm) ^ 2 := hsq
    _ = ((min dA dB : ℝ) ^ 2 / 4) * (ρ - σ).traceNorm ^ 2 := by ring
    _ ≤ ((min dA dB : ℝ) ^ 2 / 4) * B := mul_le_mul_of_nonneg_left hB (by positivity)

/-- **Confirmed Major Erratum `e001` (Sec. IV, Theorem 2, Eqs. 12–14, p. 6)**:
Theorem 2 claims that partial transpose preserves the trace norm and concludes
`|N(ρ) - N(ρ̂)| ≤ ε / 2` whenever `‖ρ - ρ̂‖₁ ≤ ε`. Both claims are false for every local
dimension `d ≥ 3`: for the maximally entangled state `ρ_d = |Φ_d⟩⟨Φ_d|` and the decohered
diagonal state `σ_d = (1/d) ∑_i |i, i⟩⟨i, i|` on `ℂ^d ⊗ ℂ^d`,
- `‖ρ_d - σ_d‖₁ = 2 (1 - 1 / d)`,
- `‖(ρ_d - σ_d)^{T_B}‖₁ = d - 1 ≠ 2 (1 - 1 / d)` (partial transpose does NOT preserve trace norm),
- `N(ρ_d) = (d - 1) / 2` and `N(σ_d) = 0`,
- `|N(ρ_d) - N(σ_d)| = (d - 1) / 2 > 1 - 1 / d = ‖ρ_d - σ_d‖₁ / 2`.
In particular, at `d = 3` (two qutrits): `‖ρ₃ - σ₃‖₁ = 4/3`, `‖(ρ₃ - σ₃)^{T_B}‖₁ = 2 ≠ 4/3`,
and `|N(ρ₃) - N(σ₃)| = 1 > 2/3`. -/
public theorem erratum_e001_thm2_negativity_partial_transpose_counterexample {d : ℕ} (hd : 3 ≤ d) :
    let φ : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0
    let ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := rankOne φ
    let σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.diagonal fun p => if p.1 = p.2 then ((1 / (d : ℝ) : ℝ) : ℂ) else 0
    IsDensityMatrix ρ ∧
    IsDensityMatrix σ ∧
    (ρ - σ).traceNorm = 2 * (1 - 1 / (d : ℝ)) ∧
    (partialTransposeB (ρ - σ)).traceNorm = (d : ℝ) - 1 ∧
    (partialTransposeB (ρ - σ)).traceNorm ≠ (ρ - σ).traceNorm ∧
    negativity ρ = ((d : ℝ) - 1) / 2 ∧
    negativity σ = 0 ∧
    (ρ - σ).traceNorm / 2 < |negativity ρ - negativity σ| := by
  intro φ ρ σ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqd : ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) = (1 / (d : ℂ)) := by
    have h1 : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd_pos.le
    have hne : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd_pos).ne'
    push_cast; field_simp [hne]; rw [sq]; exact h1.symm
  have hinvd : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    simpa [one_div] using hsqd
  have hφ_norm : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, φ]
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, star (if a = b then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) *
          (if a = b then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) = (1 / (d : ℂ)) := fun a => by
      have hterm : ∀ b : Fin d,
          star (if a = b then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) *
            (if a = b then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) =
          if a = b then (1 / (d : ℂ)) else 0 := fun b => by
        by_cases hab : a = b
        · subst hab; simp [hinvd]
        · simp [hab]
      simp_rw [hterm]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  have hρ_dm : IsDensityMatrix ρ := ⟨rankOne_posSemidef φ, by rw [rankOne_trace, hφ_norm]⟩
  have hσ_psd : σ.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte]; exact ofReal_nonneg_complex (by positivity)
    · simp [hp]
  have hσ_tr : σ.trace = 1 := by
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, σ]
    have hinner : ∀ a : Fin d, ∑ b : Fin d, (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) = 1 / (d : ℂ) := fun a => by
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  have hσ_dm : IsDensityMatrix σ := ⟨hσ_psd, hσ_tr⟩
  let Pdiag : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.diagonal fun p => if p.1 = p.2 then (1 : ℂ) else 0
  have hPdiag_herm : Pdiag.IsHermitian := by
    ext p q; simp only [Matrix.conjTranspose_apply, Pdiag, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq, Ne.symm hpq]
  have hPdiag_sq : Pdiag * Pdiag = Pdiag := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext p; split_ifs <;> simp
  have hPdiag_tr : Pdiag.trace = (d : ℂ) := by
    simp only [Pdiag, Matrix.trace_diagonal, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin d, (∑ b : Fin d, if a = b then (1 : ℂ) else 0) = 1 := fun a => by simp
    simp_rw [h1]
    simp
  have hρ_Pdiag : ρ * Pdiag = ρ ∧ Pdiag * ρ = ρ := by
    constructor
    · ext p q
      simp only [Matrix.mul_apply, ρ, rankOne, Pdiag, Matrix.diagonal_apply, Matrix.of_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, φ]
      split_ifs <;> simp
    · ext p q
      simp only [Matrix.mul_apply, ρ, rankOne, Pdiag, Matrix.diagonal_apply, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, φ]
      split_ifs <;> simp
  have hρ_sq : ρ * ρ = ρ := rankOne_mul_self φ hφ_norm
  have hPsub_psd : (Pdiag - ρ).PosSemidef := by
    have hsq : (Pdiag - ρ)ᴴ * (Pdiag - ρ) = Pdiag - ρ := by
      rw [Matrix.conjTranspose_sub, hPdiag_herm.eq, hρ_dm.1.1.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hPdiag_sq, hρ_Pdiag.1, hρ_Pdiag.2, hρ_sq]
      abel
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hσ_eq : σ = ((1 / (d : ℝ) : ℝ) : ℂ) • Pdiag := by
    ext p q
    simp only [σ, Pdiag, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hρ_sub_σ_tn : (ρ - σ).traceNorm = 2 * (1 - 1 / (d : ℝ)) := by
    open MatrixOrder in
    set Sabs : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      ((1 - 1 / (d : ℝ) : ℝ) : ℂ) • ρ + ((1 / (d : ℝ) : ℝ) : ℂ) • (Pdiag - ρ)
    have hSabs_nn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ Sabs := by
      rw [Matrix.nonneg_iff_posSemidef]
      have h1 : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)
        linarith
      exact (hρ_dm.1.smul (ofReal_nonneg_complex h1)).add
        (hPsub_psd.smul (ofReal_nonneg_complex (by positivity)))
    have hdiff_eq : ρ - σ = ((1 - 1 / (d : ℝ) : ℝ) : ℂ) • ρ - ((1 / (d : ℝ) : ℝ) : ℂ) • (Pdiag - ρ) := by
      rw [hσ_eq]; ext p q; simp; ring
    have hSabs_sq : Sabs * Sabs = (ρ - σ)ᴴ * (ρ - σ) := by
      rw [(hρ_dm.1.1.sub hσ_dm.1.1).eq, hdiff_eq]
      dsimp only [Sabs]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, hρ_sq, hρ_Pdiag.1, hρ_Pdiag.2, hPdiag_sq]
      ext p q; simp
    have hsqrt_eq : CFC.sqrt ((ρ - σ)ᴴ * (ρ - σ)) = Sabs :=
      CFC.sqrt_unique hSabs_sq hSabs_nn
    unfold Matrix.traceNorm
    rw [hsqrt_eq]
    simp only [Sabs, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hρ_dm.2, hPdiag_tr,
      smul_eq_mul, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im]
    field_simp [hd_pos.ne']
    ring
  let SWAP : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  have hSWAP_herm : SWAP.IsHermitian := by
    ext p q; simp [Matrix.conjTranspose_apply, SWAP, and_comm, eq_comm]
  have hSWAP_sq : SWAP * SWAP = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, SWAP, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hinner : ∀ x : Fin d,
        ∑ y : Fin d, (if a₁ = y ∧ b₁ = x then (1 : ℂ) else 0) * (if x = b₂ ∧ y = a₂ then 1 else 0) =
        if b₁ = x ∧ x = b₂ ∧ a₁ = a₂ then 1 else 0 := fun x => by
      by_cases hbx : b₁ = x
      · subst x
        have hterm : ∀ y : Fin d,
            (if a₁ = y ∧ b₁ = b₁ then (1 : ℂ) else 0) * (if b₁ = b₂ ∧ y = a₂ then 1 else 0) =
            if y = a₁ then (if b₁ = b₂ ∧ a₁ = a₂ then 1 else 0) else 0 := fun y => by
          by_cases hy : a₁ = y
          · subst hy; simp
          · simp [hy, Ne.symm hy]
        exact (Finset.sum_congr rfl fun y _ => hterm y).trans (by simp)
      · simp [hbx]
    simp_rw [hinner]
    have houter : (∑ x : Fin d, if b₁ = x ∧ x = b₂ ∧ a₁ = a₂ then (1 : ℂ) else 0) =
        if (a₁, b₁) = (a₂, b₂) then 1 else 0 := by
      have hterm : ∀ x : Fin d,
          (if b₁ = x ∧ x = b₂ ∧ a₁ = a₂ then (1 : ℂ) else 0) =
          if x = b₁ then (if (a₁, b₁) = (a₂, b₂) then 1 else 0) else 0 := fun x => by
        by_cases hx : b₁ = x
        · subst hx; simp [Prod.mk.injEq, and_comm]
        · simp [hx, Ne.symm hx]
      simp_rw [hterm]; simp
    exact houter
  have hSWAP_Pdiag : SWAP * Pdiag = Pdiag ∧ Pdiag * SWAP = Pdiag := by
    constructor
    · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.mul_apply, SWAP, Pdiag, Matrix.diagonal_apply, Matrix.of_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h : (a₁, b₁) = (a₂, b₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        by_cases hab : a₁ = b₁ <;> simp [hab]
      · simp only [h, ↓reduceIte]
        by_cases hab2 : a₂ = b₂
        · subst hab2
          have hnot : ¬(a₁ = a₂ ∧ b₁ = a₂) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
          simp [hnot]
        · simp [hab2]
    · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.mul_apply, SWAP, Pdiag, Matrix.diagonal_apply, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases h : (a₁, b₁) = (a₂, b₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        by_cases hab : a₁ = b₁ <;> simp [hab]
      · simp only [h, ↓reduceIte]
        by_cases hab1 : a₁ = b₁
        · subst hab1
          have hnot : ¬(a₁ = b₂ ∧ a₁ = a₂) := fun ⟨h1, h2⟩ => h (Prod.ext h2 h1)
          simp [hnot]
        · simp [hab1]
  have hpt_ρ : partialTransposeB ρ = ((1 / (d : ℝ) : ℝ) : ℂ) • SWAP := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTransposeB, ρ, rankOne, φ, SWAP, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def]
    by_cases h : a₁ = b₂ ∧ b₁ = a₂
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, Complex.conj_ofReal]
      simpa using hsqd
    · simp only [h, ↓reduceIte, mul_zero]
      by_cases h1 : a₁ = b₂
      · have h2 : a₂ ≠ b₁ := fun heq => h ⟨h1, heq.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hpt_σ : partialTransposeB σ = σ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTransposeB, σ, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : a₁ = a₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      by_cases h1 : a₁ = a₂ ∧ b₂ = b₁
      · rcases h1 with ⟨rfl, rfl⟩; exact (h ⟨rfl, rfl⟩).elim
      · simp [h1]
  have hpt_ρ_tn : (partialTransposeB ρ).traceNorm = (d : ℝ) := by
    open MatrixOrder in
    set S := ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    have hS_nn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ S :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (ofReal_nonneg_complex (by positivity)))
    have hS_sq : S * S = (partialTransposeB ρ)ᴴ * (partialTransposeB ρ) := by
      dsimp only [S]
      rw [hpt_ρ, Matrix.conjTranspose_smul, hSWAP_herm.eq, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, hSWAP_sq]
    have hsqrt_eq : CFC.sqrt ((partialTransposeB ρ)ᴴ * (partialTransposeB ρ)) = S :=
      CFC.sqrt_unique hS_sq hS_nn
    unfold Matrix.traceNorm
    rw [hsqrt_eq]
    simp only [S, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Nat.cast_mul]
    field_simp [hd_pos.ne']
    ring
  have hpt_diff_tn : (partialTransposeB (ρ - σ)).traceNorm = (d : ℝ) - 1 := by
    open MatrixOrder in
    have hdiff : partialTransposeB (ρ - σ) = ((1 / (d : ℝ) : ℝ) : ℂ) • (SWAP - Pdiag) := by
      have hsub : partialTransposeB (ρ - σ) = partialTransposeB ρ - partialTransposeB σ := by ext p q; rfl
      rw [hsub, hpt_ρ, hpt_σ, hσ_eq, smul_sub]
    set Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := 1 - Pdiag
    have hQ_psd : Q.PosSemidef := by
      have hsq : Qᴴ * Q = Q := by
        simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPdiag_herm.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPdiag_sq]
        abel
      rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self Q
    set S := ((1 / (d : ℝ) : ℝ) : ℂ) • Q
    have hS_nn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ S :=
      Matrix.nonneg_iff_posSemidef.mpr (hQ_psd.smul (ofReal_nonneg_complex (by positivity)))
    have hS_sq : S * S = (partialTransposeB (ρ - σ))ᴴ * (partialTransposeB (ρ - σ)) := by
      dsimp only [S]
      rw [hdiff, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hSWAP_herm.eq, hPdiag_herm.eq,
          Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul]
      have hQ_sq : Q * Q = Q := by
        simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPdiag_sq]; abel
      have hSW_sq : (SWAP - Pdiag) * (SWAP - Pdiag) = Q := by
        simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hSWAP_sq, hSWAP_Pdiag.1, hSWAP_Pdiag.2, hPdiag_sq]; abel
      rw [hQ_sq, hSW_sq]
    have hsqrt_eq : CFC.sqrt ((partialTransposeB (ρ - σ))ᴴ * (partialTransposeB (ρ - σ))) = S :=
      CFC.sqrt_unique hS_sq hS_nn
    unfold Matrix.traceNorm
    rw [hsqrt_eq]
    simp only [S, Q, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hPdiag_tr,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Nat.cast_mul]
    field_simp [hd_pos.ne']
    ring
  have hneg_ρ : negativity ρ = ((d : ℝ) - 1) / 2 := by
    unfold negativity; rw [hpt_ρ_tn]
  have hneg_σ : negativity σ = 0 := by
    unfold negativity
    have hσtn : σ.traceNorm = 1 := by
      have h := Matrix.PosSemidef.traceNorm_eq_trace hσ_dm.1
      rw [hσ_dm.2] at h
      exact Complex.ofReal_eq_one.mp h
    rw [hpt_σ, hσtn]
    norm_num
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : (ρ - σ).traceNorm / 2 < |negativity ρ - negativity σ| := by
    rw [hρ_sub_σ_tn, hneg_ρ, hneg_σ, sub_zero, abs_of_nonneg (by linarith)]
    have hmul : (1 - 1 / (d : ℝ)) * (d : ℝ) < (((d : ℝ) - 1) / 2) * (d : ℝ) := by
      have h1 : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
      rw [h1]; nlinarith
    have hdiv := (mul_lt_mul_iff_left₀ hd_pos).mp hmul
    linarith
  have hne_pt : (partialTransposeB (ρ - σ)).traceNorm ≠ (ρ - σ).traceNorm := by
    rw [hpt_diff_tn, hρ_sub_σ_tn]
    intro heq
    have hmul := congrArg (fun x => x * (d : ℝ)) heq
    have h1 : 2 * (1 - 1 / (d : ℝ)) * (d : ℝ) = 2 * ((d : ℝ) - 1) := by field_simp [hd_pos.ne']
    rw [h1] at hmul
    nlinarith
  exact ⟨hρ_dm, hσ_dm, hρ_sub_σ_tn, hpt_diff_tn, hne_pt, hneg_ρ, hneg_σ, hlt⟩

/-! ### Part 5: Appendix D — Noisy Distributed GHZ State Spectrum & Exact Rank 8 (Eqs. D1–D3) -/

public def ghzZeroK (K : ℕ) (hK : 2 ≤ K) : Fin K := ⟨0, by omega⟩

public def ghzLastK (K : ℕ) (hK : 2 ≤ K) : Fin K := ⟨K - 1, by omega⟩

public noncomputable def ghzVec (K : ℕ) (hK : 2 ≤ K) : Fin 4 × Fin K → ℂ := fun p =>
  if p = (0, ghzZeroK K hK) ∨ p = (3, ghzLastK K hK) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

public noncomputable def ghzP8 (K : ℕ) (hK : 2 ≤ K) :
    Matrix (Fin 4 × Fin K) (Fin 4 × Fin K) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ
    (rankOne (fun k : Fin K => if k = ghzZeroK K hK then (1 : ℂ) else 0) +
     rankOne (fun k : Fin K => if k = ghzLastK K hK then (1 : ℂ) else 0))

/-- Noisy distributed `n`-qubit GHZ state `ρ_GHZ` on `Fin 4 × Fin K` (where `Fin 4` indexes the
two bridge qubits `{n₁, n₁+1}` with `0 = |00⟩, 3 = |11⟩`, and `K = 2^(n-2) ≥ 2` indexes the
remaining `n - 2` qubits with `0 = |0^{⊗(n-2)}⟩` and `⟨K-1, _⟩ = |1^{⊗(n-2)}⟩`) under remote
CNOT depolarizing noise `λ` (App. D, Eqs. D1–D3, p. 19). -/
public noncomputable def noisyGHZ (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) :
    Matrix (Fin 4 × Fin K) (Fin 4 × Fin K) ℂ :=
  ((1 - lam : ℝ) : ℂ) • rankOne (ghzVec K hK) + ((lam / 8 : ℝ) : ℂ) • ghzP8 K hK

private lemma ghzP8_diag_and_dm {K : ℕ} (hK : 2 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ghzP8 K hK = (Matrix.diagonal fun p : Fin 4 × Fin K =>
      if p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK then (1 : ℂ) else 0) ∧
    (Finset.univ.filter fun p : Fin 4 × Fin K =>
      p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK).card = 8 ∧
    IsDensityMatrix (noisyGHZ K hK lam) := by
  have h0_ne_L : ghzZeroK K hK ≠ ghzLastK K hK := by
    intro h
    have hv := congrArg Fin.val h
    simp [ghzZeroK, ghzLastK] at hv
    omega
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]; rw [sq]; exact h2.symm
  have hψ_norm : star (ghzVec K hK) ⬝ᵥ ghzVec K hK = 1 := by
    unfold dotProduct
    have hne : ((0 : Fin 4), ghzZeroK K hK) ≠ (3, ghzLastK K hK) := fun h => by
      have := congrArg Prod.fst h; exact (by decide : (0 : Fin 4) ≠ 3) this
    have hterm : ∀ p : Fin 4 × Fin K,
        star (ghzVec K hK p) * ghzVec K hK p =
        if p = (0, ghzZeroK K hK) then (1 / 2 : ℂ)
        else if p = (3, ghzLastK K hK) then (1 / 2 : ℂ) else 0 := fun p => by
      by_cases h1 : p = (0, ghzZeroK K hK)
      · subst h1; simp [ghzVec, hinv2]
      · by_cases h2 : p = (3, ghzLastK K hK)
        · subst h2; simp [ghzVec, h1, hinv2]
        · simp [ghzVec, h1, h2]
    simp only [Pi.star_apply, hterm]
    rw [Finset.sum_ite]
    have h1 : Finset.univ.filter (fun p : Fin 4 × Fin K => p = (0, ghzZeroK K hK)) =
        {(0, ghzZeroK K hK)} := by ext p; simp
    have h2 : Finset.univ.filter (fun p : Fin 4 × Fin K => ¬p = (0, ghzZeroK K hK)) =
        Finset.univ.erase (0, ghzZeroK K hK) := by ext p; simp
    rw [h1, h2, Finset.sum_singleton]
    have h3 : (∑ x ∈ Finset.univ.erase ((0 : Fin 4), ghzZeroK K hK),
        if x = (3, ghzLastK K hK) then (1 / 2 : ℂ) else 0) = (1 / 2 : ℂ) := by simp [hne.symm]
    rw [h3]; norm_num
  have hP8_diag : ghzP8 K hK = Matrix.diagonal fun p : Fin 4 × Fin K =>
      if p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK then (1 : ℂ) else 0 := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp only [ghzP8, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.add_apply,
      rankOne, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, one_mul, true_and]
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases h0 : k₁ = ghzZeroK K hK
        · subst h0; simp [h0_ne_L]
        · by_cases hL : k₁ = ghzLastK K hK
          · subst hL; simp [h0]
          · simp [h0, hL]
      · simp only [hk, ↓reduceIte]
        by_cases h0 : k₁ = ghzZeroK K hK
        · subst h0; have : k₂ ≠ ghzZeroK K hK := Ne.symm hk; simp [h0_ne_L, this]
        · by_cases hL : k₁ = ghzLastK K hK
          · subst hL; have : k₂ ≠ ghzLastK K hK := Ne.symm hk; simp [h0, this]
          · simp [h0, hL]
    · simp [ha]
  have hP8_psd : (ghzP8 K hK).PosSemidef := by
    rw [hP8_diag, Matrix.posSemidef_diagonal_iff]
    intro p; split_ifs
    · exact ofReal_nonneg_complex zero_le_one
    · exact le_rfl
  have hS8_card : (Finset.univ.filter fun p : Fin 4 × Fin K =>
      p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK).card = 8 := by
    have hprod : (Finset.univ.filter fun p : Fin 4 × Fin K =>
        p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK) =
        (Finset.univ : Finset (Fin 4)) ×ˢ ({ghzZeroK K hK, ghzLastK K hK} : Finset (Fin K)) := by
      ext ⟨a, k⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_pair h0_ne_L]
  have hP8_tr : (ghzP8 K hK).trace = 8 := by
    rw [hP8_diag, Matrix.trace_diagonal, Finset.sum_boole, hS8_card]
    norm_num
  have hdm : IsDensityMatrix (noisyGHZ K hK lam) := by
    unfold noisyGHZ
    have hpsd : (((1 - lam : ℝ) : ℂ) • rankOne (ghzVec K hK) + ((lam / 8 : ℝ) : ℂ) • ghzP8 K hK).PosSemidef :=
      ((rankOne_posSemidef _).smul (ofReal_nonneg_complex (by linarith))).add
        (hP8_psd.smul (ofReal_nonneg_complex (by linarith)))
    have htr : (((1 - lam : ℝ) : ℂ) • rankOne (ghzVec K hK) + ((lam / 8 : ℝ) : ℂ) • ghzP8 K hK).trace = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, rankOne_trace, hψ_norm, hP8_tr,
          smul_eq_mul, smul_eq_mul, mul_one]
      push_cast; ring
    exact ⟨hpsd, htr⟩
  exact ⟨hP8_diag, hS8_card, hdm⟩

/-- **Appendix D (Eqs. D1–D3, p. 19): Validity & Exact Rank 8 of the Noisy Distributed GHZ State**:
For any `K = 2^(n - 2) ≥ 2` (i.e. `n ≥ 3` qubits) and depolarizing noise `0 < λ < 1`, the noisy
distributed GHZ state `noisyGHZ K hK lam` is a valid density matrix (`PosSemidef`, `trace = 1`)
whose exact rank is `8`. (At `n = 2`, `K = 1`, the two states `|0^{⊗0}⟩ = |1^{⊗0}⟩` coincide and
the noisy 2-qubit Bell state has rank `4`.) -/
public theorem noisyGHZ_density_and_rank8_appD {K : ℕ} (hK : 2 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsDensityMatrix (noisyGHZ K hK lam) ∧
    Module.finrank ℂ (LinearMap.range (noisyGHZ K hK lam).mulVecLin) = 8 := by
  rcases ghzP8_diag_and_dm hK hlam0 hlam1 with ⟨hP8_diag, hS8_card, hdm⟩
  refine ⟨hdm, ?_⟩
  set S8 : Finset (Fin 4 × Fin K) :=
    Finset.univ.filter fun p => p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK
  let basis8 : {p : Fin 4 × Fin K // p ∈ S8} → (Fin 4 × Fin K → ℂ) :=
    (Pi.basisFun ℂ (Fin 4 × Fin K)) ∘ Subtype.val
  have hb8_li : LinearIndependent ℂ basis8 :=
    (Pi.basisFun ℂ (Fin 4 × Fin K)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hb8_single : ∀ p : {p : Fin 4 × Fin K // p ∈ S8}, basis8 p = Pi.single p.1 (1 : ℂ) := fun p => by
    simp [basis8, Pi.basisFun_apply]
  set W8 : Submodule ℂ (Fin 4 × Fin K → ℂ) := Submodule.span ℂ (Set.range basis8)
  have hW8_dim : Module.finrank ℂ W8 = 8 := by
    rw [finrank_span_eq_card hb8_li, Fintype.card_coe, hS8_card]
  have hmem_W8 : ∀ v : Fin 4 × Fin K → ℂ, (∀ p ∉ S8, v p = 0) → v ∈ W8 := by
    intro v hv
    have hv_eq : v = ∑ p : {p : Fin 4 × Fin K // p ∈ S8}, v p.1 • basis8 p := by
      ext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb8_single, Pi.single_apply]
      by_cases hq : q ∈ S8
      · have hterm : ∀ p : {p : Fin 4 × Fin K // p ∈ S8},
            v p.1 * (if q = p.1 then (1 : ℂ) else 0) = if p = ⟨q, hq⟩ then v q else 0 := fun p => by
          by_cases hp : p = ⟨q, hq⟩
          · subst hp; simp
          · have hne : q ≠ p.1 := fun h => hp (Subtype.ext h.symm)
            simp [hp, hne]
        simp_rw [hterm]; simp
      · rw [hv q hq]
        refine (Finset.sum_eq_zero fun p _ => ?_).symm
        have hne : q ≠ p.1 := fun h => hq (h ▸ p.2)
        simp [hne]
    rw [hv_eq]
    exact Submodule.sum_mem W8 fun p _ => Submodule.smul_mem W8 _ (Submodule.subset_span ⟨p, rfl⟩)
  have hrange_le : LinearMap.range (noisyGHZ K hK lam).mulVecLin ≤ W8 := by
    rintro _ ⟨v, rfl⟩
    refine hmem_W8 _ fun p hp => ?_
    have hp_not : ¬(p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK) :=
      fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    have hψp : ghzVec K hK p = 0 := by
      unfold ghzVec
      have hnot : ¬(p = (0, ghzZeroK K hK) ∨ p = (3, ghzLastK K hK)) := fun h => by
        rcases h with rfl | rfl
        · exact hp_not (Or.inl rfl)
        · exact hp_not (Or.inr rfl)
      simp [hnot]
    change (noisyGHZ K hK lam).mulVec v p = 0
    rw [noisyGHZ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP8_diag]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
      hp_not, ↓reduceIte, zero_mul, mul_zero, add_zero]
    simp only [Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, hψp, zero_mul,
      Finset.sum_const_zero, mul_zero]
  have hinj_W8 : ∀ v : Fin 4 × Fin K → ℂ, v ∈ W8 → (noisyGHZ K hK lam).mulVec v = 0 → v = 0 := by
    intro v hvW hv0
    by_contra hvne
    have hv_supp : ∀ p ∉ S8, v p = 0 := by
      intro p hp
      have hvW' : v ∈ Submodule.span ℂ (Set.range basis8) := hvW
      rw [Submodule.mem_span_range_iff_exists_fun] at hvW'
      rcases hvW' with ⟨c, rfl⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb8_single, Pi.single_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : p ≠ q.1 := fun h => hp (h ▸ q.2)
      simp [hne]
    have hquad0 : (star v ⬝ᵥ (noisyGHZ K hK lam).mulVec v).re = 0 := by
      rw [hv0, dotProduct_zero, Complex.zero_re]
    have hquad_pos : 0 < (star v ⬝ᵥ (noisyGHZ K hK lam).mulVec v).re := by
      rw [noisyGHZ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_smul, Complex.add_re]
      have h1_nn : 0 ≤ ((((1 - lam : ℝ) : ℂ) • (star v ⬝ᵥ (rankOne (ghzVec K hK)).mulVec v))).re := by
        have hpsd1 := (rankOne_posSemidef (ghzVec K hK)).smul (ofReal_nonneg_complex (by linarith : 0 ≤ 1 - lam))
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd1).2 v
        rw [Matrix.smul_mulVec, dotProduct_smul] at hq
        exact (Complex.nonneg_iff.mp hq).1
      have h2_eq : ((((lam / 8 : ℝ) : ℂ) • (star v ⬝ᵥ (ghzP8 K hK).mulVec v))).re =
          (lam / 8) * ∑ p : Fin 4 × Fin K, Complex.normSq (v p) := by
        rw [hP8_diag]
        have hdot : star v ⬝ᵥ (Matrix.diagonal fun p : Fin 4 × Fin K =>
            if p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK then (1 : ℂ) else 0).mulVec v =
            ((∑ p : Fin 4 × Fin K, Complex.normSq (v p) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          push_cast
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ∈ S8
          · have hcond : p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK := (Finset.mem_filter.mp hp).2
            simp only [hcond, ↓reduceIte, one_mul, Complex.star_def]
            rw [mul_comm, Complex.mul_conj]
          · have hcond : ¬(p.2 = ghzZeroK K hK ∨ p.2 = ghzLastK K hK) :=
              fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
            simp [hcond, hv_supp p hp]
        rw [hdot, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsum_pos : 0 < ∑ p : Fin 4 × Fin K, Complex.normSq (v p) := by
        have hex : ∃ p : Fin 4 × Fin K, v p ≠ 0 := by
          by_contra hall; push Not at hall; exact hvne (funext hall)
        rcases hex with ⟨p₀, hp₀⟩
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hp₀)
          (Finset.single_le_sum (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ p₀))
      rw [h2_eq]
      have h2_pos : 0 < (lam / 8) * ∑ p : Fin 4 × Fin K, Complex.normSq (v p) :=
        mul_pos (by linarith) hsum_pos
      linarith
    linarith
  have hle_fin : Module.finrank ℂ (LinearMap.range (noisyGHZ K hK lam).mulVecLin) ≤ 8 := by
    calc Module.finrank ℂ (LinearMap.range (noisyGHZ K hK lam).mulVecLin)
        ≤ Module.finrank ℂ W8 := Submodule.finrank_mono hrange_le
      _ = 8 := hW8_dim
  have hge_fin : 8 ≤ Module.finrank ℂ (LinearMap.range (noisyGHZ K hK lam).mulVecLin) := by
    have hmap_le : Submodule.map (noisyGHZ K hK lam).mulVecLin W8 ≤
        LinearMap.range (noisyGHZ K hK lam).mulVecLin := by
      rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    have hinj_ker : LinearMap.ker ((noisyGHZ K hK lam).mulVecLin.domRestrict W8) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro ⟨v, hvW⟩ hv0
      exact Subtype.ext (hinj_W8 v hvW hv0)
    have hdim_map : Module.finrank ℂ (Submodule.map (noisyGHZ K hK lam).mulVecLin W8) = 8 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ((noisyGHZ K hK lam).mulVecLin.domRestrict W8)
      rw [hinj_ker, finrank_bot, add_zero, hW8_dim] at h1
      have hr : LinearMap.range ((noisyGHZ K hK lam).mulVecLin.domRestrict W8) =
          Submodule.map (noisyGHZ K hK lam).mulVecLin W8 := by
        ext y; simp [Submodule.mem_map]
      rw [← hr]; exact h1
    rw [← hdim_map]
    exact Submodule.finrank_mono hmap_le
  omega

end QatlibQuantumMeasurement.Papers.DistPLS26
