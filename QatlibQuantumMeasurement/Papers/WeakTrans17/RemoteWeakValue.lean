module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Remote Quantum Information Transfer via Weak Measurements and Non-Product Resources

Formalization of Varad R. Pande and Som Kanjilal, *Quantum Information Transfer using Weak
Measurements and Any Non-product Resource State*, fixed edition `1710.05779v1` (pp. 1–4 and
Supplemental Material pp. 6–8).
-/

namespace QatlibQuantumMeasurement.Papers.WeakTrans17

open scoped BigOperators Matrix Kronecker

/-! ### Part 1: Pure-state weak-value encoding (p. 1, Eq. (1)) -/

/-- Complex weak value of projector `|a_k⟩⟨a_k|` for pure state `ψ` and reference vector `b₀`
(p. 1, Eq. (1)): `⟨Π_k⟩_w = ⟨b₀|a_k⟩ ⟨a_k|ψ⟩ / ⟨b₀|ψ⟩`. -/
public noncomputable def pureProjWeakValue {d : ℕ} (b₀ ψ : Fin d → ℂ) (k : Fin d) : ℂ :=
  star (b₀ k) * ψ k / (∑ j : Fin d, star (b₀ j) * ψ j)

/-- **Eq. (1) of `1710.05779v1` (p. 1)**: if `⟨b₀|a_k⟩ = 1/√d` for all `k`
and `⟨b₀|ψ⟩ ≠ 0`, then `ψ k = √d ⟨b₀|ψ⟩ ⟨Π_k⟩_w`. -/
public theorem pureAmp_eq_sqrt_mul_weakValue {d : ℕ} (hd : 0 < d) (ψ : Fin d → ℂ)
    (b₀ : Fin d → ℂ) (hb₀ : ∀ k, b₀ k = ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹)
    (hov : ∑ j : Fin d, star (b₀ j) * ψ j ≠ 0) (k : Fin d) :
    ψ k = ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * (∑ j : Fin d, star (b₀ j) * ψ j) *
      pureProjWeakValue b₀ ψ k := by
  have hsq : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    exact_mod_cast this.ne'
  unfold pureProjWeakValue
  rw [hb₀ k]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hov' : ∑ j : Fin d, (starRingEnd ℂ) (b₀ j) * ψ j ≠ 0 := by simpa [Complex.star_def] using hov
  field_simp [hsq, hov']

/-- **Confirmed erratum `e001` witness (p. 1, below Eq. (1))**: for `|ψ⟩ = |b₀⟩` in `d = 2`,
`‖ψ‖² = 1` yet `∑_k ‖⟨Π_k⟩_w‖² = 1/2 ≠ 1`, refuting the text's claim that `√d ⟨b₀|ψ⟩` can be
dropped to write normalized `|ψ⟩ = ∑_k ⟨Π_k⟩_w |a_k⟩`. -/
public theorem weakValue_sum_not_normalized_in_general :
    ∃ (b₀ ψ : Fin 2 → ℂ),
      (∀ k, b₀ k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ∧
      (∑ k : Fin 2, ‖ψ k‖ ^ 2 = 1) ∧
      (∑ j : Fin 2, star (b₀ j) * ψ j ≠ 0) ∧
      (∑ k : Fin 2, ‖pureProjWeakValue b₀ ψ k‖ ^ 2) ≠ 1 := by
  let b₀ : Fin 2 → ℂ := fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have h2R : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2C : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by exact_mod_cast h2R
  have hneR : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hneC : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hneR
  have hsum : (∑ j : Fin 2, star (b₀ j) * b₀ j) = 1 := by
    simp only [b₀, Fin.sum_univ_two, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hneC]
    linear_combination -h2C
  refine ⟨b₀, b₀, fun _ => rfl, ?_, by rw [hsum]; norm_num, ?_⟩
  · simp only [b₀, Fin.sum_univ_two, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [hneR]
    linarith
  · have hval : ∀ k : Fin 2, pureProjWeakValue b₀ b₀ k = (1 / 2 : ℂ) := by
      intro k
      unfold pureProjWeakValue
      rw [hsum, div_one]
      simp only [b₀, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [hneC]
      linear_combination -h2C
    simp only [hval, Fin.sum_univ_two]
    norm_num

/-! ### Part 2: Partial traces, weak values, and first-order weak interaction -/

section MultipartiteProtocol

variable {ιI ιA ιB : Type*} [Fintype ιI] [Fintype ιA] [Fintype ιB]
  [DecidableEq ιI] [DecidableEq ιA] [DecidableEq ιB]

/-- Partial trace over system `A` of a bipartite matrix on `A × B`. -/
public def ptraceA (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιB ιB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : ιA, M (a, b₁) (a, b₂)

/-- Partial trace over systems `I` and `A` of a tripartite matrix on `I × (A × B)`. -/
public def ptraceIA (M : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ) : Matrix ιB ιB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ i : ιI, ∑ a : ιA, M (i, (a, b₁)) (i, (a, b₂))

/-- General weak value (p. 2, Eq. (2)): `⟨Π_I⟩_w = Tr(π_I Π_I ρ_I) / Tr(π_I ρ_I)`. -/
public noncomputable def weakValue (πI PI ρI : Matrix ιI ιI ℂ) : ℂ :=
  (πI * PI * ρI).trace / (πI * ρI).trace

/-- Weak-partial-value (p. 2, Eq. (4)): `⟨A⟩_{w0} = Tr((π_A A ⊗ I) ρ_AB) / Tr((π_A ⊗ I) ρ_AB)`. -/
public noncomputable def weakPartialValue (πA A : Matrix ιA ιA ℂ)
    (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) : ℂ :=
  (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace /
    ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace

/-- First-order weak-interaction state (p. 2):
`ρ_tw(g) = ρ_I ⊗ ρ_AB + i g [(Π_I ⊗ A ⊗ I), (ρ_I ⊗ ρ_AB)]`. -/
public def weakInteractFirstOrder (g : ℝ) (PI ρI : Matrix ιI ιI ℂ)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ :=
  (ρI ⊗ₖ ρAB) +
    ((Complex.I * (g : ℂ)) •
      ((PI * ρI) ⊗ₖ ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) -
       (ρI * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))))

omit [DecidableEq ιI] [DecidableEq ιA] in
/-- Exact commutator identity for the first-order weak-interaction state. -/
public theorem weakInteractFirstOrder_eq_commutator (g : ℝ) (PI ρI : Matrix ιI ιI ℂ)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    weakInteractFirstOrder g PI ρI A ρAB =
      (ρI ⊗ₖ ρAB) +
        (Complex.I * (g : ℂ)) •
          ((PI ⊗ₖ (A ⊗ₖ (1 : Matrix ιB ιB ℂ))) * (ρI ⊗ₖ ρAB) -
           (ρI ⊗ₖ ρAB) * (PI ⊗ₖ (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))) := by
  unfold weakInteractFirstOrder
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

omit [Fintype ιB] [DecidableEq ιI] [DecidableEq ιA] [DecidableEq ιB] in
/-- Partial trace over `(I, A)` of a Kronecker product `X ⊗ Y` equals `Tr(X) • ptraceA Y`. -/
public theorem ptraceIA_kronecker (X : Matrix ιI ιI ℂ) (Y : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ptraceIA (X ⊗ₖ Y) = X.trace • ptraceA Y := by
  ext b₁ b₂
  simp only [ptraceIA, ptraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

omit [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
/-- Partial trace over `A` of a product `(ρ_A ⊗ ρ_B)` equals `Tr(ρ_A) • ρ_B`. -/
public theorem ptraceA_kronecker (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    ptraceA (X ⊗ₖ Y) = X.trace • Y := by
  ext b₁ b₂
  simp only [ptraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag, Finset.sum_mul]

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- Trace of `ptraceA M` equals `Tr(M)`. -/
public theorem trace_ptraceA (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (ptraceA M).trace = M.trace := by
  simp only [ptraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun x : ιA × ιB => M x x)).symm

omit [DecidableEq ιB] in
/-- `Tr(B * ptraceA M) = Tr((I ⊗ B) * M)`. -/
public theorem trace_mul_ptraceA (B : Matrix ιB ιB ℂ) (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (B * ptraceA M).trace = (((1 : Matrix ιA ιA ℂ) ⊗ₖ B) * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceA, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  calc ∑ b : ιB, ∑ b' : ιB, B b b' * ∑ a : ιA, M (a, b') (a, b)
      = ∑ a : ιA, ∑ b : ιB, ∑ b' : ιB, B b b' * M (a, b') (a, b) := by
          simp_rw [Finset.mul_sum]
          calc ∑ b : ιB, ∑ b' : ιB, ∑ a : ιA, B b b' * M (a, b') (a, b)
              = ∑ b : ιB, ∑ a : ιA, ∑ b' : ιB, B b b' * M (a, b') (a, b) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  exact Finset.sum_comm
            _ = ∑ a : ιA, ∑ b : ιB, ∑ b' : ιB, B b b' * M (a, b') (a, b) := Finset.sum_comm
    _ = ∑ a : ιA, ∑ b : ιB, ∑ a' : ιA, ∑ b' : ιB,
          (if a = a' then (1 : ℂ) else 0) * B b b' * M (a', b') (a, b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          simp

omit [DecidableEq ιA] in
/-- **Cyclic property of partial trace (SM p. 6)**:
`ptraceA (ρ_AB * (A ⊗ I)) = ptraceA ((A ⊗ I) * ρ_AB)`. -/
public theorem ptraceA_mul_kron_one (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ptraceA (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ))) =
      ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) := by
  ext b₁ b₂
  simp only [ptraceA, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL : ∀ a : ιA,
      (∑ a' : ιA, ∑ b' : ιB, ρAB (a, b₁) (a', b') * (A a' a * if b' = b₂ then 1 else 0)) =
      ∑ a' : ιA, ρAB (a, b₁) (a', b₂) * A a' a := by
    intro a; refine Finset.sum_congr rfl fun a' _ => ?_; simp
  have hR : ∀ a : ιA,
      (∑ a' : ιA, ∑ b' : ιB, (A a a' * if b₁ = b' then 1 else 0) * ρAB (a', b') (a, b₂)) =
      ∑ a' : ιA, A a a' * ρAB (a', b₁) (a, b₂) := by
    intro a; refine Finset.sum_congr rfl fun a' _ => ?_; simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

omit [DecidableEq ιI] in
/-- Conjugate trace identity for three Hermitian matrices: `star Tr(X Y Z) = Tr(X Z Y)`. -/
public theorem star_trace_three_hermitian {X Y Z : Matrix ιI ιI ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    star (X * Y * Z).trace = (X * Z * Y).trace := by
  have h1 : (X * Y * Z)ᴴ = Z * Y * X := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hX.eq, hY.eq, hZ.eq]
  calc star (X * Y * Z).trace = ((X * Y * Z)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
    _ = (Z * Y * X).trace := by rw [h1]
    _ = (X * (Z * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (X * Z * Y).trace := by rw [Matrix.mul_assoc]

omit [DecidableEq ιI] in
/-- Realness of `Tr(X Y)` for Hermitian `X, Y`. -/
public theorem star_trace_two_hermitian {X Y : Matrix ιI ιI ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    star (X * Y).trace = (X * Y).trace := by
  have h1 : (X * Y)ᴴ = Y * X := by simp [Matrix.conjTranspose_mul, hX.eq, hY.eq]
  calc star (X * Y).trace = ((X * Y)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
    _ = (Y * X).trace := by rw [h1]
    _ = (X * Y).trace := Matrix.trace_mul_comm _ _

omit [DecidableEq ιI] in
/-- **SM Eq. (1) of `1710.05779v1` (p. 6)**: exact unnormalized Set 1 Bob state
`ρ_B^{un,1} = Tr(π_I ρ_I) (ρ_B^{in} - 2 g Im⟨Π_I⟩_w Tr_A((A ⊗ I) ρ_AB))`. -/
public theorem set1_unnormalized_bob_state (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ptraceIA ((πI ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *
        weakInteractFirstOrder g PI ρI A ρAB) =
      (πI * ρI).trace •
        (ptraceA ρAB -
          ((2 * g * (weakValue πI PI ρI).im : ℝ) : ℂ) •
            ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)) := by
  unfold weakInteractFirstOrder
  have hmul : (πI ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *
      ((ρI ⊗ₖ ρAB) +
        (Complex.I * (g : ℂ)) •
          ((PI * ρI) ⊗ₖ ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) -
           (ρI * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ))))) =
      (πI * ρI) ⊗ₖ ρAB +
      (Complex.I * (g : ℂ)) •
        ((πI * PI * ρI) ⊗ₖ ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) -
         (πI * ρI * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_assoc]
  rw [hmul]
  have hptr_add : ∀ X Y : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ,
      ptraceIA (X + Y) = ptraceIA X + ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_add_distrib]
  have hptr_sub : ∀ X Y : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ,
      ptraceIA (X - Y) = ptraceIA X - ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_sub_distrib]
  have hptr_smul : ∀ (c : ℂ) (X : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ),
      ptraceIA (c • X) = c • ptraceIA X := fun c X => by
    ext b₁ b₂; simp [ptraceIA, Finset.mul_sum]
  rw [hptr_add, hptr_smul, hptr_sub, ptraceIA_kronecker, ptraceIA_kronecker, ptraceIA_kronecker,
    ptraceA_mul_kron_one]
  have h1 : (πI * PI * ρI).trace = (πI * ρI).trace * weakValue πI PI ρI := by
    unfold weakValue; field_simp [hpI]
  have h2 : (πI * ρI * PI).trace = (πI * ρI).trace * star (weakValue πI PI ρI) := by
    rw [← star_trace_three_hermitian hπI hPI hρI, h1, star_mul',
      star_trace_two_hermitian hπI hρI]
  have him : Complex.I * (g : ℂ) * (weakValue πI PI ρI - star (weakValue πI PI ρI)) =
      -(((2 * g * (weakValue πI PI ρI).im : ℝ) : ℂ)) := by
    have hsub : weakValue πI PI ρI - star (weakValue πI PI ρI) =
        2 * ((weakValue πI PI ρI).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hsub]; push_cast; ring_nf; simp [Complex.I_sq]
  ext b₁ b₂
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2]
  linear_combination (πI * ρI).trace * ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) b₁ b₂ * him

/-- **First-order normalized Set 1 Bob state (p. 2 & SM Eq. (3))**. -/
public noncomputable def set1BobStateFirstOrder (g : ℝ) (wIm : ℝ)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιB ιB ℂ :=
  ptraceA ρAB +
    ((2 * g * wIm : ℝ) : ℂ) •
      (((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace • ptraceA ρAB -
        ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB))

omit [DecidableEq ιA] in
/-- Exact `O(g²)` normalization identity for SM Eq. (3). -/
public theorem set1BobStateFirstOrder_norm_remainder (g wIm : ℝ)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (1 - ((2 * g * wIm : ℝ) : ℂ) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace) •
        set1BobStateFirstOrder g wIm A ρAB =
      (ptraceA ρAB - ((2 * g * wIm : ℝ) : ℂ) • ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)) -
      (((2 * g * wIm : ℝ) : ℂ) ^ 2 * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace) •
        (((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace • ptraceA ρAB -
          ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)) := by
  ext b₁ b₂
  simp only [set1BobStateFirstOrder, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- **Main Eq. (3) and SM Eq. (4) of `1710.05779v1` (pp. 2 & 6)**: Bob's Set 1 expectation value. -/
public theorem set1_bob_expectation_and_eq3 (g wIm : ℝ)
    (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (B * set1BobStateFirstOrder g wIm A ρAB).trace =
      (B * ptraceA ρAB).trace +
        ((2 * g * wIm : ℝ) : ℂ) *
          (((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * (B * ptraceA ρAB).trace -
            ((A ⊗ₖ B) * ρAB).trace) := by
  have hAB : (B * ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace = ((A ⊗ₖ B) * ρAB).trace := by
    rw [trace_mul_ptraceA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  unfold set1BobStateFirstOrder
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hAB]
  simp only [smul_eq_mul]

/-- Explicit Eq. (3) inversion formula for `Im⟨Π_I⟩_w` whenever the denominator is nonzero. -/
public theorem eq3_im_weakValue_recovery {g wIm : ℝ}
    (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hden : (2 : ℂ) * (g : ℂ) *
      (((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * (B * ptraceA ρAB).trace -
        ((A ⊗ₖ B) * ρAB).trace) ≠ 0) :
    (wIm : ℂ) =
      ((B * set1BobStateFirstOrder g wIm A ρAB).trace - (B * ptraceA ρAB).trace) /
        ((2 : ℂ) * (g : ℂ) *
          (((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * (B * ptraceA ρAB).trace -
            ((A ⊗ₖ B) * ρAB).trace)) := by
  rw [eq_div_iff hden, set1_bob_expectation_and_eq3]
  push_cast
  ring

/-! ### Part 3: Set 2 extraction of `Re ⟨Π_I⟩_w` (Eqs. (4)–(5), SM Eqs. (5)–(9)) -/

omit [DecidableEq ιI] [DecidableEq ιA] in
/-- **SM Eq. (5) of `1710.05779v1` (p. 7)**: exact unnormalized Set 2 Bob state. -/
public theorem set2_unnormalized_bob_state (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    (πA A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ptraceIA ((πI ⊗ₖ (πA ⊗ₖ (1 : Matrix ιB ιB ℂ))) *
        weakInteractFirstOrder g PI ρI A ρAB) =
      (πI * ρI).trace •
        (ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)
          - (Complex.I * (g : ℂ) * star (weakValue πI PI ρI)) •
              ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))
          + (Complex.I * (g : ℂ) * weakValue πI PI ρI) •
              ptraceA (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)) := by
  unfold weakInteractFirstOrder
  have hmul : (πI ⊗ₖ (πA ⊗ₖ (1 : Matrix ιB ιB ℂ))) *
      ((ρI ⊗ₖ ρAB) +
        (Complex.I * (g : ℂ)) •
          ((PI * ρI) ⊗ₖ ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) -
           (ρI * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ))))) =
      (πI * ρI) ⊗ₖ ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) +
      (Complex.I * (g : ℂ)) •
        ((πI * PI * ρI) ⊗ₖ (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) -
         (πI * ρI * PI) ⊗ₖ ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
    congr 2; congr 1; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hmul]
  have hptr_add : ∀ X Y : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ,
      ptraceIA (X + Y) = ptraceIA X + ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_add_distrib]
  have hptr_sub : ∀ X Y : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ,
      ptraceIA (X - Y) = ptraceIA X - ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_sub_distrib]
  have hptr_smul : ∀ (c : ℂ) (X : Matrix (ιI × (ιA × ιB)) (ιI × (ιA × ιB)) ℂ),
      ptraceIA (c • X) = c • ptraceIA X := fun c X => by
    ext b₁ b₂; simp [ptraceIA, Finset.mul_sum]
  rw [hptr_add, hptr_smul, hptr_sub, ptraceIA_kronecker, ptraceIA_kronecker, ptraceIA_kronecker]
  have h1 : (πI * PI * ρI).trace = (πI * ρI).trace * weakValue πI PI ρI := by
    unfold weakValue; field_simp [hpI]
  have h2 : (πI * ρI * PI).trace = (πI * ρI).trace * star (weakValue πI PI ρI) := by
    rw [← star_trace_three_hermitian hπI hPI hρI, h1, star_mul',
      star_trace_two_hermitian hπI hρI]
  ext b₁ b₂
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2]
  ring

omit [DecidableEq ιI] [DecidableEq ιA] in
/-- **SM Eq. (6) of `1710.05779v1` (p. 7)**: exact trace of Set 2 unnormalized Bob state. -/
public theorem set2_unnormalized_trace (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    {πA A : Matrix ιA ιA ℂ} (hπA : πA.IsHermitian) (hA : A.IsHermitian)
    {ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρAB : ρAB.IsHermitian)
    (hpA : ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace ≠ 0) :
    (ptraceIA ((πI ⊗ₖ (πA ⊗ₖ (1 : Matrix ιB ιB ℂ))) *
        weakInteractFirstOrder g PI ρI A ρAB)).trace =
      (πI * ρI).trace * ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace *
        (1 - Complex.I * (g : ℂ) * star (weakValue πI PI ρI) * star (weakPartialValue πA A ρAB)
           + Complex.I * (g : ℂ) * weakValue πI PI ρI * weakPartialValue πA A ρAB) := by
  rw [set2_unnormalized_bob_state g hπI hPI hρI hpI πA A ρAB,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_ptraceA, trace_ptraceA, trace_ptraceA]
  have h1 : (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace =
      ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * weakPartialValue πA A ρAB := by
    unfold weakPartialValue; field_simp [hpA]
  have hπA1 : (πA ⊗ₖ (1 : Matrix ιB ιB ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hπA.eq, Matrix.conjTranspose_one]
  have hA1 : (A ⊗ₖ (1 : Matrix ιB ιB ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]
  have h2 : ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace =
      ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * star (weakPartialValue πA A ρAB) := by
    have hprod : (πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)) =
        (πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← star_trace_three_hermitian hπA1 hA1 hρAB, hprod, h1, star_mul',
      star_trace_two_hermitian hπA1 hρAB]
  simp only [smul_eq_mul, h1, h2]
  ring

/-- First-order normalized Set 2 Bob state (SM Eq. (8), p. 7). -/
public noncomputable def set2BobStateFirstOrder (g : ℝ) (wI wA : ℂ)
    (πA A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιB ιB ℂ :=
  (((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace)⁻¹ •
    ((1 + Complex.I * (g : ℂ) * star wI * star wA - Complex.I * (g : ℂ) * wI * wA) •
        ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)
      - (Complex.I * (g : ℂ) * star wI) •
          ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))
      + (Complex.I * (g : ℂ) * wI) •
          ptraceA (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB))

/-- **Corrected SM Eq. (9) of `1710.05779v1` (p. 7)** (correcting the printed sign on the
anticommutator term from `+ {(A ⊗ I), ρ_AB}` to `- {(A ⊗ I), ρ_AB}`):
exact identity for `⟨B⟩_f^{Re} = Tr(B ρ_B^{N,2})`. -/
public theorem set2_bob_expectation_corrected (g : ℝ) (wI wA : ℂ)
    (πA A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (B * set2BobStateFirstOrder g wI wA πA A ρAB).trace =
      (((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace)⁻¹ *
        (((πA ⊗ₖ B) * ρAB).trace
          + (wI.re : ℂ) *
              (((2 * g * wA.im : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
                + Complex.I * (g : ℂ) *
                    ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
                                  ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)
          + (wI.im : ℂ) *
              (((2 * g * wA.re : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
                - (g : ℂ) *
                    ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB +
                                  ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)) := by
  have h1 : (B * ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace = ((πA ⊗ₖ B) * ρAB).trace := by
    rw [trace_mul_ptraceA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have h2 : (B * ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace =
      ((πA ⊗ₖ B) * (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace := by
    rw [trace_mul_ptraceA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h3 : (B * ptraceA (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace =
      ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace := by
    rw [trace_mul_ptraceA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, ← Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hcomm : ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
        ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace =
      ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace -
        ((πA ⊗ₖ B) * (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have hacomm : ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB +
        ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace =
      ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB)).trace +
        ((πA ⊗ₖ B) * (ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]
  unfold set2BobStateFirstOrder
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_smul, Matrix.trace_smul, h1, h2, h3, hcomm, hacomm]
  simp only [smul_eq_mul]
  congr 1
  rcases wI with ⟨xr, xi⟩
  rcases wA with ⟨yr, yi⟩
  have hst : ∀ a b : ℝ, star (Complex.mk a b) = (a : ℂ) - (b : ℂ) * Complex.I := fun a b => by
    apply Complex.ext <;> simp
  have hmk : ∀ a b : ℝ, Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := fun a b => by
    apply Complex.ext <;> simp
  simp only [hst, hmk]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- **Corrected Main Eq. (5) of `1710.05779v1` (p. 2)**: exact recovery of `Re⟨Π_I⟩_w`
whenever `p_A ≠ 0` and the Set 2 denominator is nonzero. -/
public theorem eq5_re_weakValue_recovery_corrected {g : ℝ} {wI wA : ℂ}
    (πA A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hpA : ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace ≠ 0)
    (hden : ((2 * g * wA.im : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace +
      Complex.I * (g : ℂ) *
        ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
                      ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace ≠ 0) :
    (wI.re : ℂ) =
      ((B * set2BobStateFirstOrder g wI wA πA A ρAB).trace *
          ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace
        - ((πA ⊗ₖ B) * ρAB).trace
        - (g : ℂ) * (wI.im : ℂ) *
            (2 * (wA.re : ℂ) * ((πA ⊗ₖ B) * ρAB).trace -
              ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB +
                            ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)) /
        (((2 * g * wA.im : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace +
          Complex.I * (g : ℂ) *
            ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
                          ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace) := by
  rw [eq_div_iff hden, set2_bob_expectation_corrected]
  have hcancel : (((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace)⁻¹ *
      ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace = 1 := inv_mul_cancel₀ hpA
  set T := ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace
  have hmul : T⁻¹ *
      (((πA ⊗ₖ B) * ρAB).trace
        + (wI.re : ℂ) *
            (((2 * g * wA.im : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
              + Complex.I * (g : ℂ) *
                  ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
                                ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)
        + (wI.im : ℂ) *
            (((2 * g * wA.re : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
              - (g : ℂ) *
                  ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB +
                                ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)) * T =
      (((πA ⊗ₖ B) * ρAB).trace
        + (wI.re : ℂ) *
            (((2 * g * wA.im : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
              + Complex.I * (g : ℂ) *
                  ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB -
                                ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)
        + (wI.im : ℂ) *
            (((2 * g * wA.re : ℝ) : ℂ) * ((πA ⊗ₖ B) * ρAB).trace
              - (g : ℂ) *
                  ((πA ⊗ₖ B) * ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB +
                                ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace)) := by
    rw [mul_right_comm, inv_mul_cancel₀ hpA, one_mul]
  rw [hmul]
  push_cast
  ring

/-! ### Part 4: Necessity of a non-product resource state (SM Eqs. (12)–(13), p. 8) -/

omit [DecidableEq ιI] in
/-- **SM Eq. (12) of `1710.05779v1` (p. 8)**: if `ρ_AB = ρ_A ⊗ ρ_B` is a product state with
`Tr(ρ_B) = 1`, then in Set 1 the unnormalized Bob state is an exact scalar multiple of `ρ_B`,
the normalized state equals `ρ_B` identically, and the Eq. (3) denominator vanishes identically. -/
public theorem product_resource_set1_useless (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    (A ρA : Matrix ιA ιA ℂ) (B ρB : Matrix ιB ιB ℂ) (hρA : ρA.trace = 1) (hρB : ρB.trace = 1) :
    (let ρAB := ρA ⊗ₖ ρB
     let ρun := ptraceIA ((πI ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *
        weakInteractFirstOrder g PI ρI A ρAB)
     ρun = ((πI * ρI).trace * (1 - ((2 * g * (weakValue πI PI ρI).im : ℝ) : ℂ) * (A * ρA).trace)) • ρB ∧
     (ρun.trace ≠ 0 → (ρun.trace)⁻¹ • ρun = ρB) ∧
     ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace * (B * ptraceA ρAB).trace -
       ((A ⊗ₖ B) * ρAB).trace = 0) := by
  intro ρAB ρun
  have hptr : ptraceA ρAB = ρB := by
    dsimp only [ρAB]; rw [ptraceA_kronecker, hρA, one_smul]
  have hptrA : ptraceA ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) = (A * ρA).trace • ρB := by
    dsimp only [ρAB]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ptraceA_kronecker]
  have hrun : ρun = ((πI * ρI).trace *
      (1 - ((2 * g * (weakValue πI PI ρI).im : ℝ) : ℂ) * (A * ρA).trace)) • ρB := by
    dsimp only [ρun]
    rw [set1_unnormalized_bob_state g hπI hPI hρI hpI A ρAB, hptr, hptrA]
    ext b₁ b₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hrun, ?_, ?_⟩
  · intro htr
    rw [hrun, Matrix.trace_smul, hρB, smul_eq_mul, mul_one] at htr ⊢
    rw [smul_smul, inv_mul_cancel₀ htr, one_smul]
  · dsimp only [ρAB]
    rw [hptr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, hρB, mul_one]
    ring

omit [DecidableEq ιI] [DecidableEq ιA] in
/-- **SM Eq. (13) of `1710.05779v1` (p. 8)**: if `ρ_AB = ρ_A ⊗ ρ_B` is a product state with
`Tr(ρ_B) = 1`, then in Set 2 as well, the unnormalized Bob state is an exact scalar multiple of
`ρ_B`, so normalization yields `ρ_B` identically with zero signature of Alice's weak measurement. -/
public theorem product_resource_set2_useless (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    (πA A ρA : Matrix ιA ιA ℂ) (ρB : Matrix ιB ιB ℂ) (hρB : ρB.trace = 1) :
    (let ρAB := ρA ⊗ₖ ρB
     let ρun := ptraceIA ((πI ⊗ₖ (πA ⊗ₖ (1 : Matrix ιB ιB ℂ))) *
        weakInteractFirstOrder g PI ρI A ρAB)
     ρun = ((πI * ρI).trace *
       ((πA * ρA).trace - Complex.I * (g : ℂ) * star (weakValue πI PI ρI) * (πA * ρA * A).trace +
         Complex.I * (g : ℂ) * weakValue πI PI ρI * (πA * A * ρA).trace)) • ρB ∧
     (ρun.trace ≠ 0 → (ρun.trace)⁻¹ • ρun = ρB)) := by
  intro ρAB ρun
  have h1 : ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) = (πA * ρA).trace • ρB := by
    dsimp only [ρAB]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ptraceA_kronecker]
  have h2 : ptraceA ((πA ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB * (A ⊗ₖ (1 : Matrix ιB ιB ℂ))) =
      (πA * ρA * A).trace • ρB := by
    dsimp only [ρAB]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ptraceA_kronecker]
  have h3 : ptraceA (((πA * A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB) = (πA * A * ρA).trace • ρB := by
    dsimp only [ρAB]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ptraceA_kronecker]
  have hrun : ρun = ((πI * ρI).trace *
      ((πA * ρA).trace - Complex.I * (g : ℂ) * star (weakValue πI PI ρI) * (πA * ρA * A).trace +
        Complex.I * (g : ℂ) * weakValue πI PI ρI * (πA * A * ρA).trace)) • ρB := by
    dsimp only [ρun]
    rw [set2_unnormalized_bob_state g hπI hPI hρI hpI πA A ρAB, h1, h2, h3]
    ext b₁ b₂
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hrun, ?_⟩
  intro htr
  rw [hrun, Matrix.trace_smul, hρB, smul_eq_mul, mul_one] at htr ⊢
  rw [smul_smul, inv_mul_cancel₀ htr, one_smul]

end MultipartiteProtocol

/-! ### Part 5: Bell-diagonal resource example (p. 4, SM Eqs. (14)–(15)) & Errata witnesses -/

/-- Qubit Pauli matrices `σ_x, σ_y, σ_z` for the Bell-diagonal example on p. 4. -/
public def σX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
public def σY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
public def σZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Bloch observable `v · σ = v₁ σ_x + v₂ σ_y + v₃ σ_z`. -/
public def blochObs (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • σX + (v 1 : ℂ) • σY + (v 2 : ℂ) • σZ

/-- Bell-diagonal two-qubit resource state (p. 4):
`ρ_AB(c) = (1/4) (I + c₁ σ_x ⊗ σ_x + c₂ σ_y ⊗ σ_y + c₃ σ_z ⊗ σ_z)`. -/
public noncomputable def bellDiagState (c : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) •
    ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (c 0 : ℂ) • (σX ⊗ₖ σX) + (c 1 : ℂ) • (σY ⊗ₖ σY) + (c 2 : ℂ) • (σZ ⊗ₖ σZ))

/-- Alice's post-selection projector `π_A^l = |σ_z = -1⟩⟨σ_z = -1|` (p. 4). -/
public def projZMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Exact purity of the Bell-diagonal state (p. 4, with corrected exponent `c₃²` instead of `c₃³`):
`Tr(ρ_AB²) = (1/4) (1 + c₁² + c₂² + c₃²)`. -/
public theorem bellDiagState_purity (c : Fin 3 → ℝ) :
    (bellDiagState c * bellDiagState c).trace =
      (1 / 4 : ℂ) * (1 + (c 0 : ℂ) ^ 2 + (c 1 : ℂ) ^ 2 + (c 2 : ℂ) ^ 2) := by
  simp only [bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

/-- **SM Eq. (14) of `1710.05779v1` (p. 8)**: for the Bell-diagonal resource `ρ_AB(c)` with
`A = n·σ` and `B = m·σ`, Bob's Set 1 expectation equals
`⟨B⟩_f^{Im} = -2 g Im⟨Π_I⟩_w (m₁ n₁ c₁ + m₂ n₂ c₂ + m₃ n₃ c₃)`. -/
public theorem bellDiag_set1_eq14 (g wIm : ℝ) (c n m : Fin 3 → ℝ) :
    (blochObs m * set1BobStateFirstOrder g wIm (blochObs n) (bellDiagState c)).trace =
      -(((2 * g * wIm : ℝ) : ℂ)) *
        ((m 0 : ℂ) * (n 0 : ℂ) * (c 0 : ℂ) +
         (m 1 : ℂ) * (n 1 : ℂ) * (c 1 : ℂ) +
         (m 2 : ℂ) * (n 2 : ℂ) * (c 2 : ℂ)) := by
  rw [set1_bob_expectation_and_eq3]
  have h1 : (blochObs m * ptraceA (bellDiagState c)).trace = 0 := by
    simp only [blochObs, ptraceA, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring_nf; simp
  have h2 : ((blochObs n ⊗ₖ blochObs m) * bellDiagState c).trace =
      (m 0 : ℂ) * (n 0 : ℂ) * (c 0 : ℂ) +
      (m 1 : ℂ) * (n 1 : ℂ) * (c 1 : ℂ) +
      (m 2 : ℂ) * (n 2 : ℂ) * (c 2 : ℂ) := by
    simp only [blochObs, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]
  rw [h1, h2]
  ring

/-- **Corrected SM Eq. (15) of `1710.05779v1` (p. 8)**: for the Bell-diagonal resource with
`π_A^l = |σ_z = -1⟩⟨σ_z = -1|`, `⟨A⟩_{w0} = -n₃`, and Bob's Set 2 expectation equals
`⟨B⟩_f^{Re} = -m₃ c₃ - 2 g Re(w_I) (m₁ n₂ c₁ - m₂ n₁ c₂) - 2 g Im(w_I) (m₁ n₁ c₁ + m₂ n₂ c₂)`. -/
public theorem bellDiag_set2_eq15_corrected (g : ℝ) (wI : ℂ) (c n m : Fin 3 → ℝ) :
    weakPartialValue projZMinus (blochObs n) (bellDiagState c) = -(n 2 : ℂ) ∧
    (blochObs m *
        set2BobStateFirstOrder g wI (weakPartialValue projZMinus (blochObs n) (bellDiagState c))
          projZMinus (blochObs n) (bellDiagState c)).trace =
      -((m 2 : ℂ) * (c 2 : ℂ))
        - (2 : ℂ) * (g : ℂ) * (wI.re : ℂ) *
            ((m 0 : ℂ) * (n 1 : ℂ) * (c 0 : ℂ) - (m 1 : ℂ) * (n 0 : ℂ) * (c 1 : ℂ))
        - (2 : ℂ) * (g : ℂ) * (wI.im : ℂ) *
            ((m 0 : ℂ) * (n 0 : ℂ) * (c 0 : ℂ) + (m 1 : ℂ) * (n 1 : ℂ) * (c 1 : ℂ)) := by
  have hpA : ((projZMinus ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDiagState c).trace = (1 / 2 : ℂ) := by
    simp only [projZMinus, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Prod.mk.injEq, Fin.zero_ne_one, Fin.zero_ne_one.symm, and_false, and_self, ite_true, ite_false]
    ring
  have hwA_num : (((projZMinus * blochObs n) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      bellDiagState c).trace = -(1 / 2 : ℂ) * (n 2 : ℂ) := by
    simp only [projZMinus, blochObs, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Prod.mk.injEq, Fin.zero_ne_one, Fin.zero_ne_one.symm, and_false, and_self, ite_true, ite_false]
    ring_nf; simp
  have hwA : weakPartialValue projZMinus (blochObs n) (bellDiagState c) = -(n 2 : ℂ) := by
    unfold weakPartialValue
    rw [hpA, hwA_num]
    ring
  refine ⟨hwA, ?_⟩
  rw [hwA, set2_bob_expectation_corrected, hpA]
  have hpAB : ((projZMinus ⊗ₖ blochObs m) * bellDiagState c).trace = -(1 / 2 : ℂ) * (m 2 : ℂ) * (c 2 : ℂ) := by
    simp only [projZMinus, blochObs, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Prod.mk.injEq, Fin.zero_ne_one, Fin.zero_ne_one.symm, and_false, and_self, ite_true, ite_false]
    ring_nf
  have hcomm : ((projZMinus ⊗ₖ blochObs m) *
      ((blochObs n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDiagState c -
       bellDiagState c * (blochObs n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))).trace =
      Complex.I * ((m 0 : ℂ) * (n 1 : ℂ) * (c 0 : ℂ) - (m 1 : ℂ) * (n 0 : ℂ) * (c 1 : ℂ)) := by
    simp only [projZMinus, blochObs, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.sub_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Prod.mk.injEq, Fin.zero_ne_one, Fin.zero_ne_one.symm, and_false, and_self, ite_true, ite_false]
    ring_nf; simp; ring
  have hacomm : ((projZMinus ⊗ₖ blochObs m) *
      ((blochObs n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDiagState c +
       bellDiagState c * (blochObs n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))).trace =
      (m 0 : ℂ) * (n 0 : ℂ) * (c 0 : ℂ) +
      (m 1 : ℂ) * (n 1 : ℂ) * (c 1 : ℂ) +
      (m 2 : ℂ) * (n 2 : ℂ) * (c 2 : ℂ) := by
    simp only [projZMinus, blochObs, bellDiagState, σX, σY, σZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Prod.mk.injEq, Fin.zero_ne_one, Fin.zero_ne_one.symm, and_false, and_self, ite_true, ite_false]
    ring_nf; simp
  rw [hpAB, hcomm, hacomm]
  have hre : (-(n 2 : ℂ)).re = -(n 2) := by simp
  have him : (-(n 2 : ℂ)).im = 0 := by simp
  rw [hre, him]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- **Confirmed erratum `e002`/`e003` counterexample**: for the Bell-diagonal state with
`c = (1, 1, 1)`, `n = (1, 0, 0)`, `m = (1, 0, 0)`, `g = 1`, `w_I = i`, the exact first-order Set 2
expectation is `⟨B⟩_f^{Re} = -2`, whereas the printed SM Eq. (9) / Main Eq. (5) `+ {(A ⊗ I), ρ_AB}`
sign formula yields `+2 ≠ -2`. -/
public theorem eq5_and_eq15_printed_sign_fails :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let m : Fin 3 → ℝ := ![1, 0, 0]
    let wI : ℂ := Complex.I
    let wA := weakPartialValue projZMinus (blochObs n) (bellDiagState c)
    (blochObs m * set2BobStateFirstOrder 1 wI wA projZMinus (blochObs n) (bellDiagState c)).trace =
      -2 := by
  intro c n m wI wA
  have h := (bellDiag_set2_eq15_corrected 1 wI c n m).2
  simpa [c, n, m, wI, wA] using h

/-- **Confirmed erratum `e004` counterexample (SM p. 7)**: the tensor commutator
`[(Π_I ⊗ A ⊗ I), (ρ_I ⊗ ρ_AB)]` does not equal `[Π_I, ρ_I] ⊗ [A ⊗ I, ρ_AB]`. -/
public theorem tensor_commutator_ne_commutator_tensor :
    (σZ ⊗ₖ (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (σZ ⊗ₖ (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) -
      (σZ ⊗ₖ (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (σZ ⊗ₖ (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠
    (σZ * σZ - σZ * σZ) ⊗ₖ
      ((σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
       (σZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (σX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro h
  have h01 := congrFun (congrFun h (0, (0, 0))) (0, (1, 0))
  simp [σX, σZ, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at h01
  norm_num at h01

/-- **Separable non-product resource sufficiency witness (clarifying p. 8's "separable" slip)**:
the classically correlated separable Bell-diagonal state `c = (0, 0, 1)` yields a nonzero Set 1
extraction denominator `-2 g` for `A = B = σ_z`. -/
public theorem classical_correlated_separable_state_works (g wIm : ℝ) :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    let n : Fin 3 → ℝ := ![0, 0, 1]
    (blochObs n * set1BobStateFirstOrder g wIm (blochObs n) (bellDiagState c)).trace =
      -((2 * g * wIm : ℝ) : ℂ) := by
  intro c n
  have h := bellDiag_set1_eq14 g wIm c n n
  simpa [c, n] using h

/-- **Exact first-order Born post-selection probability for Set 1 (correcting Main Eq. (6) and
SM Eq. (10))**: for unit-trace `ρ_AB`, `Tr((π_I ⊗ I) ρ_tw) = Tr(π_I ρ_I) (1 - 2 g Im⟨Π_I⟩_w Tr((A ⊗ I) ρ_AB))`. -/
public theorem set1_postselection_prob_eq {ιI ιA ιB : Type*} [Fintype ιI] [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (g : ℝ) {πI PI ρI : Matrix ιI ιI ℂ}
    (hπI : πI.IsHermitian) (hPI : PI.IsHermitian) (hρI : ρI.IsHermitian)
    (hpI : (πI * ρI).trace ≠ 0)
    (A : Matrix ιA ιA ℂ) (ρAB : Matrix (ιA × ιB) (ιA × ιB) ℂ) (hρAB : ρAB.trace = 1) :
    (ptraceIA ((πI ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *
        weakInteractFirstOrder g PI ρI A ρAB)).trace =
      (πI * ρI).trace *
        (1 - ((2 * g * (weakValue πI PI ρI).im : ℝ) : ℂ) *
          ((A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρAB).trace) := by
  classical
  rw [set1_unnormalized_bob_state g hπI hPI hρI hpI A ρAB]
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, trace_ptraceA, trace_ptraceA, hρAB]
  simp only [smul_eq_mul]

/-- **Confirmed erratum `e005` part 1 (p. 3 & SM Eq. (10))**: when Alice's unknown state `|ψ⟩ = |−⟩`
is orthogonal to the post-selection state `|b₀⟩ = |+⟩`, the exact first-order Set 1 Born
post-selection probability `Tr((π_I ⊗ I) ρ_tw)` vanishes identically for every coupling `g`,
observable `Π_I`, observable `A`, and resource state `ρ_AB` — disproving the paper's claim that
post-selection probabilities never vanish for any unknown state. -/
public theorem set1_postselection_prob_vanishes_orthogonal (g : ℝ)
    (PI : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ρAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let πPlus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σX)
    let ρMinus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - σX)
    (ptraceIA ((πPlus ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        weakInteractFirstOrder g PI ρMinus A ρAB)).trace = 0 := by
  intro πPlus ρMinus
  have h1 : (πPlus * ρMinus).trace = 0 := by
    simp [πPlus, ρMinus, σX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (πPlus * PI * ρMinus).trace = 0 := by
    have hprod : ρMinus * πPlus = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [πPlus, ρMinus, σX, Matrix.mul_apply, Fin.sum_univ_two]
    calc (πPlus * PI * ρMinus).trace
        = (ρMinus * (πPlus * PI)).trace := Matrix.trace_mul_comm _ _
      _ = ((ρMinus * πPlus) * PI).trace := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hprod, Matrix.zero_mul, Matrix.trace_zero]
  have h3 : (πPlus * ρMinus * PI).trace = 0 := by
    have hprod : πPlus * ρMinus = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [πPlus, ρMinus, σX, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hprod, Matrix.zero_mul, Matrix.trace_zero]
  unfold weakInteractFirstOrder
  have hmul : (πPlus ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
      ((ρMinus ⊗ₖ ρAB) +
        (Complex.I * (g : ℂ)) •
          ((PI * ρMinus) ⊗ₖ ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρAB) -
           (ρMinus * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))))) =
      (πPlus * ρMinus) ⊗ₖ ρAB +
        (Complex.I * (g : ℂ)) •
          ((πPlus * PI * ρMinus) ⊗ₖ ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρAB) -
           (πPlus * ρMinus * PI) ⊗ₖ (ρAB * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hmul]
  have hptr_add : ∀ X Y : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
      ptraceIA (X + Y) = ptraceIA X + ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_add_distrib]
  have hptr_sub : ∀ X Y : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
      ptraceIA (X - Y) = ptraceIA X - ptraceIA Y := fun X Y => by
    ext b₁ b₂; simp [ptraceIA, Finset.sum_sub_distrib]
  have hptr_smul : ∀ (c : ℂ) (X : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ),
      ptraceIA (c • X) = c • ptraceIA X := fun c X => by
    ext b₁ b₂; simp [ptraceIA]; ring
  rw [hptr_add, hptr_smul, hptr_sub, ptraceIA_kronecker, ptraceIA_kronecker, ptraceIA_kronecker,
    h1, h2, h3]
  simp

/-- **Confirmed erratum `e005` part 2 (Main Eq. (6) & SM Eq. (10))**: for `g = 0`, `ρ_I = |0⟩⟨0|`,
`π_I = |+⟩⟨+|`, and the maximally mixed resource `ρ_AB = I₄ / 4`, the true Born post-selection
probability is `Tr((π_I ⊗ I) ρ) = 1/2`, whereas the paper's Eq. (6) / SM Eq. (10) expression
`Tr((π_I ⊗ I) ρ²) / Tr((π_I ⊗ I) ρ)` evaluates to `Tr(ρ_AB²) = 1/4 ≠ 1/2`. -/
public theorem born_prob_ne_purity_ratio :
    let πPlus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σX)
    let ρZero : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σZ)
    let ρAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 4 : ℂ) • 1
    let ρ : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ := ρZero ⊗ₖ ρAB
    let P : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ := πPlus ⊗ₖ 1
    (P * ρ).trace = (1 / 2 : ℂ) ∧
    (P * (ρ * ρ)).trace / (P * ρ).trace = (1 / 4 : ℂ) ∧
    (P * ρ).trace ≠ (P * (ρ * ρ)).trace / (P * ρ).trace := by
  intro πPlus ρZero ρAB ρ P
  have hπρ : (πPlus * ρZero).trace = (1 / 2 : ℂ) := by
    simp [πPlus, ρZero, σX, σZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hρZeroSq : ρZero * ρZero = ρZero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρZero, σZ, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have htrAB : ρAB.trace = 1 := by
    simp [ρAB, Matrix.trace, Matrix.diag]
  have htrABSq : (ρAB * ρAB).trace = (1 / 4 : ℂ) := by
    have hsq : ρAB * ρAB = (1 / 16 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      simp [ρAB, smul_smul]; norm_num
    rw [hsq]
    simp [Matrix.trace, Matrix.diag]
    ring
  have h1 : (P * ρ).trace = (1 / 2 : ℂ) := by
    dsimp only [P, ρ]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, hπρ, htrAB, mul_one]
  have h2 : (P * (ρ * ρ)).trace = (1 / 8 : ℂ) := by
    dsimp only [P, ρ]
    rw [← Matrix.mul_kronecker_mul, hρZeroSq, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.trace_kronecker, hπρ, htrABSq]
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num

end QatlibQuantumMeasurement.Papers.WeakTrans17

end
