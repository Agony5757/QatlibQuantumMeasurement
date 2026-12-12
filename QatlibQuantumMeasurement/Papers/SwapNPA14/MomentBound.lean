module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Complex.BigOperators

/-!
# A certificate for the SWAP moment relaxation

Section III of arXiv:1407.5911v1, Eqs. (24)–(26). Columns of V represent the
vectors Mi ψ. The Bell and fidelity matrices encode the chosen experiments
and extraction. No numerical optimum or particular isometry is required.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.SwapNPA14

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- The real trace objective on a finite moment matrix. -/
public noncomputable def value (A Γ : Matrix ι ι ℂ) : ℝ :=
  (A * Γ).trace.re

/-- Column i is the operator word Mᵢ acting on the state ψ. -/
public noncomputable def columns (M : ι → Matrix κ κ ℂ) (ψ : κ → ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun k i => (M i *ᵥ ψ) k

omit [Fintype ι] in
/-- The Gram entries equal the word moments ⟨ψ, Mᵢ† Mⱼ ψ⟩. -/
public theorem gram_entry (M : ι → Matrix κ κ ℂ) (ψ : κ → ℂ) (i j : ι) :
    ((columns M ψ)ᴴ * columns M ψ) i j = star ψ ⬝ᵥ ((M i)ᴴ * M j) *ᵥ ψ := by
  change star (M i *ᵥ ψ) ⬝ᵥ (M j *ᵥ ψ) = _
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Equation (26), including the measured Bell value as a separate equality. -/
public def feasible (A : α → Matrix ι ι ℂ) (δ : α → ℝ)
    (B : Matrix ι ι ℂ) (q : ℝ) (Γ : Matrix ι ι ℂ) : Prop :=
  Γ.PosSemidef ∧ (∀ i, value (A i) Γ = δ i) ∧ value B Γ = q

/-- The physical Gram matrix satisfies the semidefinite constraint for
any number of operator words and any finite Hilbert-space dimension. -/
public theorem moment_feasible (V : Matrix κ ι ℂ) (A : α → Matrix ι ι ℂ)
    (δ : α → ℝ) (B : Matrix ι ι ℂ) (q : ℝ)
    (hid : ∀ i, value (A i) (Vᴴ * V) = δ i)
    (hbell : value B (Vᴴ * V) = q) :
    feasible A δ B q (Vᴴ * V) :=
  ⟨Matrix.posSemidef_conjTranspose_mul_self V, hid, hbell⟩

/-- The minimum over the outer approximation lower-bounds the fidelity
of each compatible physical realization, without a tightness assumption. -/
public theorem relaxation_bound (V : Matrix κ ι ℂ) (A : α → Matrix ι ι ℂ)
    (δ : α → ℝ) (B F : Matrix ι ι ℂ) (q : ℝ)
    (hid : ∀ i, value (A i) (Vᴴ * V) = δ i)
    (hbell : value B (Vᴴ * V) = q)
    {f : ℝ} (hmin : IsLeast (value F '' {Γ | feasible A δ B q Γ}) f) :
    f ≤ value F (Vᴴ * V) :=
  hmin.2 ⟨Vᴴ * V, moment_feasible V A δ B q hid hbell, rfl⟩

/-- A Gram slack has nonnegative pairing against every PSD moment matrix. -/
public theorem slack_nonneg {Γ : Matrix ι ι ℂ} (h : Γ.PosSemidef) (C : Matrix κ ι ℂ) :
    0 ≤ value (Cᴴ * C) Γ := by
  unfold value
  rw [← Matrix.trace_mul_cycle C Γ Cᴴ]
  exact (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same C).trace_nonneg).1

variable [Fintype α]

/-- A weighted sum of constraint matrices evaluates to the same weighted
sum of right hand sides on feasible moments. -/
public theorem constraint_sum (A : α → Matrix ι ι ℂ) (δ y : α → ℝ)
    (Γ : Matrix ι ι ℂ) (h : ∀ i, value (A i) Γ = δ i) :
    value (∑ i, (y i : ℂ) • A i) Γ = ∑ i, y i * δ i := by
  simp [value, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, ← h, Complex.re_sum, Complex.mul_re]

/-- An exact dual witness certifies an affine lower bound at the observed
Bell violation, even if the SDP solver has not found a primal minimum. -/
public theorem dual_bound (A : α → Matrix ι ι ℂ) (δ y : α → ℝ)
    (B F Γ : Matrix ι ι ℂ) (q t : ℝ) (C : Matrix κ ι ℂ)
    (h : feasible A δ B q Γ)
    (hcert : F = Cᴴ * C + (t : ℂ) • B + ∑ i, (y i : ℂ) • A i) :
    t * q + ∑ i, y i * δ i ≤ value F Γ := by
  rw [hcert, ← constraint_sum A δ y Γ h.2.1, ← h.2.2]
  have hs := slack_nonneg h.1 C
  simp only [value, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hs ⊢
  exact add_le_add_left (le_add_of_nonneg_left hs) _

/-- Number of words in the three-party 5 × 5 × 5 choice in Section III. -/
public theorem three_party_size :
    Fintype.card (Fin 5 × Fin 5 × Fin 5) = 125 := by
  simp

end QatlibQuantumMeasurement.Papers.SwapNPA14
