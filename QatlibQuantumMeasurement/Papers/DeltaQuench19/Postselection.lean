module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DeltaQuench19

open scoped ComplexConjugate

variable {n : ℕ}

/-- The postselection amplitude `⟨b | ψ⟩` in the discrete orthonormal basis. -/
def postAmp (b ψ : Fin n → ℂ) : ℂ :=
  (fun i => conj (b i)) ⬝ᵥ ψ

/-- The contribution `⟨b | a⟩⟨a | ψ⟩` of the selected basis vector. -/
def component (b ψ : Fin n → ℂ) (a : Fin n) : ℂ :=
  conj (b a) * ψ a

/-- The phase increment multiplying the selected basis projector in Eq. (1). -/
noncomputable def phase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) - 1

/-- The discrete quench from Methods A multiplies component `a` by `exp(iθ)`
and leaves every other component at its original value. -/
noncomputable def quench (ψ : Fin n → ℂ) (a : Fin n) (θ : ℝ) : Fin n → ℂ :=
  ψ + phase θ • Pi.single a (ψ a)

/-- The squared postselection amplitude after the quench. This is the
postselection probability for normalized preparation and readout vectors. -/
noncomputable def postWeight (b ψ : Fin n → ℂ) (a : Fin n) (θ : ℝ) : ℝ :=
  Complex.normSq (postAmp b (quench ψ a θ))

/-- Applying the postselection bra to the actual discrete quench adds the
phase-weighted contribution of the selected basis vector. -/
theorem amp_quench (b ψ : Fin n → ℂ) (a : Fin n) (θ : ℝ) :
    postAmp b (quench ψ a θ) = postAmp b ψ + phase θ * component b ψ a := by
  simp only [postAmp, quench, dotProduct_add, dotProduct_smul, dotProduct_single,
    smul_eq_mul, component]

/-- The normalized expression in Eq. (2) is valid when the unquenched
postselection amplitude is nonzero. -/
theorem weight_eq (b ψ : Fin n → ℂ) (a : Fin n) (θ : ℝ)
    (href : postAmp b ψ ≠ 0) :
    postWeight b ψ a θ = Complex.normSq (postAmp b ψ) *
      Complex.normSq (1 + phase θ * component b ψ a / postAmp b ψ) := by
  rw [postWeight, amp_quench, ← Complex.normSq_mul]
  congr 1
  field_simp

/-- The squared amplitude splits into the reference, selected, and cross terms
of Eq. (2). The unnormalized identity also holds at zero reference amplitude. -/
theorem interference (b ψ : Fin n → ℂ) (a : Fin n) (θ : ℝ) :
    postWeight b ψ a θ = Complex.normSq (postAmp b ψ) +
      Complex.normSq (phase θ * component b ψ a) +
      2 * (postAmp b ψ * conj (phase θ * component b ψ a)).re := by
  rw [postWeight, amp_quench, Complex.normSq_add]

/-- With no phase quench, the weight is the reference weight `P₀`. -/
theorem weight_zero (b ψ : Fin n → ℂ) (a : Fin n) :
    postWeight b ψ a 0 = Complex.normSq (postAmp b ψ) := by
  simp [postWeight, amp_quench, phase]

/-- At phase π the quench subtracts twice the selected component. The contrast
from the unquenched reference is the real interference contribution minus the
selected-component weight, both multiplied by four. -/
theorem contrast_pi (b ψ : Fin n → ℂ) (a : Fin n) :
    postWeight b ψ a 0 - postWeight b ψ a Real.pi =
      4 * (postAmp b ψ * conj (component b ψ a)).re -
        4 * Complex.normSq (component b ψ a) := by
  rw [weight_zero, postWeight, amp_quench, phase, Complex.exp_pi_mul_I]
  have h : postAmp b ψ + (-1 - 1) * component b ψ a =
      postAmp b ψ - 2 * component b ψ a := by ring
  rw [h]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

end QatlibQuantumMeasurement.Papers.DeltaQuench19
