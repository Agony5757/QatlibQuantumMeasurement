module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pair readout and Fisher information in high-dimensional adaptive tomography

The elementary two-basis-vector measurements from Eq. (9), their individual
classical Fisher terms in Eq. (16), and the scalar factor in Eqs. (18)–(19)
of arXiv:2009.04791v1.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptiveDim20

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An unscaled vector for one of the source's two-level measurement outcomes.
The probability below includes the factor from normalization by √2. -/
public def pairKet (j k : ι) (phase : ℂ) : ι → ℂ :=
  Pi.single j 1 + Pi.single k phase

/-- The Born quadratic form for the normalized pair vector. -/
public noncomputable def pairBorn (ρ : Matrix ι ι ℂ) (j k : ι) (phase : ℂ) : ℝ :=
  ((fun z => star (pairKet j k phase z)) ⬝ᵥ (ρ *ᵥ pairKet j k phase)).re / 2

omit [Fintype ι] in
private theorem star_pairKet (j k : ι) (phase : ℂ) :
    (fun z => star (pairKet j k phase z)) = Pi.single j 1 + Pi.single k (star phase) := by
  funext z
  by_cases hj : z = j
  · subst z
    by_cases hk : j = k <;> simp [pairKet, hk]
  · by_cases hk : z = k
    · subst z
      simp [pairKet, hj]
    · simp [pairKet, hj, hk]

private theorem pairBorn_expand (ρ : Matrix ι ι ℂ) (j k : ι) (phase : ℂ) :
    pairBorn ρ j k phase =
      (ρ j j + ρ j k * phase + star phase * (ρ k j + ρ k k * phase)).re / 2 := by
  unfold pairBorn
  rw [star_pairKet, add_dotProduct, single_dotProduct, single_dotProduct]
  simp [pairKet, Matrix.mulVec_add, Matrix.mulVec_single]
  ring

/-- The two outcomes from each of the real and imaginary pair bases.
The coordinates x and y multiply the corresponding Eq. (9) operators by 1/2. -/
public theorem pair_born_quadratures (ρ : Matrix ι ι ℂ) (j k : ι) (a b x y : ℝ)
    (hjj : ρ j j = (a : ℂ)) (hkk : ρ k k = (b : ℂ))
    (hjk : ρ j k = ((x : ℂ) - Complex.I * y) / 2)
    (hkj : ρ k j = ((x : ℂ) + Complex.I * y) / 2) :
    pairBorn ρ j k 1 = (a + b + x) / 2 ∧
    pairBorn ρ j k (-1) = (a + b - x) / 2 ∧
    pairBorn ρ j k Complex.I = (a + b + y) / 2 ∧
    pairBorn ρ j k (-Complex.I) = (a + b - y) / 2 := by
  simp only [pairBorn_expand, hjj, hkk, hjk, hkj]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.sub_im,
      Complex.star_def, Complex.normSq_apply]
    ring

/-- Squared score sum of the two measured outcomes of one pair basis.
The slope is the actual derivative of each affine Born probability. -/
public noncomputable def pairFisher (mass t : ℝ) : ℝ :=
  (deriv (fun x : ℝ => (mass + x) / 2) t)^2 / ((mass + t) / 2) +
  (deriv (fun x : ℝ => (mass - x) / 2) t)^2 / ((mass - t) / 2)

/-- The diagonal-state classical Fisher contribution at the pilot eigenbasis. -/
public theorem pair_fisher_at_pilot {mass : ℝ} (h : 0 < mass) :
    pairFisher mass 0 = 1 / mass := by
  have hp : HasDerivAt (fun x : ℝ => (mass + x) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add mass).div_const 2
  have hm : HasDerivAt (fun x : ℝ => (mass - x) / 2) (-1 / 2) 0 := by
    simpa only [id_eq, zero_sub] using ((hasDerivAt_id (0 : ℝ)).const_sub mass).div_const 2
  unfold pairFisher
  rw [hp.deriv, hm.deriv, add_zero, sub_zero]
  field_simp
  ring

/-- Uniform exposure over the source's basis count yields the Eq. (16) pair term. -/
public theorem equal_setting_fisher {mass settings : ℝ} (hm : 0 < mass) (hs : 0 < settings) :
    pairFisher mass 0 / settings = 1 / (settings * mass) := by
  rw [pair_fisher_at_pilot hm]
  field_simp

/-- Exact scalar factor comparing the stated basis count with the ideal count
in Eqs. (18)–(19). -/
public noncomputable def basisFactor (d : ℕ) : ℝ :=
  (2 * (d : ℝ) - 1 + (d % 2 : ℕ)) / ((d : ℝ) + 1)

/-- The factor in Eqs. (18)–(19) is below two at every finite dimension. -/
public theorem basis_factor_lt_two (d : ℕ) : basisFactor d < 2 := by
  have h : ((d % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt d (by decide : 0 < 2)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  apply (div_lt_iff₀ (by linarith : (0 : ℝ) < d + 1)).2
  linarith

end QatlibQuantumMeasurement.Papers.AdaptiveDim20
