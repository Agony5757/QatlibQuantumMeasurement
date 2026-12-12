module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PereiraPure21

open Matrix
open scoped ComplexConjugate

/-- The unit complex phase of a real angle. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_conj (a : ℝ) : conj (phase a) = phase (-a) := by
  simp [phase, ← Complex.exp_conj]

private theorem phase_normSq (a : ℝ) : Complex.normSq (phase a) = 1 := by
  simp [phase, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]

/-- A projection setting in Eq. (4). Both coefficients are nonzero so
the setting lies outside the computational basis. -/
structure Setting where
  u : ℝ
  v : ℝ
  angle : ℝ
  unit : u ^ 2 + v ^ 2 = 1
  mixes : u * v ≠ 0

/-- The j = 1 pair in Eq. (3), without normalization of this subvector. -/
noncomputable def pairKet (c₀ c₁ α β : ℝ) : Fin 2 → ℂ :=
  ![(c₀ : ℂ) * phase α, (c₁ : ℂ) * phase β]

/-- The positive analyzer ket of Eq. (4). -/
noncomputable def plusKet (s : Setting) : Fin 2 → ℂ :=
  ![(s.u : ℂ), (s.v : ℂ) * phase s.angle]

/-- Normalization of the physical projection analyzer. -/
theorem plusKet_normalized (s : Setting) : star (plusKet s) ⬝ᵥ plusKet s = 1 := by
  simp only [plusKet, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change conj (s.u : ℂ) * (s.u : ℂ) + conj ((s.v : ℂ) * phase s.angle) *
    ((s.v : ℂ) * phase s.angle) = 1
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
  rw [map_mul, phase_normSq, mul_one, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← Complex.ofReal_add]
  exact_mod_cast (by simpa [pow_two] using s.unit : s.u * s.u + s.v * s.v = 1)

/-- The analyzer for a fixed computational prefix and the last qubit,
as in Eq. (4) at the first level. -/
noncomputable def prefixKet {ι : Type*} [DecidableEq ι] (b : ι) (s : Setting) :
    ι × Fin 2 → ℂ :=
  fun k => if k.1 = b then plusKet s k.2 else 0

/-- The exact Born weight of one projection. -/
noncomputable def projectionProbability {ι : Type*} [Fintype ι]
    (analyzer state : ι → ℂ) : ℝ :=
  Complex.normSq (star analyzer ⬝ᵥ state)

/-- The measured Born probability of a first-level reduced pair. -/
noncomputable def pairProbability (s : Setting) (c₀ c₁ α β : ℝ) : ℝ :=
  projectionProbability (plusKet s) (pairKet c₀ c₁ α β)

/-- Projecting the full ket with a fixed prefix reduces exactly to
projecting that prefix's two amplitudes. -/
theorem prefix_probability {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι)
    (s : Setting) (c θ : ι × Fin 2 → ℝ) :
    projectionProbability (prefixKet b s) (fun k => (c k : ℂ) * phase (θ k)) =
      pairProbability s (c (b, 0)) (c (b, 1)) (θ (b, 0)) (θ (b, 1)) := by
  unfold pairProbability projectionProbability dotProduct
  rw [Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single b]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Pi.star_apply, prefixKet, pairKet]
  · intro k _ hk
    simp [Pi.star_apply, prefixKet, hk]
  · simp

private theorem normSq_two_phases (x y a b : ℝ) :
    Complex.normSq ((x : ℂ) * phase a + (y : ℂ) * phase b) =
      x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (b - a) := by
  rw [Complex.normSq_add, map_mul, map_mul, phase_normSq, phase_normSq, mul_one, mul_one]
  have hcross : (x : ℂ) * phase a * conj ((y : ℂ) * phase b) =
      ((x * y : ℝ) : ℂ) * phase (a - b) := by
    rw [map_mul, Complex.conj_ofReal, phase_conj, sub_eq_add_neg, phase_add, Complex.ofReal_mul]
    ring
  rw [hcross, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_ofReal, Complex.normSq_ofReal, phase, Complex.exp_ofReal_mul_I_re,
    ← Real.cos_neg (a - b), neg_sub]
  ring

/-- Eq. (5) is the expansion of the actual squared projection overlap. -/
theorem pair_probability_formula (s : Setting) (c₀ c₁ α β : ℝ) :
    pairProbability s c₀ c₁ α β = s.u ^ 2 * c₀ ^ 2 + s.v ^ 2 * c₁ ^ 2 +
      2 * s.u * s.v * c₀ * c₁ *
        (Real.cos s.angle * Real.cos (β - α) + Real.sin s.angle * Real.sin (β - α)) := by
  have hamp : star (plusKet s) ⬝ᵥ pairKet c₀ c₁ α β =
      ((s.u * c₀ : ℝ) : ℂ) * phase α + ((s.v * c₁ : ℝ) : ℂ) * phase (β - s.angle) := by
    simp only [plusKet, pairKet, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change conj (s.u : ℂ) * ((c₀ : ℂ) * phase α) +
      conj ((s.v : ℂ) * phase s.angle) * ((c₁ : ℂ) * phase β) = _
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal, phase_conj, sub_eq_add_neg,
      phase_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [pairProbability, projectionProbability, hamp, normSq_two_phases]
  rw [show β - s.angle - α = (β - α) - s.angle by ring, Real.cos_sub]
  ring

/-- The normalized interference datum of Eq. (7). -/
noncomputable def normalized (s : Setting) (c₀ c₁ p : ℝ) : ℝ :=
  (p - s.u ^ 2 * c₀ ^ 2 - s.v ^ 2 * c₁ ^ 2) / (2 * (s.u * s.v) * c₀ * c₁)

/-- The trigonometric data after subtracting the diagonal contributions
and dividing by the nonzero interference factor. -/
theorem normalized_probability (s : Setting) (c₀ c₁ α β : ℝ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) :
    normalized s c₀ c₁ (pairProbability s c₀ c₁ α β) =
      Real.cos s.angle * Real.cos (β - α) + Real.sin s.angle * Real.sin (β - α) := by
  have hscale : 2 * (s.u * s.v) * c₀ * c₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s.mixes) h₀) h₁
  rw [normalized, div_eq_iff hscale, pair_probability_formula]
  ring

/-- The 2×2 first-level phase design of Eq. (6). -/
noncomputable def design (s : Fin 2 → Setting) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a => ![Real.cos (s a).angle, Real.sin (s a).angle]

/-- The cosine and sine coordinates of a relative phase. -/
noncomputable def coordinates (δ : ℝ) : Fin 2 → ℝ := ![Real.cos δ, Real.sin δ]

/-- The two actual interference measurements satisfy Eq. (6). -/
theorem measured_system (s : Fin 2 → Setting) (c₀ c₁ α β : ℝ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) :
    design s *ᵥ coordinates (β - α) =
      fun a => normalized (s a) c₀ c₁ (pairProbability (s a) c₀ c₁ α β) := by
  funext a
  rw [normalized_probability (s a) c₀ c₁ α β h₀ h₁]
  simp [design, coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant in Eq. (8) is the sine of the analyzer angle difference. -/
theorem design_det (s : Fin 2 → Setting) : (design s).det = Real.sin ((s 1).angle - (s 0).angle) := by
  rw [Matrix.det_fin_two, Real.sin_sub]
  change Real.cos (s 0).angle * Real.sin (s 1).angle -
    Real.sin (s 0).angle * Real.cos (s 1).angle = _
  ring

/-- The two-design case is nonsingular precisely when the phase
difference has nonzero sine. -/
theorem design_nonsingular (s : Fin 2 → Setting) :
    IsUnit (design s).det ↔ Real.sin ((s 1).angle - (s 0).angle) ≠ 0 := by
  rw [design_det, isUnit_iff_ne_zero]

/-- The explicit 2×2 inversion formula in Eq. (8). -/
noncomputable def solve (s : Fin 2 → Setting) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(Real.sin (s 1).angle * p 0 - Real.sin (s 0).angle * p 1) / (design s).det,
    (Real.cos (s 0).angle * p 1 - Real.cos (s 1).angle * p 0) / (design s).det]

/-- Eq. (8) is an exact left inverse to the nonsingular real design. -/
theorem solve_design (s : Fin 2 → Setting) (hdet : (design s).det ≠ 0) (x : Fin 2 → ℝ) :
    solve s (design s *ᵥ x) = x := by
  ext j
  fin_cases j
  · change solve s (design s *ᵥ x) 0 = x 0
    simp only [solve, Matrix.cons_val_zero, div_eq_iff hdet]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, design, Matrix.det_fin_two]
    ring
  · change solve s (design s *ᵥ x) 1 = x 1
    simp only [solve, Matrix.cons_val_one, Matrix.cons_val_zero, div_eq_iff hdet]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, design, Matrix.det_fin_two]
    ring

/-- The explicit nonsingular two-phase inversion recovers the true
relative phase coordinates from the actual first-level Born probabilities. -/
theorem recover_pair_phase (s : Fin 2 → Setting) (c₀ c₁ α β : ℝ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0)
    (hdet : (design s).det ≠ 0) :
    solve s (fun a => normalized (s a) c₀ c₁ (pairProbability (s a) c₀ c₁ α β)) =
      coordinates (β - α) := by
  rw [← measured_system s c₀ c₁ α β h₀ h₁, solve_design s hdet]

/-- The first-level relative phase is recovered by measuring the two
prefix analyzers on the full finite pure ket. -/
theorem recover_prefix_phase {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι)
    (s : Fin 2 → Setting) (c θ : ι × Fin 2 → ℝ) (h₀ : c (b, 0) ≠ 0) (h₁ : c (b, 1) ≠ 0)
    (hdet : (design s).det ≠ 0) :
    let state := fun k : ι × Fin 2 => (c k : ℂ) * phase (θ k)
    let data := fun a => normalized (s a) (c (b, 0)) (c (b, 1))
      (projectionProbability (prefixKet b (s a)) state)
    solve s data = coordinates (θ (b, 1) - θ (b, 0)) := by
  simpa only [prefix_probability] using
    recover_pair_phase s (c (b, 0)) (c (b, 1)) (θ (b, 0)) (θ (b, 1)) h₀ h₁ hdet

/-- The angles chosen after Eq. (8) yield determinant one. -/
theorem quarter_turn_det (s : Fin 2 → Setting) (h₀ : (s 0).angle = 0)
    (h₁ : (s 1).angle = Real.pi / 2) : (design s).det = 1 := by
  rw [design_det, h₀, h₁, sub_zero, Real.sin_pi_div_two]

/-- Reassemble the pair up to global phase, as in Eq. (9), directly
from its two ideal projection weights and the computational magnitudes. -/
theorem recover_pair_ket (s : Fin 2 → Setting) (c₀ c₁ α β : ℝ) (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0)
    (hdet : (design s).det ≠ 0) :
    let data := fun a => normalized (s a) c₀ c₁ (pairProbability (s a) c₀ c₁ α β)
    let x := solve s data
    phase α • ![(c₀ : ℂ), (c₁ : ℂ) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)] = pairKet c₀ c₁ α β := by
  dsimp only
  rw [recover_pair_phase s c₀ c₁ α β h₀ h₁ hdet]
  ext j
  fin_cases j
  · change phase α * (c₀ : ℂ) = (c₀ : ℂ) * phase α
    exact mul_comm _ _
  · change phase α * ((c₁ : ℂ) * ((Real.cos (β - α) : ℂ) +
      (Real.sin (β - α) : ℂ) * Complex.I)) = (c₁ : ℂ) * phase β
    rw [← Complex.exp_ofReal_mul_I]
    change phase α * ((c₁ : ℂ) * phase (β - α)) = (c₁ : ℂ) * phase β
    rw [mul_left_comm, ← phase_add, show α + (β - α) = β by ring]

end QatlibQuantumMeasurement.Papers.PereiraPure21
