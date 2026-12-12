module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed arXiv:2302.05140v1, Eqs. (3)–(5). The trine is described by
a unit direction (c,d) = (cos φ, sin φ) and its two 120-degree rotations.
The score matrix in the paper is written in the trine's coordinate frame. -/

@[expose] public noncomputable section

namespace QatlibQuantumMeasurement.Papers.LocalPOVM23

open scoped Matrix ComplexConjugate
open Matrix

/-- Two-dimensional effects in the computational basis. -/
abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

/-- The positive shape coordinate √((1+rₚ)/(1−rₚ)). -/
def shape (r : ℝ) : ℝ := Real.sqrt ((1 + r) / (1 - r))

/-- Weight of the pole outcome. -/
def poleWeight (s : ℝ) : ℝ := 1 / (1 + s)

/-- Ratio A₁/A₀ of the two trine amplitudes. -/
def ratio (s : ℝ) : ℝ := Real.sqrt (1 - poleWeight s)

/-- Transverse score coefficient in Eq. (5). -/
def scoreA (s : ℝ) : ℝ := Real.sqrt (1 + 1 / s)

/-- Pole coefficient in the last row of Eq. (5). -/
def scoreB (s : ℝ) : ℝ := -1 - 2 * s

/-- Unnormalized trine ket, with a real azimuthal direction (u,v). -/
def ket (t u v : ℝ) : Fin 2 → ℂ := ![1, (t : ℂ) * (u + v * Complex.I)]

/-- Pole effect q |1⟩⟨1|. -/
def pole (q : ℝ) : Op := !![0, 0; 0, (q : ℂ)]

/-- Trine-leg effect in terms of the amplitude ratio. -/
def leg (t u v : ℝ) : Op :=
  !![1 / 3, (t : ℂ) * (u - v * Complex.I) / 3;
     (t : ℂ) * (u + v * Complex.I) / 3, (t : ℂ) ^ 2 / 3]

/-- Bloch-coordinate state, allowing arbitrary real coordinates for the identities. -/
def state (x y z : ℝ) : Op :=
  !![(1 + (z : ℂ)) / 2, ((x : ℂ) - y * Complex.I) / 2;
     ((x : ℂ) + y * Complex.I) / 2, (1 - (z : ℂ)) / 2]

/-- Real Born weight of an effect against the qubit matrix. -/
def born (E : Op) (x y z : ℝ) : ℝ := (E * state x y z).trace.re

/-- The three-outcome transverse score recovers the coordinate along the first leg. -/
def along (a p₁ p₂ p₃ : ℝ) : ℝ := 2 * a * p₁ - a * p₂ - a * p₃

/-- The other transverse score recovers the perpendicular coordinate. -/
def across (a p₂ p₃ : ℝ) : ℝ := Real.sqrt 3 * a * (p₂ - p₃)

/-- Axial score from the four outcome frequencies or probabilities. -/
def axial (b pz p₁ p₂ p₃ : ℝ) : ℝ := b * pz + p₁ + p₂ + p₃

/-- Directions of the second and third legs of the trine. -/
def rotated (c d : ℝ) : ℝ × ℝ := ((-c - Real.sqrt 3 * d) / 2, (Real.sqrt 3 * c - d) / 2)

/-- The shape coordinate is positive at every allowed design radius. -/
theorem shape_pos {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < shape r := by
  exact Real.sqrt_pos_of_pos (div_pos (by linarith [hr.1]) (by linarith [hr.2]))

/-- Rotation through ±120° preserves the norm of the azimuthal direction. -/
theorem rotated_unit (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) :
    (rotated c d).1 ^ 2 + (rotated c d).2 ^ 2 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold rotated
  dsimp only
  ring_nf
  rw [hs]
  linarith

/-- In Eq. (4) the squared magnitude ratio is 1−r_z. -/
theorem ratio_sq {s : ℝ} (hs : 0 < s) : ratio s ^ 2 = 1 - poleWeight s := by
  apply Real.sq_sqrt
  unfold poleWeight
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < 1 + s)).2 (by linarith))

/-- The parameter a in the score matrix exactly cancels the trine ratio. -/
theorem score_ratio {s : ℝ} (hs : 0 < s) : scoreA s * ratio s = 1 := by
  rw [scoreA, ratio, ← Real.sqrt_mul (by positivity)]
  have h : (1 + 1 / s) * (1 - poleWeight s) = 1 := by
    unfold poleWeight
    field_simp
    ring
  rw [h, Real.sqrt_one]

/-- The pole score has the prescribed cancellation against the pole weight. -/
theorem score_pole {s : ℝ} (hs : 0 < s) : (scoreB s - 1) * poleWeight s = -2 := by
  unfold scoreB poleWeight
  field_simp
  ring

/-- A leg is the positive outer product of its unnormalized ket divided by
three, hence the weighted projector of Eq. (4). -/
theorem leg_outer (t u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    leg t u v = (1 / 3 : ℂ) • vecMulVec (ket t u v) (star (ket t u v)) := by
  have hc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.star_def]
  fin_cases i <;> fin_cases j <;> simp [leg, ket] <;> ring_nf
  rw [Complex.I_sq]
  linear_combination -(t : ℂ) ^ 2 / 3 * hc

/-- The trace of a trine effect is precisely (2−r_z)/3. -/
theorem leg_weight {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    (leg (ratio s) u v).trace = (((2 - poleWeight s) / 3 : ℝ) : ℂ) := by
  simp [leg, Matrix.trace, Fin.sum_univ_two]
  rw [← Complex.ofReal_pow, ratio_sq hs]
  push_cast
  ring

/-- The four effects sum to identity for any azimuth, including the
unsquashed tetrahedral design at rₚ = 0. -/
theorem complete {s : ℝ} (hs : 0 < s) (c d : ℝ) :
    let t := ratio s
    let u := rotated c d
    let v := rotated c (-d)
    pole (poleWeight s) + leg t c d + leg t u.1 u.2 + leg t v.1 (-v.2) = 1 := by
  dsimp only
  have ht : (ratio s : ℂ) ^ 2 = 1 - (poleWeight s : ℂ) := by
    rw [← Complex.ofReal_pow, ratio_sq hs]
    push_cast
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pole, leg, rotated, Matrix.one_apply, ht] <;> ring

/-- Born probability of the pole outcome. -/
theorem pole_born (q x y z : ℝ) : born (pole q) x y z = q * (1 - z) / 2 := by
  simp [born, pole, state, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Born probability of each trine leg, computed directly by matrix trace. -/
theorem leg_born (t u v x y z : ℝ) :
    born (leg t u v) x y z =
      (1 + z + t ^ 2 * (1 - z) + 2 * t * (u * x + v * y)) / 6 := by
  simp [born, leg, state, Matrix.trace, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im, pow_two]
  ring

/-- Expected score vector of Eq. (5), evaluated on four actual Born probabilities. -/
def scored (s c d x y z : ℝ) : ℝ × ℝ × ℝ :=
  let t := ratio s
  let a := scoreA s
  let u := rotated c d
  let v := rotated c (-d)
  let pz := born (pole (poleWeight s)) x y z
  let p₁ := born (leg t c d) x y z
  let p₂ := born (leg t u.1 u.2) x y z
  let p₃ := born (leg t v.1 (-v.2)) x y z
  (along a p₁ p₂ p₃, across a p₂ p₃, axial (scoreB s) pz p₁ p₂ p₃)

/-- Equation (5) returns coordinates in the measurement frame. In particular
the score matrix of the zero-azimuth instrument is not rotation invariant. -/
theorem score_frame {s : ℝ} (hs : 0 < s) (c d x y z : ℝ) :
    scored s c d x y z = (c * x + d * y, c * y - d * x, z) := by
  simp only [scored, leg_born, pole_born, rotated, along, across, axial,
    Prod.mk.injEq]
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (c * x + d * y) * score_ratio hs
  · linear_combination (c * y - d * x) * score_ratio hs +
      (scoreA s * ratio s * (c * y - d * x) / 3) * h₃
  · rw [ratio_sq hs]
    linear_combination (1 - z) / 2 * score_pole hs

/-- In the stated zero-azimuth setting the score rows are unbiased in the
laboratory coordinates for every design radius in [0,1). -/
theorem zero_frame {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (x y z : ℝ) :
    scored (shape r) 1 0 x y z = (x, y, z) := by
  simp [score_frame (shape_pos hr)]

/-- Undoing the trine azimuth yields all three original Bloch coordinates. -/
theorem recover {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (φ x y z : ℝ) :
    let c := Real.cos φ
    let d := Real.sin φ
    let m := scored (shape r) c d x y z
    (c * m.1 - d * m.2.1, d * m.1 + c * m.2.1, m.2.2) = (x, y, z) := by
  simp only [score_frame (shape_pos hr), Prod.mk.injEq]
  refine ⟨?_, ?_, trivial⟩
  · linear_combination x * Real.sin_sq_add_cos_sq φ
  · linear_combination y * Real.sin_sq_add_cos_sq φ

end QatlibQuantumMeasurement.Papers.LocalPOVM23
