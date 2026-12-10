module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! For a tilted pure Pauli posterior, the unique Bayes estimate is pure. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

/-- A common coordinate of the pure qubit pointing along the positive body diagonal. -/
@[expose] noncomputable def diagonalCoord : ℝ := Real.sqrt 3 / 3

/-- Root fidelity summed over the two opposite pure states at a 9-to-1 weight ratio. -/
@[expose] noncomputable def tiltedAxis (t : ℝ) : ℝ :=
  9 * Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2)

/-- Unnormalized reward for the posterior tilted toward the positive Pauli eigenstates. -/
@[expose] noncomputable def tiltedReward (x y z : ℝ) : ℝ :=
  tiltedAxis x + tiltedAxis y + tiltedAxis z

/-- The diagonal qubit is pure. -/
theorem diagonalCoord_sq : diagonalCoord ^ 2 = 1 / 3 := by
  unfold diagonalCoord
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem diagonalCoord_pos : 0 < diagonalCoord := by
  unfold diagonalCoord
  positivity

private theorem sqrt_support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt a ≤ Real.sqrt b + (a - b) / (2 * Real.sqrt b) := by
  have hh := Real.sqrt_pos.2 hb
  have hn : 0 < 2 * Real.sqrt b := by positivity
  have hx : Real.sqrt a - Real.sqrt b ≤ (a - b) / (2 * Real.sqrt b) := by
    apply (le_div_iff₀ hn).mpr
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  linarith

/-- For uniformly tilted Pauli weights, the body-diagonal pure state uniquely
maximizes mean root fidelity over the entire Bloch ball. -/
theorem tilted_unique_pure (x y z : ℝ) (h : x^2 + y^2 + z^2 ≤ 1) :
    tiltedReward x y z ≤ tiltedReward diagonalCoord diagonalCoord diagonalCoord ∧
      (tiltedReward x y z = tiltedReward diagonalCoord diagonalCoord diagonalCoord ↔
        x = diagonalCoord ∧ y = diagonalCoord ∧ z = diagonalCoord) := by
  let c := diagonalCoord
  have hc : 0 < c := diagonalCoord_pos
  have hcSq : c^2 = 1 / 3 := diagonalCoord_sq
  have hcU : c < 3 / 4 := by nlinarith
  let p := Real.sqrt ((1 + c) / 2)
  let m := Real.sqrt ((1 - c) / 2)
  have hp : 0 < p := Real.sqrt_pos.2 (by linarith)
  have hm : 0 < m := Real.sqrt_pos.2 (by linarith)
  let slope := 9 / (4 * p) - 1 / (4 * m)
  have hs : 0 < slope := by
    apply sub_pos.2
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * m) (by positivity : 0 < 4 * p)).2
    have hpm : p^2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    have hmm : m^2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
    have hlt : p < 9 * m := by
      apply (sq_lt_sq₀ hp.le (by positivity)).1
      nlinarith
    linarith
  have htangent (t : ℝ) (ht : t^2 ≤ 1) :
      tiltedAxis t ≤ tiltedAxis c + slope * (t - c) := by
    have hlo : -1 ≤ t := by nlinarith
    have hhi : t ≤ 1 := by nlinarith
    have ha := sqrt_support (a := (1+t)/2) (b := (1+c)/2) (by linarith) (by linarith)
    have hb := sqrt_support (a := (1-t)/2) (b := (1-c)/2) (by linarith) (by linarith)
    change Real.sqrt ((1+t)/2) ≤ p + (((1+t)/2) - ((1+c)/2)) / (2 * p) at ha
    change Real.sqrt ((1-t)/2) ≤ m + (((1-t)/2) - ((1-c)/2)) / (2 * m) at hb
    unfold tiltedAxis
    change 9 * Real.sqrt ((1+t)/2) + Real.sqrt ((1-t)/2) ≤ 9 * p + m + slope * (t - c)
    calc
      _ ≤ 9 * (p + (((1+t)/2) - ((1+c)/2)) / (2 * p)) +
          (m + (((1-t)/2) - ((1-c)/2)) / (2 * m)) := by linarith
      _ = _ := by
        dsimp only [slope]
        ring
  have hsum : x + y + z ≤ 3 * c := by
    by_cases hn : 0 ≤ x + y + z
    · apply (sq_le_sq₀ hn (by positivity)).1
      nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
    · linarith
  have hx := htangent x (by nlinarith [sq_nonneg y, sq_nonneg z])
  have hy := htangent y (by nlinarith [sq_nonneg x, sq_nonneg z])
  have hz := htangent z (by nlinarith [sq_nonneg x, sq_nonneg y])
  have htotal : tiltedReward x y z ≤ tiltedReward c c c + slope * (x + y + z - 3 * c) := by
    unfold tiltedReward
    linarith
  change tiltedReward x y z ≤ tiltedReward c c c ∧
    (tiltedReward x y z = tiltedReward c c c ↔ x = c ∧ y = c ∧ z = c)
  refine ⟨htotal.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hsum)]), ?_⟩
  constructor
  · intro he
    have hzsum : x + y + z = 3 * c := by
      by_contra hne
      have hn := mul_neg_of_pos_of_neg hs (sub_neg.mpr (lt_of_le_of_ne hsum hne))
      linarith
    have hh : (x - c)^2 + (y - c)^2 + (z - c)^2 ≤ 0 := by
      nlinarith [congrArg (fun t => c * t) hzsum]
    refine ⟨?_, ?_, ?_⟩
    · have he : (x-c)^2 = 0 := by nlinarith [sq_nonneg (y-c), sq_nonneg (z-c)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    · have he : (y-c)^2 = 0 := by nlinarith [sq_nonneg (x-c), sq_nonneg (z-c)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    · have he : (z-c)^2 = 0 := by nlinarith [sq_nonneg (x-c), sq_nonneg (y-c)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end QatlibQuantumMeasurement.Papers.FerrieMLE18
