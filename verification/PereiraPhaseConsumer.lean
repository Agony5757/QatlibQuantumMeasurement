module

import QatlibQuantumMeasurement.Papers.PereiraPure21.FirstPhase

namespace QatlibQuantumMeasurement.Verification.PereiraPure21

open Matrix QatlibQuantumMeasurement.Papers.PereiraPure21

private noncomputable def r : ℝ := Real.sqrt (1 / 2)

private theorem r_sq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

private theorem r_ne : r ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'

private noncomputable def balanced (θ : ℝ) : Setting where
  u := r
  v := r
  angle := θ
  unit := by rw [r_sq]; norm_num
  mixes := mul_ne_zero r_ne r_ne

private noncomputable def settings : Fin 2 → Setting :=
  fun a => balanced (![0, Real.pi / 2] a)

private noncomputable def magnitudes (k : Fin 2 × Fin 2) : ℝ := if k.1 = 0 then r else 0

private noncomputable def angles (k : Fin 2 × Fin 2) : ℝ := ![0, Real.pi / 2] k.2

private noncomputable def state (k : Fin 2 × Fin 2) : ℂ := (magnitudes k : ℂ) * phase (angles k)

private noncomputable def counts (a : Fin 2) : ℝ :=
  projectionProbability (prefixKet (0 : Fin 2) (settings a)) state

/-- The two first-level Born probabilities of |0⟩⊗|+i⟩ are 1/2 and 1.
The actual measured probabilities recover the coordinates (0, 1). -/
theorem recoverPlusI : counts 0 = 1 / 2 ∧ counts 1 = 1 ∧
    solve settings (fun a => normalized (settings a) r r (counts a)) = ![0, 1] := by
  have hzero : (settings 0).angle = 0 := rfl
  have hone : (settings 1).angle = Real.pi / 2 := rfl
  have hprob (a : Fin 2) : counts a = pairProbability (settings a) r r 0 (Real.pi / 2) := by
    unfold counts state
    rw [prefix_probability]
    rfl
  constructor
  · rw [hprob, pair_probability_formula, hzero, sub_zero, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    change r ^ 2 * r ^ 2 + r ^ 2 * r ^ 2 + 2 * r * r * r * r * (1 * 0 + 0 * 1) = _
    rw [r_sq]
    ring
  constructor
  · rw [hprob, pair_probability_formula, hone, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    change r ^ 2 * r ^ 2 + r ^ 2 * r ^ 2 + 2 * r * r * r * r * (0 * 0 + 1 * 1) = _
    have hr : r * r = 1 / 2 := by simpa [pow_two] using r_sq
    rw [r_sq, show 2 * r * r * r * r = 2 * (r * r) * (r * r) by ring, hr]
    norm_num
  · have hdet : (design settings).det ≠ 0 := by rw [quarter_turn_det settings hzero hone]; norm_num
    have h := recover_prefix_phase (0 : Fin 2) settings magnitudes angles r_ne r_ne hdet
    change solve settings (fun a => normalized (settings a) r r (counts a)) =
      coordinates (Real.pi / 2 - 0) at h
    simpa [coordinates, Real.cos_pi_div_two, Real.sin_pi_div_two] using h

end QatlibQuantumMeasurement.Verification.PereiraPure21
