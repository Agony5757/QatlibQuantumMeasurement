module

public import QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Root-fidelity Bayes reward for a uniform posterior on the six Pauli eigenstates. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

/-- The sum of the two square-root Born probabilities for one Pauli axis. -/
@[expose] noncomputable def axisReward (t : ℝ) : ℝ :=
  Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2)

/-- Average root fidelity to the six Pauli eigenstates for a Bloch-vector estimate. -/
@[expose] noncomputable def pauliReward (x y z : ℝ) : ℝ :=
  (axisReward x + axisReward y + axisReward z) / 6

/-- The average of the square roots of the actual six outcome probabilities,
using both ports of the three calibrated Pauli settings. -/
noncomputable def pauliBornReward (x y z : ℝ) : ℝ :=
  let r := QatlibQuantumMeasurement.Papers.SelfCalTomog12.readings (Real.pi / 2) x y z
  (axisReward (r 0) + axisReward (r 1) + axisReward (r 2)) / 6

private theorem axisReward_neg (t : ℝ) : axisReward (-t) = axisReward t := by
  unfold axisReward
  rw [show 1 + -t = 1 - t by ring, sub_neg_eq_add]
  exact add_comm _ _

/-- The physical Born readout of the six projectors gives the Bloch reward. -/
theorem pauli_born_reward_eq (x y z : ℝ) : pauliBornReward x y z = pauliReward x y z := by
  unfold pauliBornReward pauliReward
  rw [QatlibQuantumMeasurement.Papers.SelfCalTomog12.readings_eq]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, axisReward_neg]
  ring

private theorem axisReward_le (t : ℝ) (h : t ^ 2 ≤ 1) :
    axisReward t ≤ axisReward 0 := by
  have ht₁ : -1 ≤ t := by nlinarith
  have ht₂ : t ≤ 1 := by nlinarith
  have hp := Real.sq_sqrt (show 0 ≤ (1 + t) / 2 by linarith)
  have hm := Real.sq_sqrt (show 0 ≤ (1 - t) / 2 by linarith)
  have h₀ := Real.sq_sqrt (show 0 ≤ (1 : ℝ) / 2 by norm_num)
  have hgap := sq_nonneg (Real.sqrt ((1 + t) / 2) - Real.sqrt ((1 - t) / 2))
  unfold axisReward
  have hrw : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  have hrw' : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  rw [hrw, hrw']
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith

private theorem axisReward_eq_iff (t : ℝ) (h : t ^ 2 ≤ 1) :
    axisReward t = axisReward 0 ↔ t = 0 := by
  constructor
  · intro he
    have ht₁ : -1 ≤ t := by nlinarith
    have ht₂ : t ≤ 1 := by nlinarith
    have hp := Real.sq_sqrt (show 0 ≤ (1 + t) / 2 by linarith)
    have hm := Real.sq_sqrt (show 0 ≤ (1 - t) / 2 by linarith)
    have h₀ := Real.sq_sqrt (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    simp only [axisReward, add_zero, sub_zero] at he
    have he_sq := congrArg (fun v : ℝ => v ^ 2) he
    have hgap : (Real.sqrt ((1 + t) / 2) - Real.sqrt ((1 - t) / 2)) ^ 2 = 0 := by
      nlinarith
    have heq : Real.sqrt ((1 + t) / 2) = Real.sqrt ((1 - t) / 2) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hgap)
    rw [heq] at hp
    linarith
  · rintro rfl
    rfl

/-- The maximally mixed estimate uniquely maximizes mean root fidelity to
the six pure Pauli eigenstates over the complete Bloch ball. -/
theorem pauli_reward_max (x y z : ℝ) (h : x^2 + y^2 + z^2 ≤ 1) :
    pauliReward x y z ≤ pauliReward 0 0 0 ∧
    (pauliReward x y z = pauliReward 0 0 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : y^2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : z^2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hxc := axisReward_le x hx
  have hyc := axisReward_le y hy
  have hzc := axisReward_le z hz
  refine ⟨by dsimp only [pauliReward]; linarith, ?_⟩
  constructor
  · intro he
    dsimp only [pauliReward] at he
    exact ⟨(axisReward_eq_iff x hx).mp (by linarith),
      (axisReward_eq_iff y hy).mp (by linarith), (axisReward_eq_iff z hz).mp (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every pure qubit estimate has greater mean root-infidelity loss than
the maximally mixed estimate for the uniform six-Pauli pure-state posterior. -/
theorem pauli_pure_loss_strict (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    1 - pauliReward 0 0 0 < 1 - pauliReward x y z := by
  obtain ⟨hle, heq⟩ := pauli_reward_max x y z h.le
  have hne : pauliReward x y z ≠ pauliReward 0 0 0 := by
    intro hr
    obtain ⟨rfl, rfl, rfl⟩ := heq.mp hr
    norm_num at h
  linarith [lt_of_le_of_ne hle hne]

/-- On the six pure Pauli observations, the center has strictly lower
mean square-root probability loss than every pure Bloch estimate. -/
theorem pauli_born_pure_loss_strict (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    1 - pauliBornReward 0 0 0 < 1 - pauliBornReward x y z := by
  simpa only [pauli_born_reward_eq] using pauli_pure_loss_strict x y z h

end QatlibQuantumMeasurement.Papers.FerrieMLE18
