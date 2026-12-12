module

public import QatlibQuantumMeasurement.Papers.HamProtocol21.QubitEvolution
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.HamProtocol21.Transverse

open scoped Matrix BigOperators

/-- The matrix (τI+xX+yY+zZ)/2. For a state, τ=1 and x,y,z are
real Bloch coordinates. Allowing complex coordinates describes every
operator and extends the measurement channel linearly. -/
noncomputable def blochMatrix (τ x y z : ℂ) : QubitMatrix :=
  !![(τ + z) / 2, (x - Complex.I * y) / 2;
     (x + Complex.I * y) / 2, (τ - z) / 2]

/-- The snapshot in Eq. (1), obtained by rotating the computational
basis outcome projector back to the input frame. -/
noncomputable def snapshot (U : QubitMatrix) (b : Fin 2) : QubitMatrix :=
  Uᴴ * Matrix.single b b 1 * U

/-- The conditional Born weight in Eq. (6) equals the contraction of the
original state with its associated snapshot. -/
theorem born_eq_snapshot_trace (U ρ : QubitMatrix) (b : Fin 2) :
    (U * ρ * Uᴴ) b b = (snapshot U b * ρ).trace := by
  symm
  calc
    (snapshot U b * ρ).trace =
        (Uᴴ * (Matrix.single b b 1 * (U * ρ))).trace := by simp only [snapshot, mul_assoc]
    _ = (Matrix.single b b 1 * (U * ρ * Uᴴ)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [mul_assoc]
    _ = _ := by simp [Matrix.trace_single_mul]

/-- The conditional expectation of the physical snapshots at fixed U,
using the actual computational-basis Born weights. -/
noncomputable def measurePrepare (U ρ : QubitMatrix) : QubitMatrix :=
  ∑ b : Fin 2, (U * ρ * Uᴴ) b b • snapshot U b

private theorem trace_bloch_mul (a u v w τ x y z : ℂ) :
    (blochMatrix a u v w * blochMatrix τ x y z).trace =
      (a * τ + u * x + v * y + w * z) / 2 := by
  simp [blochMatrix, Matrix.trace, Fin.sum_univ_two]
  linear_combination -(v * y / 2) * Complex.I_sq

private theorem rotated_x_snapshots (c s : ℝ) :
    snapshot (rotationEntries .x c s) 0 = blochMatrix
      ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) 0 (2 * c * s) ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) ∧
    snapshot (rotationEntries .x c s) 1 = blochMatrix
      ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) 0 (-(2 * c * s)) (-((c : ℂ) ^ 2 - (s : ℂ) ^ 2)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [snapshot, rotationEntries, blochMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem rotated_y_snapshots (c s : ℝ) :
    snapshot (rotationEntries .y c s) 0 = blochMatrix
      ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) (-(2 * c * s)) 0 ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) ∧
    snapshot (rotationEntries .y c s) 1 = blochMatrix
      ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) (2 * c * s) 0 (-((c : ℂ) ^ 2 - (s : ℂ) ^ 2)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [snapshot, rotationEntries, blochMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
    ring

private theorem cosine_relation (t : ℝ) :
    (↑(Real.cos (t / 2)) : ℂ) ^ 2 - (↑(Real.sin (t / 2)) : ℂ) ^ 2 = Real.cos t := by
  exact_mod_cast (by
    rw [← Real.cos_two_mul', show 2 * (t / 2) = t by ring] :
      Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 = Real.cos t)

private theorem sine_relation (t : ℝ) :
    2 * (↑(Real.cos (t / 2)) : ℂ) * (↑(Real.sin (t / 2)) : ℂ) = Real.sin t := by
  have h := Real.sin_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  exact_mod_cast (calc
    2 * Real.cos (t / 2) * Real.sin (t / 2) = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by ring
    _ = Real.sin t := h.symm)

private theorem unit_relation (t : ℝ) :
    (↑(Real.cos (t / 2)) : ℂ) ^ 2 + (↑(Real.sin (t / 2)) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)

private theorem channel_from_snapshots (U : QubitMatrix) (τ x y z u v w : ℂ)
    (h₀ : snapshot U 0 = blochMatrix 1 u v w)
    (h₁ : snapshot U 1 = blochMatrix 1 (-u) (-v) (-w)) :
    measurePrepare U (blochMatrix τ x y z) =
      blochMatrix τ ((u * x + v * y + w * z) * u) ((u * x + v * y + w * z) * v)
        ((u * x + v * y + w * z) * w) := by
  rw [measurePrepare, Fin.sum_univ_two, born_eq_snapshot_trace U _ 0, born_eq_snapshot_trace U _ 1,
    h₀, h₁, trace_bloch_mul, trace_bloch_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix, smul_eq_mul] <;> ring

private theorem channel_x (t : ℝ) (τ x y z : ℂ) :
    measurePrepare (evolution .x t) (blochMatrix τ x y z) =
      blochMatrix τ 0
        ((Real.sin t * y + Real.cos t * z) * Real.sin t)
        ((Real.sin t * y + Real.cos t * z) * Real.cos t) := by
  rw [evolution_eq_rotationEntries]
  have h := rotated_x_snapshots (Real.cos (t / 2)) (Real.sin (t / 2))
  rw [unit_relation, cosine_relation, sine_relation] at h
  simpa only [zero_mul, zero_add, mul_zero] using
    channel_from_snapshots _ τ x y z 0 (Real.sin t) (Real.cos t) h.1 (by simpa only [neg_zero] using h.2)

private theorem channel_y (t : ℝ) (τ x y z : ℂ) :
    measurePrepare (evolution .y t) (blochMatrix τ x y z) =
      blochMatrix τ
        ((-(Real.sin t : ℂ) * x + Real.cos t * z) * -(Real.sin t : ℂ))
        0 ((-(Real.sin t : ℂ) * x + Real.cos t * z) * Real.cos t) := by
  rw [evolution_eq_rotationEntries]
  have h := rotated_y_snapshots (Real.cos (t / 2)) (Real.sin (t / 2))
  rw [unit_relation, cosine_relation, sine_relation] at h
  simpa only [zero_mul, add_zero, mul_zero] using
    channel_from_snapshots _ τ x y z (-(Real.sin t : ℂ)) 0 (Real.cos t) h.1
      (by simpa only [neg_zero, neg_neg] using h.2)

/-- The equally weighted average of the four physically evolved settings,
corresponding to Hamiltonians ±X/2 and ±Y/2 at time |t|. -/
noncomputable def finiteShadow (t : ℝ) (ρ : QubitMatrix) : QubitMatrix :=
  (1 / 4 : ℂ) • (measurePrepare (evolution .x t) ρ + measurePrepare (evolution .x (-t)) ρ +
    measurePrepare (evolution .y t) ρ + measurePrepare (evolution .y (-t)) ρ)

/-- The off-diagonal transmission coefficient for the four-setting average. -/
noncomputable def offRate (t : ℝ) : ℂ := (↑(Real.sin t) : ℂ) ^ 2 / 2

/-- The traceless-diagonal transmission coefficient for the four-setting average. -/
noncomputable def diagRate (t : ℝ) : ℂ := (↑(Real.cos t) : ℂ) ^ 2

/-- The Eq. (7) decomposition derived from Eq. (6) for a finite, concrete
Hamiltonian ensemble. The two signs of each axis cancel the cross terms. -/
theorem finiteShadow_eq (t : ℝ) (τ x y z : ℂ) :
    finiteShadow t (blochMatrix τ x y z) =
      blochMatrix τ (offRate t * x) (offRate t * y) (diagRate t * z) := by
  rw [finiteShadow, channel_x, channel_x, channel_y, channel_y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMatrix, offRate, diagRate, Real.sin_neg, Real.cos_neg, smul_eq_mul] <;> ring

/-- The exact zero-time specialization of Eq. (9) on the physical
forward model, retaining the diagonal and losing both coherences. -/
theorem finiteShadow_at_zero (τ x y z : ℂ) :
    finiteShadow 0 (blochMatrix τ x y z) = blochMatrix τ 0 0 z := by
  simp [finiteShadow_eq, offRate, diagRate]

end QatlibQuantumMeasurement.Papers.HamProtocol21.Transverse
