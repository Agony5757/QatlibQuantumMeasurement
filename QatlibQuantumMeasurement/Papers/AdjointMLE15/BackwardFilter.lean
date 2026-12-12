module

public import QatlibQuantumMeasurement.Papers.ReservoirQST20.ReservoirReadout

/-!
# Normalized adjoint records and independent likelihoods

Equations (4)–(5) of arXiv:1510.01726v1. Each list element is the family
of Kraus operators selected by one observation. Lists run forward in time.
Only the normalization uses a positive-trace hypothesis. The likelihood
before normalization also covers impossible records.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QatlibQuantumMeasurement.Papers.AdjointMLE15

open QatlibQuantumMeasurement.Papers.ReservoirQST20

/-- Matrices on the system Hilbert space. -/
public abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- One outcome-specific completely positive operation per time step. -/
public abbrev Record (d k : ℕ) := List (Fin k → Op d)

variable {d k : ℕ}

/-- Forward propagation with the observed sequence of unnormalized operations. -/
public noncomputable def forward : Record d k → Op d → Op d
  | [], ρ => ρ
  | K :: tail, ρ => forward tail (reservoirOutput K ρ)

/-- The unnormalized adjoint filter, initialized with the identity. -/
public noncomputable def raw : Record d k → Op d
  | [] => 1
  | K :: tail => inputEffect K (raw tail)

/-- The full forward trace equals the Born pairing with a record-dependent effect. -/
public theorem forward_trace (r : Record d k) (ρ : Op d) :
    (forward r ρ).trace = (ρ * raw r).trace := by
  induction r generalizing ρ with
  | nil => simp [forward, raw]
  | cons K tail ih => rw [forward, ih, readout_eq_trace, raw]

/-- A single backward step divides its result by the real trace. -/
public noncomputable def normalize (E : Op d) : Op d :=
  ((E.trace.re)⁻¹ : ℝ) • E

/-- The normalized backward recursion, with terminal value I as in Eq. (4). -/
public noncomputable def effect : Record d k → Op d
  | [] => 1
  | K :: tail => normalize (inputEffect K (effect tail))

/-- Each record contributes its own product of backward normalizers. -/
public noncomputable def weight : Record d k → ℝ
  | [] => 1
  | K :: tail => weight tail * (inputEffect K (effect tail)).trace.re

/-- All divisions used by the normalized filter have positive denominators. -/
public def supported : Record d k → Prop
  | [] => True
  | K :: tail => supported tail ∧ 0 < (inputEffect K (effect tail)).trace.re

/-- Every backward effect is positive semidefinite, even for a zero-weight record. -/
public theorem effect_psd (r : Record d k) : (effect r).PosSemidef := by
  induction r with
  | nil => exact Matrix.PosSemidef.one
  | cons K tail ih =>
    have hp := inputEffect_posSemidef K ih
    exact hp.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hp.trace_nonneg).1)

/-- The nonempty normalized record has trace one. The terminal identity is
excluded because its trace is the dimension. -/
public theorem effect_trace (K : Fin k → Op d) (tail : Record d k)
    (h : supported (K :: tail)) : (effect (K :: tail)).trace = 1 := by
  have hpos := (show supported tail ∧ 0 < (inputEffect K (effect tail)).trace.re from h).2
  have hp := inputEffect_posSemidef K (effect_psd tail)
  have hreal : (inputEffect K (effect tail)).trace =
      ((inputEffect K (effect tail)).trace.re : ℂ) := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [effect, normalize, Matrix.trace_smul, Complex.real_smul]
  exact (congrArg (fun z : ℂ => ((inputEffect K (effect tail)).trace.re⁻¹ : ℝ) * z) hreal).trans
    (by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one])

/-- A supported record gives a strictly positive factor independent of the initial state. -/
public theorem weight_pos (r : Record d k) (h : supported r) : 0 < weight r := by
  induction r with
  | nil => exact zero_lt_one
  | cons K tail ih =>
    rw [supported] at h
    exact mul_pos (ih h.1) h.2

/-- Kraus pullback commutes with a real scale on the future effect. -/
public theorem pull_scale (K : Fin k → Op d) (a : ℝ) (E : Op d) :
    inputEffect K (a • E) = a • inputEffect K E := by
  simp only [inputEffect, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The raw adjoint product factors into the accumulated weight and the
normalized filter for every supported sequence, of arbitrary length. -/
public theorem raw_factor (r : Record d k) (h : supported r) :
    raw r = weight r • effect r := by
  induction r with
  | nil => simp [raw, weight, effect]
  | cons K tail ih =>
    rw [supported] at h
    rw [raw, ih h.1, pull_scale, weight, effect, normalize, smul_smul,
      mul_assoc, mul_inv_cancel₀ h.2.ne', mul_one]

/-- The probability assigned to a single trajectory uses just its effect
and a scalar independent of the varied initial state. -/
public theorem record_probability (r : Record d k) (h : supported r) (ρ : Op d) :
    (forward r ρ).trace.re = weight r * (ρ * effect r).trace.re := by
  rw [forward_trace, raw_factor r h, Matrix.mul_smul, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re]

/-- Equation (5) for independent records of possibly different lengths. -/
public theorem joint_likelihood {n : ℕ} (r : Fin n → Record d k)
    (h : ∀ i, supported (r i)) (ρ : Op d) :
    (∏ i, (forward (r i) ρ).trace.re) =
      (∏ i, weight (r i)) * ∏ i, (ρ * effect (r i)).trace.re := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => record_probability _ (h i) ρ

end QatlibQuantumMeasurement.Papers.AdjointMLE15
