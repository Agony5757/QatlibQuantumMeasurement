module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.DetectorNoise26

open Matrix

/-- The depolarizing channel of Sec. II, Eq. (5), on `d × d` complex matrices:
`ρ ↦ (1 - p) ρ + (p / d) 1`.  For an `n`-qubit register, `d = 2^n`. -/
noncomputable def depol (p : ℝ) (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / (d : ℝ)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Exact depolarized Born weight.  For arbitrary complex `d × d` matrices `ρ` and `E`,
`Re tr (E ((1 - p) ρ + (p / d) 1)) = (1 - p) Re tr (E ρ) + (p / d) Re tr E`.
No positivity of `ρ` or `E` is used. -/
theorem bornWeight_depol (p : ℝ) (d : ℕ) (ρ E : Matrix (Fin d) (Fin d) ℂ) :
    ((E * depol p d ρ).trace).re
      = (1 - p) * ((E * ρ).trace).re + (p / (d : ℝ)) * (E.trace).re := by
  have h : (E * depol p d ρ).trace
      = ((1 - p : ℝ) : ℂ) * (E * ρ).trace + ((p / (d : ℝ)) : ℂ) * E.trace := by
    unfold depol
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
  have hcast : (p : ℂ) / ((d : ℝ) : ℂ) = ((p / (d : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_div p d).symm
  rw [h, hcast, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Outcome floor.  If `p ≤ 1` and the Born weight `Re tr (E ρ)` is
nonnegative, then the depolarized Born weight is at least `(p / d) Re tr E`.
This is the finite-dimensional content of Sec. IV, Eq. (22), with `Re tr E` in the
role of `τ_γ`. -/
theorem bornWeight_depol_lower {p : ℝ} (hp1 : p ≤ 1)
    {d : ℕ} (ρ E : Matrix (Fin d) (Fin d) ℂ)
    (hEP : 0 ≤ ((E * ρ).trace).re) :
    (p / (d : ℝ)) * (E.trace).re ≤ ((E * depol p d ρ).trace).re := by
  rw [bornWeight_depol]
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ (1 - p) * ((E * ρ).trace).re := mul_nonneg h1 hEP
  linarith

/-- Qubit specialization of the outcome floor: for `d = 2^n`,
`(p / 2^n) Re tr E ≤ Re tr (E (Edepol ρ))`, the `τ_γ p / 2^n` form of
Sec. IV, Eq. (22). -/
theorem bornWeight_depol_lower_qubit {p : ℝ} (hp1 : p ≤ 1) (n : ℕ)
    (ρ E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hEP : 0 ≤ ((E * ρ).trace).re) :
    (p / (2 : ℝ) ^ n) * (E.trace).re
      ≤ ((E * depol p (2 ^ n) ρ).trace).re := by
  have h := bornWeight_depol_lower (d := 2 ^ n) hp1 ρ E hEP
  simpa [Nat.cast_pow] using h

/-- The linear depolarizing action on a POVM effect, including the effect
trace in the identity contribution. -/
noncomputable def depolEffect (p : ℝ) (d : ℕ) (E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 - p : ℝ) : ℂ) • E + (((p / (d : ℝ)) : ℂ) * E.trace) • 1

/-- Applying depolarization to the effect gives the same Born weight as
applying it to the normalized state. -/
theorem bornWeight_depolEffect (p : ℝ) (d : ℕ) (ρ E : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.trace = 1) :
    (depolEffect p d E * ρ).trace.re = (E * depol p d ρ).trace.re := by
  have hleft : (depolEffect p d E * ρ).trace =
      ((1 - p : ℝ) : ℂ) * (E * ρ).trace + (((p / (d : ℝ)) : ℂ) * E.trace) := by
    rw [depolEffect, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ]
    simp only [smul_eq_mul, mul_one]
  have hright : (E * depol p d ρ).trace =
      ((1 - p : ℝ) : ℂ) * (E * ρ).trace + (((p / (d : ℝ)) : ℂ) * E.trace) := by
    rw [depol, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
  rw [hleft, hright]

/-- The detector's depolarized POVM effect obeys the probability floor
in Eq. (22) on a normalized n-qubit state. -/
theorem noisyEffect_floor {p : ℝ} (hp1 : p ≤ 1) (n : ℕ)
    (ρ E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : ρ.trace = 1)
    (hBorn : 0 ≤ (E * ρ).trace.re) :
    (p / (2 : ℝ) ^ n) * E.trace.re ≤ (depolEffect p (2 ^ n) E * ρ).trace.re := by
  rw [bornWeight_depolEffect p (2 ^ n) ρ E hρ]
  exact bornWeight_depol_lower_qubit hp1 n ρ E hBorn

end QatlibQuantumMeasurement.Papers.DetectorNoise26
