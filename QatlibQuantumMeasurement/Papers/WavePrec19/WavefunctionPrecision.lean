module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Precision limits of direct wavefunction tomography

Algebraic core of arXiv:1911.07674v1 (Nguyen and Choi, *Ultimate precision of
direct tomography of wave functions*).  The file records the complex phase of the
post-selected pointer (Eq. (8)), the optimal weak-value means (Eqs. (10)-(12)),
the NOON-state means and their error propagation (Eqs. (17)-(20)), the Fisher
information of the Ramsey measurement with the Cramer-Rao comparison, the
Heisenberg-limit variance of the Dicke scheme (Eqs. (30), (34), (35)), and the
time-reversal involution of Eq. (36).

The complex phase `phi = phi1 + i phi2` is represented by the real pair
`(p1, p2) = (Re phi, Im phi)`; all statements are real-algebraic.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WavePrec19

/-! ## Phase of the post-selected pointer (Eq. (8)) -/

/-- Cosine of the half phase `cos(phi/2) = alpha/sqrt(alpha^2 + beta^2)`, Eq. (8). -/
public noncomputable def cosHalfPhase (a b : ℝ) : ℝ :=
  a / Real.sqrt (a ^ 2 + b ^ 2)

/-- Sine of the half phase `sin(phi/2) = beta/sqrt(alpha^2 + beta^2)`, Eq. (8). -/
public noncomputable def sinHalfPhase (a b : ℝ) : ℝ :=
  b / Real.sqrt (a ^ 2 + b ^ 2)

/-- Eq. (8): for `alpha^2 + beta^2 > 0` the half-phase components satisfy
`cos^2(phi/2) + sin^2(phi/2) = 1`. -/
public theorem cosHalfPhase_sq_add_sinHalfPhase_sq (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    cosHalfPhase a b ^ 2 + sinHalfPhase a b ^ 2 = 1 := by
  have hs : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt h)
  unfold cosHalfPhase sinHalfPhase
  simp only [div_pow]
  rw [← add_div, hs]
  exact div_self (ne_of_gt h)

/-! ## Optimal weak-value means (Eqs. (10)-(12)) -/

/-- Denominator `cosh(phi2) + sinh(phi2) K_in` of Eqs. (10) and (11). -/
public noncomputable def pointerNorm (p2 kin : ℝ) : ℝ :=
  Real.cosh p2 + Real.sinh p2 * kin

/-- First component `(K1)_f` of the rotated mean vector, Eq. (10). -/
public noncomputable def k1Mean (p1 p2 k1in k2in kin : ℝ) : ℝ :=
  (Real.cos p1 * k1in - Real.sin p1 * k2in) / pointerNorm p2 kin

/-- Second component `(K2)_f` of the rotated mean vector, Eq. (10). -/
public noncomputable def k2Mean (p1 p2 k1in k2in kin : ℝ) : ℝ :=
  (Real.sin p1 * k1in + Real.cos p1 * k2in) / pointerNorm p2 kin

/-- Mean `K_f` of the coupling generator, Eq. (11). -/
public noncomputable def kMean (p2 kin : ℝ) : ℝ :=
  (Real.sinh p2 + Real.cosh p2 * kin) / pointerNorm p2 kin

/-- `tanh(phi2) = sinh(phi2)/cosh(phi2)`, the value in Eq. (12). -/
public noncomputable def tanhPhase (p2 : ℝ) : ℝ :=
  Real.sinh p2 / Real.cosh p2

/-- Eq. (12): with `K2_in = K_in = 0` the first mean becomes
`cos(phi1) / cosh(phi2) * K1_in`. -/
public theorem k1Mean_optimal (p1 p2 k1 : ℝ) :
    k1Mean p1 p2 k1 0 0 = Real.cos p1 / Real.cosh p2 * k1 := by
  unfold k1Mean pointerNorm
  simp only [mul_zero, sub_zero, add_zero]
  ring

/-- Eq. (10), second row: with `K2_in = K_in = 0` the orthogonal component
becomes `sin(phi1) / cosh(phi2) * K1_in`. -/
public theorem k2Mean_optimal (p1 p2 k1 : ℝ) :
    k2Mean p1 p2 k1 0 0 = Real.sin p1 / Real.cosh p2 * k1 := by
  unfold k2Mean pointerNorm
  simp only [mul_zero, add_zero]
  ring

/-- Eq. (12): with `K2_in = K_in = 0` the generator mean is `tanh(phi2)`. -/
public theorem kMean_optimal (p2 : ℝ) :
    kMean p2 0 = tanhPhase p2 := by
  unfold kMean pointerNorm tanhPhase
  simp only [mul_zero, add_zero]

/-! ## NOON-state means and error propagation (Eqs. (17)-(20)) -/

/-- Eq. (17): `M1 = cos(N phi1) / cosh(N phi2)`. -/
public noncomputable def noonM1 (N p1 p2 : ℝ) : ℝ :=
  Real.cos (N * p1) / Real.cosh (N * p2)

/-- Eq. (18): `M2 = tanh(N phi2) = sinh(N phi2)/cosh(N phi2)`. -/
public noncomputable def noonM2 (N p2 : ℝ) : ℝ :=
  Real.sinh (N * p2) / Real.cosh (N * p2)

/-- Eq. (18): the variance of `M2` is `sech^2(N phi2) = 1/cosh^2(N phi2)`. -/
public theorem noonM2_variance (N p2 : ℝ) :
    1 - noonM2 N p2 ^ 2 = 1 / Real.cosh (N * p2) ^ 2 := by
  unfold noonM2
  have hc : Real.cosh (N * p2) ≠ 0 := (Real.cosh_pos (N * p2)).ne'
  have hc2 : Real.cosh (N * p2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc, hc2]
  nlinarith [Real.cosh_sq_sub_sinh_sq (N * p2)]

/-- Partial derivative `d M1 / d phi1 = -N sin(N phi1)/cosh(N phi2)`, from Eq. (17). -/
public noncomputable def noonDM1Dp1 (N p1 p2 : ℝ) : ℝ :=
  -(N * Real.sin (N * p1)) / Real.cosh (N * p2)

/-- Partial derivative `d M1 / d phi2 = -N cos(N phi1) sinh(N phi2)/cosh^2(N phi2)`. -/
public noncomputable def noonDM1Dp2 (N p1 p2 : ℝ) : ℝ :=
  -(N * Real.cos (N * p1) * Real.sinh (N * p2)) / Real.cosh (N * p2) ^ 2

/-- Partial derivative `d M2 / d phi2 = N/cosh^2(N phi2)`, from Eq. (18). -/
public noncomputable def noonDM2Dp2 (N p2 : ℝ) : ℝ :=
  N / Real.cosh (N * p2) ^ 2

/-- Eq. (20): the common precision `(Delta phi1)^2 = (Delta phi2)^2 =
cosh^2(N phi2)/N^2`. -/
public noncomputable def noonVariance (N p2 : ℝ) : ℝ :=
  Real.cosh (N * p2) ^ 2 / N ^ 2

/-- Eq. (19) for `M2`: the covariance entry `C22 = cosh^2(N phi2)/N^2` reproduces
the variance `1 - M2^2 = 1/cosh^2(N phi2)` of Eq. (18). -/
public theorem noon_error_propagation_phi2 (N p2 : ℝ) (hN : N ≠ 0) :
    noonDM2Dp2 N p2 ^ 2 * noonVariance N p2 = 1 - noonM2 N p2 ^ 2 := by
  rw [noonM2_variance]
  unfold noonDM2Dp2 noonVariance
  have hc : Real.cosh (N * p2) ≠ 0 := (Real.cosh_pos (N * p2)).ne'
  have hc2 : Real.cosh (N * p2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  field_simp [hN, hN2, hc, hc2]

/-- Eq. (19) for `M1`: the same diagonal covariance entry `C11 = C22 =
cosh^2(N phi2)/N^2` reproduces the variance `1 - M1^2`, which is the inversion
leading to Eq. (20). -/
public theorem noon_error_propagation_phi1 (N p1 p2 : ℝ) (hN : N ≠ 0) :
    noonDM1Dp1 N p1 p2 ^ 2 * noonVariance N p2 +
        noonDM1Dp2 N p1 p2 ^ 2 * noonVariance N p2 = 1 - noonM1 N p1 p2 ^ 2 := by
  unfold noonDM1Dp1 noonDM1Dp2 noonVariance noonM1
  have hc : Real.cosh (N * p2) ≠ 0 := (Real.cosh_pos (N * p2)).ne'
  have hc2 : Real.cosh (N * p2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : Real.cosh (N * p2) ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  field_simp [hN, hN2, hc, hc2, hc4]
  nlinarith [Real.sin_sq_add_cos_sq (N * p1), Real.cosh_sq_sub_sinh_sq (N * p2)]

/-- Eq. (20) at the optimal condition `N phi2 -> 0`: the precision is `1/N^2`. -/
public theorem noonVariance_at_zero (N : ℝ) :
    noonVariance N 0 = 1 / N ^ 2 := by
  unfold noonVariance
  rw [mul_zero, Real.cosh_zero]
  ring

/-! ## Fisher information and the Cramer-Rao comparison -/

/-- Fisher information of a binary measurement with outcome probability `p` and
score `dp`, Appendix A. -/
public noncomputable def fisherBinary (p dp : ℝ) : ℝ :=
  dp ^ 2 / (p * (1 - p))

/-- Appendix A: the Fisher information written as a sum over the two outcomes. -/
public theorem fisherBinary_eq_sum (p dp : ℝ) (hp : p ≠ 0) (hq : 1 - p ≠ 0) :
    dp ^ 2 / p + dp ^ 2 / (1 - p) = fisherBinary p dp := by
  unfold fisherBinary
  have hpq : p * (1 - p) ≠ 0 := mul_ne_zero hp hq
  field_simp [hp, hq, hpq]
  ring

/-- Appendix A: the Ramsey measurement with `p = (1 + cos phi1)/2` and score
`dp = -sin phi1/2` has unit Fisher information, `F = 1`. -/
public theorem fisherBinary_phase (p1 : ℝ) (h : Real.sin p1 ≠ 0) :
    fisherBinary ((1 + Real.cos p1) / 2) (-(Real.sin p1) / 2) = 1 := by
  unfold fisherBinary
  have hnum : (-(Real.sin p1) / 2) ^ 2 = (Real.sin p1) ^ 2 / 4 := by ring
  have hden : ((1 + Real.cos p1) / 2) * (1 - (1 + Real.cos p1) / 2) =
      (Real.sin p1) ^ 2 / 4 := by
    nlinarith [Real.sin_sq_add_cos_sq p1]
  rw [hnum, hden]
  exact div_self (div_ne_zero (pow_ne_zero 2 h) (by norm_num))

/-! ## Heisenberg-limit variance of the Dicke scheme (Eqs. (30), (34), (35)) -/

/-- Eqs. (30) and (34): the optimal variance `2/(N(N+2))` of either quadrature. -/
public noncomputable def heisenbergVariance (N : ℝ) : ℝ :=
  2 / (N * (N + 2))

/-- Eq. (30) in terms of `j = N/2`: `2/(N(N+2)) = 1/(2 j (j+1))`. -/
public theorem heisenbergVariance_eq_spin (j : ℝ) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    heisenbergVariance (2 * j) = 1 / (2 * j * (j + 1)) := by
  unfold heisenbergVariance
  have hden : 2 * j * (2 * j + 2) = 4 * (j * (j + 1)) := by ring
  rw [hden]
  have h4 : (4 : ℝ) * (j * (j + 1)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (mul_ne_zero hj hj1)
  have h2 : (2 : ℝ) * j * (j + 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hj) hj1
  field_simp [h4, h2]
  ring

/-- Eq. (35): the reciprocal variance `(Delta phi1)^{-2}` at `phi2 = 0`. -/
public noncomputable def eq35Precision (j p1 : ℝ) : ℝ :=
  8 * j * (j + 1) / ((j ^ 2 + j - 2) * Real.tan p1 ^ 2 + 4)

/-- Eq. (35) at `phi1 = 0`: `8 j (j+1)/4 = 2 j (j+1)`. -/
public theorem eq35Precision_zero_value (j : ℝ) :
    eq35Precision j 0 = 2 * (j * (j + 1)) := by
  unfold eq35Precision
  rw [Real.tan_zero]
  ring

/-- Eqs. (34) and (35): at `phi1 = 0` the reciprocal of Eq. (35) equals the
Heisenberg-limit variance `2/(N(N+2))` with `N = 2j`. -/
public theorem eq35Precision_zero (j : ℝ) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    1 / eq35Precision j 0 = heisenbergVariance (2 * j) := by
  rw [eq35Precision_zero_value, heisenbergVariance_eq_spin j hj hj1]
  congr 1
  ring

/-- Eq. (34) versus the Cramer-Rao bound: `2/(N(N+2)) < 1/N`, the standard
quantum limit obtained with unit Fisher information (Appendix A). -/
public theorem heisenbergVariance_lt_sql (N : ℝ) (hN : 0 < N) :
    heisenbergVariance N < 1 / N := by
  unfold heisenbergVariance
  have hN2 : 0 < N + 2 := by linarith
  have hden : 0 < N * (N + 2) := mul_pos hN hN2
  rw [div_lt_iff₀ hden]
  have h : (1 / N) * (N * (N + 2)) = N + 2 := by
    rw [one_div, inv_mul_cancel_left₀ (ne_of_gt hN)]
  rw [h]
  linarith

/-! ## Time-reversal ensemble (Eq. (36)) -/

/-- Eq. (36): the time-reversed wavefunction on a basis invariant under time reversal. -/
public noncomputable def timeReversal {ι : Type*} (psi : ι → ℂ) : ι → ℂ :=
  fun x => star (psi x)

/-- Eq. (36): time reversal is an involution, `T^2 = 1`. -/
public theorem timeReversal_involutive {ι : Type*} (psi : ι → ℂ) :
    timeReversal (timeReversal psi) = psi := by
  funext x
  simp [timeReversal]

end QatlibQuantumMeasurement.Papers.WavePrec19
