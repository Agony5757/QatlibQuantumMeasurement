module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.EntTradeoff24

/-- The copy-complexity rate `d^3 / (√k * ε^2)` for state tomography with
`k`-entangled measurements, the rate characterized up to polylogarithmic
factors in Theorem 1.1 and Theorem 1.2 of 2402.16353v1. -/
public noncomputable def copyComplexity (d k : ℕ) (eps : ℝ) : ℝ :=
  (d : ℝ) ^ 3 / (Real.sqrt (k : ℝ) * eps ^ 2)

/-- At `k = 1`, `copyComplexity` reduces to the single-copy rate `d^3/ε^2`
of Theorem 1.1 of 2402.16353v1, matching the optimal incoherent rate of [6]. -/
public theorem copyComplexity_one (d : ℕ) (eps : ℝ) :
    copyComplexity d 1 eps = (d : ℝ) ^ 3 / eps ^ 2 := by
  simp [copyComplexity, Real.sqrt_one]

/-- At `k = d^2` (with `d > 0`), `copyComplexity` reduces to the
fully-entangled rate `d^2/ε^2` of Theorem 1.1 of 2402.16353v1. -/
public theorem copyComplexity_fullyEntangled (d : ℕ) (hd : 0 < d) (eps : ℝ)
    (heps : eps ≠ 0) :
    copyComplexity d (d ^ 2) eps = (d : ℝ) ^ 2 / eps ^ 2 := by
  unfold copyComplexity
  have hsqrt : Real.sqrt ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg d)]
  rw [hsqrt]
  have hd' : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  have heps2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  have hden : (d : ℝ) * eps ^ 2 ≠ 0 := mul_ne_zero hd' heps2
  field_simp [hden, heps2]

/-- For `1 ≤ k₁ ≤ k₂`, the rate `d^3/(√k ε^2)` is nonincreasing in `k`,
the monotone entanglement-copy tradeoff between Theorem 1.1 and Theorem 1.2
of 2402.16353v1. -/
public theorem copyComplexity_antitone (d : ℕ) (eps : ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₁ : 0 < k₁) (heps : 0 < eps) :
    copyComplexity d k₂ eps ≤ copyComplexity d k₁ eps := by
  unfold copyComplexity
  have hk₁' : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have hk₂' : (0 : ℝ) < (k₂ : ℝ) := lt_of_lt_of_le hk₁' hk'
  have hsqrt : Real.sqrt (k₁ : ℝ) ≤ Real.sqrt (k₂ : ℝ) := Real.sqrt_le_sqrt hk'
  have hden : Real.sqrt (k₁ : ℝ) * eps ^ 2 ≤ Real.sqrt (k₂ : ℝ) * eps ^ 2 :=
    mul_le_mul_of_nonneg_right hsqrt (sq_nonneg eps)
  have hden₁ : 0 < Real.sqrt (k₁ : ℝ) * eps ^ 2 :=
    mul_pos (Real.sqrt_pos.2 hk₁') (pow_pos heps 2)
  have hden₂ : 0 < Real.sqrt (k₂ : ℝ) * eps ^ 2 :=
    mul_pos (Real.sqrt_pos.2 hk₂') (pow_pos heps 2)
  rw [div_le_div_iff₀ hden₂ hden₁]
  exact mul_le_mul_of_nonneg_left hden (pow_nonneg (Nat.cast_nonneg d) 3)

/-- For `1 ≤ k ≤ d^2` and `d > 0`, the rate is sandwiched between the
fully-entangled rate `d^2/ε^2` and the single-copy rate `d^3/ε^2`,
the interpolation statement of Theorem 1.1 and Theorem 1.2 of
2402.16353v1. -/
public theorem copyComplexity_bounds (d k : ℕ) (eps : ℝ)
    (hd : 0 < d) (hk₁ : 1 ≤ k) (hk₂ : k ≤ d ^ 2) (heps : 0 < eps) :
    (d : ℝ) ^ 2 / eps ^ 2 ≤ copyComplexity d k eps ∧
      copyComplexity d k eps ≤ (d : ℝ) ^ 3 / eps ^ 2 := by
  constructor
  · have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk₁
    have h := copyComplexity_antitone d eps hk₂ hkpos heps
    rw [copyComplexity_fullyEntangled d hd eps (ne_of_gt heps)] at h
    exact h
  · have h := copyComplexity_antitone d eps hk₁ Nat.zero_lt_one heps
    rw [copyComplexity_one d eps] at h
    exact h

/-- Multiplying the rate by `√k` recovers the single-copy scale
`d^3/ε^2`: `√k * n_k(d,ε) = d^3/ε^2`, the invariant form of the
interpolation in Theorem 1.1 of 2402.16353v1. -/
public theorem sqrt_mul_copyComplexity (d k : ℕ) (eps : ℝ)
    (hk : 0 < k) (heps : eps ≠ 0) :
    Real.sqrt (k : ℝ) * copyComplexity d k eps = (d : ℝ) ^ 3 / eps ^ 2 := by
  unfold copyComplexity
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk')
  have heps2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  have hden : Real.sqrt (k : ℝ) * eps ^ 2 ≠ 0 := mul_ne_zero hsqrt heps2
  field_simp [hden, heps2]

/-- For `d > 0`, `k > 0`, and `ε > 0`, the rate `d^3/(√k ε^2)` is
positive. -/
public theorem copyComplexity_pos (d k : ℕ) (eps : ℝ)
    (hd : 0 < d) (hk : 0 < k) (heps : 0 < eps) :
    0 < copyComplexity d k eps := by
  unfold copyComplexity
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact div_pos (pow_pos hd' 3)
    (mul_pos (Real.sqrt_pos.2 hk') (pow_pos heps 2))

/-- The speedup over single-copy tomography is exactly `√k`:
`n₁(d,ε) / n_k(d,ε) = √k` for the rates of Theorem 1.1 of 2402.16353v1. -/
public theorem copyComplexity_ratio (d k : ℕ) (eps : ℝ)
    (hd : 0 < d) (hk : 0 < k) (heps : 0 < eps) :
    copyComplexity d 1 eps / copyComplexity d k eps = Real.sqrt (k : ℝ) := by
  have hkpos : copyComplexity d k eps ≠ 0 :=
    ne_of_gt (copyComplexity_pos d k eps hd hk heps)
  rw [copyComplexity_one d eps,
    ← sqrt_mul_copyComplexity d k eps hk (ne_of_gt heps)]
  field_simp [hkpos]

end QatlibQuantumMeasurement.Papers.EntTradeoff24

end
