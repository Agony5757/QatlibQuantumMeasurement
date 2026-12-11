module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Rehacek13

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reduced Fisher matrix of Eq. (2.6). -/
noncomputable def fisherMatrix (p : I → ℝ) (q : ℝ) : Matrix I I ℝ :=
  fun i j => (if i = j then (p i)⁻¹ else 0) + q⁻¹

/-- Multinomial covariance matrix in the reduced coordinates. -/
noncomputable def covarianceMatrix (p : I → ℝ) : Matrix I I ℝ :=
  fun i j => (if i = j then p i else 0) - p i * p j

/-- Eq. (2.6): the reduced Fisher matrix and the multinomial covariance
matrix multiply to the identity in the given order. -/
theorem fisherMatrix_mul_covarianceMatrix (p : I → ℝ) (q : ℝ)
    (hp : ∀ i, 0 < p i) (hq : 0 < q) (hsum : (∑ i, p i) + q = 1) :
    fisherMatrix p q * covarianceMatrix p = 1 := by
  ext i j
  change (∑ k, ((if i = k then (p i)⁻¹ else 0) + q⁻¹) *
      ((if k = j then p k else 0) - p k * p j)) = (if i = j then 1 else 0)
  have hpi : p i ≠ 0 := ne_of_gt (hp i)
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hsum' : (∑ k, p k) = 1 - q := by linarith
  have hA : (∑ k, (if i = k then (p i)⁻¹ else 0) *
      (if k = j then p k else 0)) = (if i = j then (1 : ℝ) else 0) := by
    by_cases hij : i = j
    · subst j
      rw [Finset.sum_eq_single i
        (fun k _ hk => by simp [hk, Ne.symm hk])
        (fun h => absurd (Finset.mem_univ i) h)]
      simpa using inv_mul_cancel₀ hpi
    · rw [Finset.sum_eq_single j
        (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp [hij]
  have hB : (∑ k, (if i = k then (p i)⁻¹ else 0) * (p k * p j)) = p j := by
    rw [Finset.sum_eq_single i
      (fun k _ hk => by simp [Ne.symm hk])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [ite_eq_left rfl, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hC : (∑ k, q⁻¹ * (if k = j then p k else 0)) = q⁻¹ * p j := by
    rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single j
      (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ j) h)]
    rw [ite_eq_left rfl]
  have hD : (∑ k, q⁻¹ * (p k * p j)) = q⁻¹ * (p j * (1 - q)) := by
    rw [← Finset.mul_sum]
    have hpp : (∑ k, p k * p j) = p j * (1 - q) := by
      rw [← Finset.sum_mul, hsum']
      ring
    rw [hpp]
  have hterm : ∀ k ∈ (Finset.univ : Finset I),
      ((if i = k then (p i)⁻¹ else 0) + q⁻¹) *
        ((if k = j then p k else 0) - p k * p j)
      = ((if i = k then (p i)⁻¹ else 0) * (if k = j then p k else 0)
          - (if i = k then (p i)⁻¹ else 0) * (p k * p j))
        + (q⁻¹ * (if k = j then p k else 0) - q⁻¹ * (p k * p j)) := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hB, hC, hD]
  have hq' : q⁻¹ * p j - q⁻¹ * (p j * (1 - q)) = p j := by
    field_simp
    ring
  rw [hq']
  by_cases hij : i = j <;> simp [hij]

end QatlibQuantumMeasurement.Papers.Rehacek13
