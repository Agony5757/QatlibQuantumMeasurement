module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- Weighted Cauchy–Schwarz inequality for a finite family with nonnegative
weights. This is Cauchy–Schwarz for the semi-inner product
`⟨a, b⟩ = ∑ i, p i * a i * b i`. -/
theorem weighted_cauchy_schwarz {ι : Type*} [Fintype ι] (p a b : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * a i * b i) ^ 2 ≤ (∑ i, p i * (a i) ^ 2) * (∑ i, p i * (b i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (p i) * a i) (fun i => Real.sqrt (p i) * b i)
  have hprod : (∑ i, (Real.sqrt (p i) * a i) * (Real.sqrt (p i) * b i))
      = ∑ i, p i * a i * b i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
    calc (Real.sqrt (p i) * a i) * (Real.sqrt (p i) * b i)
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (a i * b i) := by ring
      _ = p i * a i * b i := by
        rw [hsq]
        ring
  have hsqA : (∑ i, (Real.sqrt (p i) * a i) ^ 2) = ∑ i, p i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
    calc (Real.sqrt (p i) * a i) ^ 2
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (a i) ^ 2 := by ring
      _ = p i * (a i) ^ 2 := by
        rw [hsq]
  have hsqB : (∑ i, (Real.sqrt (p i) * b i) ^ 2) = ∑ i, p i * (b i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
    calc (Real.sqrt (p i) * b i) ^ 2
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (b i) ^ 2 := by ring
      _ = p i * (b i) ^ 2 := by
        rw [hsq]
  rw [hprod, hsqA, hsqB] at h
  exact h

/-- **Scalar finite Cramér–Rao bound, undivided form.** If `p` is a
nonnegative weight family, `v` an estimator of the real parameter `θ`, `score`
the score `∂_θ log p` at `θ`, and the differentiated unbiasedness (moment)
identity `∑ i, p i * (v i - θ) * score i = 1` holds, then the mean squared
error `∑ i, p i * (v i - θ) ^ 2` and the Fisher information
`∑ i, p i * (score i) ^ 2` satisfy `1 ≤ MSE * I`. No division is performed,
so positivity of the Fisher information is not needed. -/
theorem scalar_cramer_rao_undivided {ι : Type*} [Fintype ι]
    (p v score : ι → ℝ) (θ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmoment : ∑ i, p i * (v i - θ) * score i = 1) :
    1 ≤ (∑ i, p i * (v i - θ) ^ 2) * (∑ i, p i * (score i) ^ 2) := by
  have h := weighted_cauchy_schwarz p (fun i => v i - θ) score hp
  rw [hmoment] at h
  simpa using h

/-- **Scalar finite Cramér–Rao bound.** With strictly positive Fisher
information `I = ∑ i, p i * (score i) ^ 2`, the undivided bound of
`scalar_cramer_rao_undivided` gives `1 / I ≤ ∑ i, p i * (v i - θ) ^ 2`. -/
theorem scalar_cramer_rao {ι : Type*} [Fintype ι]
    (p v score : ι → ℝ) (θ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmoment : ∑ i, p i * (v i - θ) * score i = 1)
    (hI : 0 < ∑ i, p i * (score i) ^ 2) :
    1 / (∑ i, p i * (score i) ^ 2) ≤ ∑ i, p i * (v i - θ) ^ 2 := by
  have h := scalar_cramer_rao_undivided p v score θ hp hmoment
  exact (div_le_iff₀ hI).mpr h

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
