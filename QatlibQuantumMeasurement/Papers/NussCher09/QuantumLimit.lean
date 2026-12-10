module

public import QatlibQuantumMeasurement.Papers.NussCher09.ClassicalLimit
public import QatlibQuantumMeasurement.Papers.NussCher09.OperatorMoment

@[expose] public section

open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.NussCher09

universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Equal-prior probability of error for a projection test on tensor copies of two states. -/
noncomputable def projectionRisk (ρ σ : Matrix I I ℂ) (n : ℕ)
    (P : Matrix (CopyIndex I n) (CopyIndex I n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((Matrix.trace (tensorCopies ρ n * P)).re +
    (Matrix.trace (tensorCopies σ n * (1 - P))).re)

set_option maxHeartbeats 500000 in
/-- The quantum Chernoff lower bound, Theorem 2.2. For every sequence of
projection tests the lower limit of the normalized logarithmic risk is at least
the logarithm of the infimum of the trace of the operator powers. The
extended-real convention includes zero error. -/
theorem symmetric_chernoff_lower
    (ρ σ : {A : Matrix I I ℂ // A.PosSemidef ∧ A.trace = 1})
    (P : (n : ℕ) → Matrix (CopyIndex I n) (CopyIndex I n) ℂ)
    (hP : ∀ n, (P n)ᴴ = P n) (hPP : ∀ n, P n * P n = P n) :
    ENNReal.log (ENNReal.ofReal (sInf
      ((fun s : ℝ => (Matrix.trace ((ρ : Matrix I I ℂ) ^ (1 - s) *
        (σ : Matrix I I ℂ) ^ s)).re) '' Icc 0 1))) ≤
      liminf (fun n => logRiskRate (projectionRisk ρ σ n (P n)) n) atTop := by
  let U : Matrix I I ℂ := star (ρ.prop.1.isHermitian.eigenvectorUnitary : Matrix I I ℂ) *
    (σ.prop.1.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  let p := fun ij : I × I => ρ.prop.1.isHermitian.eigenvalues ij.1 * Complex.normSq (U ij.1 ij.2)
  let q := fun ij : I × I => σ.prop.1.isHermitian.eigenvalues ij.2 * Complex.normSq (U ij.1 ij.2)
  have hp (ij : I × I) : 0 ≤ p ij := mul_nonneg (ρ.prop.1.eigenvalues_nonneg _) (Complex.normSq_nonneg _)
  have hq (ij : I × I) : 0 ≤ q ij := mul_nonneg (σ.prop.1.eigenvalues_nonneg _) (Complex.normSq_nonneg _)
  have hmoment : chernoffMass p q '' Icc 0 1 =
      (fun s : ℝ => (Matrix.trace ((ρ : Matrix I I ℂ) ^ (1 - s) * (σ : Matrix I I ℂ) ^ s)).re) '' Icc 0 1 := by
    apply Set.image_congr
    intro s hs
    have h := congrArg Complex.re (chernoff_moment_eq_operator_trace (I := I)
      (ρ : Matrix I I ℂ) (σ : Matrix I I ℂ) ρ.prop.1 σ.prop.1 s hs.1 hs.2)
    simpa only [Complex.ofReal_re, chernoffMass, Fintype.sum_prod_type, p, q, U] using h
  have hclassical := finite_chernoff_extended p q hp hq (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hmoment] at hclassical
  rw [← hclassical.liminf_eq]
  have hcompare (n : ℕ) : (1 / 4 : ℝ) * productOverlap p q n ≤ projectionRisk ρ σ n (P n) :=
    projection_error_ge_product_overlap (I := I) (ρ : Matrix I I ℂ) (σ : Matrix I I ℂ)
      ρ.prop.1 σ.prop.1 n (P n) (hP n) (hPP n)
  exact liminf_le_liminf (Eventually.of_forall fun n => logRiskRate_mono (hcompare n) n)

end QatlibQuantumMeasurement.Papers.NussCher09
