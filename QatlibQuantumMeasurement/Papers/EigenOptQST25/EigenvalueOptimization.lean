module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Same-eigenbasis reconstruction and the printed update

The cost identities in arXiv:2501.07404v1 use actual spectral matrices and
measurement ket expectations. The trace calculation uses the six printed
coefficients of Eq. (3) and the plus sign in step 3. -/

@[expose] public section

open scoped ComplexOrder Matrix

namespace QatlibQuantumMeasurement.Papers.EigenOptQST25

variable {d : ℕ} {J : Type*} [Fintype J]

/-- The spectral matrix using the columns of `U` as eigenvectors. -/
public def spectralMatrix (U : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ

/-- The Born expectation of a measurement ket in the given matrix. -/
public def bornWeight (ρ : Matrix (Fin d) (Fin d) ℂ) (m : Fin d → ℂ) : ℝ :=
  (star m ⬝ᵥ (ρ *ᵥ m)).re

/-- The squared absolute value of the overlap between a basis column and a ket. -/
public def overlapWeight (U : Matrix (Fin d) (Fin d) ℂ) (m : Fin d → ℂ) (i : Fin d) : ℝ :=
  Complex.normSq ((Uᴴ *ᵥ m) i)

/-- The overlap uses the conjugate of the basis column in the bra. -/
public theorem overlapWeight_eq (U : Matrix (Fin d) (Fin d) ℂ) (m : Fin d → ℂ) (i : Fin d) :
    overlapWeight U m i = Complex.normSq (star (U.col i) ⬝ᵥ m) := rfl

/-- The matrix Born expectation is the eigenvalue-weighted sum of squared
overlaps, with the imaginary part vanishing for real eigenvalues. -/
public theorem spectral_born_complex (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℝ) (m : Fin d → ℂ) :
    star m ⬝ᵥ (spectralMatrix U v *ᵥ m) =
      (↑(∑ i, v i * overlapWeight U m i) : ℂ) := by
  have hleft : star m ᵥ* U = star (Uᴴ *ᵥ m) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [spectralMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    hleft]
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal, Complex.ofReal_mul]
  change starRingEnd ℂ ((Uᴴ *ᵥ m) i) * ((v i : ℂ) * (Uᴴ *ᵥ m) i) = _
  rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, overlapWeight]

/-- Eq. (1)'s Born weight in real scalar form. -/
public theorem spectral_born (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℝ) (m : Fin d → ℂ) :
    bornWeight (spectralMatrix U v) m = ∑ i, v i * overlapWeight U m i := by
  rw [bornWeight, spectral_born_complex, Complex.ofReal_re]

/-- The least-squares surrogate at the start of Eq. (1). -/
public noncomputable def tomographyCost (ρ : Matrix (Fin d) (Fin d) ℂ)
    (m : J → Fin d → ℂ) (data : J → ℝ) : ℝ :=
  ∑ j, (bornWeight ρ (m j) - data j) ^ 2

/-- Eq. (1), when the measured data agree with the reconstructed matrix
on every measured ket and both matrices use the same eigenbasis. -/
public theorem same_basis_cost (U : Matrix (Fin d) (Fin d) ℂ) (v candidate : Fin d → ℝ)
    (m : J → Fin d → ℂ) (data : J → ℝ)
    (hdata : ∀ j, data j = bornWeight (spectralMatrix U v) (m j)) :
    tomographyCost (spectralMatrix U candidate) m data =
      ∑ j, (∑ i, (candidate i - v i) * overlapWeight U (m j) i) ^ 2 := by
  unfold tomographyCost
  apply Finset.sum_congr rfl
  intro j _
  rw [hdata, spectral_born, spectral_born]
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- The first `k` indices of the ordered spectrum, corresponding to the
indices numbered `1` through `n₊` in the paper. -/
public def keptIndices (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => i.val < k)

/-- Eliminating one retained shift leaves `k - 1` retained indices. -/
public theorem retained_free_count (k : ℕ) (hkd : k ≤ d) (pivot : Fin d)
    (hp : pivot ∈ keptIndices d k) : ((keptIndices d k).erase pivot).card = k - 1 := by
  have hblock : keptIndices d k = Finset.univ.map (Fin.castLEEmb hkd) := by
    ext i
    constructor
    · intro hi
      refine Finset.mem_map.mpr ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [Finset.card_erase_of_mem hp, hblock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The trailing part of the spectrum contributes this offset for each measurement ket. -/
public noncomputable def costOffset (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℝ) (k : ℕ) (m : Fin d → ℂ) : ℝ :=
  -(∑ i ∈ (keptIndices d k)ᶜ, v i * overlapWeight U m i)

/-- Eq. (2), including the measurement-dependent offset from the deleted block. -/
public theorem reduced_cost (U : Matrix (Fin d) (Fin d) ℂ) (v candidate : Fin d → ℝ)
    (m : J → Fin d → ℂ) (data : J → ℝ) (k : ℕ)
    (hdata : ∀ j, data j = bornWeight (spectralMatrix U v) (m j))
    (hcandidate : ∀ i ∈ (keptIndices d k)ᶜ, candidate i = 0) :
    tomographyCost (spectralMatrix U candidate) m data =
      ∑ j, ((∑ i ∈ keptIndices d k, (candidate i - v i) * overlapWeight U (m j) i) +
        costOffset U v k (m j)) ^ 2 := by
  rw [same_basis_cost U v candidate m data hdata]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_sum_compl (keptIndices d k)]
  congr 2
  rw [costOffset, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcandidate i hi, zero_sub, neg_mul]

/-- The trace is the sum of spectral entries when the columns of `U` are orthonormal. -/
public theorem spectral_trace (U : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ)
    (hU : Uᴴ * U = 1) :
    (spectralMatrix U v).trace = (↑(∑ i, v i) : ℂ) := by
  rw [spectralMatrix, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.ofReal_sum]

/-- The trace constraint after Eq. (2) solves for any one retained shift.
Taking `pivot` to be the last retained index gives the displayed elimination. -/
public theorem eliminate_retained_shift (U : Matrix (Fin d) (Fin d) ℂ)
    (v candidate : Fin d → ℝ) (hU : Uᴴ * U = 1) (k : ℕ) (pivot : Fin d)
    (hp : pivot ∈ keptIndices d k) (hcandidate : ∀ i ∈ (keptIndices d k)ᶜ, candidate i = 0)
    (htrace : (spectralMatrix U candidate).trace = (spectralMatrix U v).trace) :
    candidate pivot - v pivot = (∑ i ∈ (keptIndices d k)ᶜ, v i) -
      ∑ i ∈ (keptIndices d k).erase pivot, (candidate i - v i) := by
  rw [spectral_trace U candidate hU, spectral_trace U v hU] at htrace
  have hs : (∑ i, candidate i) = ∑ i, v i := by exact_mod_cast htrace
  have hzero : (∑ i, (candidate i - v i)) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  have htail : (∑ i ∈ (keptIndices d k)ᶜ, (candidate i - v i)) =
      -(∑ i ∈ (keptIndices d k)ᶜ, v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hcandidate i hi, zero_sub]
  rw [← Finset.sum_add_sum_compl (keptIndices d k), htail,
    ← (keptIndices d k).sum_erase_add _ hp] at hzero
  linarith

/-- The six decimal coefficients displayed immediately after Eq. (3). -/
public noncomputable def fitCoefficient : Fin 6 → ℝ :=
  ![121 / 100, 2103 / 100, -11980 / 100, 33923 / 100, -41831 / 100, 18826 / 100]

/-- The literal odd-power polynomial of Eq. (3). -/
public noncomputable def fitPolynomial (x : ℝ) : ℝ :=
  ∑ i : Fin 6, fitCoefficient i * (x - 1) ^ (2 * i.val + 1)

/-- The displayed coefficients give a negative value at a sampled argument. -/
public theorem fitPolynomial_two_thirds :
    fitPolynomial (2 / 3) = -(7299701 / 8857350) := by
  norm_num [fitPolynomial, fitCoefficient, Fin.sum_univ_six]

/-- The weights are evaluated at the paper's one-based index shifted by one. -/
public noncomputable def fittedWeight (k : ℕ) (i : Fin d) : ℝ :=
  fitPolynomial ((i.val : ℝ) / ((k : ℝ) - 1 / 2))

/-- The retained indices other than the first, corresponding to `2,…,n₊`. -/
public def weightedIndices (d k : ℕ) : Finset (Fin d) :=
  (keptIndices d k).filter (fun i => 0 < i.val)

/-- The normalizing sum `N_f` in step 2 of the printed update. -/
public noncomputable def fitNormalization (d k : ℕ) : ℝ :=
  ∑ i ∈ weightedIndices d k, fittedWeight k i

/-- The absolute mass `a_mod` of the explicitly discarded spectrum. -/
public noncomputable def negativeMass (v : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ (keptIndices d k)ᶜ, |v i|

/-- Retain the leading block, zero the trailing block, and distribute the
specified signed amount over the weighted retained indices. -/
public noncomputable def weightedSpectrum (v : Fin d → ℝ) (k : ℕ) (amount : ℝ) (i : Fin d) : ℝ :=
  (if i ∈ keptIndices d k then v i else 0) +
    (if i ∈ weightedIndices d k then (amount / fitNormalization d k) * fittedWeight k i else 0)

/-- The literal step 3 uses a positive absolute mass with the printed plus sign. -/
public noncomputable def printedSpectrum (v : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  weightedSpectrum v k (negativeMass v k)

private theorem weightedSpectrum_sum (v : Fin d → ℝ) (k : ℕ) (amount : ℝ)
    (hN : fitNormalization d k ≠ 0) :
    (∑ i, weightedSpectrum v k amount i) = (∑ i ∈ keptIndices d k, v i) + amount := by
  simp only [weightedSpectrum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]
  change (∑ i ∈ keptIndices d k, v i) + amount / fitNormalization d k * fitNormalization d k = _
  rw [div_mul_cancel₀ _ hN]

private theorem retained_sum (v : Fin d → ℝ) (k : ℕ) (hunit : (∑ i, v i) = 1)
    (hvn : ∀ i ∈ (keptIndices d k)ᶜ, v i ≤ 0) :
    (∑ i ∈ keptIndices d k, v i) = 1 + negativeMass v k := by
  have hneg : negativeMass v k = -(∑ i ∈ (keptIndices d k)ᶜ, v i) := by
    rw [negativeMass, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (hvn i hi)
  rw [← Finset.sum_add_sum_compl (keptIndices d k)] at hunit
  linarith

/-- With the literal sign and nonzero `N_f`, the output matrix has excess
trace equal to twice the modulus of the discarded negative eigenvalues. -/
public theorem printed_trace (U : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ)
    (hU : Uᴴ * U = 1) (k : ℕ) (hN : fitNormalization d k ≠ 0)
    (htrace : (spectralMatrix U v).trace = 1)
    (hvn : ∀ i ∈ (keptIndices d k)ᶜ, v i ≤ 0) :
    (spectralMatrix U (printedSpectrum v k)).trace = (↑(1 + 2 * negativeMass v k) : ℂ) := by
  have hv : (∑ i, v i) = 1 := by
    rw [spectral_trace U v hU] at htrace
    exact_mod_cast htrace
  rw [spectral_trace U _ hU, printedSpectrum, weightedSpectrum_sum _ _ _ hN,
    retained_sum v k hv hvn]
  congr 1
  ring

/-- A local subtraction variant distributes the mass with opposite sign. -/
public noncomputable def subtractedSpectrum (v : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  weightedSpectrum v k (-negativeMass v k)

/-- The subtraction variant restores trace one. It also gives a positive
semidefinite matrix when the actual weighted removals fit the retained entries. -/
public theorem subtracted_physical (U : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ)
    (hU : Uᴴ * U = 1) (k : ℕ) (hN : fitNormalization d k ≠ 0)
    (htrace : (spectralMatrix U v).trace = 1)
    (hvn : ∀ i ∈ (keptIndices d k)ᶜ, v i ≤ 0)
    (hvp : ∀ i ∈ keptIndices d k, 0 ≤ v i)
    (hbudget : ∀ i ∈ weightedIndices d k,
      (negativeMass v k / fitNormalization d k) * fittedWeight k i ≤ v i) :
    (spectralMatrix U (subtractedSpectrum v k)).trace = 1 ∧
      (spectralMatrix U (subtractedSpectrum v k)).PosSemidef := by
  have hv : (∑ i, v i) = 1 := by
    rw [spectral_trace U v hU] at htrace
    exact_mod_cast htrace
  constructor
  · rw [spectral_trace U _ hU, subtractedSpectrum, weightedSpectrum_sum _ _ _ hN,
      retained_sum v k hv hvn, add_assoc, add_neg_cancel, add_zero, Complex.ofReal_one]
  · have hdiag : (Matrix.diagonal (fun i => (subtractedSpectrum v k i : ℂ))).PosSemidef := by
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      apply Complex.zero_le_real.mpr
      unfold subtractedSpectrum weightedSpectrum
      by_cases hw : i ∈ weightedIndices d k
      · have hk : i ∈ keptIndices d k := (Finset.mem_filter.mp hw).1
        rw [ite_eq_left hk, ite_eq_left hw, neg_div, neg_mul, ← sub_eq_add_neg]
        exact sub_nonneg.mpr (hbudget i hw)
      · rw [ite_eq_right hw, add_zero]
        split_ifs with hi
        · exact hvp i hi
        · exact le_rfl
    exact hdiag.mul_mul_conjTranspose_same U

end QatlibQuantumMeasurement.Papers.EigenOptQST25
