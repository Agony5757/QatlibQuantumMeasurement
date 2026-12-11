module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Singular-Value Schatten-1 / Schatten-2 and Trace-Distance Bounds

Shared finite-dimensional algebraic inequalities relating the Schatten-1
(trace/nuclear) norm, the Schatten-2 (Frobenius / Hilbert–Schmidt) norm,
trace distance, and numerical rank on finite singular-value spectra:

* `‖s‖₁² ≤ |ι| · ‖s‖₂²` and `‖s‖₁ ≤ √|ι| · ‖s‖₂`;
* rank-restricted forms `‖s‖₁² ≤ r · ‖s‖₂²` and `‖s‖₁ ≤ √r · ‖s‖₂` whenever
  at most `r` singular values are nonzero;
* trace-distance bound `D_tr(s) ≤ (√r / 2) · ‖s‖₂`;
* Frobenius-to-trace-norm target-accuracy transfer (`‖s‖₂ ≤ ε / √r → ‖s‖₁ ≤ ε`).
-/

namespace QatlibQuantumMeasurement.Concepts.SchattenBounds

section SingularSpectrum

variable {ι : Type*} [Fintype ι]

/-- Schatten-1 (trace / nuclear) norm `‖s‖₁ = ∑_i |s_i|` of a finite singular-value spectrum. -/
public def schattenOne (s : ι → ℝ) : ℝ :=
  ∑ i, |s i|

/-- Squared Schatten-2 (Frobenius / Hilbert–Schmidt) norm `‖s‖₂² = ∑_i s_i²`. -/
public def schattenTwoSq (s : ι → ℝ) : ℝ :=
  ∑ i, s i ^ 2

/-- Schatten-2 (Frobenius / Hilbert–Schmidt) norm `‖s‖₂ = √(∑_i s_i²)`. -/
public noncomputable def schattenTwo (s : ι → ℝ) : ℝ :=
  Real.sqrt (schattenTwoSq s)

/-- Trace distance `D_tr(s) = ‖s‖₁ / 2` from the singular-value spectrum of `ρ - σ`. -/
public noncomputable def traceDist (s : ι → ℝ) : ℝ :=
  schattenOne s / 2

/-- Effective rank `#{i | s_i ≠ 0}` of a finite singular-value spectrum. -/
public noncomputable def supportRank (s : ι → ℝ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun i => s i ≠ 0).card

/-- The Schatten-1 norm is nonnegative. -/
public theorem schattenOne_nonneg (s : ι → ℝ) : 0 ≤ schattenOne s :=
  Finset.sum_nonneg fun i _ => abs_nonneg (s i)

/-- The squared Schatten-2 norm is nonnegative. -/
public theorem schattenTwoSq_nonneg (s : ι → ℝ) : 0 ≤ schattenTwoSq s :=
  Finset.sum_nonneg fun i _ => sq_nonneg (s i)

/-- The Schatten-2 norm is nonnegative. -/
public theorem schattenTwo_nonneg (s : ι → ℝ) : 0 ≤ schattenTwo s :=
  Real.sqrt_nonneg _

/-- Squaring the Schatten-2 norm recovers `∑_i s_i²`. -/
public theorem schattenTwo_sq (s : ι → ℝ) : schattenTwo s ^ 2 = schattenTwoSq s :=
  Real.sq_sqrt (schattenTwoSq_nonneg s)

/-- Full-dimension squared Cauchy–Schwarz inequality:
`‖s‖₁² ≤ |ι| · ‖s‖₂²`. -/
public theorem schattenOne_sq_le_card_mul_schattenTwoSq (s : ι → ℝ) :
    schattenOne s ^ 2 ≤ (Fintype.card ι : ℝ) * schattenTwoSq s := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => |s i|) (fun _ => (1 : ℝ))
  have h' : schattenOne s ^ 2 ≤ schattenTwoSq s * (Fintype.card ι : ℝ) := by
    simpa [schattenOne, schattenTwoSq, sq_abs] using h
  linarith

/-- Full-dimension Schatten-1 / Schatten-2 inequality:
`‖s‖₁ ≤ √|ι| · ‖s‖₂`. -/
public theorem schattenOne_le_sqrt_card_mul_schattenTwo (s : ι → ℝ) :
    schattenOne s ≤ Real.sqrt (Fintype.card ι : ℝ) * schattenTwo s := by
  have hsq := schattenOne_sq_le_card_mul_schattenTwoSq s
  calc schattenOne s
      = Real.sqrt (schattenOne s ^ 2) := (Real.sqrt_sq (schattenOne_nonneg s)).symm
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * schattenTwoSq s) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card ι : ℝ) * schattenTwo s :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

/-- Rank-restricted squared Schatten inequality: if at most `r` singular values are
nonzero (`supportRank s ≤ r`), then `‖s‖₁² ≤ r · ‖s‖₂²`. -/
public theorem schattenOne_sq_le_rank_mul_schattenTwoSq (s : ι → ℝ) {r : ℕ}
    (hr : supportRank s ≤ r) :
    schattenOne s ^ 2 ≤ (r : ℝ) * schattenTwoSq s := by
  classical
  set supp := Finset.univ.filter (fun i => s i ≠ 0) with hsupp
  have hsub : supp ⊆ Finset.univ := Finset.subset_univ supp
  have hcard_nat : supp.card ≤ r := by
    simpa [hsupp, supportRank] using hr
  have hout : ∀ i, i ∉ supp → s i = 0 := by
    intro i hi
    by_contra hne
    exact hi (by simp [hsupp, hne])
  have hsum_abs : schattenOne s = ∑ i ∈ supp, |s i| := by
    unfold schattenOne
    refine (Finset.sum_subset hsub ?_).symm
    intro i _ hi
    simp [hout i hi]
  have hsum_sq : schattenTwoSq s = ∑ i ∈ supp, s i ^ 2 := by
    unfold schattenTwoSq
    refine (Finset.sum_subset hsub ?_).symm
    intro i _ hi
    simp [hout i hi]
  have hcs : (∑ i ∈ supp, |s i|) ^ 2 ≤ (∑ i ∈ supp, |s i| ^ 2) * (supp.card : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq supp (fun i => |s i|) (fun _ => (1 : ℝ))
  have hsq_abs : (∑ i ∈ supp, |s i| ^ 2) = schattenTwoSq s := by
    rw [hsum_sq]
    exact Finset.sum_congr rfl fun i _ => sq_abs (s i)
  have hcardR : (supp.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_nat
  calc schattenOne s ^ 2
      = (∑ i ∈ supp, |s i|) ^ 2 := by rw [hsum_abs]
    _ ≤ (∑ i ∈ supp, |s i| ^ 2) * (supp.card : ℝ) := hcs
    _ = schattenTwoSq s * (supp.card : ℝ) := by rw [hsq_abs]
    _ ≤ schattenTwoSq s * (r : ℝ) := mul_le_mul_of_nonneg_left hcardR (schattenTwoSq_nonneg s)
    _ = (r : ℝ) * schattenTwoSq s := by ring

/-- Rank-restricted Schatten-1 / Schatten-2 inequality: if `supportRank s ≤ r`,
then `‖s‖₁ ≤ √r · ‖s‖₂`. -/
public theorem schattenOne_le_sqrt_rank_mul_schattenTwo (s : ι → ℝ) {r : ℕ}
    (hr : supportRank s ≤ r) :
    schattenOne s ≤ Real.sqrt (r : ℝ) * schattenTwo s := by
  have hsq := schattenOne_sq_le_rank_mul_schattenTwoSq s hr
  calc schattenOne s
      = Real.sqrt (schattenOne s ^ 2) := (Real.sqrt_sq (schattenOne_nonneg s)).symm
    _ ≤ Real.sqrt ((r : ℝ) * schattenTwoSq s) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (r : ℝ) * schattenTwo s := Real.sqrt_mul (Nat.cast_nonneg r) _

/-- Trace-distance version of the rank-restricted Schatten bound:
`D_tr(s) ≤ (√r / 2) · ‖s‖₂`. -/
public theorem traceDist_le_half_sqrt_rank_mul_schattenTwo (s : ι → ℝ) {r : ℕ}
    (hr : supportRank s ≤ r) :
    traceDist s ≤ (Real.sqrt (r : ℝ) / 2) * schattenTwo s := by
  have h := schattenOne_le_sqrt_rank_mul_schattenTwo s hr
  unfold traceDist
  linarith

/-- Target-accuracy Frobenius-to-trace-norm error transfer: for `r > 0`, if
`supportRank s ≤ r` and `‖s‖₂ ≤ ε / √r`, then `‖s‖₁ ≤ ε`. -/
public theorem schattenOne_le_of_schattenTwo_le (s : ι → ℝ) {r : ℕ} (hrpos : 0 < r)
    (hr : supportRank s ≤ r) {eps : ℝ}
    (h2 : schattenTwo s ≤ eps / Real.sqrt (r : ℝ)) :
    schattenOne s ≤ eps := by
  have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hrpos)
  calc schattenOne s
      ≤ Real.sqrt (r : ℝ) * schattenTwo s := schattenOne_le_sqrt_rank_mul_schattenTwo s hr
    _ ≤ Real.sqrt (r : ℝ) * (eps / Real.sqrt (r : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hsr)
    _ = eps := mul_div_cancel₀ eps (ne_of_gt hsr)

end SingularSpectrum

end QatlibQuantumMeasurement.Concepts.SchattenBounds

end
