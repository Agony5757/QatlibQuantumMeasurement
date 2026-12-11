module

public import QatlibQuantumMeasurement.Concepts.FiniteEvent
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalScore
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalMSE
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.EmpiricalTail

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory

variable {N M : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The one-shot Fisher matrix at the base of the physical Kraus chart. -/
noncomputable def mpdoFisher (C : Fin N → K → Bool → Matrix I I ℂ)
    (j k : Fin N × KrausAxis I K) : ℝ :=
  fisherEntry (sicBornWeight (mpdoNorm C)) (mpdoScore C) j k

/-- The statistic computed by averaging the products of the two physical
scores over independent sample words. -/
noncomputable def mpdoEmpFisher (C : Fin N → K → Bool → Matrix I I ℂ)
    (x : Fin M → (Fin N → Fin 4)) (j k : Fin N × KrausAxis I K) : ℝ :=
  empFisher (mpdoScore C) x j k

/-- The single-shot variance of the two-score product, under the physical
Born law at the base point. -/
noncomputable def mpdoFisherVar (C : Fin N → K → Bool → Matrix I I ℂ)
    (j k : Fin N × KrausAxis I K) : ℝ :=
  ∑ w, sicBornWeight (mpdoNorm C) w *
    (mpdoScore C w j * mpdoScore C w k - mpdoFisher C j k) ^ 2

/-- Averaging the score products evaluated at the true physical chart
origin has mean equal to the one-shot Fisher entry. -/
theorem mpdoEmpFisher_mean (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : M ≠ 0) (hz : 0 < (mpdoRaw C).trace.re) (j k : Fin N × KrausAxis I K) :
    (∫ x, mpdoEmpFisher C x j k ∂(mpdoShotLaw M C hz)) = mpdoFisher C j k := by
  let p := sicBornWeight (mpdoNorm C)
  have hp : ∑ w, p w = 1 := sum_sicBornWeight _ (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero)
  rw [integral_fintype Integrable.of_finite]
  simp_rw [mpdoShotLaw_singleton, smul_eq_mul]
  simpa only [p, mpdoEmpFisher, empFisher, mpdoFisher, fisherEntry, mul_assoc] using
    empiricalMean_expectation p hp hM (fun w => mpdoScore C w j * mpdoScore C w k)

/-- The actual sampling mean-square error is the single-shot product-score
variance divided by the positive number of shots. -/
theorem mpdoEmpFisher_mse (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : M ≠ 0) (hz : 0 < (mpdoRaw C).trace.re) (j k : Fin N × KrausAxis I K) :
    (∫ x, (mpdoEmpFisher C x j k - mpdoFisher C j k) ^ 2 ∂(mpdoShotLaw M C hz)) =
      mpdoFisherVar C j k / M := by
  let p := sicBornWeight (mpdoNorm C)
  have hp : ∑ w, p w = 1 := sum_sicBornWeight _ (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero)
  rw [integral_fintype Integrable.of_finite]
  simp_rw [mpdoShotLaw_singleton, smul_eq_mul]
  simpa only [p, mpdoEmpFisher, empFisher, mpdoFisherVar, mpdoFisher, fisherEntry, mul_assoc] using
    empiricalMean_mse p hp hM (fun w => mpdoScore C w j * mpdoScore C w k)

/-- The physical empirical Fisher entry has a finite-shot Chebyshev bound
for a prescribed positive absolute error threshold. -/
theorem mpdoEmpFisher_tail (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : M ≠ 0) (hz : 0 < (mpdoRaw C).trace.re) (j k : Fin N × KrausAxis I K)
    (ε : ℝ) (hε : 0 < ε) :
    (mpdoShotLaw M C hz).real {x | ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|} ≤
      mpdoFisherVar C j k / (M * ε ^ 2) := by
  let μ := mpdoShotLaw M C hz
  let e := fun (x : Fin M → (Fin N → Fin 4)) => (mpdoEmpFisher C x j k - mpdoFisher C j k) ^ 2
  have hevent : {x : Fin M → (Fin N → Fin 4) | ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|} = {x | ε ^ 2 ≤ e x} := by
    ext x
    change ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k| ↔
      ε ^ 2 ≤ (mpdoEmpFisher C x j k - mpdoFisher C j k) ^ 2
    rw [sq_le_sq, abs_of_pos hε]
  rw [hevent]
  have h := measureReal_ge_le μ e (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
  change (mpdoShotLaw M C hz).real {x | ε ^ 2 ≤ e x} ≤
    (∫ x, (mpdoEmpFisher C x j k - mpdoFisher C j k) ^ 2 ∂(mpdoShotLaw M C hz)) / ε ^ 2 at h
  rw [mpdoEmpFisher_mse M C hM hz j k] at h
  simpa only [div_div] using h

/-- A simultaneous error beyond the chosen threshold in any entry of the
physical empirical Fisher matrix is bounded by the sum of its entry bounds. -/
theorem mpdoEmpFisher_all_tail (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : M ≠ 0) (hz : 0 < (mpdoRaw C).trace.re) (ε : ℝ) (hε : 0 < ε) :
    (mpdoShotLaw M C hz).real {x | ∃ j k, ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|} ≤
      (∑ j, ∑ k, mpdoFisherVar C j k) / (M * ε ^ 2) := by
  let J := Fin N × KrausAxis I K
  let err : J × J → Set (Fin M → (Fin N → Fin 4)) := fun jk =>
    {x | ε ≤ |mpdoEmpFisher C x jk.1 jk.2 - mpdoFisher C jk.1 jk.2|}
  have hc : {x : Fin M → (Fin N → Fin 4) | ∃ j k, ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|} ⊆ ⋃ jk, err jk := by
    rintro x ⟨j,k,hjk⟩
    exact Set.mem_iUnion.mpr ⟨(j,k), hjk⟩
  have h := Concepts.FiniteEvent.measureReal_le_sum_of_cover (mpdoShotLaw M C hz) _ err hc
    (fun jk => mpdoFisherVar C jk.1 jk.2 / (M * ε ^ 2))
    (fun jk => mpdoEmpFisher_tail M C hM hz jk.1 jk.2 ε hε)
  rw [Fintype.sum_prod_type] at h
  refine h.trans_eq ?_
  simp only [Finset.sum_div]
  rfl

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
