module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.GramError
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalFisher
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SampleSupport
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.ScoreError

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory

variable {N M : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 900000 in
/-- A fitted score may be a function of the same observations used to
compute the empirical matrix. On the good fit event a pointwise score error
enlarges the genuine physical Fisher tail threshold by the Gram error. -/
theorem mpdoPluginFisher_tail (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : 0 < M) (hz : 0 < (mpdoRaw C).trace.re)
    (sHat : (Fin M → (Fin N → Fin 4)) → (Fin N → Fin 4) → (Fin N × KrausAxis I K) → ℝ)
    (badFit : Set (Fin M → (Fin N → Fin 4))) {B η ε : ℝ}
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hε : 0 < ε)
    (hg : ∀ x ∉ badFit, ∀ i, sicBornWeight (mpdoNorm C) (x i) ≠ 0 →
      ∀ j, |mpdoScore C (x i) j| ≤ B ∧ |sHat x (x i) j - mpdoScore C (x i) j| ≤ η) :
    (mpdoShotLaw M C hz).real
      {x | ∃ j k, ε + η * (2 * B + η) ≤ |empFisher (sHat x) x j k - mpdoFisher C j k|} ≤
      (∑ j, ∑ k, mpdoFisherVar C j k) / (M * ε ^ 2) + (mpdoShotLaw M C hz).real badFit := by
  let μ := mpdoShotLaw M C hz
  let p := sicBornWeight (mpdoNorm C)
  let off : Set (Fin M → (Fin N → Fin 4)) := {x | ∃ i, p (x i) = 0}
  let ref : Set (Fin M → (Fin N → Fin 4)) :=
    {x | ∃ j k, ε ≤ |mpdoEmpFisher C x j k - mpdoFisher C j k|}
  have hoff : μ.real off = 0 := zero_sample_support p μ (mpdoShotLaw_singleton M C hz)
  have href : μ.real ref ≤ (∑ j, ∑ k, mpdoFisherVar C j k) / (M * ε ^ 2) :=
    mpdoEmpFisher_all_tail M C hM.ne' hz ε hε
  have hcover : {x | ∃ j k, ε + η * (2 * B + η) ≤
      |empFisher (sHat x) x j k - mpdoFisher C j k|} ⊆ ref ∪ (badFit ∪ off) := by
    rintro x ⟨j,k,hjk⟩
    by_cases hb : x ∈ badFit
    · exact Or.inr (Or.inl hb)
    by_cases hOff : x ∈ off
    · exact Or.inr (Or.inr hOff)
    have hp i : p (x i) ≠ 0 := fun hi => hOff ⟨i, hi⟩
    have herror : |empFisher (sHat x) x j k - mpdoEmpFisher C x j k| ≤ η * (2 * B + η) :=
      empFisher_error hM hB hη (mpdoScore C) (sHat x) x j k
        (fun i => (hg x hb i (hp i) j).1) (fun i => (hg x hb i (hp i) j).2)
        (fun i => (hg x hb i (hp i) k).1) (fun i => (hg x hb i (hp i) k).2)
    have hsum : |empFisher (sHat x) x j k - mpdoFisher C j k| ≤
        |empFisher (sHat x) x j k - mpdoEmpFisher C x j k| +
          |mpdoEmpFisher C x j k - mpdoFisher C j k| := by
      rw [← sub_add_sub_cancel (empFisher (sHat x) x j k) (mpdoEmpFisher C x j k)
        (mpdoFisher C j k)]
      exact abs_add_le _ _
    exact Or.inl ⟨j, k, by linarith⟩
  refine (measureReal_mono hcover (measure_ne_top μ _)).trans ?_
  calc
    μ.real (ref ∪ (badFit ∪ off)) ≤ μ.real ref + μ.real (badFit ∪ off) := measureReal_union_le _ _
    _ ≤ (∑ j, ∑ k, mpdoFisherVar C j k) / (M * ε ^ 2) + (μ.real badFit + μ.real off) :=
      add_le_add href (measureReal_union_le _ _)
    _ = _ := by rw [hoff, add_zero]

set_option maxHeartbeats 1000000 in
/-- Fitted Born probabilities and their fitted derivatives may be computed
from the observed tuple. On sampled support, a common positive probability
floor translates their errors into a physical empirical Fisher tail bound. -/
theorem mpdoPluginRatio_tail (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : 0 < M) (hz : 0 < (mpdoRaw C).trace.re)
    (q : (Fin M → (Fin N → Fin 4)) → (Fin N → Fin 4) → ℝ)
    (dHat : (Fin M → (Fin N → Fin 4)) → (Fin N → Fin 4) → (Fin N × KrausAxis I K) → ℝ)
    (badFit : Set (Fin M → (Fin N → Fin 4))) {κ B η δ ε : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hg : ∀ x ∉ badFit, ∀ i, sicBornWeight (mpdoNorm C) (x i) ≠ 0 →
      κ ≤ sicBornWeight (mpdoNorm C) (x i) ∧ κ ≤ q x (x i) ∧
      |sicBornWeight (mpdoNorm C) (x i) - q x (x i)| ≤ δ ∧
      ∀ j, |sicNormInsert C j.1 j.2 (x i)| ≤ B ∧
        |sicNormInsert C j.1 j.2 (x i) - dHat x (x i) j| ≤ η) :
    let γ := η / κ + B * δ / κ ^ 2
    (mpdoShotLaw M C hz).real
      {x | ∃ j k, ε + γ * (2 * (B / κ) + γ) ≤
        |empFisher (fun w j => supportScore (q x w) (dHat x w j)) x j k - mpdoFisher C j k|} ≤
      (∑ j, ∑ k, mpdoFisherVar C j k) / (M * ε ^ 2) + (mpdoShotLaw M C hz).real badFit := by
  dsimp only
  apply mpdoPluginFisher_tail M C hM hz _ badFit
    (div_nonneg hB hκ.le) (add_nonneg (div_nonneg hη hκ.le) (div_nonneg (mul_nonneg hB hδ) (sq_nonneg _))) hε
  intro x hx i hi j
  obtain ⟨hp,hq,hpq,hderiv⟩ := hg x hx i hi
  obtain ⟨hd,hde⟩ := hderiv j
  simp only [mpdoScore, supportScore]
  exact ⟨abs_div_le_floor hκ hp hd,
    by rw [abs_sub_comm]; exact scoreRatio_error hκ hp hq hd hde hpq⟩

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
