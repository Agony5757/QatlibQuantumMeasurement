module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QatlibQuantumMeasurement.Concepts.DualFrameTomography

@[expose] public section

/-!
# Trace-penalized maximum likelihood for quantum states

Theorem 3 of arXiv:2506.16646v2 compares the unit-trace problem (2) and
the PSD problem (5), with the trace penalty set to the total frequency.
We prove the optimizer equivalence on the finite-likelihood domain.
-/

open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.RigMLE25

open QatlibQuantumMeasurement.Concepts.DualFrameTomography (bornProb bornProb_smul)

variable {d : ℕ} {ι : Type*}

/-- The indexed PSD measurement effects and nonnegative counts or empirical frequencies.
The indices may combine outcomes from multiple POVMs. -/
structure Data (d : ℕ) (ι : Type*) where
  effect : ι → Matrix (Fin d) (Fin d) ℂ
  effect_psd : ∀ i, (effect i).PosSemidef
  frequency : ι → ℝ
  frequency_nonneg : ∀ i, 0 ≤ frequency i

/-- Finite negative log likelihood requires a PSD matrix and a positive Born
term only at indices whose frequency is positive. -/
def Admissible (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ∀ i, 0 < data.frequency i → 0 < (bornProb data.effect ρ i).re

/-- The complex Born trace is real for PSD effects and PSD state matrices,
so the real argument of the logarithm is the source's trace pairing. -/
theorem bornProb_eq_real (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (i : ι) :
    bornProb data.effect ρ i = ((bornProb data.effect ρ i).re : ℂ) := by
  have hy : star (bornProb data.effect ρ i) = bornProb data.effect ρ i := by
    unfold bornProb
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.isHermitian.eq,
      (data.effect_psd i).isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hy
  rw [Complex.star_def, Complex.conj_im] at him
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

variable [Fintype ι]

/-- The penalty coefficient `λ = ∑ᵢ fᵢ` in Theorem 3. -/
noncomputable def totalFrequency (data : Data d ι) : ℝ :=
  ∑ i, data.frequency i

/-- Outcomes with positive frequency in the observed record. -/
noncomputable def observed (data : Data d ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => 0 < data.frequency i

private theorem observed_frequency_pos (data : Data d ι) {i : ι}
    (hi : i ∈ observed data) : 0 < data.frequency i := by
  classical
  exact (Finset.mem_filter.mp hi).2

private theorem sum_observed (data : Data d ι) :
    ∑ i ∈ observed data, data.frequency i = totalFrequency data := by
  classical
  unfold observed totalFrequency
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < data.frequency i
  · simp [hi]
  · simp [le_antisymm (le_of_not_gt hi) (data.frequency_nonneg i)]

/-- Negative log likelihood from Eq. (1), omitting the zero frequency summands. -/
noncomputable def negLogLikelihood (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  -∑ i ∈ observed data, data.frequency i * Real.log (bornProb data.effect ρ i).re

/-- The PSD objective from Eq. (5) at the penalty coefficient of Theorem 3. -/
noncomputable def penalizedObjective (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  negLogLikelihood data ρ + totalFrequency data * ρ.trace.re

/-- A global minimizer of Eq. (2) on the unit-trace finite-likelihood domain. -/
def IsTraceOneMLE (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Admissible data ρ ∧ ρ.trace = 1 ∧
    ∀ σ, Admissible data σ → σ.trace = 1 → negLogLikelihood data ρ ≤ negLogLikelihood data σ

/-- A global minimizer of Eq. (5) on the PSD finite-likelihood domain. -/
def IsPenalizedMLE (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Admissible data ρ ∧
    ∀ σ, Admissible data σ → penalizedObjective data ρ ≤ penalizedObjective data σ

omit [Fintype ι] in
private theorem realBorn_smul (data : Data d ι) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (i : ι) (t : ℝ) :
    (bornProb data.effect ((t : ℂ) • ρ) i).re = t * (bornProb data.effect ρ i).re := by
  rw [bornProb_smul]
  simp [Complex.mul_re]

omit [Fintype ι] in
/-- Multiplying an admissible matrix by a positive scalar preserves the PSD
and observed-Born conditions. -/
theorem admissible_smul (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Admissible data ρ) {t : ℝ} (ht : 0 < t) : Admissible data ((t : ℂ) • ρ) := by
  refine ⟨hρ.1.smul (Complex.nonneg_iff.mpr ⟨ht.le, Complex.ofReal_im t⟩), ?_⟩
  intro i hi
  rw [realBorn_smul]
  exact mul_pos ht (hρ.2 i hi)

/-- On the positive radial ray, the negative log likelihood changes by
`−(∑ᵢ fᵢ) log t`. -/
theorem negLogLikelihood_smul (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Admissible data ρ) {t : ℝ} (ht : 0 < t) :
    negLogLikelihood data ((t : ℂ) • ρ) =
      negLogLikelihood data ρ - totalFrequency data * Real.log t := by
  unfold negLogLikelihood
  rw [sub_eq_add_neg, ← neg_add, ← sum_observed data, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hborn := hρ.2 i (observed_frequency_pos data hi)
  rw [realBorn_smul, Real.log_mul ht.ne' hborn.ne']
  ring

/-- Positive total frequency and a finite likelihood rule out a zero-trace
PSD matrix, so an admissible matrix can be normalized. -/
theorem admissible_trace_pos (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) : 0 < ρ.trace.re := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < data.frequency i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => h i)) hweight
  have hρne : ρ ≠ 0 := by
    intro hz
    have hborn := hρ.2 i hi
    simp [hz, bornProb] at hborn
  have htr := Complex.nonneg_iff.mp hρ.1.trace_nonneg
  refine lt_of_le_of_ne htr.1 fun hz => ?_
  exact hρne (hρ.1.trace_eq_zero_iff.mp (Complex.ext hz.symm htr.2.symm))

/-- Divide a matrix by its real trace. Use `normalize_admissible` and
`normalize_trace_one` to obtain an admissible density matrix. -/
noncomputable def normalize (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (((ρ.trace.re)⁻¹ : ℝ) : ℂ) • ρ

/-- Trace normalization stays in the finite-likelihood domain. -/
theorem normalize_admissible (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) :
    Admissible data (normalize ρ) :=
  admissible_smul data hρ (inv_pos.mpr (admissible_trace_pos data hweight hρ))

/-- The trace-normalized matrix has complex trace exactly one. -/
theorem normalize_trace_one (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) :
    (normalize ρ).trace = 1 := by
  have htrace : ((ρ.trace.re : ℝ) : ℂ) = ρ.trace := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hρ.1.trace_nonneg).2
  have hnonzero := (admissible_trace_pos data hweight hρ).ne'
  calc
    (normalize ρ).trace = ((ρ.trace.re⁻¹ : ℝ) : ℂ) * ρ.trace := by
      rw [normalize, Matrix.trace_smul, smul_eq_mul]
    _ = ((ρ.trace.re⁻¹ : ℝ) : ℂ) * (ρ.trace.re : ℂ) :=
      congrArg (fun z : ℂ => ((ρ.trace.re⁻¹ : ℝ) : ℂ) * z) htrace.symm
    _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hnonzero, Complex.ofReal_one]

private theorem penalizedObjective_trace_one (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.trace = 1) : penalizedObjective data ρ = negLogLikelihood data ρ + totalFrequency data := by
  simp [penalizedObjective, hρ]

/-- The trace penalty gap along each admissible ray is
`λ (t − 1 − log t)`, where `t` is the real trace. -/
theorem normalization_gap (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) :
    penalizedObjective data ρ - penalizedObjective data (normalize ρ) =
      totalFrequency data * (ρ.trace.re - 1 - Real.log ρ.trace.re) := by
  have ht := admissible_trace_pos data hweight hρ
  have hray : (ρ.trace.re : ℂ) • normalize ρ = ρ := by
    rw [normalize, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
      Complex.ofReal_one, one_smul]
  have hlik := negLogLikelihood_smul data (normalize_admissible data hweight hρ) ht
  rw [hray] at hlik
  rw [penalizedObjective_trace_one data (normalize_trace_one data hweight hρ)]
  unfold penalizedObjective
  rw [hlik]
  ring

/-- Normalization weakly improves the penalized negative log likelihood. -/
theorem normalize_penalized_le (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) :
    penalizedObjective data (normalize ρ) ≤ penalizedObjective data ρ := by
  apply sub_nonneg.mp
  rw [normalization_gap data hweight hρ]
  exact mul_nonneg hweight.le
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (admissible_trace_pos data hweight hρ)))

/-- Normalization strictly improves the penalized objective when the real
trace differs from one. -/
theorem normalize_penalized_lt (data : Data d ι) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hweight : 0 < totalFrequency data) (hρ : Admissible data ρ) (htrace : ρ.trace.re ≠ 1) :
    penalizedObjective data (normalize ρ) < penalizedObjective data ρ := by
  apply sub_pos.mp
  rw [normalization_gap data hweight hρ]
  exact mul_pos hweight
    (sub_pos.mpr (Real.log_lt_sub_one_of_pos (admissible_trace_pos data hweight hρ) htrace))

/-- Theorem 3, optimizer equivalence for Eqs. (2) and (5). On the complex PSD
finite-likelihood domain with positive total frequency, the unit-trace and
trace-penalized formulations have the same global minimizers. -/
theorem traceOneMLE_iff_penalizedMLE (data : Data d ι) (hweight : 0 < totalFrequency data)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : IsTraceOneMLE data ρ ↔ IsPenalizedMLE data ρ := by
  constructor
  · rintro ⟨hρ, htrace, hmin⟩
    refine ⟨hρ, fun σ hσ => ?_⟩
    have hσnorm := normalize_admissible data hweight hσ
    have hσtrace := normalize_trace_one data hweight hσ
    calc
      penalizedObjective data ρ = negLogLikelihood data ρ + totalFrequency data :=
        penalizedObjective_trace_one data htrace
      _ ≤ negLogLikelihood data (normalize σ) + totalFrequency data :=
        add_le_add (hmin _ hσnorm hσtrace) le_rfl
      _ = penalizedObjective data (normalize σ) :=
        (penalizedObjective_trace_one data hσtrace).symm
      _ ≤ penalizedObjective data σ := normalize_penalized_le data hweight hσ
  · rintro ⟨hρ, hmin⟩
    have hreal : ρ.trace.re = 1 := by
      by_contra hne
      exact (not_lt_of_ge (hmin _ (normalize_admissible data hweight hρ)))
        (normalize_penalized_lt data hweight hρ hne)
    have htrace : ρ.trace = 1 :=
      Complex.ext hreal (Complex.nonneg_iff.mp hρ.1.trace_nonneg).2.symm
    refine ⟨hρ, htrace, fun σ hσ hσtrace => ?_⟩
    have h := hmin σ hσ
    rw [penalizedObjective_trace_one data htrace, penalizedObjective_trace_one data hσtrace] at h
    exact le_of_add_le_add_right h

end QatlibQuantumMeasurement.Papers.RigMLE25
