module

public import QatlibQuantumMeasurement.Papers.MaxEntVar13.MaxEntVariational

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MaxEntVar13

open Matrix
open scoped ComplexOrder

variable {d : ℕ}

/-- A nonnegative, normalized coefficient vector matching the noiseless data. -/
def FitsEigenData (I : Finset (Fin d)) (f c : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧ ∀ i ∈ I, c i = f i

/-- The uniform residual mass per unmeasured eigenbasis vector, Eq. (21). -/
noncomputable def residualMean (I : Finset (Fin d)) (f : Fin d → ℝ) : ℝ :=
  (1 - ∑ i ∈ I, f i) / ((Iᶜ).card : ℝ)

/-- Eq. (22) uses prescribed measured coefficients and the uniform residual
on the unmeasured indices. -/
noncomputable def eq22Coeffs (I : Finset (Fin d)) (f : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i ∈ I then f i else residualMean I f

private theorem mean_mass (I : Finset (Fin d)) (hI : Iᶜ.Nonempty) (f : Fin d → ℝ) :
    (∑ _i ∈ Iᶜ, residualMean I f) = 1 - ∑ i ∈ I, f i := by
  have hc : ((Iᶜ).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
  rw [Finset.sum_const, nsmul_eq_mul, residualMean, mul_div_cancel₀ _ hc]

/-- The uniform completion is feasible even when measured coefficients or
the residual mass vanish. -/
theorem eq22_feasible (I : Finset (Fin d)) (hI : Iᶜ.Nonempty) (f : Fin d → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hmass : ∑ i ∈ I, f i ≤ 1) :
    FitsEigenData I f (eq22Coeffs I f) := by
  have hmean : 0 ≤ residualMean I f := div_nonneg (sub_nonneg.mpr hmass) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, fun i hi => ite_eq_left hi⟩
  · intro i
    by_cases hi : i ∈ I
    · simpa [eq22Coeffs, hi] using hf i hi
    · simpa [eq22Coeffs, hi] using hmean
  · rw [← Finset.sum_add_sum_compl I (eq22Coeffs I f)]
    simp only [eq22Coeffs]
    rw [Finset.sum_congr rfl (fun i hi => ite_eq_left hi),
      Finset.sum_congr rfl (fun i hi => ite_eq_right (Finset.mem_compl.mp hi)),
      mean_mass I hI f]
    ring

/-- Eq. (29) has minimum equal to the residual mean, and every feasible
coefficient vector attaining that value equals Eq. (22). -/
theorem eq29_unique (I : Finset (Fin d)) (hI : Iᶜ.Nonempty) (f c : Fin d → ℝ)
    (hc : FitsEigenData I f c) :
    Iᶜ.sup' hI (eq22Coeffs I f) ≤ Iᶜ.sup' hI c ∧
      (Iᶜ.sup' hI c ≤ Iᶜ.sup' hI (eq22Coeffs I f) → c = eq22Coeffs I f) := by
  have hMass := unmeasured_mass I c f hc.2.1 hc.2.2
  have hpos : 0 < ((Iᶜ).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hSup : Iᶜ.sup' hI (eq22Coeffs I f) = residualMean I f := calc
    Iᶜ.sup' hI (eq22Coeffs I f) = Iᶜ.sup' hI (fun _ => residualMean I f) :=
      Finset.sup'_congr hI rfl (fun _ hi => ite_eq_right (Finset.mem_compl.mp hi))
    _ = residualMean I f := Finset.sup'_const _ _
  rw [hSup]
  constructor
  · apply (div_le_iff₀ hpos).mpr
    rw [← hMass, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i hi => Finset.le_sup' c hi)
  · intro hBest
    have hCap : ∀ i ∈ Iᶜ, c i ≤ residualMean I f :=
      fun i hi => (Finset.le_sup' c hi).trans hBest
    funext i
    by_cases hi : i ∈ I
    · simpa [eq22Coeffs, hi] using hc.2.2 i hi
    · have hi' : i ∈ Iᶜ := Finset.mem_compl.mpr hi
      rw [eq22Coeffs, ite_eq_right hi]
      by_contra hne
      have hlt := Finset.sum_lt_sum hCap ⟨i, hi', lt_of_le_of_ne (hCap i hi') hne⟩
      rw [hMass, mean_mass I hI f] at hlt
      exact (lt_irrefl _) hlt

private theorem log_bound_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x * Real.log y - x * Real.log x < y - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa using hy
  have hratio : 0 < y / x := div_pos hy h
  have hratioNe : y / x ≠ 1 := by
    intro he
    exact hne (by simpa using ((div_eq_iff h.ne').mp he).symm)
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hratio hratioNe) h
  have hm : x * (y / x) = y := by rw [mul_comm, div_mul_cancel₀ _ h.ne']
  have hR : x * (y / x - 1) = y - x := by rw [mul_sub, hm, mul_one]
  rw [Real.log_div hy.ne' h.ne', hR, mul_sub] at hlog
  exact hlog

private theorem log_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y - x * Real.log x ≤ y - x := by
  by_cases he : x = y
  · simp [he]
  exact (log_bound_strict hx hy he).le

/-- In the fixed eigenbasis the diagonal von Neumann entropy is uniquely
maximized by Eq. (22), including at the boundary of the probability simplex. -/
theorem eq22_entropy (I : Finset (Fin d)) (hI : Iᶜ.Nonempty) (f c : Fin d → ℝ)
    (hc : FitsEigenData I f c) :
    entropy c ≤ entropy (eq22Coeffs I f) ∧
      (entropy (eq22Coeffs I f) ≤ entropy c → c = eq22Coeffs I f) := by
  let R := 1 - ∑ i ∈ I, f i
  let z := residualMean I f
  have hMass : ∑ j ∈ Iᶜ, c j = R := unmeasured_mass I c f hc.2.1 hc.2.2
  have hR : 0 ≤ R := hMass ▸ Finset.sum_nonneg (fun i _ => hc.1 i)
  by_cases hzero : R = 0
  · have hSame : c = eq22Coeffs I f := by
      funext i
      by_cases hi : i ∈ I
      · simpa [eq22Coeffs, hi] using hc.2.2 i hi
      · have hle : c i ≤ ∑ j ∈ Iᶜ, c j :=
          Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_compl.mpr hi)
        rw [hMass, hzero] at hle
        have he : c i = 0 := le_antisymm hle (hc.1 i)
        rw [eq22Coeffs, ite_eq_right hi, residualMean]
        change c i = R / ((Iᶜ).card : ℝ)
        rw [he, hzero, zero_div]
    simp [hSame]
  have hz : 0 < z := div_pos (lt_of_le_of_ne hR (Ne.symm hzero))
    (by exact_mod_cast Finset.card_pos.mpr hI)
  have hTarget : ∑ j ∈ Iᶜ, eq22Coeffs I f j * Real.log (eq22Coeffs I f j) =
      R * Real.log z := calc
    (∑ j ∈ Iᶜ, eq22Coeffs I f j * Real.log (eq22Coeffs I f j)) =
        ∑ _j ∈ Iᶜ, z * Real.log z :=
      Finset.sum_congr rfl fun j hj => by simp [z, eq22Coeffs, Finset.mem_compl.mp hj]
    _ = R * Real.log z := by rw [← Finset.sum_mul, mean_mass I hI f]
  have hData : ∑ j ∈ I, c j * Real.log (c j) =
      ∑ j ∈ I, eq22Coeffs I f j * Real.log (eq22Coeffs I f j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hc.2.2 i hi, eq22Coeffs, ite_eq_left hi]
  have hDiff : ∑ j ∈ Iᶜ, (z - c j) = 0 := by
    rw [Finset.sum_sub_distrib, mean_mass I hI f, hMass, sub_self]
  have hEnt : ∀ q : Fin d → ℝ,
      entropy q = -((∑ j ∈ I, q j * Real.log (q j)) +
        ∑ j ∈ Iᶜ, q j * Real.log (q j)) := by
    intro q
    rw [Finset.sum_add_sum_compl I, entropy]
  have hStep : ∀ j ∈ Iᶜ, c j * Real.log z - c j * Real.log (c j) ≤ z - c j :=
    fun j _ => log_bound (hc.1 j) hz
  constructor
  · have hs := Finset.sum_le_sum hStep
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, hDiff] at hs
    rw [hEnt, hEnt, hData, hTarget]
    linarith
  · intro hBest
    funext i
    by_cases hi : i ∈ I
    · simpa [eq22Coeffs, hi] using hc.2.2 i hi
    · change c i = if i ∈ I then f i else z
      rw [ite_eq_right hi]
      by_contra hne
      have hs := Finset.sum_lt_sum hStep ⟨i, Finset.mem_compl.mpr hi,
        log_bound_strict (hc.1 i) hz hne⟩
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, hDiff] at hs
      rw [hEnt, hEnt, hData, hTarget] at hBest
      linarith

/-- Assemble a matrix from its coefficients in the known eigenbasis. -/
def eigenDensity (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℝ) :
    DensityMatrix d :=
  ⟨∑ i, (c i : ℂ) • P i⟩

/-- The density matrix of Eq. (22) is the measured weighted sum plus the
uniform residual coefficient times the sum of the unmeasured projectors. -/
theorem eq22_matrix (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (I : Finset (Fin d)) (f : Fin d → ℝ) :
    (eigenDensity P (eq22Coeffs I f)).mat =
      (∑ i ∈ I, (f i : ℂ) • P i) + (residualMean I f : ℂ) • ∑ i ∈ Iᶜ, P i := by
  change (∑ i, (eq22Coeffs I f i : ℂ) • P i) = _
  rw [← Finset.sum_add_sum_compl I, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [eq22Coeffs, hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [eq22Coeffs, Finset.mem_compl.mp hi]

/-- Nonnegative normalized coefficients of positive trace-one eigenprojectors
assemble to a density matrix. -/
theorem eigen_state (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℝ)
    (hP : ∀ i, (P i).PosSemidef) (hTrace : ∀ i, (P i).trace = 1)
    (hc : ∀ i, 0 ≤ c i) (hSum : (∑ i, c i) = 1) :
    (eigenDensity P c).IsState := by
  have hPSD : (eigenDensity P c).mat.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    exact (hP i).smul (Complex.zero_le_real.mpr (hc i))
  refine ⟨hPSD.isHermitian, hPSD, ?_⟩
  simp only [eigenDensity, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hTrace, mul_one]
  exact_mod_cast hSum

/-- Trace-orthonormal eigenprojectors read back their actual assembled
coefficients, as in Eq. (15). -/
theorem eigen_expect (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℝ)
    (hP : ∀ i j, (P i * P j).trace = if i = j then 1 else 0) (i : Fin d) :
    vqtExpectation (P i) (eigenDensity P c) = c i := by
  simp only [vqtExpectation, eigenDensity, Matrix.mul_sum, Matrix.trace_sum]
  have hterm (j : Fin d) : (P i * ((c j : ℂ) • P j)).trace =
      if j = i then (c i : ℂ) else 0 := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hP]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  simp only [hterm]
  simp

/-- The unique minimax and maximum-entropy coefficient assignments produce
the same actual matrix in the given eigenbasis. -/
theorem same_eigen_state (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (I : Finset (Fin d)) (hI : Iᶜ.Nonempty) (f c q : Fin d → ℝ)
    (hc : FitsEigenData I f c) (hq : FitsEigenData I f q)
    (hVQT : Iᶜ.sup' hI c ≤ Iᶜ.sup' hI (eq22Coeffs I f))
    (hME : entropy (eq22Coeffs I f) ≤ entropy q) :
    eigenDensity P c = eigenDensity P q := by
  rw [(eq29_unique I hI f c hc).2 hVQT, (eq22_entropy I hI f q hq).2 hME]

end QatlibQuantumMeasurement.Papers.MaxEntVar13
