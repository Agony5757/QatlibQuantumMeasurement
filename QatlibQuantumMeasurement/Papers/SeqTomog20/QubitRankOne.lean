module

public import QatlibQuantumMeasurement.Papers.SeqTomog20.SequentialNecessity

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SeqTomog20

open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

/-- The two qubit Kraus matrices of Example 2 in amplitude coordinates. -/
def rankOneKraus (a b : ℝ) (o : Fin 2) : Operator 2 :=
  if o = 0 then !![(a : ℂ), (b : ℂ); (a : ℂ), -(b : ℂ)]
  else !![(b : ℂ), -Complex.I * (a : ℂ); (b : ℂ), Complex.I * (a : ℂ)]

private theorem rankOne_total (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) = 1) :
    (∑ o, (rankOneKraus a b o)ᴴ * rankOneKraus a b o) = 1 := by
  have hc : (2 : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneKraus, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.conj_ofReal, Complex.conj_I] <;>
    linear_combination (norm := ring_nf) hc
  simp [Complex.I_sq]

private noncomputable def rankOneInstrument (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) = 1) :
    Instrument (Fin 2) 2 2 := Instrument.ofKraus (rankOneKraus a b) (rankOne_total a b h)

private theorem traceDual_conj (Φ : Operator 2 →ₗ[ℂ] Operator 2) (K B : Operator 2)
    (hΦ : ∀ A, Φ A = K * A * Kᴴ) : traceDual Φ B = Kᴴ * B * K := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [trace_dual_mul, hΦ]
  calc
    (B * (K * A * Kᴴ)).trace = (((B * K) * A) * Kᴴ).trace := by simp only [mul_assoc]
    _ = (Kᴴ * ((B * K) * A)).trace := Matrix.trace_mul_comm _ _
    _ = (Kᴴ * B * K * A).trace := by simp only [mul_assoc]

private theorem rankOne_effect (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) = 1)
    (word : Fin 2 → Fin 2) :
    recordEffect (rankOneInstrument a b h) 2 word =
      (rankOneKraus a b (word 0))ᴴ *
        ((rankOneKraus a b (word 1))ᴴ * rankOneKraus a b (word 1)) *
        rankOneKraus a b (word 0) := by
  have hzero : recordEffect (rankOneInstrument a b h) 0
      (Fin.tail (Fin.tail word)) = 1 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    rw [trace_recordEffect, one_mul]
    rfl
  rw [recordEffect_succ, recordEffect_succ, hzero]
  simp only [rankOneInstrument]
  rw [traceDual_conj _ _ _ (Instrument.ofKraus_branch _ _ _)]
  rw [traceDual_conj _ _ _ (Instrument.ofKraus_branch _ _ _), mul_one]
  rfl

private def qubitCoeff (a b : ℝ) : ℂ :=
  2 * (a : ℂ) * (b : ℂ) * ((a : ℂ)^2 - (b : ℂ)^2)

private def qubitRecordMatrix (a b : ℝ) (i j : Fin 2) : Operator 2 :=
  let q := qubitCoeff a b
  let ea := (a : ℂ)^2
  let eb := (b : ℂ)^2
  if i = 0 then
    if j = 0 then !![ea, q; q, eb] else !![ea, -q; -q, eb]
  else
    if j = 0 then !![eb, -Complex.I * q; Complex.I * q, ea]
    else !![eb, Complex.I * q; -Complex.I * q, ea]

private theorem qubit_record_formula (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) = 1)
    (i j : Fin 2) :
    recordEffect (rankOneInstrument a b h) 2 ![i,j] = qubitRecordMatrix a b i j := by
  rw [rankOne_effect]
  have hi : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  have hc : (2 : ℂ) * ((a : ℂ)^2 + (b : ℂ)^2) = 1 := by exact_mod_cast h
  ext u v
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    simp [rankOneKraus, qubitRecordMatrix, qubitCoeff, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.conj_ofReal, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq, hi, Complex.I_pow_four])
  all_goals first
    | linear_combination (a : ℂ)^2 * hc
    | linear_combination (b : ℂ)^2 * hc
    | ring

private def qubitX : Operator 2 := !![0, 1; 1, 0]
private def qubitY : Operator 2 := !![0, -Complex.I; Complex.I, 0]
private def qubitZ : Operator 2 := !![1, 0; 0, -1]

private theorem eq_qubit_pauli_coordinates (A : Operator 2) :
    A = ((A 0 0 + A 1 1) / 2) • (1 : Operator 2) +
      ((A 0 0 - A 1 1) / 2) • qubitZ +
      ((A 0 1 + A 1 0) / 2) • qubitX +
      (Complex.I * (A 0 1 - A 1 0) / 2) • qubitY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitX, qubitY, qubitZ, Matrix.smul_apply, Matrix.add_apply] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;> ring

private theorem rankOne_span (a b : ℝ)
    (hn : 2 * (a ^ 2 + b ^ 2) = 1)
    (hq : qubitCoeff a b ≠ 0)
    (hd : (a : ℂ)^2 - (b : ℂ)^2 ≠ 0) :
    Submodule.span ℂ (Set.range (recordEffect (rankOneInstrument a b hn) 2)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (recordEffect (rankOneInstrument a b hn) 2))
  have hR (i j : Fin 2) : qubitRecordMatrix a b i j ∈ S := by
    rw [← qubit_record_formula a b hn i j]
    exact Submodule.subset_span ⟨![i,j], rfl⟩
  have hc : (2 : ℂ) * ((a : ℂ)^2 + (b : ℂ)^2) = 1 := by exact_mod_cast hn
  have h1 : (1 : Operator 2) ∈ S := by
    have he : qubitRecordMatrix a b 0 0 + qubitRecordMatrix a b 0 1 +
        qubitRecordMatrix a b 1 0 + qubitRecordMatrix a b 1 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qubitRecordMatrix, Matrix.add_apply] <;>
        linear_combination hc
    rw [← he]
    exact S.add_mem (S.add_mem (S.add_mem (hR 0 0) (hR 0 1)) (hR 1 0)) (hR 1 1)
  have sX : qubitX ∈ S := by
    have he : qubitRecordMatrix a b 0 0 - qubitRecordMatrix a b 0 1 =
        (2 * qubitCoeff a b) • qubitX := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qubitRecordMatrix, qubitX, Matrix.sub_apply, Matrix.smul_apply] <;> ring
    have hm := S.sub_mem (hR 0 0) (hR 0 1)
    rwa [he, S.smul_mem_iff (mul_ne_zero (by norm_num) hq)] at hm
  have sY : qubitY ∈ S := by
    have he : qubitRecordMatrix a b 1 0 - qubitRecordMatrix a b 1 1 =
        (2 * qubitCoeff a b) • qubitY := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qubitRecordMatrix, qubitY, Matrix.sub_apply, Matrix.smul_apply] <;> ring
    have hm := S.sub_mem (hR 1 0) (hR 1 1)
    rwa [he, S.smul_mem_iff (mul_ne_zero (by norm_num) hq)] at hm
  have sZ : qubitZ ∈ S := by
    have he : qubitRecordMatrix a b 0 0 + qubitRecordMatrix a b 0 1 -
        (qubitRecordMatrix a b 1 0 + qubitRecordMatrix a b 1 1) =
        (2 * ((a : ℂ)^2 - (b : ℂ)^2)) • qubitZ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qubitRecordMatrix, qubitZ, Matrix.sub_apply, Matrix.smul_apply] <;> ring
    have hm := S.sub_mem (S.add_mem (hR 0 0) (hR 0 1)) (S.add_mem (hR 1 0) (hR 1 1))
    rwa [he, S.smul_mem_iff (mul_ne_zero (by norm_num) hd)] at hm
  apply Submodule.eq_top_iff'.mpr
  intro A
  change A ∈ S
  rw [eq_qubit_pauli_coordinates A]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ sZ))
    (S.smul_mem _ sX)) (S.smul_mem _ sY)

/-- The two rank-one Kraus matrices in Example 2, after multiplying out its
unitaries and putting the normalization factor inside each Kraus matrix. -/
noncomputable def exampleTwoKraus (p : ℝ) (o : Fin 2) : Operator 2 :=
  rankOneKraus (Real.sqrt (1 - p) / 2) (Real.sqrt (1 + p) / 2) o

/-- Example 2 of Zhuravlev and Filippov. Throughout the open parameter
interval, the specified single-Kraus branches define a qubit instrument
whose two-step measurement record determines every density operator. -/
theorem example_two_informationally_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ I : Instrument (Fin 2) 2 2,
      (∀ o A, I.branch o A = exampleTwoKraus p o * A * (exampleTwoKraus p o)ᴴ) ∧
      ∀ A B : Operator 2, IsDensityOperator A → IsDensityOperator B →
        (∀ word : Fin 2 → Fin 2, (repeatBranch I 2 word A).trace.re =
          (repeatBranch I 2 word B).trace.re) → A = B := by
  let a := Real.sqrt (1 - p) / 2
  let b := Real.sqrt (1 + p) / 2
  have ha2 : a ^ 2 = (1 - p) / 4 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hb2 : b ^ 2 = (1 + p) / 4 := by
    dsimp [b]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hn : 2 * (a ^ 2 + b ^ 2) = 1 := by rw [ha2, hb2]; ring
  have hda : a ^ 2 - b ^ 2 ≠ 0 := by rw [ha2, hb2]; intro he; linarith
  have hd : (a : ℂ)^2 - (b : ℂ)^2 ≠ 0 := by exact_mod_cast hda
  have ha : a ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num))
  have hb : b ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num))
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hq : qubitCoeff a b ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hac) hbc) hd
  refine ⟨rankOneInstrument a b hn, ?_, ?_⟩
  · intro o A
    rfl
  · intro A B hA hB he
    exact eq_of_spanning_record_probs (rankOneInstrument a b hn) 2
      (rankOne_span a b hn hq hd) A B hA.1 hB.1 he

end QatlibQuantumMeasurement.Papers.SeqTomog20
