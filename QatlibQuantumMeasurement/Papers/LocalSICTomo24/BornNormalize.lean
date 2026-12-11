module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.BornPairing
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICComplete
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalBorn

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The product SIC effects over all outcome words sum to identity on the
space indexed by the qubit words, including the empty register. -/
theorem sum_wordEffect (n : ℕ) :
    (∑ w : Fin n → Fin 4, wordEffect w) = 1 := by
  classical
  ext t s
  simp only [Matrix.sum_apply, wordEffect, Matrix.one_apply]
  refine (Fintype.prod_sum (κ := fun _ : Fin n => Fin 4)
    (fun i m => sicWeight m (s i) (t i))).symm.trans ?_
  simp_rw [sum_sicWeight]
  by_cases h : s = t
  · subst t
    simp
  · have hd : ∃ i, s i ≠ t i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hd
    rw [show (if t = s then (1 : ℂ) else 0) = 0 by simp [Ne.symm h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Completeness of the product effects normalizes the sum of the exact
complex Born trace pairings to the trace of the MPO density matrix. -/
theorem sum_born_eq_trace (sites : List (SiteTensor I)) :
    (∑ w : Fin sites.length → Fin 4, (densityOperator sites * wordEffect w).trace) =
      (densityOperator sites).trace := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, sum_wordEffect, Matrix.mul_one]

/-- The initial total mass of the transfer sampler is the real trace of the
density matrix defined by the same physical MPO. -/
theorem prefixMass_eq_densityTrace (sites : List (SiteTensor I)) :
    prefixMass 1 sites = (densityOperator sites).trace.re := by
  rw [← sum_wordMass]
  simp_rw [wordMass_eq_outcomeTrace, Matrix.one_mul, ← born_eq_outcomeTrace]
  change (∑ w, Complex.reAddGroupHom (densityOperator sites * wordEffect w).trace) = _
  rw [← map_sum, sum_born_eq_trace]
  rfl

/-- A trace-one physical MPDO yields the usual global Born probabilities
when sampled by the local SIC chain. -/
theorem mpdo_chainMass_eq_born (C : List (K → Bool → Matrix I I ℂ))
    (hn : (densityOperator (C.map mpdoTensor)).trace = 1)
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    chainMass 1 (C.map mpdoTensor) w =
      (densityOperator (C.map mpdoTensor) * wordEffect w).trace.re := by
  rw [mpdo_chainMass_eq_wordMass C (by rw [prefixMass_eq_densityTrace, hn]; rfl),
    wordMass_eq_outcomeTrace, Matrix.one_mul, ← born_eq_outcomeTrace]

/-- For nonzero total density trace, the sampler implements the Born law
of the density normalized by its trace. -/
theorem mpdo_chainMass_eq_normalizedBorn (C : List (K → Bool → Matrix I I ℂ))
    (hn : (densityOperator (C.map mpdoTensor)).trace.re ≠ 0)
    (w : Fin (C.map mpdoTensor).length → Fin 4) :
    chainMass 1 (C.map mpdoTensor) w =
      ((((densityOperator (C.map mpdoTensor)).trace.re⁻¹ : ℝ) : ℂ) •
        densityOperator (C.map mpdoTensor) * wordEffect w).trace.re := by
  rw [chainMass_eq_joint _ _ w (by rw [prefixMass_eq_densityTrace]; exact hn)
      (mpdo_wordMass_nonneg C),
    prefixMass_eq_densityTrace, wordMass_eq_outcomeTrace, Matrix.one_mul,
    ← born_eq_outcomeTrace, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    div_eq_inv_mul]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
