module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.AuxSystem25.AuxCorrelatedTomography

open QatlibQuantumMeasurement.Papers.AuxSystem25

/-- Eqs. (14)–(17): exact equivalence between quantum-controlled and classical-bit phase mechanisms. -/
example (ik jk fm : ZMod 2) :
    phaseControlPhase ik jk fm = classicalSPhase ik jk fm ∧
    phaseControlPhase ik jk fm = iAt ((ik + jk) * fm) * signAt (jk * (ik + jk) * fm) :=
  phase_mechanisms_quantum_classical_equivalence.2.1 ik jk fm

/-- Appendix B & C: Hankel `n_f = 2n - 1` Gate Matrix is linearly independent for every `n`,
whereas single-gate `n_f = n` is impossible for `n ≥ 2`. -/
example : IsLinearlyIndependentGateMatrix (hankelGateMatrix 3) :=
  hankel_gate_matrix_linearly_independent 3

example (M : Fin 3 → Fin 3 → Fin 3) :
    ¬ IsLinearlyIndependentGateMatrix (fun r c => singleBitVec (M r c)) :=
  minimal_ancilla_single_gate_impossibility (n := 3) (by norm_num) M

/-- Appendix B Global Self-Retaining Cancellation on the 3-qubit Hankel ACQST circuit. -/
example (α β : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → ℝ) :
    ∑ p : (Fin 3 → ZMod 2) × (Fin 5 → ZMod 2), acqstProb (hankelGateMatrix 3) α β p.1 p.2 = 1 :=
  (global_self_retaining_cancellation_and_purity_eq23 (hankelGateMatrix 3)
    (hankel_gate_matrix_linearly_independent 3) α β).1

/-- Appendix A: exact finite-shot bias `(1 - 2^(-N)) α` of the conditional estimator. -/
example (α : ℝ) :
    ∑ nα ∈ Finset.range (10 + 1),
      (if nα = 0 then (0 : ℝ) else α) * binomPMF 10 (1 / 2) nα = (1 - (1 / 2 : ℝ) ^ 10) * α :=
  (appendix_A_conditional_estimator_bias_and_variance 10 α).2.1

/-- Eqs. (7)–(12): optimal `1 : d` shot allocation and trace-distance scaling. -/
example :
    ((4 : ℝ) ^ 2 + 4 - 1 - 1 / 4) / (100 + 400) ≤
      (1 - 1 / 4) / 100 + ((4 : ℝ) ^ 2 - 4) / 400 :=
  (optimal_allocation_and_trace_distance_eq7_eq12 (d := 4) (N_diag := 100) (N_off := 400)
    (by norm_num) (by norm_num) (by norm_num)).2.1

/-- Method 2 purity estimation & confirmed erratum `e001` (Eq. (32) misses factor `2`). -/
example :
    2 * (1 / 4 : ℝ) ^ 2 = 1 / 2 - 2 * (1 / 2 + (1 / 4 : ℝ)) * (1 / 2 - (1 / 4 : ℝ)) ∧
    (1 / 2 : ℝ) - (1 / 2) * (1 / 2) = 1 / 4 ∧ (1 / 4 : ℝ) ≠ 0 :=
  (purity_method2_eq31_eq37_and_erratum_e001 (Nα := 10) (by norm_num) (1 / 4)).1
