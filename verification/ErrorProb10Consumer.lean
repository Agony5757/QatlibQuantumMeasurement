module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.ErrorProb10.RayleighAndSixState

open QatlibQuantumMeasurement.Papers.ErrorProb10

/-- Pinsker quadratic lower bound on KL divergence and non-asymptotic Sanov upper bound. -/
example {q p : Fin 2 → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    (1 / 2) * ∑ x : Fin 2, (q x - p x) ^ 2 ≤ klDiv q p :=
  klDiv_ge_half_sum_sq hq hp hp_pos

example {p : Fin 2 → ℝ} (hp_pos : ∀ a, 0 < p a) (A : Set (Fin 2 → ℝ)) (R : ℝ)
    (hR : ∀ q : Fin 2 → ℝ, IsProbDist q → q ∈ A → R ≤ klDiv q p) :
    sanovProb p 10 A ≤ ((10 + 1 : ℕ) : ℝ) ^ (Fintype.card (Fin 2)) * Real.exp (-(10 : ℝ) * R) :=
  sanov_nonasymp_upper_bound (by norm_num) hp_pos A R hR

/-- Six-state qubit POVM Born rule and exact inverse Fisher matrix Eq. (25). -/
example (s : Fin 3 → ℝ) (hs : sqNorm s < 1) :
    (∑ x : Fin 6, sixStatePOVM x = 1) ∧
    (∀ x : Fin 6, (qubitState s * sixStatePOVM x).trace = (sixStateProb s x : ℂ)) ∧
    (fisherMatrixLinear sixStateV sixStateW s).PosDef :=
  ⟨(sixState_born_and_fisher_inv_eq25 s hs).1,
    (sixState_born_and_fisher_inv_eq25 s hs).2.1,
    (sixState_born_and_fisher_inv_eq25 s hs).2.2.2.2.1⟩

/-- Confirmed errata `e001` (HS² = 2 T² on qubits) and `e002` (overcomplete MLE fails Eq. A.35), plus sample inversion. -/
example (s s' : Fin 3 → ℝ) :
    ((qubitState s - qubitState s') * (qubitState s - qubitState s')).trace =
      (((1 / 2 : ℝ) * sqNorm (s - s') : ℝ) : ℂ) :=
  sixState_hs_vs_trace_erratum_e001.1 s s'

example := sixState_overcomplete_mle_erratum_e002 (1 / 20) (by norm_num) (by norm_num)

example {p : Fin 2 → ℝ} (hp_pos : ∀ a, 0 < p a) (A : Set (Fin 2 → ℝ)) (R δ : ℝ)
    (hR_pos : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : ∀ q : Fin 2 → ℝ, IsProbDist q → q ∈ A → R ≤ klDiv q p)
    (N : ℕ)
    (hN_bound : (2 / R) * Real.log (1 / δ) + (8 * ((Fintype.card (Fin 2) : ℝ) + 1) / R) ^ 2 + 1 ≤ (N : ℝ)) :
    sanovProb p N A ≤ δ :=
  sample_complexity_error_prob_inversion hp_pos A R δ hR_pos hδ0 hδ1 hR N hN_bound
