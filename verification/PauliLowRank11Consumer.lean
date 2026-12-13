module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.PauliLowRank11.PauliParseval
import QatlibQuantumMeasurement.Papers.PauliLowRank11.RecoveryAndNNQ

open QatlibQuantumMeasurement.Papers.PauliLowRank11
open scoped BigOperators Matrix

/-! Ordinary consumer exercising the compiled public API of `PauliLowRank11` across
`PauliParseval` and `RecoveryAndNNQ`. -/

/-- Sec. 2.2 Eq. (8) tail trace-norm bound and Prop. 2.3 Eq. (10). -/
example {d r : ℕ} (hd : 0 < d) (hr0 : 0 < r) (hrd : r ≤ d)
    (σ : Fin d → ℝ) (hanti : Antitone σ) (htr : ∑ i : Fin d, σ i = 1)
    {err C0 C1 noise : ℝ} (hC1 : 0 ≤ C1)
    (heq7 : err ≤ C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise +
      C1 * (∑ i : Fin d, if (i : ℕ) < r then 0 else σ i) / (r : ℝ)) :
    err ≤ C0 * Real.sqrt ((r * d : ℕ) : ℝ) * noise + C1 / (r : ℝ) - C1 / (d : ℝ) :=
  (density_tail_trace_norm_and_eq8 hd hr0 hrd σ hanti htr hC1 heq7).2

/-- Sec. 3.1 Eqs. (25)–(26) sample complexity `O(r d log^6 d)` & mean RIP error bound. -/
example {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {m E0 C4 K lam : ℝ} (hE0 : 0 ≤ E0) (hC4 : 0 < C4) (hK : 0 < K) (hlam : 1 ≤ lam)
    (hm : lam * (4 * C4 ^ 2 * (d : ℝ) * (r : ℝ) * K ^ 2 * (Real.log d) ^ 6) ≤ m)
    (heq22 : E0 ≤ 2 * Real.sqrt (E0 + 1) * (Real.sqrt r * C4 * K * (Real.log d) ^ 3) *
      Real.sqrt ((d : ℝ) / m)) :
    E0 ≤ 1 / lam + 1 / Real.sqrt lam :=
  (mean_rip_error_bound_eq25_eq26 hd hr hE0 hC4 hK hlam hm heq22).2.2

/-- Sec. 3.2 Eqs. (40)–(43) Gaussian metric bound `d_G ≤ 2 R ‖·‖_X` & Dudley integrals Eqs. (50)–(55). -/
example {ι : Type*} [Fintype ι] {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) (R : ℝ)
    (hX : Real.sqrt (∑ i : Fin m, ‖hsPair (V i) X‖ ^ 2) ≤ R)
    (hY : Real.sqrt (∑ i : Fin m, ‖hsPair (V i) Y‖ ^ 2) ≤ R) :
    gaussianMetric V X Y ≤ 2 * R * maxInnerNorm V (X - Y) :=
  (gaussianMetric_le_two_R_maxInnerNorm_eq42_eq43 V X Y).2 R hX hY

example {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∫ y in Set.Ioi (1 / A), Real.log (1 + 2 * K * y) / y ^ 2 ≤ A * Real.log (1 + 2 * K / A) + A :=
  (dudley_small_scale_integrals_eq50_eq53 hA hK).2.2.1

example {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) ^ (1 / Real.log d) = Real.exp 1 :=
  (schatten_duality_parameters_eq58_eq59 hd).2.2.2

/-- Sec. 4 Eq. (60) concrete matrix NNQ property `A(B₁) ⊇ √(d/m) B₂`. -/
example {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (S : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (horth : ∀ i j : Fin m, hsPair (S i) (S j) = if i = j then 1 else 0)
    (y : Fin m → ℂ) (hy : ∑ i : Fin m, ‖y i‖ ^ 2 ≤ (d : ℝ) / (m : ℝ)) :
    let X : Matrix (Fin d) (Fin d) ℂ :=
      (((Real.sqrt m / (d : ℝ) : ℝ) : ℂ)) • ∑ i : Fin m, y i • S i
    scaledSamplingOp d S X = y ∧ Real.sqrt d * Real.sqrt (frobSq X).re ≤ 1 :=
  let h := pauli_sampling_nnq_property_eq60 hd hm S horth y hy
  ⟨h.1, h.2.2⟩
