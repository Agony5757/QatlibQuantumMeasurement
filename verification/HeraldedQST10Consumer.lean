module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.HeraldedQST10.ParentHamiltonianGap

open QatlibQuantumMeasurement.Papers.HeraldedQST10
open scoped Matrix ComplexOrder

/-- Projection anticommutator bound (Lemma for Nachtergaele/parent-Hamiltonian spectral gap). -/
example {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (hPQP : (P * Q * P).IsHermitian) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ i : Fin 2, hPQP.eigenvalues i ≠ 1 → hPQP.eigenvalues i ≤ γ ^ 2) :
    (P * Q + Q * P + (γ : ℂ) • (P + Q)).PosSemidef :=
  anticommutator_posSemidef_of_projection_spectrum hPh hP2 hQh hQ2 hPQP hγ0 hγ

/-- Trace difference of projection expectations bounded by trace norm, and trace norm vs Hilbert–Schmidt norm. -/
example {P ρ σ : Matrix (Fin 2) (Fin 2) ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) :
    |(P * ρ).trace.re - (P * σ).trace.re| ≤ (ρ - σ).traceNorm :=
  projection_trace_diff_le_traceNorm hPh hP2

example {Δ : Matrix (Fin 2) (Fin 2) ℂ} (hΔ : Δ.IsHermitian) :
    Δ.traceNorm ≤ Real.sqrt (Fintype.card (Fin 2) : ℝ) *
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (Δ i j)) :=
  traceNorm_le_sqrt_card_mul_hsNorm hΔ

/-- Periodic MPS amplitude bond-sum expansion and GHZ local indistinguishability. -/
example (A : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 3 → Fin 2) :
    mpsAmplitude A s =
      ∑ α : Fin 3 → Fin 2, ∏ j : Fin 3, A j (s j) (α j) (α (cycNext (by norm_num) j)) :=
  mpsAmplitude_eq_bond_sum (by norm_num) A s

example (φ : ℝ) :
    ∑ s : Fin 3 → Fin 2, Complex.normSq (ghzVec 3 φ s) = 1 :=
  (ghz_local_indistinguishable_and_string_witness (n := 3) (by norm_num) φ).1
