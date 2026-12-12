module

import QatlibQuantumMeasurement.Papers.SchattenConv07.SchattenRates
import QatlibQuantumMeasurement.Papers.SchattenConv07.NonCommAndRates

/-!
# Ordinary consumer for `SchattenConv07` (`0711.0721v1`)

Exercises both the general non-commuting matrix Schatten inequalities (Lemmas 1–3, Theorem 1,
Corollary 1) and the countable `ℓ¹/ℓᵖ(ℕ)` results (Theorem 1, Corollaries 1–2, Examples 1–4,
and the Example 1 printed-bound erratum counterexample).
-/

namespace SchattenConv07Consumer

open QatlibQuantumMeasurement.Papers.SchattenConv07 Filter Topology

example {d : Type*} [Fintype d] [DecidableEq d] (A P : Matrix d d ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) :
    (P * A * P).traceNorm + ((1 - P) * A * (1 - P)).traceNorm ≤ A.traceNorm :=
  traceNorm_block_diag_le A P hPh hPi

example {d : Type*} [Fintype d] [DecidableEq d] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Matrix d d ℂ) (A : Matrix d d ℂ)
    (hPh : ∀ i ∈ s, (P i).IsHermitian) (hPi : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    (∑ i ∈ s, P i * A * P i).traceNorm ≤ A.traceNorm :=
  traceNorm_sum_orthogonalProj_le s P A hPh hPi horth

example {d : Type*} [Fintype d] [DecidableEq d] {p : ℝ} (hp : 1 < p)
    (A₀ A : Matrix d d ℂ) (hA₀_h : A₀.IsHermitian) (S : Finset d)
    (hA₀ : A₀.traceNorm = 1) (hA : A.traceNorm = 1) :
    (A₀ - A).traceNorm ≤
      3 * (S.card : ℝ) ^ ((p - 1) / p) * schattenNorm (A₀ - A) p +
        2 * ∑ i ∈ Sᶜ, |hA₀_h.eigenvalues i| :=
  matrix_theorem1_hermitian hp A₀ A hA₀_h S hA₀ hA

example {d : Type*} [Fintype d] [DecidableEq d] {p : ℝ} (hp : 1 < p)
    (A₀ : Matrix d d ℂ) (A : ℕ → Matrix d d ℂ)
    (hA₀ : A₀.traceNorm = 1) (hA : ∀ m, (A m).traceNorm = 1)
    (hconv : Tendsto (fun m => schattenNorm (A₀ - A m) p) atTop (𝓝 0)) :
    Tendsto (fun m => (A₀ - A m).traceNorm) atTop (𝓝 0) :=
  matrix_corollary1 hp A₀ A hA₀ hA hconv

example {p : ℝ} (hp : 1 < p) (a₀ a : ℕ → ℂ)
    (hs₀ : Summable (fun n => ‖a₀ n‖)) (hsa : Summable (fun n => ‖a n‖))
    (h₀ : seqL1Norm a₀ = 1) (ha : seqL1Norm a = 1)
    (hne : 0 < seqLpNorm p (fun n => a₀ n - a n)) :
    let q : ℝ := p / (p - 1)
    seqL1Norm (fun n => a₀ n - a n) ≤
      (3 * (tailCutoff a₀ (seqLpNorm p (fun n => a₀ n - a n)) : ℝ) ^ (1 / q) + 2) *
        seqLpNorm p (fun n => a₀ n - a n) :=
  seq_corollary2 hp a₀ a hs₀ hsa h₀ ha hne

example {p α C : ℝ} (hp : 1 < p) (hα : 1 < α) (hα_lt : α < 2 - 1 / p) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (heq : ∀ n, ‖a₀ n‖ = C * ((n + 1 : ℕ) : ℝ) ^ (-α))
    (ε : ℕ → ℝ) (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let q : ℝ := p / (p - 1)
    Tendsto (fun m => (3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) + 2) * ε m) atTop atTop :=
  example3_corollary2_rhs_tendsto_atTop hp hα hα_lt hC a₀ heq ε hε_pos hε_lim

example {p β C : ℝ} (hp : 1 < p) (hβ : 0 < β) (hC : 0 < C)
    (a₀ : ℕ → ℂ) (hdecay : ∀ n, ‖a₀ n‖ ≤ C * Real.exp (-β * (n : ℝ)))
    (ε : ℕ → ℝ) (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let q : ℝ := p / (p - 1)
    Tendsto (fun m => (3 * (tailCutoff a₀ (ε m) : ℝ) ^ (1 / q) + 2) * ε m) atTop (𝓝 0) :=
  example4_corollary2_rhs_tendsto_zero hp hβ hC a₀ hdecay ε hε_pos hε_lim

example :
    ∃ (p α C : ℝ) (N : ℕ) (a₀ a : ℕ → ℂ),
      1 < p ∧ 1 < α ∧ 0 < C ∧ 1 ≤ N ∧
      Summable (fun n => ‖a₀ n‖) ∧ Summable (fun n => ‖a n‖) ∧
      seqL1Norm a₀ = 1 ∧ seqL1Norm a = 1 ∧
      (∀ n, ‖a₀ n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-α)) ∧
      3 * (N : ℝ) ^ ((p - 1) / p) * seqLpNorm p (fun n => a₀ n - a n) +
        2 / ((α - 1) * (N : ℝ) ^ (α - 1)) <
        seqL1Norm (fun n => a₀ n - a n) :=
  example1_printed_bound_fails

end SchattenConv07Consumer
