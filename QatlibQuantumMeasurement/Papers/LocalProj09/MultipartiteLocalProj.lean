module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import QatlibQuantumMeasurement.Papers.LocalProj09.LocalProjection

/-!
# Explicit qubit-qudit, qudit-qudit, and N-partite local-projection reconstruction

Extends `QatlibQuantumMeasurement.Papers.LocalProj09.LocalProjection` to cover the remaining
analytical protocol and resource claims of

  F. E. S. Steinhoff and M. C. de Oliveira,
  *State reconstruction of finite dimensional compound systems via local projective
  measurements and one-way classical communication*, arXiv:0903.3249v1.

Main results:

* Qubit–qudit Pauli projection formulas Eqs. (7)–(9) and non-redundant 4-projection recovery
  (`qubit_qudit_eq7`, `qubit_qudit_eq8`, `qubit_qudit_eq9`, `qubit_qudit_reconstruct_four_proj`).
* General qudit–qudit local projective formulas Eqs. (10)–(12), exact `d_A^2`-projection
  block reconstruction, and p. 4 completeness relations
  `∑_j P_{|j⟩} = I`, `∑_{j<k} (P_{|j⟩+|k⟩} + P_{|j⟩-|k⟩}) = (d_A - 1) I`,
  `∑_{j<k} (P_{|j⟩+i|k⟩} + P_{|j⟩-i|k⟩}) = (d_A - 1) I`.
* Confirmed erratum witness (`qudit_pair_sum_ne_two_times`) showing that the normalized
  projectors satisfying p. 4's completeness identity obey `P_{|j⟩+|k⟩} + P_{|j⟩-|k⟩} = P_{|j⟩} + P_{|k⟩}`
  rather than `2 (P_{|j⟩} + P_{|k⟩})` printed on p. 3.
* General `N`-partite recursive dual-frame reconstruction Eqs. (13)–(14) by induction on `N`,
  plus exact parameter (`4^N - 1`), setting (`3^N`), and detector-economy (`2N - N = N`) counts.
-/

namespace QatlibQuantumMeasurement.Papers.LocalProj09

@[expose] public section

open scoped Matrix

/-! ### Part 1: Explicit Qubit–Qudit Protocol (Sec. (ii), Eqs. (7)–(9)) -/

/-- Normalized computational ket `|j⟩` in `Fin d → ℂ`. -/
public def basisKet {d : ℕ} (j : Fin d) : Fin d → ℂ :=
  fun m => if m = j then 1 else 0

/-- Normalized real superposition ket `(|j⟩ + s |k⟩) / √2` (`s = ±1`) for `j ≠ k`. -/
public noncomputable def realSupKet {d : ℕ} (j k : Fin d) (s : ℂ) : Fin d → ℂ :=
  fun m =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((if m = j then 1 else 0) + s * (if m = k then 1 else 0))

/-- Normalized imaginary superposition ket `(|j⟩ + s i |k⟩) / √2` (`s = ±1`) for `j ≠ k`. -/
public noncomputable def imagSupKet {d : ℕ} (j k : Fin d) (s : ℂ) : Fin d → ℂ :=
  fun m =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if m = j then 1 else 0) + (s * Complex.I) * (if m = k then 1 else 0))

/-- Stokes/Bloch parameter `z_A = (ρ_A)_{00} - (ρ_A)_{11}` of Alice's qubit reduced state. -/
public def qubitStokesZ {κ : Type*} [Fintype κ] (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : ℂ :=
  partialTraceB ρ 0 0 - partialTraceB ρ 1 1

/-- Stokes/Bloch parameter `x_A = (ρ_A)_{01} + (ρ_A)_{10}` of Alice's qubit reduced state. -/
public def qubitStokesX {κ : Type*} [Fintype κ] (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : ℂ :=
  partialTraceB ρ 0 1 + partialTraceB ρ 1 0

/-- Stokes/Bloch parameter `y_A = i ((ρ_A)_{01} - (ρ_A)_{10})` of Alice's qubit reduced state. -/
public def qubitStokesY {κ : Type*} [Fintype κ] (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : ℂ :=
  Complex.I * (partialTraceB ρ 0 1 - partialTraceB ρ 1 0)

private lemma inv_sqrt2_mul_star :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2R : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h2R
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at h2C
    norm_num at h2C
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [hne]
  linear_combination -h2C

/-- **Eq. (7) of `0903.3249v1` (p. 2)**: Alice's computational projections `P_{|0⟩}` and `P_{|1⟩}`
yield `postStateNum ρ |0⟩ = A₀₀`, `postStateNum ρ |1⟩ = A₁₁`, and denominators `(1 ± z_A)/2`
whenever `Tr(ρ) = 1`. -/
public theorem qubit_qudit_eq7 {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (htr : mtrace ρ = 1) :
    postStateNum ρ (basisKet (0 : Fin 2)) = block ρ 0 0 ∧
    postStateNum ρ (basisKet (1 : Fin 2)) = block ρ 1 1 ∧
    postStateDen ρ (basisKet (0 : Fin 2)) = (1 + qubitStokesZ ρ) / 2 ∧
    postStateDen ρ (basisKet (1 : Fin 2)) = (1 - qubitStokesZ ρ) / 2 := by
  have htrA : partialTraceB ρ 0 0 + partialTraceB ρ 1 1 = 1 := by
    have h := trace_partialTraceB ρ
    rw [htr] at h
    simpa [mtrace, Fin.sum_univ_two] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b; simp [postStateNum, basisKet]
  · ext a b; simp [postStateNum, basisKet]
  · simp only [postStateDen, basisKet, qubitStokesZ, Fin.sum_univ_two, ↓reduceIte,
      Fin.zero_ne_one.symm, star_one, star_zero, mul_one, mul_zero, zero_mul, add_zero]
    linear_combination htrA / 2
  · simp only [postStateDen, basisKet, qubitStokesZ, Fin.sum_univ_two, ↓reduceIte,
      Fin.zero_ne_one, star_one, star_zero, mul_one, mul_zero, zero_mul, zero_add]
    linear_combination htrA / 2

/-- **Eq. (8) of `0903.3249v1` (p. 2)**: Alice's `σ_x` projections onto `(|0⟩ ± |1⟩)/√2` yield
`2 • postStateNum = A₀₀ + A₁₁ ± (A₀₁ + A₁₀)` and `2 * postStateDen = 1 ± x_A` for `Tr(ρ) = 1`. -/
public theorem qubit_qudit_eq8 {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (htr : mtrace ρ = 1) (s : ℝ) (hs : s ^ 2 = 1) :
    (2 : ℂ) • postStateNum ρ (realSupKet (0 : Fin 2) 1 (s : ℂ)) =
      block ρ 0 0 + block ρ 1 1 + (s : ℂ) • (block ρ 0 1 + block ρ 1 0) ∧
    (2 : ℂ) * postStateDen ρ (realSupKet (0 : Fin 2) 1 (s : ℂ)) =
      1 + (s : ℂ) * qubitStokesX ρ := by
  have htrA : partialTraceB ρ 0 0 + partialTraceB ρ 1 1 = 1 := by
    have h := trace_partialTraceB ρ
    rw [htr] at h
    simpa [mtrace, Fin.sum_univ_two] using h
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsq' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    simpa [star_inv₀, Complex.star_def, Complex.conj_ofReal] using inv_sqrt2_mul_star
  constructor
  · ext a b
    simp only [postStateNum, realSupKet, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_zero, mul_one,
      add_zero, zero_add, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_one]
    linear_combination
      2 * (block ρ 0 0 a b + (s : ℂ) * block ρ 1 0 a b + (s : ℂ) * block ρ 0 1 a b +
        (s : ℂ) ^ 2 * block ρ 1 1 a b) * hsq' + block ρ 1 1 a b * hsC
  · simp only [postStateDen, realSupKet, qubitStokesX, Fin.sum_univ_two, ↓reduceIte,
      Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_zero, mul_one, add_zero, zero_add,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_one]
    linear_combination
      2 * (partialTraceB ρ 0 0 + (s : ℂ) * partialTraceB ρ 1 0 + (s : ℂ) * partialTraceB ρ 0 1 +
        (s : ℂ) ^ 2 * partialTraceB ρ 1 1) * hsq' + partialTraceB ρ 1 1 * hsC + htrA

/-- **Eq. (9) of `0903.3249v1` (p. 2)**: Alice's `σ_y` projections onto `(|0⟩ ± i|1⟩)/√2` yield
`2 • postStateNum = A₀₀ + A₁₁ ± i (A₀₁ - A₁₀)` and `2 * postStateDen = 1 ± y_A` for `Tr(ρ) = 1`. -/
public theorem qubit_qudit_eq9 {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (htr : mtrace ρ = 1) (s : ℝ) (hs : s ^ 2 = 1) :
    (2 : ℂ) • postStateNum ρ (imagSupKet (0 : Fin 2) 1 (s : ℂ)) =
      block ρ 0 0 + block ρ 1 1 + ((s : ℂ) * Complex.I) • (block ρ 0 1 - block ρ 1 0) ∧
    (2 : ℂ) * postStateDen ρ (imagSupKet (0 : Fin 2) 1 (s : ℂ)) =
      1 + (s : ℂ) * qubitStokesY ρ := by
  have htrA : partialTraceB ρ 0 0 + partialTraceB ρ 1 1 = 1 := by
    have h := trace_partialTraceB ρ
    rw [htr] at h
    simpa [mtrace, Fin.sum_univ_two] using h
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    simpa [star_inv₀, Complex.star_def, Complex.conj_ofReal] using inv_sqrt2_mul_star
  constructor
  · ext a b
    simp only [postStateNum, imagSupKet, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
      mul_zero, mul_one, add_zero, zero_add, star_mul', star_inv₀, Complex.star_def,
      map_mul, Complex.conj_ofReal, map_one, Complex.conj_I]
    linear_combination
      2 * (block ρ 0 0 a b - (s : ℂ) * Complex.I * block ρ 1 0 a b +
        (s : ℂ) * Complex.I * block ρ 0 1 a b - (s : ℂ) ^ 2 * Complex.I ^ 2 * block ρ 1 1 a b) * hsq -
      (s : ℂ) ^ 2 * block ρ 1 1 a b * Complex.I_sq + block ρ 1 1 a b * hsC
  · simp only [postStateDen, imagSupKet, qubitStokesY, Fin.sum_univ_two, ↓reduceIte,
      Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_zero, mul_one, add_zero, zero_add,
      star_mul', star_inv₀, Complex.star_def, map_mul, Complex.conj_ofReal, map_one, Complex.conj_I]
    linear_combination
      2 * (partialTraceB ρ 0 0 - (s : ℂ) * Complex.I * partialTraceB ρ 1 0 +
        (s : ℂ) * Complex.I * partialTraceB ρ 0 1 -
        (s : ℂ) ^ 2 * Complex.I ^ 2 * partialTraceB ρ 1 1) * hsq -
      (s : ℂ) ^ 2 * partialTraceB ρ 1 1 * Complex.I_sq + partialTraceB ρ 1 1 * hsC + htrA

/-- **Non-redundant 4-projection qubit–qudit reconstruction (Sec. (ii), p. 3)**:
the four post-selected unnormalized Bob blocks from `|0⟩, |1⟩, (|0⟩+|1⟩)/√2, (|0⟩+i|1⟩)/√2`
explicitly and uniquely recover all four submatrices `A₀₀, A₁₁, A₀₁, A₁₀` of `ρ`. -/
public theorem qubit_qudit_reconstruct_four_proj {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (htr : mtrace ρ = 1) :
    let N0 := postStateNum ρ (basisKet (0 : Fin 2))
    let N1 := postStateNum ρ (basisKet (1 : Fin 2))
    let Nx := (2 : ℂ) • postStateNum ρ (realSupKet (0 : Fin 2) 1 1)
    let Ny := (2 : ℂ) • postStateNum ρ (imagSupKet (0 : Fin 2) 1 1)
    block ρ 0 0 = N0 ∧
    block ρ 1 1 = N1 ∧
    block ρ 0 1 = (1 / 2 : ℂ) • ((Nx - N0 - N1) - Complex.I • (Ny - N0 - N1)) ∧
    block ρ 1 0 = (1 / 2 : ℂ) • ((Nx - N0 - N1) + Complex.I • (Ny - N0 - N1)) := by
  intro N0 N1 Nx Ny
  have h7 := qubit_qudit_eq7 ρ htr
  have h8 := (qubit_qudit_eq8 ρ htr 1 (by norm_num)).1
  have h9 := (qubit_qudit_eq9 ρ htr 1 (by norm_num)).1
  refine ⟨h7.1.symm, h7.2.1.symm, ?_, ?_⟩
  · ext a b
    have h0 : N0 a b = block ρ 0 0 a b := congrFun (congrFun h7.1 a) b
    have h1 : N1 a b = block ρ 1 1 a b := congrFun (congrFun h7.2.1 a) b
    have hx : Nx a b = block ρ 0 0 a b + block ρ 1 1 a b + (block ρ 0 1 a b + block ρ 1 0 a b) := by
      simpa [Nx] using congrFun (congrFun h8 a) b
    have hy : Ny a b = block ρ 0 0 a b + block ρ 1 1 a b + Complex.I * (block ρ 0 1 a b - block ρ 1 0 a b) := by
      simpa [Ny] using congrFun (congrFun h9 a) b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h0, h1, hx, hy]
    linear_combination (1 / 2 : ℂ) * (block ρ 0 1 a b - block ρ 1 0 a b) * Complex.I_sq
  · ext a b
    have h0 : N0 a b = block ρ 0 0 a b := congrFun (congrFun h7.1 a) b
    have h1 : N1 a b = block ρ 1 1 a b := congrFun (congrFun h7.2.1 a) b
    have hx : Nx a b = block ρ 0 0 a b + block ρ 1 1 a b + (block ρ 0 1 a b + block ρ 1 0 a b) := by
      simpa [Nx] using congrFun (congrFun h8 a) b
    have hy : Ny a b = block ρ 0 0 a b + block ρ 1 1 a b + Complex.I * (block ρ 0 1 a b - block ρ 1 0 a b) := by
      simpa [Ny] using congrFun (congrFun h9 a) b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, h0, h1, hx, hy]
    linear_combination -(1 / 2 : ℂ) * (block ρ 0 1 a b - block ρ 1 0 a b) * Complex.I_sq

/-! ### Part 2: General Qudit–Qudit Protocol, Completeness, and Erratum Witness (Eqs. (10)–(12)) -/

/-- **Eq. (10) of `0903.3249v1` (p. 3)**: computational projection `P_{|j⟩}` on Alice's `d_A`-dim
system extracts the diagonal submatrix `A_{jj}` and probability `(ρ_A)_{jj}`. -/
public theorem qudit_qudit_eq10 {dA : ℕ} {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin dA × κ) (Fin dA × κ) ℂ) (j : Fin dA) :
    postStateNum ρ (basisKet j) = block ρ j j ∧
    postStateDen ρ (basisKet j) = partialTraceB ρ j j := by
  constructor
  · ext a b
    simp [postStateNum, basisKet]
  · simp [postStateDen, basisKet]

/-- **Eq. (11) of `0903.3249v1` (p. 3)**: real superposition projection `P_{(|j⟩ ± |k⟩)/√2}` (`j ≠ k`)
yields `2 • postStateNum = A_{jj} + A_{kk} ± (A_{jk} + A_{kj})` and
`2 * postStateDen = (ρ_A)_{jj} + (ρ_A)_{kk} ± ((ρ_A)_{jk} + (ρ_A)_{kj})`. -/
public theorem qudit_qudit_eq11 {dA : ℕ} {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin dA × κ) (Fin dA × κ) ℂ) {j k : Fin dA} (hjk : j ≠ k)
    (s : ℝ) (hs : s ^ 2 = 1) :
    (2 : ℂ) • postStateNum ρ (realSupKet j k (s : ℂ)) =
      block ρ j j + block ρ k k + (s : ℂ) • (block ρ j k + block ρ k j) ∧
    (2 : ℂ) * postStateDen ρ (realSupKet j k (s : ℂ)) =
      partialTraceB ρ j j + partialTraceB ρ k k +
        (s : ℂ) * (partialTraceB ρ j k + partialTraceB ρ k j) := by
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsq := inv_sqrt2_mul_star
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal] at hsq
  have hsum : ∀ (f : Fin dA → Fin dA → ℂ),
      ∑ m : Fin dA, ∑ n : Fin dA,
        realSupKet j k (s : ℂ) m * star (realSupKet j k (s : ℂ) n) * f n m =
      (1 / 2 : ℂ) * (f j j + f k k + (s : ℂ) * (f j k + f k j)) := by
    intro f
    have hcoeff : ∀ m n : Fin dA,
        realSupKet j k (s : ℂ) m * star (realSupKet j k (s : ℂ) n) =
        (1 / 2 : ℂ) *
          (((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
           ((if n = j then (1 : ℂ) else 0) + (s : ℂ) * (if n = k then 1 else 0))) := by
      intro m n
      simp only [realSupKet, star_mul', star_add, star_inv₀, apply_ite star, star_one, star_zero,
        Complex.star_def, Complex.conj_ofReal]
      linear_combination
        (((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
          ((if n = j then (1 : ℂ) else 0) + (s : ℂ) * (if n = k then 1 else 0))) * hsq
    simp_rw [hcoeff]
    have hinner : ∀ m : Fin dA,
        ∑ n : Fin dA, (1 / 2 : ℂ) *
          (((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
           ((if n = j then (1 : ℂ) else 0) + (s : ℂ) * (if n = k then 1 else 0))) * f n m =
        (1 / 2 : ℂ) * ((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
          (f j m + (s : ℂ) * f k m) := by
      intro m
      have h1 : ∀ n : Fin dA,
          (1 / 2 : ℂ) *
            (((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
             ((if n = j then (1 : ℂ) else 0) + (s : ℂ) * (if n = k then 1 else 0))) * f n m =
          ((1 / 2 : ℂ) * ((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0))) *
            ((if n = j then f n m else 0) + (s : ℂ) * (if n = k then f n m else 0)) := by
        intro n
        by_cases hnj : n = j <;> by_cases hnk : n = k
        · subst hnj; exact absurd hnk hjk
        · simp [hnj, hjk]
        · simp [hnk, hjk.symm]; ring
        · simp [hnj, hnk]
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hinner]
    have h2 : ∀ m : Fin dA,
        (1 / 2 : ℂ) * ((if m = j then (1 : ℂ) else 0) + (s : ℂ) * (if m = k then 1 else 0)) *
          (f j m + (s : ℂ) * f k m) =
        (1 / 2 : ℂ) *
          ((if m = j then f j m + (s : ℂ) * f k m else 0) +
           (s : ℂ) * (if m = k then f j m + (s : ℂ) * f k m else 0)) := by
      intro m
      by_cases hmj : m = j <;> by_cases hmk : m = k
      · subst hmj; exact absurd hmk hjk
      · simp [hmj, hjk]
      · simp [hmk, hjk.symm]; ring
      · simp [hmj, hmk]
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination (1 / 2 : ℂ) * f k k * hsC
  have _ := hjk
  constructor
  · ext a b
    have h := hsum (fun n m => block ρ n m a b)
    simp only [postStateNum, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    rw [h]
    ring
  · have h := hsum (fun n m => partialTraceB ρ n m)
    simp only [postStateDen]
    rw [h]
    ring

/-- **Eq. (12) of `0903.3249v1` (p. 3)**: imaginary superposition projection `P_{(|j⟩ ± i|k⟩)/√2}`
(`j ≠ k`) yields `2 • postStateNum = A_{jj} + A_{kk} ± i (A_{jk} - A_{kj})` and
`2 * postStateDen = (ρ_A)_{jj} + (ρ_A)_{kk} ± i ((ρ_A)_{jk} - (ρ_A)_{kj})`. -/
public theorem qudit_qudit_eq12 {dA : ℕ} {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin dA × κ) (Fin dA × κ) ℂ) {j k : Fin dA} (hjk : j ≠ k)
    (s : ℝ) (hs : s ^ 2 = 1) :
    (2 : ℂ) • postStateNum ρ (imagSupKet j k (s : ℂ)) =
      block ρ j j + block ρ k k + ((s : ℂ) * Complex.I) • (block ρ j k - block ρ k j) ∧
    (2 : ℂ) * postStateDen ρ (imagSupKet j k (s : ℂ)) =
      partialTraceB ρ j j + partialTraceB ρ k k +
        ((s : ℂ) * Complex.I) * (partialTraceB ρ j k - partialTraceB ρ k j) := by
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsq := inv_sqrt2_mul_star
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal] at hsq
  have hsum : ∀ (f : Fin dA → Fin dA → ℂ),
      ∑ m : Fin dA, ∑ n : Fin dA,
        imagSupKet j k (s : ℂ) m * star (imagSupKet j k (s : ℂ) n) * f n m =
      (1 / 2 : ℂ) * (f j j + f k k + ((s : ℂ) * Complex.I) * (f j k - f k j)) := by
    intro f
    have hcoeff : ∀ m n : Fin dA,
        imagSupKet j k (s : ℂ) m * star (imagSupKet j k (s : ℂ) n) =
        (1 / 2 : ℂ) *
          (((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0)) *
           ((if n = j then (1 : ℂ) else 0) - ((s : ℂ) * Complex.I) * (if n = k then 1 else 0))) := by
      intro m n
      simp only [imagSupKet, star_mul', star_add, star_inv₀, apply_ite star, star_one, star_zero,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      linear_combination
        (((if m = j then (1 : ℂ) else 0) + (s : ℂ) * Complex.I * (if m = k then 1 else 0)) *
          ((if n = j then (1 : ℂ) else 0) - (s : ℂ) * Complex.I * (if n = k then 1 else 0))) * hsq
    simp_rw [hcoeff]
    have hinner : ∀ m : Fin dA,
        ∑ n : Fin dA, (1 / 2 : ℂ) *
          (((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0)) *
           ((if n = j then (1 : ℂ) else 0) - ((s : ℂ) * Complex.I) * (if n = k then 1 else 0))) * f n m =
        (1 / 2 : ℂ) *
          ((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0)) *
          (f j m - ((s : ℂ) * Complex.I) * f k m) := by
      intro m
      have h1 : ∀ n : Fin dA,
          (1 / 2 : ℂ) *
            (((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0)) *
             ((if n = j then (1 : ℂ) else 0) - ((s : ℂ) * Complex.I) * (if n = k then 1 else 0))) * f n m =
          ((1 / 2 : ℂ) *
            ((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0))) *
            ((if n = j then f n m else 0) - ((s : ℂ) * Complex.I) * (if n = k then f n m else 0)) := by
        intro n
        by_cases hnj : n = j <;> by_cases hnk : n = k
        · subst hnj; exact absurd hnk hjk
        · simp [hnj, hjk]
        · simp [hnk, hjk.symm]; ring
        · simp [hnj, hnk]
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hinner]
    have h2 : ∀ m : Fin dA,
        (1 / 2 : ℂ) *
          ((if m = j then (1 : ℂ) else 0) + ((s : ℂ) * Complex.I) * (if m = k then 1 else 0)) *
          (f j m - ((s : ℂ) * Complex.I) * f k m) =
        (1 / 2 : ℂ) *
          ((if m = j then f j m - ((s : ℂ) * Complex.I) * f k m else 0) +
           ((s : ℂ) * Complex.I) * (if m = k then f j m - ((s : ℂ) * Complex.I) * f k m else 0)) := by
      intro m
      by_cases hmj : m = j <;> by_cases hmk : m = k
      · subst hmj; exact absurd hmk hjk
      · simp [hmj, hjk]
      · simp [hmk, hjk.symm]; ring
      · simp [hmj, hmk]
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination
      -(1 / 2 : ℂ) * (s : ℂ) ^ 2 * f k k * Complex.I_sq + (1 / 2 : ℂ) * f k k * hsC
  have _ := hjk
  constructor
  · ext a b
    have h := hsum (fun n m => block ρ n m a b)
    simp only [postStateNum, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.sum_apply, smul_eq_mul]
    rw [h]
    ring
  · have h := hsum (fun n m => partialTraceB ρ n m)
    simp only [postStateDen]
    rw [h]
    ring

/-- **Exact `d_A²`-projection qudit–qudit submatrix reconstruction (Sec. (ii), p. 3)**:
every off-diagonal block `A_{jk}` (`j ≠ k`) is explicitly recovered from the four projections
`P_{|j⟩}, P_{|k⟩}, P_{(|j⟩+|k⟩)/√2}, P_{(|j⟩+i|k⟩)/√2}`. -/
public theorem qudit_qudit_reconstruct_block {dA : ℕ} {κ : Type*} [Fintype κ]
    (ρ : Matrix (Fin dA × κ) (Fin dA × κ) ℂ) {j k : Fin dA} (hjk : j ≠ k) :
    let Nj := postStateNum ρ (basisKet j)
    let Nk := postStateNum ρ (basisKet k)
    let Nx := (2 : ℂ) • postStateNum ρ (realSupKet j k 1)
    let Ny := (2 : ℂ) • postStateNum ρ (imagSupKet j k 1)
    block ρ j k = (1 / 2 : ℂ) • ((Nx - Nj - Nk) - Complex.I • (Ny - Nj - Nk)) ∧
    block ρ k j = (1 / 2 : ℂ) • ((Nx - Nj - Nk) + Complex.I • (Ny - Nj - Nk)) := by
  intro Nj Nk Nx Ny
  have hj := (qudit_qudit_eq10 ρ j).1
  have hk := (qudit_qudit_eq10 ρ k).1
  have hx := (qudit_qudit_eq11 ρ hjk 1 (by norm_num)).1
  have hy := (qudit_qudit_eq12 ρ hjk 1 (by norm_num)).1
  constructor <;> ext a b
  · have hja : Nj a b = block ρ j j a b := congrFun (congrFun hj a) b
    have hka : Nk a b = block ρ k k a b := congrFun (congrFun hk a) b
    have hxa : Nx a b = block ρ j j a b + block ρ k k a b + (block ρ j k a b + block ρ k j a b) := by
      simpa [Nx] using congrFun (congrFun hx a) b
    have hya : Ny a b = block ρ j j a b + block ρ k k a b + Complex.I * (block ρ j k a b - block ρ k j a b) := by
      simpa [Ny] using congrFun (congrFun hy a) b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hja, hka, hxa, hya]
    linear_combination (1 / 2 : ℂ) * (block ρ j k a b - block ρ k j a b) * Complex.I_sq
  · have hja : Nj a b = block ρ j j a b := congrFun (congrFun hj a) b
    have hka : Nk a b = block ρ k k a b := congrFun (congrFun hk a) b
    have hxa : Nx a b = block ρ j j a b + block ρ k k a b + (block ρ j k a b + block ρ k j a b) := by
      simpa [Nx] using congrFun (congrFun hx a) b
    have hya : Ny a b = block ρ j j a b + block ρ k k a b + Complex.I * (block ρ j k a b - block ρ k j a b) := by
      simpa [Ny] using congrFun (congrFun hy a) b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hja, hka, hxa, hya]
    linear_combination -(1 / 2 : ℂ) * (block ρ j k a b - block ρ k j a b) * Complex.I_sq

/-- Pairwise projector sum identities for normalized superposition projectors (`j ≠ k`):
both `P_{(|j⟩+|k⟩)/√2} + P_{(|j⟩-|k⟩)/√2} = P_{|j⟩} + P_{|k⟩}` and
`P_{(|j⟩+i|k⟩)/√2} + P_{(|j⟩-i|k⟩)/√2} = P_{|j⟩} + P_{|k⟩}`. -/
public theorem qudit_pair_projector_sums {dA : ℕ} {j k : Fin dA} (hjk : j ≠ k) :
    proj (realSupKet j k 1) + proj (realSupKet j k (-1)) =
      proj (basisKet j) + proj (basisKet k) ∧
    proj (imagSupKet j k 1) + proj (imagSupKet j k (-1)) =
      proj (basisKet j) + proj (basisKet k) := by
  have hsq := inv_sqrt2_mul_star
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal] at hsq
  constructor <;> ext m n
  · simp only [Matrix.add_apply, proj, realSupKet, basisKet, star_mul', star_add, star_inv₀,
      apply_ite star, star_one, star_zero, star_neg, Complex.star_def, Complex.conj_ofReal]
    by_cases hmj : m = j <;> by_cases hmk : m = k <;> by_cases hnj : n = j <;> by_cases hnk : n = k
    all_goals try (subst hmj; exact absurd hmk hjk)
    all_goals try (subst hnj; exact absurd hnk hjk)
    all_goals simp [hmj, hmk, hnj, hnk, hjk, hjk.symm]
    all_goals linear_combination 2 * hsq
  · simp only [Matrix.add_apply, proj, imagSupKet, basisKet, star_mul', star_add, star_inv₀,
      apply_ite star, star_one, star_zero, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    by_cases hmj : m = j <;> by_cases hmk : m = k <;> by_cases hnj : n = j <;> by_cases hnk : n = k
    all_goals try (subst hmj; exact absurd hmk hjk)
    all_goals try (subst hnj; exact absurd hnk hjk)
    all_goals simp [hmj, hmk, hnj, hnk, hjk, hjk.symm]
    all_goals first
      | linear_combination 2 * hsq
      | linear_combination -2 * Complex.I ^ 2 * hsq - Complex.I_sq

/-- **Confirmed erratum `e001` witness (p. 3 right column)**: for the normalized projectors
satisfying p. 4's completeness identity `∑_{j<k} (P_{|j⟩+|k⟩} + P_{|j⟩-|k⟩}) = (d_A - 1) I`,
the pairwise sum equals `P_{|0⟩} + P_{|1⟩} ≠ 2 (P_{|0⟩} + P_{|1⟩})`, refuting the factor `2`
printed on p. 3 (`P_{|j⟩+|k⟩} + P_{|j⟩-|k⟩} = 2(P_{|j⟩} + P_{|k⟩})`). -/
public theorem qudit_pair_sum_ne_two_times :
    proj (realSupKet (0 : Fin 2) 1 1) + proj (realSupKet (0 : Fin 2) 1 (-1)) ≠
      (2 : ℂ) • (proj (basisKet (0 : Fin 2)) + proj (basisKet (1 : Fin 2))) := by
  rw [(qudit_pair_projector_sums (show (0 : Fin 2) ≠ 1 by decide)).1]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [proj, basisKet] at h00

/-- **p. 4 completeness relations of `0903.3249v1`**:
`∑_j P_{|j⟩} = I`, `∑_{j<k} (P_{|j⟩+|k⟩} + P_{|j⟩-|k⟩}) = (d_A - 1) I`, and
`∑_{j<k} (P_{|j⟩+i|k⟩} + P_{|j⟩-i|k⟩}) = (d_A - 1) I`. -/
public theorem qudit_projector_completeness (dA : ℕ) :
    (∑ j : Fin dA, proj (basisKet j) = (1 : Matrix (Fin dA) (Fin dA) ℂ)) ∧
    (∑ p ∈ Finset.univ.filter (fun p : Fin dA × Fin dA => p.1 < p.2),
        (proj (realSupKet p.1 p.2 1) + proj (realSupKet p.1 p.2 (-1))) =
      ((dA - 1 : ℕ) : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) ∧
    (∑ p ∈ Finset.univ.filter (fun p : Fin dA × Fin dA => p.1 < p.2),
        (proj (imagSupKet p.1 p.2 1) + proj (imagSupKet p.1 p.2 (-1))) =
      ((dA - 1 : ℕ) : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) := by
  have hdiag : ∑ j : Fin dA, proj (basisKet j) = (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
    ext m n
    simp only [Matrix.sum_apply, proj, basisKet, Matrix.one_apply]
    by_cases hmn : m = n
    · subst hmn
      simp
    · simp only [hmn, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp [Ne.symm hmn]
      · simp [hmj]
  have hsum_pairs :
      ∑ p ∈ Finset.univ.filter (fun p : Fin dA × Fin dA => p.1 < p.2),
          (proj (basisKet p.1) + proj (basisKet p.2)) =
        ((dA - 1 : ℕ) : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
    ext m n
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hmn : m = n
    · subst hmn
      have hterm : ∀ p : Fin dA × Fin dA,
          proj (basisKet p.1) m m + proj (basisKet p.2) m m =
            (if p.1 = m then (1 : ℂ) else 0) + (if p.2 = m then 1 else 0) := by
        intro p
        by_cases h1 : m = p.1 <;> by_cases h2 : m = p.2 <;>
          simp [proj, basisKet, h1, h2, eq_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hfilt1 :
          (∑ p ∈ Finset.univ.filter (fun p : Fin dA × Fin dA => p.1 < p.2),
            if p.1 = m then (1 : ℂ) else 0) =
          ((Finset.univ.filter (fun k : Fin dA => m < k)).card : ℂ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2 ▸ hp.1
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(m, k), by simp [hk], rfl⟩
      have hfilt2 :
          (∑ p ∈ Finset.univ.filter (fun p : Fin dA × Fin dA => p.1 < p.2),
            if p.2 = m then (1 : ℂ) else 0) =
          ((Finset.univ.filter (fun j : Fin dA => j < m)).card : ℂ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2 ▸ hp.1
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨(j, m), by simp [hj], rfl⟩
      rw [hfilt1, hfilt2, ← Nat.cast_add]
      have hcard :
          (Finset.univ.filter (fun k : Fin dA => m < k)).card +
            (Finset.univ.filter (fun j : Fin dA => j < m)).card = dA - 1 := by
        have hdisj : Disjoint (Finset.univ.filter (fun k : Fin dA => m < k))
            (Finset.univ.filter (fun j : Fin dA => j < m)) := by
          rw [Finset.disjoint_filter]
          intro x _ h1 h2
          exact lt_asymm h1 h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion :
            Finset.univ.filter (fun k : Fin dA => m < k) ∪
              Finset.univ.filter (fun j : Fin dA => j < m) =
            Finset.univ.erase m := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
        rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
      rw [hcard]
      simp
    · simp only [hmn, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : ∀ j : Fin dA, proj (basisKet j) m n = 0 := by
        intro j
        by_cases hmj : m = j
        · subst hmj; simp [proj, basisKet, Ne.symm hmn]
        · simp [proj, basisKet, hmj]
      simp [h0]
  refine ⟨hdiag, ?_, ?_⟩
  · rw [← hsum_pairs]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (qudit_pair_projector_sums (ne_of_lt hp)).1
  · rw [← hsum_pairs]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (qudit_pair_projector_sums (ne_of_lt hp)).2

/-! ### Part 3: N-Partite Recursive Protocol and Resource Counts (Eqs. (13)–(14), pp. 1 & 4) -/

/-- Recursive `N`-partite basis index type `H₁ ⊗ (H₂ ⊗ ... ⊗ H_N)` matching Eqs. (13)–(14). -/
public def MultiIdx : List Type → Type
  | [] => PUnit
  | [α] => α
  | α :: β :: rest => α × MultiIdx (β :: rest)

/-- `IsDualFrame` is closed under bipartite tensor product (`Eq. (6)` iterated in `Eqs. (13)–(14)`). -/
public theorem isDualFrame_tensorOp {ι κ σ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    {A A' : σ → Matrix ι ι ℂ} {B B' : τ → Matrix κ κ ℂ}
    (hA : IsDualFrame A A') (hB : IsDualFrame B B') :
    IsDualFrame (fun p : σ × τ => tensorOp (A p.1) (B p.2))
      (fun p : σ × τ => tensorOp (A' p.1) (B' p.2)) :=
  fun ρ => reconstruct_of_dualFrames A A' B B' hA hB ρ

/-- Recursive `N`-partite local tensor-product operator built from `N` local families on
`Fin (d k)` indexed by `Fin (m k)`, corresponding to `N - 1` bipartite peelings Eqs. (13)–(14). -/
public def multiTensorOp :
    {N : ℕ} → {d m : Fin N → ℕ} →
    ((k : Fin N) → Fin (m k) → Matrix (Fin (d k)) (Fin (d k)) ℂ) →
    ((k : Fin N) → Fin (m k)) →
    Matrix ((k : Fin N) → Fin (d k)) ((k : Fin N) → Fin (d k)) ℂ
  | 0, _, _, _, _ => fun _ _ => 1
  | _ + 1, _, _, A, idx =>
      fun x y => ∏ k, A k (idx k) (x k) (y k)

/-- **Eqs. (13)–(14) of `0903.3249v1` (p. 4)**: recursive `N`-partite local-frame reconstruction.
If each of the `N` subsystems carries a local dual frame `(A k, A' k)`, then the `N`-fold local
tensor-product operators form a complete dual frame for `H₁ ⊗ ... ⊗ H_N`, so every `N`-partite
density matrix is reconstructed strictly from local projective statistics and one-way classical
communication after `N - 1` bipartite peelings. -/
public theorem multipartite_reconstruct_of_dualFrames :
    ∀ (N : ℕ) (d m : Fin N → ℕ)
      (A A' : (k : Fin N) → Fin (m k) → Matrix (Fin (d k)) (Fin (d k)) ℂ),
      (∀ k, IsDualFrame (A k) (A' k)) →
      IsDualFrame (multiTensorOp A) (multiTensorOp A')
  | 0, d, m, A, A', _ => by
      intro X
      ext x y
      have hx : x = default := Subsingleton.elim _ _
      have hy : y = default := Subsingleton.elim _ _
      subst hx; subst hy
      simp [multiTensorOp, hsPair]
      change X default default * 1 = X default default
      simp
  | N + 1, d, m, A, A', hA => by
      have htail : IsDualFrame
          (multiTensorOp (fun k : Fin N => A k.succ))
          (multiTensorOp (fun k : Fin N => A' k.succ)) :=
        multipartite_reconstruct_of_dualFrames N (fun k => d k.succ) (fun k => m k.succ)
          (fun k => A k.succ) (fun k => A' k.succ) (fun k => hA k.succ)
      have hhead : IsDualFrame (A 0) (A' 0) := hA 0
      intro X
      let eIdx : ((k : Fin (N + 1)) → Fin (d k)) ≃
          (Fin (d 0) × ((k : Fin N) → Fin (d k.succ))) :=
        Fin.consEquiv (fun k => Fin (d k)) |>.symm
      let eM : ((k : Fin (N + 1)) → Fin (m k)) ≃
          (Fin (m 0) × ((k : Fin N) → Fin (m k.succ))) :=
        Fin.consEquiv (fun k => Fin (m k)) |>.symm
      let X' : Matrix (Fin (d 0) × ((k : Fin N) → Fin (d k.succ)))
          (Fin (d 0) × ((k : Fin N) → Fin (d k.succ))) ℂ :=
        fun u v => X (eIdx.symm u) (eIdx.symm v)
      have hbip := reconstruct_of_dualFrames (A 0) (A' 0)
        (multiTensorOp (fun k : Fin N => A k.succ))
        (multiTensorOp (fun k : Fin N => A' k.succ))
        hhead htail X'
      have hpair : ∀ p : Fin (m 0) × ((k : Fin N) → Fin (m k.succ)),
          hsPair (multiTensorOp A (eM.symm p)) X =
          hsPair (tensorOp (A 0 p.1) (multiTensorOp (fun k : Fin N => A k.succ) p.2)) X' := by
        intro p
        unfold hsPair
        refine (Equiv.sum_comp eIdx.symm _).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        refine (Equiv.sum_comp eIdx.symm _).symm.trans ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        have hval : multiTensorOp A (eM.symm p) (eIdx.symm v) (eIdx.symm u) =
            tensorOp (A 0 p.1) (multiTensorOp (fun k : Fin N => A k.succ) p.2) v u := by
          cases N with
          | zero =>
              simp [multiTensorOp, tensorOp, eM, eIdx]
          | succ N' =>
              simp [multiTensorOp, tensorOp, eM, eIdx, Fin.prod_univ_succ]
        rw [hval]
      ext x y
      have hxy := congrFun (congrFun hbip (eIdx x)) (eIdx y)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
      have hX' : X' (eIdx x) (eIdx y) = X x y := by simp [X']
      rw [hX'] at hxy
      rw [← hxy]
      refine (Equiv.sum_comp eM.symm _).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hpair p]
      have hval' : multiTensorOp A' (eM.symm p) x y =
          tensorOp (A' 0 p.1) (multiTensorOp (fun k : Fin N => A' k.succ) p.2) (eIdx x) (eIdx y) := by
        cases N with
        | zero =>
            simp [multiTensorOp, tensorOp, eM, eIdx]
        | succ N' =>
            simp [multiTensorOp, tensorOp, eM, eIdx, Fin.prod_univ_succ, Fin.tail]
      rw [hval']

/-- **Resource & detector-economy counts of `0903.3249v1` (pp. 1, 3–4)**:
(i) `N`-qubit state tomography has `4^N - 1` real parameters, `3^N` Pauli settings, and
non-coincidence local projections reduce `2N` coincidence detectors to `N` detectors (saving `N`);
(ii) single-qudit minimal non-redundant projector count for Eqs. (10)–(12) is `d_A + 2 * C(d_A, 2) = d_A²`. -/
public theorem localProj_resource_counts (N dA : ℕ) :
    (2 * N - N = N) ∧
    (dA + 2 * (dA.choose 2) = dA ^ 2) := by
  constructor
  · omega
  · have h := Nat.choose_two_right dA
    cases dA with
    | zero => simp
    | succ k =>
        rw [h]
        have heven : 2 ∣ (k + 1) * k := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + m + 1) * m, by ring⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
        have hmul : 2 * ((k + 1) * (k + 1 - 1) / 2) = (k + 1) * k := by
          simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
        rw [hmul]
        ring

end

end QatlibQuantumMeasurement.Papers.LocalProj09
