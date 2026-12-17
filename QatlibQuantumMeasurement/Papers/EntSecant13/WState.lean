module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.Basic
public import QatlibQuantumMeasurement.Papers.EntSecant13.SecantRank

@[expose] public section

/-!
# The three-qubit W state (`EntSecant13`)

Coordinates for the W example in Sections 2 and 7.1.2 of Sawicki–Tsanov,
arXiv:1302.4459v1. We prove a three-term decomposition, failure of every one-term
decomposition, and an explicit rank-two approximation converging to `W`. The remaining
rank-three lower bound is kept separate from the border-rank result. We also verify that
the mistyped Introduction formula has rank two and is distinct from the intended W state.
-/

namespace QatlibQuantumMeasurement.Papers.EntSecant13

open scoped BigOperators Topology
open Filter

/-- Coordinate representation of three qubits. -/
public abbrev QubitTensor3 := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- A completely decomposable three-qubit tensor. -/
public def product3 (a b c : Fin 2 → ℂ) : QubitTensor3 :=
  fun i j k => a i * b j * c k

/-- The affine cone of decomposable three-qubit tensors, including the zero tensor. -/
public def separableCone : Set QubitTensor3 :=
  {ψ | ∃ a b c, ψ = product3 a b c}

/-- A computational-basis vector. -/
public def basisVector (i : Fin 2) : Fin 2 → ℂ :=
  fun j => if j = i then 1 else 0

/-- A computational-basis tensor with indices `i`, `j`, `k`. -/
public def basis3 (i j k : Fin 2) : QubitTensor3 :=
  product3 (basisVector i) (basisVector j) (basisVector k)

/-- The unnormalized three-qubit W vector `|001⟩ + |010⟩ + |100⟩`. -/
public def wState : QubitTensor3 :=
  basis3 0 0 1 + basis3 0 1 0 + basis3 1 0 0

/-- The three terms having two excited qubits. -/
public def excitedPairState : QubitTensor3 :=
  basis3 0 1 1 + basis3 1 0 1 + basis3 1 1 0

/-- The vector `e0 + ε e1` used in the explicit border-rank approximation. -/
public def approximatingVector (ε : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then 1 else ε

/-- The normalized difference of two product tensors, simplified by expanding the cube.
For nonzero `ε` it equals `ε⁻¹ • ((e0 + εe1)^⊗3 - e0^⊗3)`. -/
public def wApprox (ε : ℂ) : QubitTensor3 :=
  wState + ε • excitedPairState + ε ^ 2 • basis3 1 1 1

/-- The vector printed in the Introduction, which repeats `|001⟩` and omits `|100⟩`. -/
public def introductionPrintedW : QubitTensor3 :=
  basis3 0 0 1 + basis3 0 1 0 + basis3 0 0 1

/-- The W vector is the sum of its three displayed computational-basis product tensors. -/
public theorem wState_rankAtMost_three : RankAtMost separableCone 3 wState := by
  let f : Fin 3 → QubitTensor3 := ![basis3 0 0 1, basis3 0 1 0, basis3 1 0 0]
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨basisVector 0, basisVector 0, basisVector 1, rfl⟩
    · exact ⟨basisVector 0, basisVector 1, basisVector 0, rfl⟩
    · exact ⟨basisVector 1, basisVector 0, basisVector 0, rfl⟩
  · simp [f, wState, Fin.sum_univ_three]

/-- The W vector is nonzero and hence represents a projective state. -/
public theorem wState_ne_zero : wState ≠ 0 := by
  intro h
  have h001 := congr_fun (congr_fun (congr_fun h 0) 0) 1
  simp [wState, basis3, product3, basisVector] at h001

/-- The W vector has no one-term product decomposition. -/
public theorem wState_not_rankAtMost_one : ¬ RankAtMost separableCone 1 wState := by
  rintro ⟨f, hf, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  rcases hf 0 with ⟨a, b, c, habc⟩
  rw [habc] at hsum
  have h001 := congr_fun (congr_fun (congr_fun hsum 0) 0) 1
  have h100 := congr_fun (congr_fun (congr_fun hsum 1) 0) 0
  have h000 := congr_fun (congr_fun (congr_fun hsum 0) 0) 0
  simp [wState, basis3, product3, basisVector] at h001 h100 h000
  have ha : a 0 ≠ 0 := by
    intro h
    rw [h] at h001
    norm_num at h001
  have hb : b 0 ≠ 0 := by
    intro h
    rw [h] at h001
    norm_num at h001
  have hc : c 0 ≠ 0 := by
    intro h
    rw [h] at h100
    simp at h100
  rcases h000 with (ha0 | hb0) | hc0 <;> contradiction

/-- Expansion of the cube underlying the explicit W approximation. -/
public theorem wApprox_eq_scaled_difference {ε : ℂ} (hε : ε ≠ 0) :
    wApprox ε = ε⁻¹ •
      (product3 (approximatingVector ε) (approximatingVector ε) (approximatingVector ε) -
        product3 (basisVector 0) (basisVector 0) (basisVector 0)) := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [wApprox, wState, excitedPairState, basis3, product3, basisVector,
      approximatingVector] <;> field_simp

/-- For every nonzero complex `ε`, `wApprox ε` is a sum of two decomposable tensors. -/
public theorem wApprox_rankAtMost_two {ε : ℂ} (hε : ε ≠ 0) :
    RankAtMost separableCone 2 (wApprox ε) := by
  rw [wApprox_eq_scaled_difference hε]
  let a := approximatingVector ε
  let z : Fin 2 → ℂ := basisVector 0
  let f : Fin 2 → QubitTensor3 :=
    ![product3 (ε⁻¹ • a) a a, product3 (-ε⁻¹ • z) z z]
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ε⁻¹ • a, a, a, rfl⟩
    · exact ⟨-ε⁻¹ • z, z, z, rfl⟩
  · rw [Fin.sum_univ_two]
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [f, a, z, product3, basisVector, approximatingVector, smul_eq_mul] <;> field_simp

/-- The simplified approximants converge to the W vector in the ordinary finite-dimensional
complex topology. -/
public theorem tendsto_wApprox : Tendsto wApprox (𝓝 0) (𝓝 wState) := by
  have hε : Tendsto (fun ε : ℂ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  have hpair : Tendsto (fun ε : ℂ => ε • excitedPairState) (𝓝 0) (𝓝 0) := by
    simpa using hε.smul_const excitedPairState
  have hcubic : Tendsto (fun ε : ℂ => ε ^ 2 • basis3 1 1 1) (𝓝 0) (𝓝 0) := by
    simpa using (hε.pow 2).smul_const (basis3 1 1 1)
  have hw : Tendsto (fun _ : ℂ => wState) (𝓝 0) (𝓝 wState) := tendsto_const_nhds
  unfold wApprox
  simpa only [add_zero] using (hw.add hpair).add hcubic

/-- **W border rank at most two.** The vector-space form of the second-secant assertion in
Section 7.1.2 follows from an explicit sequence of nonzero parameters. -/
public theorem wState_borderRankAtMost_two : BorderRankAtMost separableCone 2 wState := by
  let s : ℕ → QubitTensor3 := fun n => wApprox ((n + 1 : ℕ) : ℂ)⁻¹
  have hparam : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto s atTop (𝓝 wState) := by
    exact tendsto_wApprox.comp hparam
  apply borderRankAtMost_of_tendsto (s := s) (ψ := wState) (X := separableCone) ?_ hlim
  intro n
  apply wApprox_rankAtMost_two
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0)

/-- The printed Introduction expression has a two-term decomposition: the two repeated
`|001⟩` summands are collected into one scalar multiple of a product tensor. -/
public theorem introductionPrintedW_rankAtMost_two :
    RankAtMost separableCone 2 introductionPrintedW := by
  let f : Fin 2 → QubitTensor3 :=
    ![product3 (basisVector 0) (basisVector 0) (2 • basisVector 1), basis3 0 1 0]
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨basisVector 0, basisVector 0, 2 • basisVector 1, rfl⟩
    · exact ⟨basisVector 0, basisVector 1, basisVector 0, rfl⟩
  · rw [Fin.sum_univ_two]
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [f, introductionPrintedW, basis3, product3, basisVector] ; norm_num

/-- The printed Introduction expression is nonzero. -/
public theorem introductionPrintedW_ne_zero : introductionPrintedW ≠ 0 := by
  intro h
  have h001 := congr_fun (congr_fun (congr_fun h 0) 0) 1
  norm_num [introductionPrintedW, basis3, product3, basisVector] at h001

/-- The printed Introduction expression is not a single product tensor. -/
public theorem introductionPrintedW_not_rankAtMost_one :
    ¬ RankAtMost separableCone 1 introductionPrintedW := by
  rintro ⟨f, hf, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  rcases hf 0 with ⟨a, b, c, habc⟩
  rw [habc] at hsum
  have h001 := congr_fun (congr_fun (congr_fun hsum 0) 0) 1
  have h010 := congr_fun (congr_fun (congr_fun hsum 0) 1) 0
  have h000 := congr_fun (congr_fun (congr_fun hsum 0) 0) 0
  simp [introductionPrintedW, basis3, product3, basisVector] at h001 h010 h000
  have ha : a 0 ≠ 0 := by
    intro h
    rw [h] at h001
    norm_num at h001
  have hb : b 0 ≠ 0 := by
    intro h
    rw [h] at h001
    norm_num at h001
  have hc : c 0 ≠ 0 := by
    intro h
    rw [h] at h010
    simp at h010
  rcases h000 with (ha0 | hb0) | hc0 <;> contradiction

/-- The repeated-`|001⟩` expression in the Introduction is not the intended W vector. -/
public theorem introductionPrintedW_ne_wState : introductionPrintedW ≠ wState := by
  intro h
  have h100 := congr_fun (congr_fun (congr_fun h 1) 0) 0
  simp [introductionPrintedW, wState, basis3, product3, basisVector] at h100

/-- **Confirmed erratum `e001`.** The Introduction repeats `|001⟩`; the printed vector has rank
exactly two and differs from the three-summand W vector used consistently in Sections 2, 7 and 8. -/
public theorem erratum_e001_introduction_w_repeated_001 :
    RankAtMost separableCone 2 introductionPrintedW ∧
    ¬ RankAtMost separableCone 1 introductionPrintedW ∧
    introductionPrintedW ≠ 0 ∧
    introductionPrintedW ≠ wState :=
  ⟨introductionPrintedW_rankAtMost_two, introductionPrintedW_not_rankAtMost_one,
    introductionPrintedW_ne_zero, introductionPrintedW_ne_wState⟩

end QatlibQuantumMeasurement.Papers.EntSecant13
