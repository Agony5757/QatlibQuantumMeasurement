module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumMeasurement.Papers.MixedToPure25

/-- The rank-one density matrix `|ψ⟩⟨ψ|` of a bipartite pure state with
amplitudes `ψ` on registers of dimensions `d` and `r`. -/
public def pureDensity {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun x y => ψ x.1 x.2 * star (ψ y.1 y.2)

/-- Partial trace over the second (purifying) register. -/
public def partialTraceB {d r : ℕ}
    (M : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑ a : Fin r, M (i, a) (j, a)

/-- The reduced state `ρ = Tr_B |ψ⟩⟨ψ|` of a bipartite pure state. -/
public def reducedState {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  partialTraceB (pureDensity ψ)

/-- Purification identity (Theorem 1.1): the partial trace of `|ψ⟩⟨ψ|` over
the purifying register is the Gram matrix `∑_a ψ_{i,a} \overline{ψ_{j,a}}`. -/
public theorem reducedState_apply {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ)
    (i j : Fin d) :
    reducedState ψ i j = ∑ a : Fin r, ψ i a * star (ψ j a) := by
  rfl

/-- The reduced state is the Gram matrix `ψ ψᴴ`, the matrix form of the
purification identity `ρ = Tr_B |ψ⟩⟨ψ|` (Theorem 1.1). -/
public theorem reducedState_eq_mul_conjTranspose {d r : ℕ}
    (ψ : Matrix (Fin d) (Fin r) ℂ) :
    reducedState ψ = ψ * ψᴴ := by
  ext i j
  simp [reducedState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The trace of `|ψ⟩⟨ψ|` is the squared norm
`∑_{i,a} ψ_{i,a} \overline{ψ_{i,a}}` (Theorem 1.1 normalization). -/
public theorem pureDensity_trace {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    (pureDensity ψ).trace =
      ∑ x : Fin d × Fin r, ψ x.1 x.2 * star (ψ x.1 x.2) := by
  simp [Matrix.trace, pureDensity]

/-- Partial trace preserves the trace, `Tr(Tr_B M) = Tr(M)`, the trace-one
part of the purification reduction in Figure 1. -/
public theorem partialTraceB_trace {d r : ℕ}
    (M : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    (partialTraceB M).trace = M.trace := by
  calc
    (partialTraceB M).trace
        = ∑ i : Fin d, ∑ a : Fin r, M (i, a) (i, a) := by
          simp [Matrix.trace, partialTraceB]
    _ = ∑ x : Fin d × Fin r, M x x := by
          rw [Fintype.sum_prod_type]

/-- The reduced state has the same trace as `|ψ⟩⟨ψ|`; in particular it is a
trace-one state when the purification is normalized (Theorem 1.1). -/
public theorem reducedState_trace {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    (reducedState ψ).trace =
      ∑ x : Fin d × Fin r, ψ x.1 x.2 * star (ψ x.1 x.2) := by
  change (partialTraceB (pureDensity ψ)).trace =
    ∑ x : Fin d × Fin r, ψ x.1 x.2 * star (ψ x.1 x.2)
  rw [partialTraceB_trace, pureDensity_trace]

/-- Partial trace is additive; the reduction in Figure 1 is linear. -/
public theorem partialTraceB_add {d r : ℕ}
    (M N : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    partialTraceB (M + N) = partialTraceB M + partialTraceB N := by
  ext i j
  simp [partialTraceB, Finset.sum_add_distrib]

/-- Partial trace is homogeneous; the reduction in Figure 1 is linear. -/
public theorem partialTraceB_smul {d r : ℕ} (c : ℂ)
    (M : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    partialTraceB (c • M) = c • partialTraceB M := by
  ext i j
  simp [partialTraceB, Finset.mul_sum]

/-- Partial trace sends the zero matrix to zero, the zero case of the
linearity used in Figure 1. -/
public theorem partialTraceB_zero {d r : ℕ} :
    partialTraceB (0 : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) = 0 := by
  ext i j
  simp [partialTraceB]

/-- `|ψ⟩⟨ψ|` is Hermitian, as required of a density matrix in Theorem 1.1. -/
public theorem pureDensity_isHermitian {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    (pureDensity ψ)ᴴ = pureDensity ψ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pureDensity, star_mul, star_star]

/-- The reduced state is Hermitian, as required of a density matrix
(Theorem 1.1). -/
public theorem reducedState_isHermitian {d r : ℕ} (ψ : Matrix (Fin d) (Fin r) ℂ) :
    (reducedState ψ)ᴴ = reducedState ψ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, reducedState_apply, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [star_mul, star_star]

/-- The reduced state is positive semidefinite, being the Gram matrix `ψ ψᴴ`
(Theorem 1.1). -/
public theorem reducedState_posSemidef {d r : ℕ}
    (ψ : Matrix (Fin d) (Fin r) ℂ) :
    (reducedState ψ).PosSemidef := by
  rw [reducedState_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose ψ

/-- The pure-state overlap `⟨ψ|φ⟩ = ∑_{i,a} \overline{ψ_{i,a}} φ_{i,a}`. -/
public def overlap {d r : ℕ} (ψ φ : Matrix (Fin d) (Fin r) ℂ) : ℂ :=
  ∑ i : Fin d, ∑ a : Fin r, star (ψ i a) * φ i a

/-- The squared overlap `|⟨ψ|φ⟩|²` of two bipartite pure states. -/
public def pureFidelity {d r : ℕ} (ψ φ : Matrix (Fin d) (Fin r) ℂ) : ℝ :=
  Complex.normSq (overlap ψ φ)

/-- Conjugate symmetry of the pure-state overlap,
`⟨φ|ψ⟩ = \overline{⟨ψ|φ⟩}`, used in the Uhlmann step of Theorem 1.3. -/
public theorem overlap_conj {d r : ℕ} (ψ φ : Matrix (Fin d) (Fin r) ℂ) :
    overlap φ ψ = star (overlap ψ φ) := by
  unfold overlap
  simp only [star_sum, star_mul, star_star]

/-- Fidelity is symmetric, `|⟨ψ|φ⟩|² = |⟨φ|ψ⟩|²`, the pure-state input to
Uhlmann's theorem in the proof of Theorem 1.3. -/
public theorem pureFidelity_symm {d r : ℕ} (ψ φ : Matrix (Fin d) (Fin r) ℂ) :
    pureFidelity ψ φ = pureFidelity φ ψ := by
  unfold pureFidelity
  rw [overlap_conj ψ φ]
  exact (Complex.normSq_conj _).symm

/-- Fidelity is nonnegative; `|⟨v|ρ⟩|²` is a squared modulus in the
Uhlmann step of Theorem 1.3. -/
public theorem pureFidelity_nonneg {d r : ℕ} (ψ φ : Matrix (Fin d) (Fin r) ℂ) :
    0 ≤ pureFidelity ψ φ := by
  unfold pureFidelity
  exact Complex.normSq_nonneg (overlap ψ φ)

/-- The pure-state trace distance `T(ψ,φ) = sqrt(1 - |⟨ψ|φ⟩|²)`. -/
public noncomputable def pureTraceDistance {d r : ℕ}
    (ψ φ : Matrix (Fin d) (Fin r) ℂ) : ℝ :=
  Real.sqrt (1 - pureFidelity ψ φ)

/-- Error transfer (Uhlmann step in Theorem 1.3): if the pure-state fidelity
is at least `1 - ε`, then the pure-state trace distance is at most
`sqrt ε`. -/
public theorem pureTraceDistance_le_sqrt_of_fidelity_ge {d r : ℕ}
    (ψ φ : Matrix (Fin d) (Fin r) ℂ) {ε : ℝ}
    (_hε : 0 ≤ ε) (hF : 1 - ε ≤ pureFidelity ψ φ)
    (_hle : pureFidelity ψ φ ≤ 1) :
    pureTraceDistance ψ φ ≤ Real.sqrt ε := by
  unfold pureTraceDistance
  apply Real.sqrt_le_sqrt
  all_goals linarith

/-- Exact recovery (Figure 1, step 3): the estimator `ρ̂ = tr₂(|v⟩⟨v|)` is
obtained from any pure-state estimate `|v⟩⟨v|` by partial trace. -/
public theorem recovery_partialTrace {d r : ℕ} (φ : Matrix (Fin d) (Fin r) ℂ) :
    partialTraceB (pureDensity φ) = reducedState φ := by
  rfl

/-- If `φ` is a purification of `ρ`, i.e. `ρ = Tr_B |φ⟩⟨φ|`, then the
partial-trace estimator recovers `ρ` exactly (Theorem 1.3). -/
public theorem recover_eq_of_purifies {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (φ : Matrix (Fin d) (Fin r) ℂ) (h : reducedState φ = ρ) :
    partialTraceB (pureDensity φ) = ρ := by
  rw [recovery_partialTrace, h]

/-- Combined reduction and error transfer (Theorem 1.3): a pure-state
estimate `φ` with fidelity at least `1 - ε` with a purification `ψ` yields
the reduced estimate `Tr_B |φ⟩⟨φ|` with pure-state trace distance at most
`sqrt ε`. -/
public theorem reduction_error_transfer {d r : ℕ}
    (ψ φ : Matrix (Fin d) (Fin r) ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hF : 1 - ε ≤ pureFidelity ψ φ)
    (hle : pureFidelity ψ φ ≤ 1) :
    pureTraceDistance ψ φ ≤ Real.sqrt ε ∧
      partialTraceB (pureDensity φ) = reducedState φ := by
  exact ⟨pureTraceDistance_le_sqrt_of_fidelity_ge ψ φ hε hF hle, rfl⟩

end QatlibQuantumMeasurement.Papers.MixedToPure25

end
