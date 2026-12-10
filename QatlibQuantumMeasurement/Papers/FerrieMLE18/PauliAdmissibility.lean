module

public import QatlibQuantumMeasurement.Papers.FerrieMLE18.MatrixFidelity
public import QatlibQuantumMeasurement.Papers.FerrieMLE18.TiltedPosterior
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
import Mathlib.Tactic.FinCases

/-! A mixed and a pure output of a uniquely Bayes qubit estimator with
nonzero probability for both observations at every physical state. -/

public section

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

open QatlibQuantumMeasurement.Papers.SelfCalTomog12

/-- Positive semidefinite trace-one operators on a qubit. -/
abbrev Density := {ρ : Matrix (Fin 2) (Fin 2) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

private noncomputable def density (x y z : ℝ) (h : x^2 + y^2 + z^2 ≤ 1) : Density :=
  ⟨bloch x y z, (bloch_psd_iff x y z).mpr h, bloch_trace x y z⟩

/-- Two unsharp effects measuring the positive body diagonal of the Bloch sphere. -/
noncomputable def effect (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then bloch (1/2) (1/2) (1/2) else bloch (-(1/2)) (-(1/2)) (-(1/2))

/-- The two effects define a POVM. -/
theorem effect_povm : (∀ b, (effect b).PosSemidef) ∧ effect true + effect false = 1 := by
  constructor
  · intro b
    cases b <;> simp [effect, bloch_psd_iff] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effect, bloch, Matrix.one_apply] <;> ring

/-- Born probability of one observation of the two-outcome POVM. -/
noncomputable def likelihood (b : Bool) (ρ : Density) : ℝ := (effect b * ρ.val).trace.re

private theorem likelihood_bloch (b : Bool) (x y z : ℝ) (h : x^2+y^2+z^2≤1) :
    likelihood b (density x y z h) =
      if b then 1/2 + (x+y+z)/4 else 1/2 - (x+y+z)/4 := by
  cases b <;>
    simp [likelihood, effect, density, bloch, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Both datasets have positive likelihood at every qubit density operator. -/
theorem likelihood_pos (b : Bool) (ρ : Density) : 0 < likelihood b ρ := by
  let x := 2 * (ρ.val 0 1).re
  let y := -2 * (ρ.val 0 1).im
  let z := (ρ.val 0 0).re - (ρ.val 1 1).re
  have he : ρ.val = bloch x y z := as_bloch ρ.val ρ.property.1.isHermitian ρ.property.2
  have hp : (bloch x y z).PosSemidef := he ▸ ρ.property.1
  have h := (bloch_psd_iff x y z).mp hp
  have heq : ρ = density x y z h := Subtype.ext he
  rw [heq, likelihood_bloch]
  have hs : (x+y+z)^2 ≤ 3 := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  cases b <;> simp <;> nlinarith

/-- Root-infidelity risk before observing which POVM outcome occurs. -/
noncomputable def risk (δ : Bool → Density) (ρ : Density) : ℝ :=
  likelihood true ρ * (1 - matrixRootFidelity ρ.val (δ true).val) +
    likelihood false ρ * (1 - matrixRootFidelity ρ.val (δ false).val)

private noncomputable def support (j : Fin 6) : Density :=
  ⟨projector (pauliState j), projector_psd _, by
    rw [projector, Matrix.trace_vecMulVec, dotProduct_comm, pauli_state_unit]⟩

private noncomputable def prior (j : Fin 6) : ℝ := ![1/4, 1/12, 1/4, 1/12, 1/4, 1/12] j

private def tilt (j : Fin 6) : ℝ := ![9, 1, 9, 1, 9, 1] j

private theorem trace_mul_projector (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (A * projector v).trace = star v ⬝ᵥ A.mulVec v := by
  rw [projector, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem prior_likelihood (j : Fin 6) :
    prior j * likelihood true (support j) = tilt j / 48 ∧
      prior j * likelihood false (support j) = 1/16 := by
  have hp := congrFun (pauli_probabilities (1/2) (1/2) (1/2)) j
  have hm := congrFun (pauli_probabilities (-(1/2)) (-(1/2)) (-(1/2))) j
  change (star (pauliState j) ⬝ᵥ (effect true).mulVec (pauliState j)).re = _ at hp
  change (star (pauliState j) ⬝ᵥ (effect false).mulVec (pauliState j)).re = _ at hm
  simp only [likelihood, support, trace_mul_projector, hp, hm]
  fin_cases j <;> norm_num [prior, tilt]

private noncomputable def matrixTiltedReward (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ j, tilt j * matrixRootFidelity (projector (pauliState j)) ρ

private theorem matrix_tilted_reward_eq (x y z : ℝ) (h : (bloch x y z).PosSemidef) :
    matrixTiltedReward (bloch x y z) = tiltedReward x y z := by
  unfold matrixTiltedReward
  simp_rw [matrix_root_pure _ (pauli_state_unit _) _ h]
  change (∑ j, tilt j * Real.sqrt ((fun j =>
    (star (pauliState j) ⬝ᵥ (bloch x y z).mulVec (pauliState j)).re) j)) = _
  rw [pauli_probabilities]
  simp [Fin.sum_univ_succ, tilt, tiltedReward, tiltedAxis]
  ring

private noncomputable def bright : Density :=
  density diagonalCoord diagonalCoord diagonalCoord (by linarith [diagonalCoord_sq])

private noncomputable def mixed : Density := density 0 0 0 (by norm_num)

/-- The Bayes estimator for the chosen six-state prior reports a pure state
at one outcome and the maximally mixed state at the other. -/
noncomputable def mixedPureEstimator (b : Bool) : Density := if b then bright else mixed

private theorem tilted_max (ρ : Density) :
    matrixTiltedReward ρ.val ≤ matrixTiltedReward bright.val ∧
      (matrixTiltedReward ρ.val = matrixTiltedReward bright.val ↔ ρ = bright) := by
  let x := 2 * (ρ.val 0 1).re
  let y := -2 * (ρ.val 0 1).im
  let z := (ρ.val 0 0).re - (ρ.val 1 1).re
  have he : ρ.val = bloch x y z := as_bloch ρ.val ρ.property.1.isHermitian ρ.property.2
  have hp : (bloch x y z).PosSemidef := he ▸ ρ.property.1
  have ht := tilted_unique_pure x y z ((bloch_psd_iff x y z).mp hp)
  have hv := (congrArg matrixTiltedReward he).trans (matrix_tilted_reward_eq x y z hp)
  have hb := matrix_tilted_reward_eq diagonalCoord diagonalCoord diagonalCoord bright.property.1
  change matrixTiltedReward bright.val = _ at hb
  rw [hv, hb]
  refine ⟨ht.1, ?_⟩
  constructor
  · intro h
    obtain ⟨hx, hy, hz⟩ := ht.2.mp h
    apply Subtype.ext
    change ρ.val = bloch diagonalCoord diagonalCoord diagonalCoord
    simpa [hx, hy, hz] using he
  · intro h
    exact hv.symm.trans (congrArg (fun ρ : Density => matrixTiltedReward ρ.val) h) |>.trans hb

private noncomputable def priorLoss (δ : Bool → Density) : ℝ :=
  ∑ j, prior j * risk δ (support j)

private theorem prior_loss_eq (δ : Bool → Density) :
    priorLoss δ = 1 - matrixTiltedReward (δ true).val / 48 -
      (3/8) * matrixPauliReward (δ false).val := by
  have h (j : Fin 6) :
      prior j * risk δ (support j) =
      (tilt j / 48) * (1 - matrixRootFidelity (projector (pauliState j)) (δ true).val) +
      (1/16) * (1 - matrixRootFidelity (projector (pauliState j)) (δ false).val) := by
    rw [risk, mul_add, ← mul_assoc, ← mul_assoc, (prior_likelihood j).1, (prior_likelihood j).2]
    rfl
  simp only [priorLoss, h, matrixTiltedReward, matrixPauliReward, Fin.sum_univ_succ]
  norm_num [tilt]
  ring

/-- The estimator uniquely minimizes the prior-averaged risk. Any competing
estimator with no larger prior risk must agree at both outcomes. -/
private theorem prior_risk_unique (δ : Bool → Density)
    (h : priorLoss δ ≤ priorLoss mixedPureEstimator) : δ = mixedPureEstimator := by
  have ht := tilted_max (δ true)
  have hρ := (δ false).property
  have hm := matrix_pauli_unique_mixed (δ false).val hρ.1 hρ.2
  rw [prior_loss_eq, prior_loss_eq] at h
  change 1 - matrixTiltedReward (δ true).val / 48 - (3/8) * matrixPauliReward (δ false).val ≤
    1 - matrixTiltedReward bright.val / 48 - (3/8) * matrixPauliReward mixed.val at h
  have hmt : matrixPauliReward (δ false).val ≤ matrixPauliReward mixed.val := hm.1
  have he : δ true = bright := ht.2.mp (by linarith [ht.1])
  have hfalse : matrixPauliReward (δ false).val = matrixPauliReward mixed.val := by
    linarith [ht.1]
  have hf : δ false = mixed := Subtype.ext (hm.2.mp hfalse)
  funext b
  cases b
  · exact hf
  · exact he

/-- No estimator can have no greater risk at every state and strictly smaller
risk at one state. Thus the displayed estimator is admissible on all qubit states. -/
theorem mixed_pure_admissible :
    ¬ ∃ δ : Bool → Density, (∀ ρ, risk δ ρ ≤ risk mixedPureEstimator ρ) ∧
      ∃ ρ, risk δ ρ < risk mixedPureEstimator ρ := by
  rintro ⟨δ, hδ, ρ, hstrict⟩
  have h : priorLoss δ ≤ priorLoss mixedPureEstimator := by
    apply Finset.sum_le_sum
    intro j _
    have hj : 0 ≤ prior j := by fin_cases j <;> norm_num [prior]
    exact mul_le_mul_of_nonneg_left (hδ _) hj
  rw [prior_risk_unique δ h] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Counterexample to Theorem 2 as printed. The two datasets rule out exactly
the same states, the true output is pure, and the false output is mixed, yet
the estimator is admissible for the source's matrix root-infidelity loss. -/
theorem printed_theorem_two_counterexample :
    (∀ ρ : Density, likelihood true ρ = 0 ↔ likelihood false ρ = 0) ∧
      (mixedPureEstimator true).val * (mixedPureEstimator true).val = (mixedPureEstimator true).val ∧
      (mixedPureEstimator false).val * (mixedPureEstimator false).val ≠ (mixedPureEstimator false).val ∧
      ¬ ∃ δ : Bool → Density, (∀ ρ, risk δ ρ ≤ risk mixedPureEstimator ρ) ∧
        ∃ ρ, risk δ ρ < risk mixedPureEstimator ρ := by
  refine ⟨?_, ?_, ?_, mixed_pure_admissible⟩
  · intro ρ
    exact iff_of_false (ne_of_gt (likelihood_pos true ρ)) (ne_of_gt (likelihood_pos false ρ))
  · have h := bloch_square diagonalCoord diagonalCoord diagonalCoord
    rw [diagonalCoord_sq] at h
    norm_num at h
    exact h
  · intro h
    change bloch 0 0 0 * bloch 0 0 0 = bloch 0 0 0 at h
    have he := congrArg (fun ρ : Matrix (Fin 2) (Fin 2) ℂ => (ρ 0 0).re) h
    norm_num [bloch, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at he

end QatlibQuantumMeasurement.Papers.FerrieMLE18
