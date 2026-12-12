module

import QatlibQuantumMeasurement.Papers.HaarBayes23.BayesianFidelity

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QatlibQuantumMeasurement.Papers.HaarBayes23

private def computationalState (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = a then 1 else 0

private noncomputable def twoStateEnsemble : Ensemble 2 (Fin 2) where
  state := computationalState
  density a := by
    constructor
    · apply Matrix.PosSemidef.diagonal
      intro i
      change (0 : ℂ) ≤ if i = a then 1 else 0
      by_cases hi : i = a <;> simp [hi]
    · simp [computationalState, Matrix.trace]
  prior _ := 1 / 2
  prior_nonneg _ := by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]

private theorem ensemble_invertible : IsUnit (ensembleMean twoStateEnsemble) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_fin_two]
  norm_num [ensembleMean, weightedState, twoStateEnsemble, computationalState, Fin.sum_univ_two,
    Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- The equal two-state ensemble produces both PGM outcomes with probability one half. -/
private example (x : Fin 2) :
    evidence twoStateEnsemble (fun a => born (pgmEffect twoStateEnsemble x)
      (twoStateEnsemble.state a)) = 1 / 2 :=
  pgmEvidence_eq_prior twoStateEnsemble ensemble_invertible x

private example (a x : Fin 2) :
    posterior twoStateEnsemble (fun b => born (pgmEffect twoStateEnsemble x)
      (twoStateEnsemble.state b)) a =
      born (pgmEffect twoStateEnsemble a) (twoStateEnsemble.state x) :=
  pgmPosterior_eq_swapped twoStateEnsemble ensemble_invertible x a (by norm_num [twoStateEnsemble])

private example (M P : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) (ht : M.trace = 1)
    (hP : (1 - P).PosSemidef) (hmoment : ensembleMean twoStateEnsemble = (2 : ℝ)⁻¹ • P) :
    evidence twoStateEnsemble (fun a => born M (twoStateEnsemble.state a)) ≤ (2 : ℝ)⁻¹ :=
  evidence_le_inv_of_moment twoStateEnsemble M P hM ht hP (by norm_num) hmoment

/-- Fidelity of the mean for a two-step record is the posterior average of the source fidelities. -/
private example (M : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ j i, (M j i).PosSemidef) (hM : ∀ j, ∑ i, M j i = 1)
    (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1)
    (he : ∀ x : Fin 2 → Fin 2, 0 < recordLikelihood M x (pureProjector v) →
      0 < evidence twoStateEnsemble (fun a => recordLikelihood M x (twoStateEnsemble.state a))) :
    (∑ x : Fin 2 → Fin 2, recordLikelihood M x (pureProjector v) *
      (1 - fidelity (pureProjector v)
        (bayesMean twoStateEnsemble (fun a => recordLikelihood M x (twoStateEnsemble.state a))))) =
      1 - ∑ x : Fin 2 → Fin 2, recordLikelihood M x (pureProjector v) *
        ∑ a, posterior twoStateEnsemble (fun b => recordLikelihood M x (twoStateEnsemble.state b)) a *
          fidelity (pureProjector v) (twoStateEnsemble.state a) :=
  finiteRecordRisk_eq twoStateEnsemble M hP hM v hv he
