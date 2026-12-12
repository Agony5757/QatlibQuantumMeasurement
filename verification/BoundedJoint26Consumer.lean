module

import QatlibQuantumMeasurement.Papers.BoundedJoint26.SupportGraphs
import QatlibQuantumMeasurement.Papers.BoundedJoint26.MomentContraction

open scoped Matrix ComplexOrder Kronecker
open QatlibQuantumMeasurement.Papers.BoundedJoint26

private def tilt : Matrix (Fin 1) (Fin 1) ℂ := 1

/-- The graph at `X = [1]` is the diagonal line in the two-dimensional space. -/
private example : (graphProjector tilt).mulVec (fun _ => 1) = fun _ => 1 := by
  have h := graphProjector_fix_graph tilt (fun _ => 1)
  have hv : Sum.elim (fun _ : Fin 1 => (1 : ℂ)) (tilt.mulVec (fun _ => 1)) = fun _ => 1 := by
    funext i
    cases i <;> simp [tilt]
  rwa [hv] at h

private example : (graphState tilt).PosSemidef ∧ (graphState tilt).trace = 1 ∧
    (graphState tilt).rank = 1 :=
  graphState_density_rank tilt (by decide)

private example (X : Matrix (Fin 1) (Fin 1) ℂ) (h : graphState X = graphState tilt) : X = tilt :=
  graphState_injective (by decide) h

/-- The graph-state complement sees only the width term of the supplied moment. -/
private example (N s jMean : ℝ) :
    let Q := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) - graphProjector tilt
    (QatlibQuantumMeasurement.Papers.MpoTomog24.copySwap * (Q ⊗ₖ Q) *
      gaussianCenteredMoment (graphState tilt) N s jMean).trace =
      ((jMean / (N * s) : ℝ) : ℂ) * Q.trace ^ 2 := by
  dsimp only
  apply offSupport_moment_trace
  rw [graphState, Matrix.mul_smul, sub_mul, one_mul, graphProjector_idempotent, sub_self, smul_zero]
