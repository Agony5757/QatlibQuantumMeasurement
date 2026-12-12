module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts
public import QatlibQuantumMeasurement.Papers.InlinePhoton18.DetectorBound

/-! # Four-detector degeneracy under the printed layout of arXiv:1808.05038v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

open scoped Matrix

/-- The four real coordinates of a Hermitian single-photon density operator. -/
def hermitianCoordinates : (Fin 4 → ℝ) →ₗ[ℝ] ModeMatrix where
  toFun u := !![(u 0 : ℂ), (u 2 : ℂ) + Complex.I * (u 3 : ℂ);
    (u 2 : ℂ) - Complex.I * (u 3 : ℂ), (u 1 : ℂ)]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> ring
  map_smul' a u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, Complex.real_smul] <;> ring

private noncomputable def realCount (P : ModeMatrix) : ModeMatrix →ₗ[ℝ] ℝ where
  toFun X := (X * P).trace.re
  map_add' X Y := by simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' a X := by simp [Matrix.trace_smul, Complex.real_smul]

/-- The Fig. 4 four-detector layout in the printed model, with an arbitrary starting
position in each waveguide and the specified within-waveguide separation `2L/M = L/2`. -/
noncomputable def fourReadout (β C : ℝ) (start : Fin 2 → ℝ)
    (u : Fin 4 → ℝ) (m : Fin 2 × Bool) : ℝ :=
  let z := start m.1 + if m.2 then revivalLength β C / 2 else 0
  (physicalCount β C z m.1 (hermitianCoordinates u)).re

/-- Under the printed transfer and within-waveguide spacing, both rows of each
waveguide agree, regardless of the offset between the waveguides. -/
theorem fourReadout_repeat (β C : ℝ) (hη : frequency β C ≠ 0) (start : Fin 2 → ℝ)
    (u : Fin 4 → ℝ) (q : Fin 2) :
    fourReadout β C start u (q, true) = fourReadout β C start u (q, false) := by
  simp [fourReadout, physicalCount_add_half_revival β C _ hη]

/-- The exact Eq. (2) click map for four detectors at Fig. 4's printed spacing cannot
have full column rank in Eq. (4), even when either waveguide is shifted. -/
theorem fourReadout_not_injective (β C : ℝ) (hη : frequency β C ≠ 0)
    (start : Fin 2 → ℝ) : ¬ Function.Injective (fourReadout β C start) := by
  let η := frequency β C
  let reduced : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi fun q =>
      (realCount (analysisProjector (β / η) (C / η) (η * start q) q)).comp hermitianCoordinates
  intro hfull
  have hinj : Function.Injective reduced := by
    intro u v h
    apply hfull
    funext m
    rcases m with ⟨q, k⟩
    have hq := congrFun h q
    have hbase : fourReadout β C start u (q, false) = fourReadout β C start v (q, false) := by
      simpa [reduced, realCount, fourReadout, physicalCount, detectorCount, η] using hq
    cases k
    · exact hbase
    · simpa only [fourReadout_repeat β C hη] using hbase
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  norm_num [Module.finrank_fintype_fun_eq_card] at hdim

end QatlibQuantumMeasurement.Papers.InlinePhoton18
