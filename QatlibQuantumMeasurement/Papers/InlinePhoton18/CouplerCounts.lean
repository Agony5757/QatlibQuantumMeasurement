module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Single-photon transfer and click counts in arXiv:1808.05038v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

open scoped Matrix ComplexOrder

abbrev ModeMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The source Eq. (2) transfer matrix in normalized detuning, coupling and phase. -/
noncomputable def transfer (b c θ : ℝ) : ModeMatrix :=
  let d : ℂ := (Real.cos θ : ℂ)
  let s : ℂ := Complex.I * (Real.sin θ : ℂ)
  !![d - (b : ℂ) * s, -(c : ℂ) * s;
     -(c : ℂ) * s, d + (b : ℂ) * s]

/-- The physical scale `η = √(C²+β²)` from Eq. (2). -/
noncomputable def frequency (β C : ℝ) : ℝ := Real.sqrt (C ^ 2 + β ^ 2)

/-- The actual Eq. (2) two-waveguide transfer at propagation position `z`. -/
noncomputable def coupler (β C z : ℝ) : ModeMatrix :=
  let η := frequency β C
  transfer (β / η) (C / η) (η * z)

/-- The revival length printed after Eq. (2). -/
noncomputable def revivalLength (β C : ℝ) : ℝ := 2 * Real.pi / frequency β C

/-- The actual Eq. (2) matrix at normalized phase zero is the identity. -/
theorem transfer_zero_phase (b c : ℝ) : transfer b c 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer]

/-- A phase increment of π changes the source transfer by a uniform sign. -/
theorem transfer_add_pi (b c θ : ℝ) : transfer b c (θ + Real.pi) = -transfer b c θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, Real.cos_add, Real.sin_add] <;> ring

/-- At a full printed revival length the lossless waveguide transfer is exactly the identity. -/
theorem coupler_revives (β C : ℝ) (hη : frequency β C ≠ 0) :
    coupler β C (revivalLength β C) = 1 := by
  have hphase : frequency β C * revivalLength β C = Real.pi + Real.pi := by
    unfold revivalLength
    field_simp
    ring
  have hpi (b c : ℝ) : transfer b c Real.pi = -transfer b c 0 := by
    simpa only [zero_add] using transfer_add_pi b c 0
  dsimp only [coupler]
  rw [hphase, transfer_add_pi, hpi, neg_neg, transfer_zero_phase]

/-- The rank-one analysis projector of the selected row `q` of the source transfer matrix. -/
noncomputable def analysisProjector (b c θ : ℝ) (q : Fin 2) : ModeMatrix :=
  let v := fun k => transfer b c θ q k
  Matrix.vecMulVec v (star v)

/-- The single-click count from Eq. (3) at fixed photon number `N = 1`. -/
noncomputable def detectorCount (b c θ : ℝ) (q : Fin 2) (ρ : ModeMatrix) : ℂ :=
  (ρ * analysisProjector b c θ q).trace

/-- A detector's observable receives no sign from the half-revival transfer. -/
theorem analysisProjector_add_pi (b c θ : ℝ) (q : Fin 2) :
    analysisProjector b c (θ + Real.pi) q = analysisProjector b c θ q := by
  unfold analysisProjector
  rw [transfer_add_pi]
  ext i j
  simp [Matrix.vecMulVec]

/-- Single-photon counts in one waveguide repeat after a half revival, for every state. -/
theorem detectorCount_add_pi (b c θ : ℝ) (q : Fin 2) (ρ : ModeMatrix) :
    detectorCount b c (θ + Real.pi) q ρ = detectorCount b c θ q ρ := by
  rw [detectorCount, analysisProjector_add_pi]
  rfl

/-- The physical Eq. (3) single-click expression at propagation position `z`. -/
noncomputable def physicalCount (β C z : ℝ) (q : Fin 2) (ρ : ModeMatrix) : ℂ :=
  let η := frequency β C
  detectorCount (β / η) (C / η) (η * z) q ρ

/-- The repeat is at the spacing `L/2 = 2L/4` printed for four detectors. -/
theorem physicalCount_add_half_revival (β C z : ℝ) (hη : frequency β C ≠ 0)
    (q : Fin 2) (ρ : ModeMatrix) :
    physicalCount β C (z + revivalLength β C / 2) q ρ = physicalCount β C z q ρ := by
  have hphase : frequency β C * (z + revivalLength β C / 2) =
      frequency β C * z + Real.pi := by
    unfold revivalLength
    field_simp
  dsimp only [physicalCount]
  rw [hphase, detectorCount_add_pi]

/-- The mode-superposition state with relative sign selected by `b`. -/
noncomputable def signState (b : Bool) : ModeMatrix :=
  let v : Fin 2 → ℂ := ![1, if b then 1 else -1]
  (1 / 2 : ℂ) • Matrix.vecMulVec v (star v)

/-- Both sign-state witnesses are actual density matrices. -/
theorem signState_density (b : Bool) : (signState b).PosSemidef ∧ (signState b).trace = 1 := by
  have h : (0 : ℂ) ≤ 1 / 2 := by
    rw [← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
    exact_mod_cast (by norm_num : 0 ≤ (1 / 2 : ℝ))
  constructor
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul h
  · cases b <;> norm_num [signState, Matrix.trace_fin_two, Matrix.vecMulVec, Matrix.smul_apply]

/-- The two witnesses have opposite real coherence. -/
theorem signState_distinct : signState true ≠ signState false := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [signState, Matrix.vecMulVec, Matrix.smul_apply] at h01

/-- With zero detuning the two sign states have identical Eq. (3) readouts at every position. -/
theorem resonant_signState_eq (c θ : ℝ) (q : Fin 2) :
    detectorCount 0 c θ q (signState true) = detectorCount 0 c θ q (signState false) := by
  have hcos : (starRingEnd ℂ) (Complex.cos θ) = Complex.cos θ := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : (starRingEnd ℂ) (Complex.sin θ) = Complex.sin θ := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  fin_cases q <;>
    simp [detectorCount, analysisProjector, transfer, signState, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec, hcos, hsin] <;> ring

end QatlibQuantumMeasurement.Papers.InlinePhoton18
