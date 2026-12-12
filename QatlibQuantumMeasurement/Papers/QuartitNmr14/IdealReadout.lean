module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Ideal longitudinal readout for Method 3, arXiv:1410.2440v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.QuartitNmr14

open scoped Matrix

/-- The four levels of a spin-3/2 nucleus. -/
abbrev Level := Fin 4

/-- Six unordered transitions, grouped by the three disjoint pairings in Eq. (53). -/
abbrev Transition := Fin 6

/-- One population from a paired readout. The bits select `Y` versus `X` and lower versus
upper level, respectively. Grouping rows by transition permutes the recorded populations. -/
abbrev Readout := Transition × Bool × Bool

/-- The three pairings in Eq. (53), each measured with `Y` and `X` pulses. -/
abbrev Setting := Fin 3 × Bool

/-- Rows from both disjoint transitions in a pairing belong to the same observation setting. -/
def settingOf (r : Readout) : Setting :=
  (⟨r.1.val / 2, by have := r.1.isLt; omega⟩, r.2.1)

/-- Eq. (53) uses six readouts of four populations each. -/
theorem readout_sizes : Fintype.card Setting = 6 ∧
    ∀ k : Setting, (Finset.univ.filter (fun r => settingOf r = k)).card = 4 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨k, quad⟩
  fin_cases k <;> cases quad <;> decide +kernel

/-- The Eq. (36) real coordinates, grouped into four populations and two coherences per pair. -/
abbrev Coordinate := Level ⊕ (Transition × Bool)

/-- Eq. (53) pairs `(01,23)`, `(02,13)` and `(03,12)` in the same readout. -/
def endpoints (e : Transition) : Level × Level :=
  ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)] e

/-- The diagonal and upper-triangular real or imaginary coordinates of the state in Eq. (36). -/
def stateCoordinates (ρ : Matrix Level Level ℂ) : Coordinate → ℝ
  | .inl i => (ρ i i).re
  | .inr (e, false) => (ρ (endpoints e).1 (endpoints e).2).re
  | .inr (e, true) => (ρ (endpoints e).1 (endpoints e).2).im

/-- The 24-by-16 matrix of ideal population rows in Eqs. (28), (45), and (53)–(54).
Each row averages the two populations and adds the selected signed coherence. -/
def rationalDesign : Matrix Readout Coordinate ℚ := fun r c =>
  match c with
  | .inl i => (if i = (endpoints r.1).1 then 1 / 2 else 0) +
              (if i = (endpoints r.1).2 then 1 / 2 else 0)
  | .inr h => if h = (r.1, r.2.1) then (if r.2.2 then 1 else -1) else 0

/-- The Method 3 ideal observation matrix `A′` over the reals. -/
noncomputable def design : Matrix Readout Coordinate ℝ := rationalDesign.map (Rat.castHom ℝ)

private theorem design_population (r : Readout) (i : Level) :
    design r (.inl i) = (if i = (endpoints r.1).1 then 1 / 2 else 0) +
      (if i = (endpoints r.1).2 then 1 / 2 else 0) := by
  simp only [design, Matrix.map_apply, rationalDesign, map_add]
  split_ifs <;> norm_num

private theorem design_coherence (r : Readout) (z : Transition × Bool) :
    design r (.inr z) = if z = (r.1, r.2.1) then (if r.2.2 then 1 else -1) else 0 := by
  simp only [design, Matrix.map_apply, rationalDesign]
  split_ifs <;> norm_num

private theorem design_row (x : Coordinate → ℝ) (r : Readout) :
    (design *ᵥ x) r = (x (.inl (endpoints r.1).1) + x (.inl (endpoints r.1).2)) / 2 +
      (if r.2.2 then 1 else -1) * x (.inr (r.1, r.2.1)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, design_population, design_coherence,
    add_mul, Finset.sum_add_distrib, ite_mul]
  ring

/-- Entries of the row of the quarter-turn pulse before the common factor `1/√2`.
These are the rows of `(A1)` and `(A2)` at `θ = π/2`. -/
def pulseCoefficients : Bool → Bool → ℂ × ℂ
  | false, false => (1, -1)
  | false, true => (1, 1)
  | true, false => (1, -Complex.I)
  | true, true => (-Complex.I, 1)

/-- The nonzero support of a row of the simultaneous disjoint rotations in Eq. (53). -/
def unscaledPulseRow (r : Readout) : Level → ℂ :=
  Pi.single (endpoints r.1).1 (pulseCoefficients r.2.1 r.2.2).1 +
    Pi.single (endpoints r.1).2 (pulseCoefficients r.2.1 r.2.2).2

/-- The actual ideal population of the selected level in `R ρ R†` from Eqs. (27)–(28).
The two factors `1/√2` of the pulse row contribute the factor `1/2`. -/
noncomputable def populationReadout (ρ : Matrix Level Level ℂ) (r : Readout) : ℝ :=
  ((1 / 2 : ℂ) * (unscaledPulseRow r ⬝ᵥ ρ *ᵥ star (unscaledPulseRow r))).re

private theorem pulseRow_quadratic (ρ : Matrix Level Level ℂ) (m n : Level) (a b : ℂ) :
    (Pi.single m a + Pi.single n b) ⬝ᵥ ρ *ᵥ star (Pi.single m a + Pi.single n b) =
      a * (ρ m m * star a + ρ m n * star b) + b * (ρ n m * star a + ρ n n * star b) := by
  simp [star_add, Pi.star_single, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct,
    single_dotProduct]
  ring

/-- The model of Eq. (53) and Appendix A gives exactly the ideal design rows on every
Hermitian input. Both packed coherences are read from the same pulse setting. -/
theorem populationReadout_eq_design (ρ : Matrix Level Level ℂ) (hρ : ρ.IsHermitian) (r : Readout) :
    populationReadout ρ r = (design *ᵥ stateCoordinates ρ) r := by
  rw [design_row, populationReadout, unscaledPulseRow, pulseRow_quadratic]
  obtain ⟨e, quad, side⟩ := r
  have hh : ρ (endpoints e).2 (endpoints e).1 = star (ρ (endpoints e).1 (endpoints e).2) := by
    simpa only [Matrix.conjTranspose_apply] using
      (congrFun (congrFun hρ.eq (endpoints e).2) (endpoints e).1).symm
  cases quad <;> cases side <;>
    simp [pulseCoefficients, stateCoordinates, hh, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> ring

/-- The trace direction in Eq. (36) is the indicator of the four diagonal coordinates. -/
def rationalTraceDirection : Coordinate → ℚ
  | .inl _ => 1
  | .inr _ => 0

/-- Trace direction expressed in the real coordinate space. -/
noncomputable def traceDirection : Coordinate → ℝ := fun i => (rationalTraceDirection i : ℝ)

/-- The normal matrix `C′ = (A′)ᵀ A′` of Eq. (37). -/
noncomputable def normal : Matrix Coordinate Coordinate ℝ := designᵀ * design

private theorem rationalGram : rationalDesignᵀ * rationalDesign =
    (2 : ℚ) • (1 : Matrix Coordinate Coordinate ℚ) +
      Matrix.vecMulVec rationalTraceDirection rationalTraceDirection := by
  decide +kernel

/-- Direct calculation of the Method 3 ideal Gram matrix from the actual 24 observation rows. -/
theorem normal_eq : normal = (2 : ℝ) • (1 : Matrix Coordinate Coordinate ℝ) +
    Matrix.vecMulVec traceDirection traceDirection := by
  unfold normal design
  rw [← Matrix.transpose_map, ← Matrix.map_mul, rationalGram]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [traceDirection, Matrix.vecMulVec_apply, Matrix.smul_apply]
  · simp [traceDirection, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]

end QatlibQuantumMeasurement.Papers.QuartitNmr14
