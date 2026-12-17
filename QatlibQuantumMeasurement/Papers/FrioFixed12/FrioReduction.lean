module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.FrioFixed12

open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

variable {d : ℕ}

local notation "OpUnit" => (Operator d)ˣ

/-- The unnormalized state after the conclusive filter. -/
def filteredState (K : OpUnit) (X : Operator d) : Operator d :=
  (K : Operator d) * X * (K : Operator d)ᴴ

/-- The effect after absorption of the inverse conclusive filter. -/
def transformedEffect (K : OpUnit) (E : Operator d) : Operator d :=
  ((↑K⁻¹ : Operator d))ᴴ * E * (↑K⁻¹ : Operator d)

/-- The probability of passing the conclusive filter. -/
def conclusiveMass (K : OpUnit) (X : Operator d) : ℝ :=
  (filteredState K X).trace.re

/-- Conditional state after passing the conclusive filter. -/
noncomputable def conditionalState (K : OpUnit) (X : Operator d) : Operator d :=
  ((conclusiveMass K X)⁻¹ : ℝ) • filteredState K X

private theorem inv_mul_adj (K : OpUnit) :
    (K : Operator d)ᴴ * (↑K⁻¹ : Operator d)ᴴ = 1 := by
  have h : (↑K⁻¹ : Operator d) * (K : Operator d) = 1 := Units.inv_mul K
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
    congrArg Matrix.conjTranspose h

private theorem adj_inv_mul (K : OpUnit) :
    (↑K⁻¹ : Operator d)ᴴ * (K : Operator d)ᴴ = 1 := by
  have h : (K : Operator d) * (↑K⁻¹ : Operator d) = 1 := Units.mul_inv K
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
    congrArg Matrix.conjTranspose h

/-- Born weights agree before and after moving an invertible filter from
the conclusive effects to the input ensemble. -/
theorem trace_filtered_effect (K : OpUnit) (X E : Operator d) :
    (filteredState K X * transformedEffect K E).trace = (X * E).trace := by
  have hm : filteredState K X * transformedEffect K E =
      (K : Operator d) * (X * E) * (↑K⁻¹ : Operator d) := by
    unfold filteredState transformedEffect
    calc
      _ = (K : Operator d) *
          (X * (((K : Operator d)ᴴ * (↑K⁻¹ : Operator d)ᴴ) * E)) *
          (↑K⁻¹ : Operator d) := by simp only [mul_assoc]
      _ = _ := by rw [inv_mul_adj, one_mul]
  rw [hm, Matrix.trace_units_conj]

/-- Equation (6) for an invertible conclusive part. The inverse of its
positive square root turns the two conclusive effects into a binary POVM. -/
theorem whiten_of_posDef (E F : Operator d) (hE : E.PosSemidef) (hF : F.PosSemidef)
    (hEF : (E + F).PosDef) :
    ∃ K : OpUnit, (K : Operator d) = CFC.sqrt (E + F) ∧
      (transformedEffect K E).PosSemidef ∧ (transformedEffect K F).PosSemidef ∧
      transformedEffect K E + transformedEffect K F = 1 := by
  have hn : 0 ≤ E + F := Matrix.nonneg_iff_posSemidef.mpr hEF.posSemidef
  have hu := (CFC.isUnit_sqrt_iff (E + F) hn).mpr hEF.isUnit
  let K := hu.unit
  have hk : (K : Operator d) = CFC.sqrt (E + F) := hu.unit_spec
  have hh : (K : Operator d)ᴴ = K := by
    rw [hk]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hsq : (K : Operator d) * (K : Operator d) = E + F := by
    rw [hk]
    exact CFC.sqrt_mul_sqrt_self _ hn
  refine ⟨K, hk, hE.conjTranspose_mul_mul_same _, hF.conjTranspose_mul_mul_same _, ?_⟩
  unfold transformedEffect
  rw [← add_mul, ← mul_add, ← hsq]
  calc
    _ = ((K : Operator d) * (↑K⁻¹ : Operator d))ᴴ *
        ((K : Operator d) * (↑K⁻¹ : Operator d)) := by
          rw [Matrix.conjTranspose_mul, hh]
          simp only [mul_assoc]
    _ = 1 := by rw [Units.mul_inv, Matrix.conjTranspose_one, one_mul]

private theorem filtered_nonzero (K : OpUnit) {X : Operator d} (hX : X ≠ 0) :
    filteredState K X ≠ 0 := by
  intro hz
  apply hX
  have h := congrArg (fun Y : Operator d =>
    (↑K⁻¹ : Operator d) * Y * ((↑K⁻¹ : Operator d))ᴴ) hz
  simpa only [filteredState, mul_zero, zero_mul, Matrix.mul_assoc, inv_mul_adj, one_mul,
    ← Matrix.mul_assoc (↑K⁻¹ : Operator d) (K : Operator d), Units.inv_mul, mul_one] using h

/-- No input density operator has zero conclusive mass for an invertible filter. -/
theorem conclusiveMass_pos (K : OpUnit) (X : Operator d) (hX : IsDensityOperator X) :
    0 < conclusiveMass K X := by
  have hNZ : X ≠ 0 := by
    intro h
    have ht := hX.2
    rw [h, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have hf := hX.1.mul_mul_conjTranspose_same (K : Operator d)
  have htr := Complex.nonneg_iff.mp hf.trace_nonneg
  have hne : (filteredState K X).trace ≠ 0 :=
    fun h => filtered_nonzero K hNZ (hf.trace_eq_zero_iff.mp h)
  refine lt_of_le_of_ne htr.1 ?_
  intro hz
  exact hne (Complex.ext hz.symm htr.2.symm)

/-- The conditional filter output in Equation (7) is a density operator. -/
theorem conditionalState_density (K : OpUnit) (X : Operator d) (hX : IsDensityOperator X) :
    IsDensityOperator (conditionalState K X) := by
  have hf := hX.1.mul_mul_conjTranspose_same (K : Operator d)
  have hm := conclusiveMass_pos K X hX
  have hreal : (filteredState K X).trace = (conclusiveMass K X : ℂ) := by
    apply Complex.ext
    · simp [conclusiveMass]
    · exact (Complex.nonneg_iff.mp hf.trace_nonneg).2.symm
  unfold conditionalState
  have hes : (conclusiveMass K X)⁻¹ • filteredState K X =
      (((conclusiveMass K X)⁻¹ : ℝ) : ℂ) • filteredState K X := rfl
  rw [hes]
  refine ⟨hf.smul (by exact_mod_cast inv_nonneg.mpr hm.le), ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, hreal, ← Complex.ofReal_mul, inv_mul_cancel₀ hm.ne',
    Complex.ofReal_one]

/-- The weighted Born term from Equations (7)–(8). Multiplication by the
total conclusive weight recovers the original contribution exactly. -/
theorem conditionalBorn_scale (K : OpUnit) (X E : Operator d) (hX : IsDensityOperator X)
    (prior total : ℝ) (hTotal : 0 < total) :
    total * ((prior * conclusiveMass K X / total) *
      (conditionalState K X * transformedEffect K E).trace.re) =
      prior * (X * E).trace.re := by
  have hm := conclusiveMass_pos K X hX
  have ht : (conditionalState K X * transformedEffect K E).trace.re =
      (conclusiveMass K X)⁻¹ * (X * E).trace.re := by
    change (((((conclusiveMass K X)⁻¹ : ℝ) : ℂ) • filteredState K X) *
       transformedEffect K E).trace.re = _
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_filtered_effect]
    simp [smul_eq_mul, Complex.mul_re]
  rw [ht]
  field_simp

/-- Pull a whitened conclusive effect back to the original measurement. -/
def pullbackEffect (K : OpUnit) (E : Operator d) : Operator d :=
  (K : Operator d)ᴴ * E * (K : Operator d)

/-- Once the filter is fixed, every binary POVM on the transformed states
can be pulled back to the original conclusive effects. -/
theorem pullback_binary (K : OpUnit) (E F : Operator d)
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hEF : E + F = 1) :
    (pullbackEffect K E).PosSemidef ∧ (pullbackEffect K F).PosSemidef ∧
      pullbackEffect K E + pullbackEffect K F = (K : Operator d)ᴴ * (K : Operator d) := by
  refine ⟨hE.conjTranspose_mul_mul_same _, hF.conjTranspose_mul_mul_same _, ?_⟩
  unfold pullbackEffect
  rw [← add_mul, ← mul_add, hEF, mul_one]

/-- Whitening after pullback recovers the transformed effect. -/
theorem whiten_pullback (K : OpUnit) (E : Operator d) :
    transformedEffect K (pullbackEffect K E) = E := by
  unfold transformedEffect pullbackEffect
  have hv : (K : Operator d) * (↑K⁻¹ : Operator d) = 1 := Units.mul_inv K
  calc
    _ = ((↑K⁻¹ : Operator d)ᴴ * (K : Operator d)ᴴ) * E *
        ((K : Operator d) * (↑K⁻¹ : Operator d)) := by simp only [mul_assoc]
    _ = _ := by rw [adj_inv_mul, hv, one_mul, mul_one]

private theorem conclusiveMass_add_inconclusive (K : OpUnit) (X R : Operator d)
    (hX : IsDensityOperator X) (hK : (K : Operator d)ᴴ * (K : Operator d) + R = 1) :
    conclusiveMass K X + (X * R).trace.re = 1 := by
  have htrace : (filteredState K X).trace + (X * R).trace = 1 := by
    unfold filteredState
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm ((K : Operator d)ᴴ * (K : Operator d)),
      ← Matrix.trace_add, ← mul_add, hK, mul_one, hX.2]
  exact congrArg Complex.re htrace

/-- For normalized binary priors, the total passing weight in Equation (7)
is one minus the inconclusive probability from Equation (3). -/
theorem conclusiveWeight_eq_one_sub (K : OpUnit) (X Y R : Operator d)
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y)
    (hK : (K : Operator d)ᴴ * (K : Operator d) + R = 1) (p : ℝ) :
    p * conclusiveMass K X + (1 - p) * conclusiveMass K Y =
      1 - (p * (X * R).trace.re + (1 - p) * (Y * R).trace.re) := by
  have h₁ : conclusiveMass K X = 1 - (X * R).trace.re := by
    linarith [conclusiveMass_add_inconclusive K X R hX hK]
  have h₂ : conclusiveMass K Y = 1 - (Y * R).trace.re := by
    linarith [conclusiveMass_add_inconclusive K Y R hY hK]
  rw [h₁, h₂]
  ring

private theorem transform_sum (K : OpUnit) (E F : Operator d)
    (hEF : E + F = (K : Operator d)ᴴ * (K : Operator d)) :
    transformedEffect K E + transformedEffect K F = 1 := by
  unfold transformedEffect
  rw [← add_mul, ← mul_add, hEF]
  have hv : (K : Operator d) * (↑K⁻¹ : Operator d) = 1 := Units.mul_inv K
  calc
    _ = ((K : Operator d) * (↑K⁻¹ : Operator d))ᴴ *
        ((K : Operator d) * (↑K⁻¹ : Operator d)) := by
      rw [Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    _ = 1 := by rw [hv, Matrix.conjTranspose_one, one_mul]

/-- At fixed inconclusive effect with an invertible passing filter, the
attainable error values are exactly the ordinary binary error values of the
conditional ensemble, scaled by the probability of passing the filter. -/
theorem fixed_filter_error_values (K : OpUnit) (X Y : Operator d)
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let total := p * conclusiveMass K X + (1-p) * conclusiveMass K Y
    {r : ℝ | ∃ E F : Operator d, E.PosSemidef ∧ F.PosSemidef ∧
      E + F = (K : Operator d)ᴴ * (K : Operator d) ∧
      p * (X * F).trace.re + (1-p) * (Y * E).trace.re = r} =
    {r : ℝ | ∃ E F : Operator d, E.PosSemidef ∧ F.PosSemidef ∧ E + F = 1 ∧
      total * ((p * conclusiveMass K X / total) * (conditionalState K X * F).trace.re +
        ((1-p) * conclusiveMass K Y / total) * (conditionalState K Y * E).trace.re) = r} := by
  dsimp only
  let total := p * conclusiveMass K X + (1-p) * conclusiveMass K Y
  have htotal : 0 < total := by
    by_cases h : p = 0
    · simpa [total, h] using conclusiveMass_pos K Y hY
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) (conclusiveMass_pos K X hX))
        (mul_nonneg (sub_nonneg.mpr hp1) (conclusiveMass_pos K Y hY).le)
  have he (E F : Operator d) :
      total * ((p * conclusiveMass K X / total) *
        (conditionalState K X * transformedEffect K F).trace.re +
        ((1-p) * conclusiveMass K Y / total) *
          (conditionalState K Y * transformedEffect K E).trace.re) =
        p * (X * F).trace.re + (1-p) * (Y * E).trace.re := by
    rw [mul_add, conditionalBorn_scale K X F hX p total htotal,
      conditionalBorn_scale K Y E hY (1-p) total htotal]
  ext r
  constructor
  · rintro ⟨E, F, hE, hF, hEF, hr⟩
    exact ⟨transformedEffect K E, transformedEffect K F, hE.conjTranspose_mul_mul_same _,
      hF.conjTranspose_mul_mul_same _, transform_sum K E F hEF, (he E F).trans hr⟩
  · rintro ⟨E, F, hE, hF, hEF, hr⟩
    rcases pullback_binary K E F hE hF hEF with ⟨hE', hF', hsum⟩
    refine ⟨pullbackEffect K E, pullbackEffect K F, hE', hF', hsum, ?_⟩
    rw [← he, whiten_pullback, whiten_pullback]
    exact hr

end QatlibQuantumMeasurement.Papers.FrioFixed12
