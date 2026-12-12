module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Fisher trace for single-qubit direct state tomography

The six effective projections, conditional count law and Hilbert–Schmidt loss
of arXiv:1607.07764v1 give the trace expression in Eq. (14). -/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.DirectErr16

/-- The Hermitian trace-one state chart with upper off-diagonal entry `z + i w`. -/
public noncomputable def qubit (x z w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), ⟨z, w⟩; ⟨z, -w⟩, ((1 - x : ℝ) : ℂ)]

/-- The setting-1 and setting-2 effective kets in Eq. (4) with both outcome signs. -/
public noncomputable def effectiveKets (a b : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![(a : ℂ), ⟨0, b⟩], ![(a : ℂ), ⟨0, -b⟩]],
    ![![(a : ℂ), (b : ℂ)], ![(a : ℂ), ((-b : ℝ) : ℂ)]]]

/-- The Born projection of Eq. (3) in the system Hilbert space. -/
public noncomputable def projection (ρ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re

/-- The common sum of unnormalized probabilities in the two nonorthogonal settings. -/
public noncomputable def settingMass (lam x : ℝ) : ℝ := 1 - lam + 2 * lam * x

private theorem compute_projections (a b x z w : ℝ) :
    (fun t k => projection (qubit x z w) (effectiveKets a b t k)) =
      ![![a ^ 2 * x + b ^ 2 * (1 - x) - 2 * a * b * w,
          a ^ 2 * x + b ^ 2 * (1 - x) + 2 * a * b * w],
        ![a ^ 2 * x + b ^ 2 * (1 - x) + 2 * a * b * z,
          a ^ 2 * x + b ^ 2 * (1 - x) - 2 * a * b * z]] := by
  funext t k
  fin_cases t <;> fin_cases k <;>
    simp [projection, qubit, effectiveKets, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Eq. (6) for the actual projections in either nonorthogonal setting. -/
public theorem effective_projection_mass (lam a b x z w : ℝ)
    (ha : a ^ 2 = (1 + lam) / 2) (hb : b ^ 2 = (1 - lam) / 2) (t : Fin 2) :
    projection (qubit x z w) (effectiveKets a b t 0) +
      projection (qubit x z w) (effectiveKets a b t 1) = settingMass lam x := by
  have hk (k : Fin 2) := congrFun (congrFun (compute_projections a b x z w) t) k
  rw [hk 0, hk 1]
  fin_cases t <;> simp [ha, hb, settingMass] <;> ring

/-- The coordinates `(p₀₀,p₀₁,p₀₂)` of the projected qubit. -/
public noncomputable def measuredCoordinates (a b x z w : ℝ) : Fin 3 → ℝ :=
  ![projection (qubit x z w) ![1, 0],
    projection (qubit x z w) (effectiveKets a b 0 0),
    projection (qubit x z w) (effectiveKets a b 1 0)]

/-- The three measured Born projections in the trace-one state chart. -/
public theorem measuredCoordinates_eq (a b x z w : ℝ) :
    measuredCoordinates a b x z w =
      ![x, a ^ 2 * x + b ^ 2 * (1 - x) - 2 * a * b * w,
        a ^ 2 * x + b ^ 2 * (1 - x) + 2 * a * b * z] := by
  have hk (t : Fin 2) := congrFun (congrFun (compute_projections a b x z w) t) 0
  funext i
  fin_cases i
  · simp [measuredCoordinates, projection, qubit, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [measuredCoordinates] using hk 0
  · simpa [measuredCoordinates] using hk 1

/-- The Hilbert–Schmidt quadratic form in the appendix, using settings `0,1,2`. -/
public noncomputable def metric (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 / (1 - lam ^ 2)) • !![1 + lam ^ 2, -lam, -lam; -lam, 1, 0; -lam, 0, 1]

/-- Eq. (10) in the actual three measured coordinates, with the appendix matrix `Q`. -/
public theorem hilbertSchmidt_eq_metric (lam a b x z w x' z' w' : ℝ)
    (ha : a ^ 2 = (1 + lam) / 2) (hb : b ^ 2 = (1 - lam) / 2)
    (hden : 1 - lam ^ 2 ≠ 0) :
    (Matrix.trace ((qubit x z w - qubit x' z' w') ^ 2)).re =
      let delta := measuredCoordinates a b x z w - measuredCoordinates a b x' z' w'
      delta ⬝ᵥ (metric lam *ᵥ delta) := by
  have hc : (2 * a * b) ^ 2 = 1 - lam ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 1 - lam ^ 2 := by
        rw [ha, hb]
        ring
  have hm :
      (Matrix.trace ((qubit x z w - qubit x' z' w') ^ 2)).re =
        2 * ((x - x') ^ 2 + (z - z') ^ 2 + (w - w') ^ 2) := by
    simp [qubit, pow_two, Matrix.trace, Fin.sum_univ_two, Complex.mul_re]
    ring
  have hd :
      measuredCoordinates a b x z w - measuredCoordinates a b x' z' w' =
        ![x - x', lam * (x - x') - 2 * a * b * (w - w'),
          lam * (x - x') + 2 * a * b * (z - z')] := by
    rw [measuredCoordinates_eq, measuredCoordinates_eq]
    funext i
    fin_cases i <;> simp [ha, hb] <;> ring
  dsimp only
  rw [hm, hd]
  simp [metric, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply]
  field_simp [hden]
  linear_combination (-((z - z') ^ 2 + (w - w') ^ 2)) * hc

/-- Positive measured probabilities for both outcomes in each setting. -/
public def Regular (lam x y z : ℝ) : Prop :=
  0 < x ∧ 0 < 1 - x ∧ 0 < y ∧ 0 < settingMass lam x - y ∧
    0 < z ∧ 0 < settingMass lam x - z

/-- The normalized outcome-0 probability from a setting of total mass `S`. -/
public noncomputable def conditional (p S : ℝ) : ℝ := p / S

/-- Eq. (8) uses the two complementary conditional probabilities of a nonzero setting mass. -/
public theorem conditional_normalizes (p S : ℝ) (hS : S ≠ 0) :
    conditional p S + conditional (S - p) S = 1 := by
  rw [conditional, conditional, ← add_div]
  rw [add_sub_cancel, div_self hS]

/-- The variation of the conditioned probability as both weights change. -/
public noncomputable def conditionalSlope (p S dp dS : ℝ) : ℝ :=
  (dp - (p / S) * dS) / S

/-- Differentiation of the conditional counts in Eq. (8) retains the normalization variation. -/
public theorem conditional_hasDerivAt (p S dp dS : ℝ) (hS : S ≠ 0) :
    HasDerivAt (fun t : ℝ => conditional (p + t * dp) (S + t * dS))
      (conditionalSlope p S dp dS) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hp : HasDerivAt (fun t : ℝ => p + t * dp) dp 0 := by
    simpa using (ht.mul_const dp).const_add p
  have hs : HasDerivAt (fun t : ℝ => S + t * dS) dS 0 := by
    simpa using (ht.mul_const dS).const_add S
  have h := hp.fun_div hs (by simpa using hS)
  have hf : (dp * S - p * dS) / S ^ 2 = conditionalSlope p S dp dS := by
    unfold conditionalSlope
    field_simp [hS]
  simpa [conditional, hf] using h

/-- The cross product of two conditional binary scores averaged over the two outcomes. -/
public noncomputable def bernoulliInfo (p S dp dS ep eS : ℝ) : ℝ :=
  let d := conditionalSlope p S dp dS
  let e := conditionalSlope p S ep eS
  d * e / conditional p S + (-d) * (-e) / conditional (S - p) S

private theorem bernoulliInfo_eq (p S dp dS ep eS : ℝ)
    (hp : p ≠ 0) (hq : S - p ≠ 0) (hS : S ≠ 0) :
    bernoulliInfo p S dp dS ep eS =
      (dp - p / S * dS) * (ep - p / S * eS) / (p * (S - p)) := by
  unfold bernoulliInfo conditionalSlope conditional
  field_simp [hp, hq, hS]
  ring

/-- The outcome-0 Born weight at each of the three settings. -/
public noncomputable def firstWeights (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

/-- The outcome weight sum at each setting, including unit mass at setting 0. -/
public noncomputable def totals (lam x : ℝ) : Fin 3 → ℝ :=
  ![1, settingMass lam x, settingMass lam x]

/-- The mass derivative of setting `t` in measured coordinate `i`. -/
public noncomputable def totalShift (lam : ℝ) (t i : Fin 3) : ℝ :=
  if t ≠ 0 ∧ i = 0 then 2 * lam else 0

/-- The outcome-0 weight derivative of setting `t` in measured coordinate `i`. -/
public noncomputable def coordinateShift (t i : Fin 3) : ℝ :=
  if t = i then 1 else 0

/-- The product of the outcome weights at each setting, used in the inverse information. -/
public noncomputable def weightProducts (lam x y z : ℝ) (t : Fin 3) : ℝ :=
  firstWeights x y z t * (totals lam x t - firstWeights x y z t)

private theorem weightProducts_ne {lam x y z : ℝ} (h : Regular lam x y z) (t : Fin 3) :
    weightProducts lam x y z t ≠ 0 := by
  rcases h with ⟨hx, hx', hy, hy', hz, hz'⟩
  fin_cases t
  · simpa [weightProducts, firstWeights, totals] using (mul_pos hx hx').ne'
  · simpa [weightProducts, firstWeights, totals] using (mul_pos hy hy').ne'
  · simpa [weightProducts, firstWeights, totals] using (mul_pos hz hz').ne'

private noncomputable def jacobian (lam x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun t i =>
  coordinateShift t i - firstWeights x y z t / totals lam x t * totalShift lam t i

/-- The triangular change from mass-scaled conditional variations to measured weight variations. -/
public noncomputable def inverseJacobian (lam x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; y / settingMass lam x * (2 * lam), 1, 0;
    z / settingMass lam x * (2 * lam), 0, 1]

/-- The Fisher matrix of Eq. (13) as the sum of the three conditional binary information matrices. -/
public noncomputable def fisher (lam x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  ∑ t : Fin 3, bernoulliInfo (firstWeights x y z t) (totals lam x t)
    (coordinateShift t i) (totalShift lam t i) (coordinateShift t j) (totalShift lam t j)

/-- The per-trial inverse information in the original probability coordinates. -/
public noncomputable def inverseInformation (lam x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inverseJacobian lam x y z * Matrix.diagonal (weightProducts lam x y z) *
    (inverseJacobian lam x y z)ᵀ

private theorem fisher_matrix (lam x y z : ℝ) (h : Regular lam x y z) :
    fisher lam x y z = (jacobian lam x y z)ᵀ *
      Matrix.diagonal (fun t => (weightProducts lam x y z t)⁻¹) * jacobian lam x y z := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [fisher, Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro t _
  have hvar := mul_ne_zero_iff.mp (weightProducts_ne h t)
  have hS : totals lam x t ≠ 0 := by
    rcases h with ⟨_, _, hy, hy', _, _⟩
    have hs : 0 < settingMass lam x := by linarith
    fin_cases t <;> simp [totals, hs.ne']
  rw [bernoulliInfo_eq _ _ _ _ _ _ hvar.1 hvar.2 hS]
  simp only [jacobian, weightProducts, div_eq_mul_inv]
  ring

private theorem jacobian_right_inverse (lam x y z : ℝ) :
    jacobian lam x y z * inverseJacobian lam x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, inverseJacobian, coordinateShift, totalShift, Matrix.mul_apply,
      firstWeights, totals, Fin.sum_univ_three]

private theorem jacobian_left_inverse (lam x y z : ℝ) :
    inverseJacobian lam x y z * jacobian lam x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, inverseJacobian, coordinateShift, totalShift, Matrix.mul_apply,
      firstWeights, totals, Fin.sum_univ_three]

/-- The matrix used in the trace bound is the actual inverse of the regular Fisher matrix. -/
public theorem fisher_inv_eq (lam x y z : ℝ) (h : Regular lam x y z) :
    (fisher lam x y z)⁻¹ = inverseInformation lam x y z := by
  apply Matrix.inv_eq_right_inv
  let J := jacobian lam x y z
  let K := inverseJacobian lam x y z
  let D := Matrix.diagonal (weightProducts lam x y z)
  let R := Matrix.diagonal (fun t => (weightProducts lam x y z t)⁻¹)
  have hJK : J * K = 1 := jacobian_right_inverse lam x y z
  have hKJ : Jᵀ * Kᵀ = 1 := by
    rw [← Matrix.transpose_mul, jacobian_left_inverse lam x y z, Matrix.transpose_one]
  have hRD : R * D = 1 := by
    rw [show R * D = Matrix.diagonal (fun t =>
      (weightProducts lam x y z t)⁻¹ * weightProducts lam x y z t) by
        exact Matrix.diagonal_mul_diagonal _ _]
    simp [inv_mul_cancel₀ (weightProducts_ne h _)]
  rw [fisher_matrix lam x y z h, inverseInformation]
  change (Jᵀ * R * J) * (K * D * Kᵀ) = 1
  calc
    (Jᵀ * R * J) * (K * D * Kᵀ) = Jᵀ * (R * ((J * K) * D)) * Kᵀ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hJK, Matrix.one_mul, hRD, Matrix.mul_one, hKJ]

private theorem trace_inverse_metric (lam x y z : ℝ) (hS : settingMass lam x ≠ 0)
    (hgap : 1 - lam ^ 2 ≠ 0) :
    Matrix.trace (metric lam * inverseInformation lam x y z) =
      2 / (1 - lam ^ 2) *
        ((1 + lam ^ 2) * x * (1 - x) + y * (settingMass lam x - y) +
          z * (settingMass lam x - z) -
          4 * lam ^ 2 / (settingMass lam x) ^ 2 * x * (1 - x) *
            (y * (settingMass lam x - y) + z * (settingMass lam x - z))) := by
  simp only [metric, inverseInformation, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Fin.sum_univ_three]
  simp [inverseJacobian, weightProducts, firstWeights, totals]
  field_simp [hS, hgap]
  ring

/-- Eq. (14), the per-trial Hilbert–Schmidt Fisher trace for regular conditional DST data. -/
public theorem fisher_trace_eq (lam x y z : ℝ) (h : Regular lam x y z) (hgap : 1 - lam ^ 2 ≠ 0) :
    Matrix.trace (metric lam * (fisher lam x y z)⁻¹) =
      2 / (1 - lam ^ 2) *
        ((1 + lam ^ 2) * x * (1 - x) + y * (settingMass lam x - y) +
          z * (settingMass lam x - z) -
          4 * lam ^ 2 / (settingMass lam x) ^ 2 * x * (1 - x) *
            (y * (settingMass lam x - y) + z * (settingMass lam x - z))) := by
  rcases h with ⟨hx, hx', hy, hy', hz, hz'⟩
  have hS : settingMass lam x ≠ 0 := (show 0 < settingMass lam x by linarith).ne'
  rw [fisher_inv_eq lam x y z ⟨hx, hx', hy, hy', hz, hz'⟩, trace_inverse_metric lam x y z hS hgap]

end QatlibQuantumMeasurement.Papers.DirectErr16
