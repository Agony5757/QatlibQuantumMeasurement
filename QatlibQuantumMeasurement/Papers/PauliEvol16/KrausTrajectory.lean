module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QatlibQuantumMeasurement.Papers.PauliEvol16.KrylovObservable

/-! # The prescribed Kraus trajectory in arXiv:1601.02002v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.PauliEvol16

open scoped Matrix ComplexOrder

/-- The weights of Eqs. (10)–(12), using `κ` as the value of the decoherence function. -/
def krausWeight (κ : ℝ) (a : Fin 3 → ℝ) (j : Fin 4) : ℝ :=
  ![1 - (a 0 + a 1 + a 2) * (1 - κ), a 0 * (1 - κ), a 1 * (1 - κ), a 2 * (1 - κ)] j

/-- Eq. (10) and Eq. (11), including the nonnegative square root of each weight. -/
noncomputable def kraus (κ : ℝ) (a : Fin 3 → ℝ) (j : Fin 4) : Qubit :=
  (Real.sqrt (krausWeight κ a j) : ℂ) • pauli j

/-- The actual operator sum of Eq. (15). -/
noncomputable def krausChannel (κ : ℝ) (a : Fin 3 → ℝ) (X : Qubit) : Qubit :=
  ∑ j : Fin 4, kraus κ a j * X * (kraus κ a j)ᴴ

private theorem pauli_adjoint (j : Fin 4) : (pauli j)ᴴ = pauli j := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [pauli, Matrix.conjTranspose_apply]

private theorem krausWeight_nonneg {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : a 0 + a 1 + a 2 ≤ 1) (j : Fin 4) :
    0 ≤ krausWeight κ a j := by
  have htotal : 0 ≤ a 0 + a 1 + a 2 := by linarith [ha 0, ha 1, ha 2]
  have hk : 0 ≤ 1 - κ := sub_nonneg.mpr hκ₁
  fin_cases j
  · change 0 ≤ 1 - (a 0 + a 1 + a 2) * (1 - κ)
    exact sub_nonneg.mpr (by nlinarith [mul_nonneg htotal hκ₀])
  · simpa [krausWeight] using mul_nonneg (ha 0) hk
  · simpa [krausWeight] using mul_nonneg (ha 1) hk
  · simpa [krausWeight] using mul_nonneg (ha 2) hk

private theorem kraus_term (κ : ℝ) (a : Fin 3 → ℝ) (j : Fin 4) (X : Qubit)
    (hw : 0 ≤ krausWeight κ a j) : kraus κ a j * X * (kraus κ a j)ᴴ =
      (krausWeight κ a j : ℂ) • (pauli j * X * pauli j) := by
  rw [kraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauli_adjoint,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hw]

/-- The operator-sum trajectory is affine in the single scalar `κ`. Its coefficient of `1−κ`
is the Pauli generator with the global rate removed. -/
theorem krausChannel_affine {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : a 0 + a 1 + a 2 ≤ 1) (X : Qubit) :
    krausChannel κ a X = X + ((1 - κ : ℝ) : ℂ) • generator 1 a X := by
  unfold krausChannel
  simp_rw [kraus_term _ _ _ _ (krausWeight_nonneg hκ₀ hκ₁ ha hsum _)]
  ext i j
  simp [generator, conjugation, krausWeight, Fin.sum_univ_succ,
    show pauli 0 = (1 : Qubit) from rfl, Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- Eq. (14): under the admissible weights, the Kraus operators satisfy completeness. -/
theorem sum_kraus_adjoint_mul {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : a 0 + a 1 + a 2 ≤ 1) :
    (∑ j : Fin 4, (kraus κ a j)ᴴ * kraus κ a j) = (1 : Qubit) := by
  have hK (j : Fin 4) : (kraus κ a j)ᴴ = kraus κ a j := by
    rw [kraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauli_adjoint]
  have hL : generator 1 a 1 = 0 := by
    rw [show (1 : Qubit) = pauli 0 from rfl, generator_pauli]
    simp [rate]
  simpa only [krausChannel, Matrix.mul_one, hK, hL, smul_zero, add_zero] using
    krausChannel_affine hκ₀ hκ₁ ha hsum 1

/-- The Eq. (15) formula at time `t`, with the source choice `κ(t) = exp(−γt)`. -/
noncomputable def originalTrajectory (γ : ℝ) (a : Fin 3 → ℝ) (X : Qubit) (t : ℝ) : Qubit :=
  krausChannel (Real.exp (-γ * t)) a X

/-- Every trace record of the prescribed Kraus family lies in the span of the two time
profiles `1` and `κ(t)`, regardless of the distinct generator rates. -/
theorem originalTrajectory_trace (γ : ℝ) (hγ : 0 ≤ γ) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : a 0 + a 1 + a 2 ≤ 1) (Q X : Qubit) (t : ℝ) (ht : 0 ≤ t) :
    (Q * originalTrajectory γ a X t).trace = (Q * X).trace +
      ((1 - Real.exp (-γ * t) : ℝ) : ℂ) * (Q * generator 1 a X).trace := by
  have hk := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht)
  rw [originalTrajectory, krausChannel_affine (Real.exp_pos _).le hk ha hsum,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- A particular allowed triple of distinct nonnegative anisotropic Pauli rates. -/
noncomputable def exampleWeights : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]

/-- The source's canonical observable with all three Pauli coordinates nonzero. -/
def exampleObservable : Qubit := observable 1 (-1) 1 (-1)

/-- The rank-one operator of a two-component vector. -/
def projector (v : Fin 2 → ℂ) : Qubit := Matrix.vecMulVec v (star v)

/-- Two density matrices with different Pauli coordinates and the same one-observable trace
under the source Kraus trajectory. -/
noncomputable def exampleState (b : Bool) : Qubit :=
  (1 / 8 : ℂ) • (projector ![1, if b then 1 else -1] +
    (2 : ℂ) • projector ![1, if b then -Complex.I else Complex.I] +
    (2 : ℂ) • projector ![if b then 1 else 0, if b then 0 else 1])

/-- Both indistinguishable states are positive semidefinite and have trace one. -/
theorem exampleState_density (b : Bool) : (exampleState b).PosSemidef ∧ (exampleState b).trace = 1 := by
  have hP (v : Fin 2 → ℂ) : (projector v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have h2 : (0 : ℂ) ≤ 2 := by exact_mod_cast (by norm_num : 0 ≤ (2 : ℝ))
  have h8 : (0 : ℂ) ≤ 1 / 8 := by
    rw [← show ((1 / 8 : ℝ) : ℂ) = (1 / 8 : ℂ) by norm_num]
    exact_mod_cast (by norm_num : 0 ≤ (1 / 8 : ℝ))
  constructor
  · exact (((hP _).add ((hP _).smul h2)).add ((hP _).smul h2)).smul h8
  · cases b <;> norm_num [exampleState, projector, Matrix.trace_fin_two, Matrix.vecMulVec,
      Matrix.smul_apply, Complex.I_mul_I]

/-- The two states are distinct, as their first populations differ. -/
theorem exampleState_distinct : exampleState true ≠ exampleState false := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [exampleState, projector, Matrix.vecMulVec, Matrix.smul_apply] at h00

private theorem exampleWeights_nonneg (i : Fin 3) : 0 ≤ exampleWeights i := by
  fin_cases i <;> norm_num [exampleWeights]

private theorem exampleWeights_sum : exampleWeights 0 + exampleWeights 1 + exampleWeights 2 ≤ 1 := by
  norm_num [exampleWeights]

private theorem example_reading (X : Qubit) :
    (exampleObservable * X).trace = 2 * (coordinates X 1 + coordinates X 2 + coordinates X 3) := by
  simp [exampleObservable, observable, coordinates, Matrix.trace_fin_two, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two]
  ring

/-- A concrete all-time obstruction to extending the Eq. (26) generator criterion to the
specific Kraus trajectory of Eqs. (10)–(15). -/
theorem example_same_trace (t : ℝ) (ht : 0 ≤ t) :
    (exampleObservable * originalTrajectory 1 exampleWeights (exampleState true) t).trace =
      (exampleObservable * originalTrajectory 1 exampleWeights (exampleState false) t).trace := by
  rw [originalTrajectory_trace _ (by norm_num) _ exampleWeights_nonneg exampleWeights_sum _ _ _ ht,
    originalTrajectory_trace _ (by norm_num) _ exampleWeights_nonneg exampleWeights_sum _ _ _ ht]
  simp only [example_reading, coordinates_generator]
  norm_num [coordinates, observable, rate, exampleWeights, exampleState, projector,
    Matrix.vecMulVec, Matrix.smul_apply, Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]

end QatlibQuantumMeasurement.Papers.PauliEvol16
