module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination

/-! # Coupling-deformed pointer observables

In arXiv:1512.03652v1 the coordinate matrix has the evolved pointer kets as
columns. The matrix entry with bra label `n` and ket label `m` appears at row
`n`, column `m`, and pairs with the system postselection coefficient at
row `m`, column `n` under the trace. -/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.DefPtrQST16

/-- The deformed pointer observable of Eq. (16), in the orthonormal pointer basis. -/
public noncomputable def deformedObservable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Sᴴ)⁻¹ * Q * S⁻¹

/-- Eq. (14): conjugating with the pointer-coordinate columns recovers the target. -/
public theorem deformedObservable_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q : Matrix ι ι ℂ) (hS : IsUnit S.det) :
    Sᴴ * deformedObservable S Q * S = Q := by
  have hSH : IsUnit (Sᴴ).det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hS)
  calc
    _ = (Sᴴ * (Sᴴ)⁻¹) * Q * (S⁻¹ * S) := by
      simp only [deformedObservable, Matrix.mul_assoc]
    _ = Q := by
      rw [Matrix.mul_nonsing_inv _ hSH, Matrix.nonsing_inv_mul _ hS,
        Matrix.one_mul, Matrix.mul_one]

/-- A Hermitian target gives a Hermitian observable in the pointer basis. -/
public theorem deformedObservable_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian) : (deformedObservable S Q).IsHermitian := by
  change (deformedObservable S Q)ᴴ = deformedObservable S Q
  simp only [deformedObservable, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]

/-- The bra is the row index, so the matrix entry at `(n,m)` equals the scalar in Eq. (13). -/
public theorem pointer_gram_entry {ι : Type*} [Fintype ι]
    (S C : Matrix ι ι ℂ) (n m : ι) :
    (Sᴴ * C * S) n m = star (S.col n) ⬝ᵥ (C *ᵥ S.col m) := by
  rw [Matrix.mul_assoc]
  rfl

/-- Eq. (9): combine the eigenvalue-block weights `H` with the coordinates of the
evolved pointer states, then divide by the postselection weight. -/
public noncomputable def conditionedPointer {ι : Type*} [Fintype ι]
    (S H : Matrix ι ι ℂ) (p : ℂ) : Matrix ι ι ℂ :=
  p⁻¹ • (S * H * Sᴴ)

private theorem trace_pointer_gram {ι : Type*} [Fintype ι]
    (S H C : Matrix ι ι ℂ) (p : ℂ) :
    (conditionedPointer S H p * C).trace = (H * (Sᴴ * C * S)).trace / p := by
  rw [conditionedPointer, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  calc
    _ = (S * (H * (Sᴴ * C))).trace := by simp only [Matrix.mul_assoc]
    _ = ((H * (Sᴴ * C)) * S).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The exact postselection pairing in Eqs. (12)–(16). For rank-one
postselection the weights are the state coefficients times the reversed
postselection-projector coefficients, grouped by the measured eigenvalues. -/
public theorem deformedObservable_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H Q : Matrix ι ι ℂ) (hS : IsUnit S.det) (p : ℂ) :
    (conditionedPointer S H p * deformedObservable S Q).trace = (H * Q).trace / p := by
  rw [trace_pointer_gram, deformedObservable_gram S Q hS]

/-- Qubit coordinate matrix for a Pauli-`X` pointer initially in `|0⟩`, as in Eq. (17). -/
public noncomputable def qubitCoordinates (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (Real.cos g : ℂ); 0, -Complex.I * (Real.sin g : ℂ)]

/-- The matrix in Eq. (17) is invertible whenever its sine factor is nonzero. -/
public theorem qubitCoordinates_isUnit (g : ℝ) (hs : Real.sin g ≠ 0) :
    IsUnit (qubitCoordinates g).det := by
  have hsC : (Real.sin g : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [qubitCoordinates, Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, isUnit_iff_ne_zero]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsC

/-- The scaled form of the Pauli-`Y` pointer observable in Eqs. (19) and (22). -/
public noncomputable def scaledY (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, -2 * (Real.tan (g / 2) : ℂ)]

/-- The scaled Pauli-`X` pointer observable of Eqs. (20) and (22). -/
public def scaledX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli-`Y` target, with the sine factor for the scaled observable. -/
public noncomputable def scaledTargetY (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(Real.sin g : ℂ)) • (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ)

/-- Pauli-`X` target: the bra row and ket column fix the two imaginary signs. -/
public noncomputable def scaledTargetX (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sin g : ℂ) • (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)

private theorem half_angle (g : ℝ) (hs : Real.sin g ≠ 0) :
    Real.cos g + Real.sin g * Real.tan (g / 2) = 1 := by
  have hsin : Real.sin g = 2 * Real.sin (g / 2) * Real.cos (g / 2) := by
    rw [← Real.sin_two_mul, show 2 * (g / 2) = g by ring]
  have hcos : Real.cos g = 1 - 2 * Real.sin (g / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (g / 2) = g by ring]
  have hc : Real.cos (g / 2) ≠ 0 := by
    intro hz
    exact hs (by rw [hsin, hz, mul_zero])
  rw [hcos, hsin, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- Eq. (19) in scaled form. The diagonal correction uses the half-angle identity. -/
public theorem scaledY_gram (g : ℝ) (hs : Real.sin g ≠ 0) :
    (qubitCoordinates g)ᴴ * scaledY g * qubitCoordinates g = scaledTargetY g := by
  have hhalf : (Real.cos g : ℂ) + (Real.sin g : ℂ) * (Real.tan (g / 2) : ℂ) = 1 := by
    exact_mod_cast half_angle g hs
  rw [div_eq_mul_inv] at hhalf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitCoordinates, scaledY, scaledTargetY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def,
      -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_tan] <;>
    ring_nf <;> simp [Complex.I_sq, -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_tan]
  linear_combination (-2 * (Real.sin g : ℂ)) * hhalf

/-- Eq. (20) in scaled form, with opposite imaginary entries in the target. -/
public theorem scaledX_gram (g : ℝ) :
    (qubitCoordinates g)ᴴ * scaledX * qubitCoordinates g = scaledTargetX g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitCoordinates, scaledX, scaledTargetX, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
    ring

/-- Restore the factor `g / sin g` to the scaled readout observable. -/
public noncomputable def rescaleReadout (g : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((g : ℂ) / (Real.sin g : ℂ)) • C

/-- The two displayed observables of Eqs. (19)–(20) give the targets of
Eq. (18) and its Pauli-`X` counterpart. -/
public theorem qubit_observables_gram (g : ℝ) (hs : Real.sin g ≠ 0) :
    (qubitCoordinates g)ᴴ * rescaleReadout g (scaledY g) * qubitCoordinates g =
      -(g : ℂ) • (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (qubitCoordinates g)ᴴ * rescaleReadout g scaledX * qubitCoordinates g =
      (g : ℂ) • (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsC : (Real.sin g : ℂ) ≠ 0 := by exact_mod_cast hs
  have hX : (g : ℂ) / (Real.sin g : ℂ) * (Real.sin g : ℂ) = (g : ℂ) :=
    div_mul_cancel₀ _ hsC
  have hY : (g : ℂ) / (Real.sin g : ℂ) * -(Real.sin g : ℂ) = -(g : ℂ) := by
    rw [mul_neg, hX]
  constructor
  · rw [rescaleReadout, Matrix.mul_smul, Matrix.smul_mul, scaledY_gram g hs,
      scaledTargetY, smul_smul, hY]
  · rw [rescaleReadout, Matrix.mul_smul, Matrix.smul_mul, scaledX_gram,
      scaledTargetX, smul_smul, hX]

/-- Eq. (21): with the exact postselected pointer, the deformed observables
give the `g`-linear target trace pairings for both Pauli readouts. -/
public theorem qubit_observables_trace (g : ℝ) (hs : Real.sin g ≠ 0)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) :
    let D := conditionedPointer (qubitCoordinates g) H p
    (D * rescaleReadout g (scaledY g)).trace =
      (H * (-(g : ℂ) • (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ))).trace / p ∧
    (D * rescaleReadout g scaledX).trace =
      (H * ((g : ℂ) • (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ))).trace / p := by
  obtain ⟨hy, hx⟩ := qubit_observables_gram g hs
  dsimp only
  rw [trace_pointer_gram, hy, trace_pointer_gram, hx]
  exact ⟨rfl, rfl⟩

/-- The pointer matrix retaining the constant and first-order terms in
Eq. (10), with the same coefficients and postselection weight as Eq. (9). -/
public noncomputable def linearizedPointer (g : ℝ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  p⁻¹ • !![H 0 0 + H 0 1 + H 1 0 + H 1 1, (Complex.I * (g : ℂ)) * (H 0 1 + H 1 1);
    -(Complex.I * (g : ℂ)) * (H 1 0 + H 1 1), 0]

/-- The two exact deformed pointer traces agree with the corresponding
Pauli traces on the first-order pointer matrix, as stated in Eq. (21). -/
public theorem pauli_traces_match_linearized (g : ℝ) (hs : Real.sin g ≠ 0)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) :
    let D := conditionedPointer (qubitCoordinates g) H p
    (D * rescaleReadout g (scaledY g)).trace =
      (linearizedPointer g H p * !![0, -Complex.I; Complex.I, 0]).trace ∧
    (D * rescaleReadout g scaledX).trace = (linearizedPointer g H p * scaledX).trace := by
  obtain ⟨hy, hx⟩ := qubit_observables_trace g hs H p
  constructor
  · rw [hy, linearizedPointer, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    congr 1
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
    ring
  · rw [hx, linearizedPointer, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    congr 1
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, scaledX]
    ring

/-- Eigenvalue of the coordinate projector onto `n` at coordinate `i`. -/
public def projectorSector {ι : Type*} [DecidableEq ι] (n i : ι) : Fin 2 :=
  if i = n then 1 else 0

/-- Group the coefficients of Eq. (9) by the eigenvalues `0,1` of the
projector onto coordinate `n`. The postselection effect is `|c⟩⟨c|`. -/
public def qubitPostselectionCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (c : ι → ℂ) (n : ι) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ∑ m, ∑ l, if projectorSector n m = a ∧ projectorSector n l = b
    then ρ m l * c l * star (c m) else 0

private theorem qubit_postselection_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (c : ι → ℂ) (n : ι) :
    let H := qubitPostselectionCoefficients ρ c n
    H 1 0 + H 1 1 = star (c n) * (ρ *ᵥ c) n := by
  dsimp only [qubitPostselectionCoefficients]
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, if i = n then ∑ j, ρ i j * c j * star (c i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = n
      · simp only [ite_eq_left hi]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = n <;> simp [projectorSector, hi, hj]
      · simp [projectorSector, hi]
    _ = _ := by
      simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
      exact mul_comm _ _

private theorem scaledTarget_combination (g : ℝ) :
    -scaledTargetY g + Complex.I • scaledTargetX g =
      (2 * (Real.sin g : ℂ)) • (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledTargetY, scaledTargetX] <;>
    ring_nf <;> simp [Complex.I_sq]
  ring

private theorem scaledTrace_combination (g : ℝ) (hs : Real.sin g ≠ 0)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) :
    let D := conditionedPointer (qubitCoordinates g) H p;
    -(D * scaledY g).trace + Complex.I * (D * scaledX).trace =
      2 * (Real.sin g : ℂ) * (H 1 0 + H 1 1) / p := by
  dsimp only
  rw [trace_pointer_gram, scaledY_gram g hs, trace_pointer_gram, scaledX_gram]
  calc
    _ = (-(H * scaledTargetY g).trace + Complex.I * (H * scaledTargetX g).trace) / p := by
      ring
    _ = (H * (-scaledTargetY g + Complex.I • scaledTargetX g)).trace / p := by
      rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_neg,
        Matrix.trace_smul, smul_eq_mul]
    _ = _ := by
      rw [scaledTarget_combination, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- The scaled Pauli readouts in Eq. (22) recover the rank-one postselected
matrix element. The grouping realizes the measured projector's two eigenvalues. -/
public theorem qubit_readout (g : ℝ) (hs : Real.sin g ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (c : ι → ℂ) (n : ι) (p : ℂ) :
    let D := conditionedPointer (qubitCoordinates g) (qubitPostselectionCoefficients ρ c n) p;
    -(D * scaledY g).trace + Complex.I * (D * scaledX).trace =
      2 * (Real.sin g : ℂ) * (star (c n) * (ρ *ᵥ c) n) / p := by
  dsimp only
  rw [scaledTrace_combination g hs, qubit_postselection_row]

/-- Eq. (22) reconstructs an entry of the system density matrix from the
exact postselected qubit pointer measurements. The columns of `B` are the
postselection basis, and `p` contains the nonzero postselection weights. -/
public theorem qubit_reconstruct_entry (g : ℝ) (hs : Real.sin g ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ B : Matrix ι ι ℂ) (hB : Bᴴ * B = 1)
    (n m : ι) (hβ : ∀ j, B n j ≠ 0) (p : ι → ℂ) (hp : ∀ j, p j ≠ 0) :
    let D j := conditionedPointer (qubitCoordinates g)
      (qubitPostselectionCoefficients ρ (B.col j) n) (p j)
    ρ n m = (∑ j, p j * (star (B m j) / star (B n j)) *
      (-(D j * scaledY g).trace + Complex.I * (D j * scaledX).trace)) /
        (2 * (Real.sin g : ℂ)) := by
  have hsC : (Real.sin g : ℂ) ≠ 0 := by exact_mod_cast hs
  have hden : (2 : ℂ) * (Real.sin g : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hsC
  have hunit : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
  dsimp only
  calc
    _ = (ρ * B * Bᴴ) n m := by rw [Matrix.mul_assoc, hunit, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [qubit_readout g hs]
      have hβj : star (B n j) ≠ 0 := star_ne_zero.mpr (hβ j)
      change (ρ *ᵥ B.col j) n * star (B m j) = _
      field_simp [hp j, hβj, hden]
      rfl

end QatlibQuantumMeasurement.Papers.DefPtrQST16
