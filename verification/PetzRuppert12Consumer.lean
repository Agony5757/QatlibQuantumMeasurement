module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.PetzRuppert12.ComplementarySICOptimality

open QatlibQuantumMeasurement.Papers.PetzRuppert12
open scoped ComplexOrder

/-- Hadamard determinant inequality (basis of Theorem 1) and two-qubit 9-Pauli orthogonality (Example 1). -/
example (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det ^ 2 ≤ ∏ i : Fin 3, (∑ j : Fin 3, T i j ^ 2) :=
  (hadamard_det_sq_le_prod_row_norm_sq T).1

example :
    (∀ i j : Fin 4, (twoQubitPauli i j).IsHermitian) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → (twoQubitPauli i j).trace = 0) :=
  ⟨two_qubit_nine_pauli_example1.1, two_qubit_nine_pauli_example1.2.1⟩

/-- Lemma 1 (Bloch norm squared bound `Tr(A²) ≤ n² - n`) and equicorrelated matrix determinant. -/
example {A : Matrix (Fin 3) (Fin 3) ℂ} (hA_herm : A.IsHermitian)
    (hA_tr : A.trace = 0) (hpos : (1 + A).PosSemidef) :
    (A * A).trace.re ≤ (3 : ℝ) ^ 2 - (3 : ℝ) :=
  (bloch_norm_sq_bound_lemma1 (by norm_num) hA_herm hA_tr hpos).1

example (a b : ℝ) :
    (Matrix.of (fun i j : Fin 4 => if i = j then a + b else b)).det =
      a ^ (4 - 1) * (a + (4 : ℝ) * b) :=
  det_equicorrelated (by norm_num) a b

/-- Theorem 3 (conditional SIC optimality), confirmed erratum `e001`, and qutrit 7-effect Example 2. -/
example {θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hθ : θ₃ ^ 2 ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - θ₃ ^ 2)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1)
    (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1)
    (hab : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₃ + b₃) ^ 2 ≤ 1)
    (hB_pos : 0 < condSicDenDet a₁ a₂ b₁ b₂) :
    (2 - c) ^ 2 ≤ condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ / condSicDenDet a₁ a₂ b₁ b₂ :=
  (conditional_sic_optimal_theorem3 hθ hc0 hc1 ha hb hab hB_pos).1

example :
    ∃ (θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ),
      θ₃ ^ 2 ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 - θ₃ ^ 2 ∧
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ 1 ∧ b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ 1 ∧
      (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₃ + b₃) ^ 2 ≤ 1 ∧
      0 < condSicDenDet a₁ a₂ b₁ b₂ ∧
      condSicNumDet θ₃ c a₁ a₂ a₃ b₁ b₂ b₃ <
        condSicNumDet θ₃ c 1 0 0 (-(1 / 2)) (Real.sqrt 3 / 2) 0 :=
  independent_numerator_minimization_erratum.2

example :
    (∑ k : Fin 7, qutritCondSicPOVM k = 1) ∧
    (∀ j k : Fin 7, j ≠ k → (qutritCondSicProj j * qutritCondSicProj k).trace = (2 / 9 : ℂ)) :=
  ⟨qutrit_conditional_sic_example2.2.2.1, qutrit_conditional_sic_example2.2.2.2.2.1⟩
