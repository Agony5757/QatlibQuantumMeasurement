module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Concepts.DualFrameTomography
import QatlibQuantumMeasurement.Papers.EquidistQST09.FourierBlock
import QatlibQuantumMeasurement.Papers.GillMassar00.InfoTraceBound
import QatlibQuantumMeasurement.Papers.LowRankAlg26.LocalSubspace
import QatlibQuantumMeasurement.Papers.PainiGrp00.GroupFrame
import QatlibQuantumMeasurement.Papers.PureMinPOVM25.VitalBound
import QatlibQuantumMeasurement.Papers.RandUnitary09.UnitaryOrbit
import QatlibQuantumMeasurement.Papers.SchattenConv07.SchattenRates
import QatlibQuantumMeasurement.Papers.SymmProj03.WeylProjectors

/-!
Ordinary downstream consumer exercising the shared `Concepts.DualFrameTomography` unit
and all eight Wave 2 C01 paper modules on concrete finite instances.
-/

open Matrix

-- 1. Concepts.DualFrameTomography + PainiGrp00 on Pauli-4 qubit unitary group (d = 2, |G| = 4, κ = 2)
private def pauliGroup : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

private lemma pauliGroup_schur :
    QatlibQuantumMeasurement.Papers.PainiGrp00.SatisfiesSchurOrthogonality pauliGroup 2 := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauliGroup, Fin.sum_univ_four] <;> ring

private example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (∑ g : Fin 4, ((pauliGroup g)ᴴ * A).trace • pauliGroup g) = A :=
  QatlibQuantumMeasurement.Papers.PainiGrp00.assertion2_eq9 pauliGroup 2 (by norm_num)
    pauliGroup_schur A

private example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • QatlibQuantumMeasurement.Papers.PainiGrp00.twirl pauliGroup A =
      A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  QatlibQuantumMeasurement.Papers.PainiGrp00.assertion1_eq6 pauliGroup 2 (by norm_num)
    pauliGroup_schur A

private example :
    QatlibQuantumMeasurement.Concepts.DualFrameTomography.kron
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  QatlibQuantumMeasurement.Concepts.DualFrameTomography.kron_one_one

-- 2. SymmProj03: d = 3 Weyl commutation and unitarity
private example :
    QatlibQuantumMeasurement.Papers.SymmProj03.shift 3 *
        QatlibQuantumMeasurement.Papers.SymmProj03.clock 3
          (QatlibQuantumMeasurement.Papers.SymmProj03.zeta 3) =
      QatlibQuantumMeasurement.Papers.SymmProj03.zeta 3 •
        (QatlibQuantumMeasurement.Papers.SymmProj03.clock 3
          (QatlibQuantumMeasurement.Papers.SymmProj03.zeta 3) *
          QatlibQuantumMeasurement.Papers.SymmProj03.shift 3) :=
  QatlibQuantumMeasurement.Papers.SymmProj03.weyl_commutation_zeta (n := 3) (by decide)

private example :
    (QatlibQuantumMeasurement.Papers.SymmProj03.clock 3
      (QatlibQuantumMeasurement.Papers.SymmProj03.zeta 3))ᴴ *
      QatlibQuantumMeasurement.Papers.SymmProj03.clock 3
        (QatlibQuantumMeasurement.Papers.SymmProj03.zeta 3) = 1 :=
  QatlibQuantumMeasurement.Papers.SymmProj03.clock_zeta_conjTranspose_mul_self

-- 3. EquidistQST09: N = 2 even-dimensional unobservability obstruction
private example (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ρ + QatlibQuantumMeasurement.Papers.EquidistQST09.halfPeriodPerturb 1 (1 : ℝ) ≠ ρ ∧
      ∀ s j : ZMod 2,
        QatlibQuantumMeasurement.Papers.EquidistQST09.equidistProb (fun _ => (1 : ℝ))
          (ρ + QatlibQuantumMeasurement.Papers.EquidistQST09.halfPeriodPerturb 1 1) s j =
        QatlibQuantumMeasurement.Papers.EquidistQST09.equidistProb (fun _ => (1 : ℝ)) ρ s j :=
  QatlibQuantumMeasurement.Papers.EquidistQST09.even_not_informationally_complete (m := 1)
    (by decide) (fun _ => (1 : ℝ)) ρ 1 (by norm_num)

-- 4. RandUnitary09: orbit orthogonality and nonvanishing 2x2 Vandermonde determinant
private example :
    (Matrix.vandermonde (![(1 : ℂ), -1])).det ≠ 0 :=
  QatlibQuantumMeasurement.Papers.RandUnitary09.det_vandermonde_ne_zero ![(1 : ℂ), -1] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num at hij)

-- 5. LowRankAlg26: exact global column-space recovery on ℂ²
private example :
    LinearMap.range (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      ⨅ (_ : Unit), QatlibQuantumMeasurement.Papers.LowRankAlg26.liftedConstraint
        (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
        (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
  QatlibQuantumMeasurement.Papers.LowRankAlg26.range_eq_iInf_of_finrank_le
    (fun _ : Unit => (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))
    (fun _ : Unit => (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))
    LinearMap.id
    (fun _ => le_rfl)
    (by
      have h : (⨅ (_ : Unit), QatlibQuantumMeasurement.Papers.LowRankAlg26.liftedConstraint
          (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
          (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))) =
          LinearMap.range (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := by
        simp [QatlibQuantumMeasurement.Papers.LowRankAlg26.liftedConstraint]
      rw [h])

-- 6. PureMinPOVM25: vital cardinality bound on ℝ²
private example {m : ℕ} (φ : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (S : Set (Fin 2 → ℝ))
    (h : QatlibQuantumMeasurement.Papers.PureMinPOVM25.Vital φ S) :
    m ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
  QatlibQuantumMeasurement.Papers.PureMinPOVM25.vital_fin_card_le_finrank φ S h

-- 7. GillMassar00: qubit rank-one POVM saturates tr F⁻¹ I = 1 (Hadamard basis on d = 2)
private noncomputable def qubitHadamard :
    QatlibQuantumMeasurement.Papers.GillMassar00.AmplitudeData 1 2 where
  amp
    | 0, 0 => ((Real.sqrt 2)⁻¹ : ℝ)
    | 0, 1 => ((Real.sqrt 2)⁻¹ : ℝ)
    | 1, 0 => ((Real.sqrt 2)⁻¹ : ℝ)
    | 1, 1 => -((Real.sqrt 2)⁻¹ : ℝ)

private example :
    QatlibQuantumMeasurement.Papers.GillMassar00.fisherTrace qubitHadamard = 1 := by
  refine QatlibQuantumMeasurement.Papers.GillMassar00.qubit_eq26 qubitHadamard ?_ ?_
  · intro k
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases k <;>
      simp [QatlibQuantumMeasurement.Papers.GillMassar00.absSq, qubitHadamard, Fin.sum_univ_two] <;>
      nlinarith [hsq]
  · intro ξ
    fin_cases ξ <;>
      simp [QatlibQuantumMeasurement.Papers.GillMassar00.outcomeProbability,
        QatlibQuantumMeasurement.Papers.GillMassar00.absSq, qubitHadamard]

-- 8. SchattenConv07: Theorem 1 Eq. (1) on d = 2 with p = 2
private example (a₀ a : Fin 2 → ℂ)
    (h₀ : QatlibQuantumMeasurement.Papers.SchattenConv07.l1Norm a₀ = 1)
    (ha : QatlibQuantumMeasurement.Papers.SchattenConv07.l1Norm a = 1) :
    QatlibQuantumMeasurement.Papers.SchattenConv07.l1Norm (fun i => a₀ i - a i) ≤
      3 * ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ (((2 : ℝ) - 1) / 2) *
        QatlibQuantumMeasurement.Papers.SchattenConv07.lpNorm 2 (fun i => a₀ i - a i) +
      2 * ∑ i ∈ (Finset.univ : Finset (Fin 2))ᶜ, ‖a₀ i‖ :=
  QatlibQuantumMeasurement.Papers.SchattenConv07.l1Norm_sub_le_three_mul (p := 2) (by norm_num)
    a₀ a Finset.univ h₀ ha
