module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.Yamagata11.QubitEfficiency

open QatlibQuantumMeasurement.Papers.Yamagata11
open QatlibQuantumMeasurement.Papers.Sugiyama13 (QubitBloch)
open scoped Matrix ComplexOrder

/-- SLD formula (Lemma 4) & quantum Fisher information matrix (Lemma 5) on an interior qubit Bloch state. -/
example (x : QubitBloch) (hx : blochNormSq x < 1) :
    (tauState x).PosDef ∧
    (sldFisher x).PosDef ∧
    (sldFisher x)⁻¹ = sldFisherInv x :=
  ⟨(sld_formula_lemma4 x hx).2.2.2.1, (sld_fisher_matrix_lemma5 x hx).2.1,
    (sld_fisher_matrix_lemma5 x hx).2.2.2.2⟩

/-- Pauli tomography POVM Fisher matrix Eq. (16) and Gill–Massar saturation `Tr(J⁻¹ I) = 1`. -/
example (x : QubitBloch) (hx : blochNormSq x < 1) :
    classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM = pauliFisher x ∧
    ((sldFisher x)⁻¹ * classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM).trace = 1 :=
  ⟨(pauliTomography_fisher_eq16 x hx).1, (pauliTomography_fisher_eq16 x hx).2.2.2⟩

/-- Theorem 3: exact characterization of positive weights for which Pauli tomography is locally optimal. -/
example (x : QubitBloch) (hx : blochNormSq x < 1)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : H.PosDef) :
    (∀ (s : ℕ) (M : Fin s → Matrix (Fin 2) (Fin 2) ℂ),
        IsValidPOVM (tauState x) M →
        (classicalFisherFromSLD (tauState x) (sldOp x) M).PosDef →
        (H * (classicalFisherFromSLD (tauState x) (sldOp x) pauliTomographyPOVM)⁻¹).trace ≤
          (H * (classicalFisherFromSLD (tauState x) (sldOp x) M)⁻¹).trace) ↔
      ∃ c : ℝ, 0 < c ∧ H = c • tomographyOptimalWeight x :=
  tomography_optimal_weight_theorem3 x hx H hH

/-- Confirmed erratum `e001` (p. 6): `k • I J⁻¹ I = (k/9) • H_tom`, not `(9k) • H_tom`. -/
example (x : QubitBloch) (hx : blochNormSq x < 1) :
    (1 : ℝ) • (pauliFisher x * (sldFisher x)⁻¹ * pauliFisher x) =
      (1 / 9 : ℝ) • tomographyOptimalWeight x ∧
    (1 : ℝ) • (pauliFisher x * (sldFisher x)⁻¹ * pauliFisher x) ≠
      (9 * 1 : ℝ) • tomographyOptimalWeight x :=
  ⟨(pauliTomography_weight_factor_erratum x hx 1).1,
    (pauliTomography_weight_factor_erratum x hx 1).2 (by norm_num)⟩

/-- Rotational non-invariance of `tomographyOptimalWeight` and anisotropy range `[0, 2/3]`. -/
example :
    ∃ (x : QubitBloch) (U : Matrix (Fin 3) (Fin 3) ℝ),
      blochNormSq x < 1 ∧
      Uᵀ * U = 1 ∧ U.det = 1 ∧
      Uᵀ * tomographyOptimalWeight (WithLp.toLp 2 (U *ᵥ x.ofLp)) * U ≠
        tomographyOptimalWeight x :=
  tomographyOptimalWeight_not_rot_invariant

example (x : QubitBloch) (hx0 : 0 < blochNormSq x) :
    0 ≤ rotSymAnisotropy x ∧ rotSymAnisotropy x ≤ 2 / 3 :=
  ⟨(rotSymAnisotropy_bounds x hx0).1, (rotSymAnisotropy_bounds x hx0).2.1⟩
