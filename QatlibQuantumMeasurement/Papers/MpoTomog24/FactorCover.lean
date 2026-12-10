module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.ConstrainedMPO
public import QatlibQuantumMeasurement.Papers.MpoTomog24.VolumeCover
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The left unfoldings in Appendix C and their product covering numbers. -/

public section

set_option autoImplicit false

open scoped NNReal ENNReal
open Metric

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- The left unfolding uses the two physical indices and the left bond
as the row index, and the right bond as the column index. -/
@[expose] def unfoldSite {d l r : ℕ} :
    (Fin d → Fin d → Matrix (Fin l) (Fin r) ℂ) ≃
      Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ where
  toFun T p j := T p.1.1 p.1.2 p.2 j
  invFun A i j u v := A ((i,j),u) v
  left_inv _ := rfl
  right_inv A := by
    ext ⟨⟨_, _⟩, _⟩ _
    rfl

private theorem unfoldSite_sub {d l r : ℕ} (S T : Fin d → Fin d → Matrix (Fin l) (Fin r) ℂ) :
    unfoldSite (S - T) = unfoldSite S - unfoldSite T := rfl

private theorem unfoldSite_smul {d l r : ℕ} (c : ℝ) (T : Fin d → Fin d → Matrix (Fin l) (Fin r) ℂ) :
    unfoldSite (c • T) = c • unfoldSite T := rfl

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm on a site unfolding. -/
@[expose] noncomputable def frobeniusUnfold {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ := ‖A‖

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator norm on a site unfolding. -/
@[expose] noncomputable def spectralUnfold {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ := ‖A‖

/-- The site norm is spectral in the interior and Frobenius at the last site. -/
@[expose] noncomputable def mpoFactorNorm {n d : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n)
    (T : Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) : ℝ :=
  if (i : ℕ) + 1 = n then frobeniusUnfold (unfoldSite T) else spectralUnfold (unfoldSite T)

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_unfold_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℂ) : frobeniusUnfold (c • A) = |c| * frobeniusUnfold A := by
  simp [frobeniusUnfold, norm_smul, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
private theorem spectral_unfold_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℂ) : spectralUnfold (c • A) = |c| * spectralUnfold A := by
  let : NormedSpace ℝ (Matrix m n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix m n ℂ)
  simp [spectralUnfold, norm_smul, Real.norm_eq_abs]

/-- Site norms are homogeneous for the real scaling used in the net reduction. -/
theorem mpoFactorNorm_smul {n d : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin n) (c : ℝ)
    (T : Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) :
    mpoFactorNorm i (c • T) = |c| * mpoFactorNorm i T := by
  by_cases hi : (i : ℕ) + 1 = n <;>
    simp [mpoFactorNorm, hi, unfoldSite_smul, frobenius_unfold_smul, spectral_unfold_smul]

private theorem unfolding_finrank (d l r : ℕ) :
    Module.finrank ℝ (Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ) = 2 * d^2 * l * r := by
  simp only [Module.finrank_matrix, Fintype.card_prod, Fintype.card_fin, Complex.finrank_real_complex]
  ring

open scoped Matrix.Norms.Frobenius in
private theorem exists_frobenius_cover (d l r : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : Finset (Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ),
      (∀ A ∈ C, frobeniusUnfold A ≤ 1) ∧
      (∀ A, frobeniusUnfold A ≤ 1 → ∃ B ∈ C, frobeniusUnfold (A-B) ≤ (ε : ℝ)) ∧
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * d^2 * l * r) := by
  obtain ⟨C, hC, hcover, hsize⟩ :=
    exists_norm_ball_cover (E := Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ) ε hε
  refine ⟨C, fun A hA => ?_, fun A hA => ?_, ?_⟩
  · simpa only [mem_closedBall, dist_zero_right, frobeniusUnfold] using hC hA
  · have hh : A ∈ closedBall 0 1 := by simpa [frobeniusUnfold] using hA
    obtain ⟨B, hB, hdist⟩ := hcover hh
    have hd : edist A B ≤ (ε : ℝ≥0∞) := hdist
    have hdistReal : dist A B ≤ (ε : ℝ) := by exact_mod_cast (edist_le_coe.mp hd)
    exact ⟨B, hB, by simpa only [frobeniusUnfold, dist_eq_norm] using hdistReal⟩
  · simpa only [unfolding_finrank] using hsize

open scoped Matrix.Norms.L2Operator in
private theorem exists_spectral_cover (d l r : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : Finset (Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ),
      (∀ A ∈ C, spectralUnfold A ≤ 1) ∧
      (∀ A, spectralUnfold A ≤ 1 → ∃ B ∈ C, spectralUnfold (A-B) ≤ (ε : ℝ)) ∧
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * d^2 * l * r) := by
  let : NormedSpace ℝ (Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ) :=
    NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨C, hC, hcover, hsize⟩ :=
    exists_norm_ball_cover (E := Matrix ((Fin d × Fin d) × Fin l) (Fin r) ℂ) ε hε
  refine ⟨C, fun A hA => ?_, fun A hA => ?_, ?_⟩
  · simpa only [mem_closedBall, dist_zero_right, spectralUnfold] using hC hA
  · have hh : A ∈ closedBall 0 1 := by simpa [spectralUnfold] using hA
    obtain ⟨B, hB, hdist⟩ := hcover hh
    have hd : edist A B ≤ (ε : ℝ≥0∞) := hdist
    have hdistReal : dist A B ≤ (ε : ℝ) := by exact_mod_cast (edist_le_coe.mp hd)
    exact ⟨B, hB, by simpa only [spectralUnfold, dist_eq_norm] using hdistReal⟩
  · simpa only [unfolding_finrank] using hsize

/-- Each true site unit ball has an internal covering set with the complex
factor's real dimension as the exponent. -/
theorem exists_mpo_site_cover {n d : ℕ} (r : Fin (n + 1) → ℕ) (i : Fin n) (ε : ℝ≥0)
    (hε : 0 < ε) :
    ∃ C : Finset (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ),
      (∀ T ∈ C, mpoFactorNorm i T ≤ 1) ∧
      (∀ T, mpoFactorNorm i T ≤ 1 → ∃ Y ∈ C, mpoFactorNorm i (T-Y) ≤ (ε : ℝ)) ∧
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * d^2 * r i.castSucc * r i.succ) := by
  let test (A : Matrix ((Fin d × Fin d) × Fin (r i.castSucc)) (Fin (r i.succ)) ℂ) :=
    if (i : ℕ) + 1 = n then frobeniusUnfold A else spectralUnfold A
  have hS :
      ∃ S : Finset (Matrix ((Fin d × Fin d) × Fin (r i.castSucc)) (Fin (r i.succ)) ℂ),
        (∀ A ∈ S, test A ≤ 1) ∧
        (∀ A, test A ≤ 1 → ∃ B ∈ S, test (A-B) ≤ (ε : ℝ)) ∧
        (S.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * d^2 * r i.castSucc * r i.succ) := by
    by_cases hi : (i : ℕ) + 1 = n
    · simpa only [test, hi, ite_true] using exists_frobenius_cover d (r i.castSucc) (r i.succ) ε hε
    · simpa only [test, hi, ite_false] using exists_spectral_cover d (r i.castSucc) (r i.succ) ε hε
  obtain ⟨S, hIns, hCov, hSize⟩ := hS
  let C := S.map (unfoldSite (d := d) (l := r i.castSucc) (r := r i.succ)).symm.toEmbedding
  refine ⟨C, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hT
    simpa only [mpoFactorNorm, Equiv.coe_toEmbedding, Equiv.apply_symm_apply, test] using hIns A hA
  · intro T hT
    obtain ⟨B, hB, hdist⟩ := hCov (unfoldSite T) hT
    refine ⟨unfoldSite.symm B, Finset.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
    simpa only [mpoFactorNorm, unfoldSite_sub, Equiv.apply_symm_apply, test] using hdist
  · simpa only [C, Finset.card_map] using hSize

/-- Assemble the site nets into a single product cover at the dimension
exponent in Appendix C, Eq. (44). -/
theorem exists_mpo_factor_cover {n d : ℕ} (r : Fin (n + 1) → ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : (i : Fin n) → Finset (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ),
      (∀ i T, T ∈ C i → mpoFactorNorm i T ≤ 1) ∧
      (∀ T : MpoFactors n d r, (∀ i, mpoFactorNorm i (T i) ≤ 1) →
        ∃ w : ∀ i, ↥(C i), ∀ i, mpoFactorNorm i ((ε : ℝ)⁻¹ • (T i - (w i).1)) ≤ 1) ∧
      (∏ i, ((C i).card : ℝ)) ≤
        (1 + 2 / (ε : ℝ)) ^ (∑ i : Fin n, 2 * d^2 * r i.castSucc * r i.succ) := by
  classical
  choose C hunit hcov hsize using fun i : Fin n => exists_mpo_site_cover (d := d) r i ε hε
  refine ⟨C, hunit, ?_, ?_⟩
  · intro T hT
    choose Y hy hyDist using fun i => hcov i (T i) (hT i)
    refine ⟨fun i => ⟨Y i, hy i⟩, fun i => ?_⟩
    have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
    rw [mpoFactorNorm_smul, abs_of_nonneg (inv_nonneg.mpr hε₀.le)]
    calc
      _ ≤ (ε : ℝ)⁻¹ * ε := mul_le_mul_of_nonneg_left (hyDist i) (inv_nonneg.mpr hε₀.le)
      _ = 1 := inv_mul_cancel₀ hε₀.ne'
  · calc
      _ ≤ ∏ i : Fin n, (1 + 2 / (ε : ℝ)) ^ (2 * d^2 * r i.castSucc * r i.succ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hsize i)
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- At the source's radius 1/(2n), a bond cap R gives at most
(1+4n)^(2nd²R²) product-net points. -/
theorem exists_mpo_half_cover {n d R : ℕ} (hn : 0 < n) (r : Fin (n + 1) → ℕ)
    (hR : ∀ j, r j ≤ R) :
    ∃ (ε : ℝ≥0)
      (C : (i : Fin n) → Finset (Fin d → Fin d → Matrix (Fin (r i.castSucc)) (Fin (r i.succ)) ℂ)),
      0 < ε ∧ (n : ℝ) * (ε : ℝ) = 1/2 ∧
      (∀ i T, T ∈ C i → mpoFactorNorm i T ≤ 1) ∧
      (∀ T : MpoFactors n d r, (∀ i, mpoFactorNorm i (T i) ≤ 1) →
        ∃ w : ∀ i, ↥(C i), ∀ i, mpoFactorNorm i ((ε : ℝ)⁻¹ • (T i - (w i).1)) ≤ 1) ∧
      (∏ i, ((C i).card : ℝ)) ≤ (1 + 4 * (n : ℝ)) ^ (2 * n * d^2 * R^2) := by
  let ε : ℝ≥0 := 1 / (2 * (n : ℝ≥0))
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcoe : (ε : ℝ) = 1 / (2 * (n : ℝ)) := by simp [ε]
  have hhalf : (n : ℝ) * (ε : ℝ) = 1/2 := by
    rw [hcoe]
    field_simp [hn₀.ne']
  obtain ⟨C, hunit, hcov, hcard⟩ := exists_mpo_factor_cover (d := d) r ε hε
  refine ⟨ε, C, hε, hhalf, hunit, hcov, hcard.trans ?_⟩
  have hsum : (∑ i : Fin n, 2 * d^2 * r i.castSucc * r i.succ) ≤ 2 * n * d^2 * R^2 := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * d^2 * R * R := Finset.sum_le_sum fun i _ => by
        gcongr
        · exact hR i.castSucc
        · exact hR i.succ
      _ = _ := by simp; ring
  have hbase : 1 + 2 / (ε : ℝ) = 1 + 4 * (n : ℝ) := by
    rw [hcoe]
    field_simp [hn₀.ne']
    ring
  rw [hbase]
  exact pow_le_pow_right₀ (by linarith) hsum

end QatlibQuantumMeasurement.Papers.MpoTomog24
