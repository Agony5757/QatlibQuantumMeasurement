module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.StochMLE22

open Matrix Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- A feasible scalar offset for the logarithmic barrier in Algorithm 2. -/
def Admissible (lam : ι → ℝ) (θ : ℝ) : Prop := ∀ i, 0 < θ + lam i

/-- The new eigenvalues in Algorithm 2, line 9. -/
noncomputable def weights (lam : ι → ℝ) (θ : ℝ) (i : ι) : ℝ := (θ + lam i)⁻¹

/-- The left-hand side of the trace-one equation. -/
noncomputable def weightSum (lam : ι → ℝ) (θ : ℝ) : ℝ := ∑ i, weights lam θ i

/-- The scalar logarithmic barrier function in Algorithm 2, line 3. -/
noncomputable def dualBarrier (lam : ι → ℝ) (θ : ℝ) : ℝ := θ - ∑ i, Real.log (θ + lam i)

/-- On the positive-denominator domain, stationarity of the dual barrier
is precisely the trace-one equation. -/
theorem dualBarrier_derivative (lam : ι → ℝ) (θ : ℝ) (hθ : Admissible lam θ) :
    HasDerivAt (dualBarrier lam) (1 - weightSum lam θ) θ := by
  have hterm (i : ι) : HasDerivAt (fun t : ℝ => Real.log (t + lam i)) (weights lam θ i) θ := by
    simpa [weights, Function.comp_def] using
      (Real.hasDerivAt_log (hθ i).ne').comp θ ((hasDerivAt_id θ).add_const (lam i))
  exact (hasDerivAt_id θ).sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i)

/-- The sum of reciprocals strictly decreases over the admissible domain. -/
theorem weightSum_strictAnti [Nonempty ι] (lam : ι → ℝ) :
    StrictAntiOn (weightSum lam) {θ | Admissible lam θ} := by
  intro a ha b hb hab
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  exact inv_strictAntiOn (ha i) (hb i) (add_lt_add_left hab _)

/-- Any attained minimum eigenvalue gives a finite bracket for the root.
The left endpoint is the initialization in Algorithm 2, line 4. -/
theorem root_bracket [Nonempty ι] (lam : ι → ℝ) (j : ι) (hj : ∀ i, lam j ≤ lam i) :
    ∃ θ ∈ Icc (1 - lam j) ((Fintype.card ι : ℝ) - lam j), Admissible lam θ ∧ weightSum lam θ = 1 := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos (α := ι)
  have hdim : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  let a := 1 - lam j
  let b := d - lam j
  have hab : a ≤ b := sub_le_sub_right hdim _
  have hdom (t : ℝ) (ht : a ≤ t) : Admissible lam t := by
    intro i
    have := hj i
    dsimp [a] at ht
    linarith
  have hcontinuous : ContinuousOn (weightSum lam) (Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht => (hdom t ht.1 i).ne'
  have ha : 1 ≤ weightSum lam a := by
    have hsingle : weights lam a j ≤ weightSum lam a :=
      Finset.single_le_sum (f := fun i => weights lam a i)
        (fun i _ => (inv_pos.mpr (hdom a le_rfl i)).le) (Finset.mem_univ j)
    have hw : weights lam a j = 1 := by simp [weights, a]
    exact hw ▸ hsingle
  have hb : weightSum lam b ≤ 1 := by
    calc
      weightSum lam b ≤ ∑ _ : ι, d⁻¹ := Finset.sum_le_sum fun i _ =>
        (inv_le_inv₀ (hdom b hab i) hd).2 (by dsimp [b]; linarith [hj i])
      _ = 1 := by simp [d, ne_of_gt (Fintype.card_pos (α := ι))]
  obtain ⟨θ, hθ, hroot⟩ := intermediate_value_Icc' hab hcontinuous ⟨hb, ha⟩
  exact ⟨θ, hθ, hdom θ hθ.1, hroot⟩

/-- The admissible trace-one equation has exactly one root for every
nonempty finite real spectrum. -/
theorem existsUnique_root [Nonempty ι] (lam : ι → ℝ) :
    ∃! θ, Admissible lam θ ∧ weightSum lam θ = 1 := by
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  obtain ⟨θ, _, hθ, hroot⟩ := root_bracket lam j fun i => hmin i (Finset.mem_univ i)
  exact ⟨θ, ⟨hθ, hroot⟩, fun t ht => (weightSum_strictAnti lam).injOn ht.1 hθ (ht.2.trans hroot.symm)⟩

/-- The Burg minimization objective for trace-one spectra in the supplied
eigenbasis of the coefficient matrix of the mirror step. -/
noncomputable def burgCost (lam x : ι → ℝ) : ℝ := ∑ i, (lam i * x i - Real.log (x i))

private theorem burg_gap (lam y : ι → ℝ) (θ : ℝ) (hθ : Admissible lam θ)
    (hroot : weightSum lam θ = 1) (hy : ∀ i, 0 < y i) (hysum : ∑ i, y i = 1) :
    burgCost lam y - burgCost lam (weights lam θ) =
      ∑ i, (y i / weights lam θ i - 1 - Real.log (y i / weights lam θ i)) := by
  calc
    _ = ∑ i, ((lam i * y i - Real.log (y i) + θ * y i) -
        (lam i * weights lam θ i - Real.log (weights lam θ i) + θ * weights lam θ i)) := by
      have hsum : ∑ i, weights lam θ i = 1 := hroot
      unfold burgCost
      conv_rhs =>
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hysum, hsum]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw : 0 < weights lam θ i := inv_pos.mpr (hθ i)
      have hd : (θ + lam i) * weights lam θ i = 1 := mul_inv_cancel₀ (hθ i).ne'
      rw [Real.log_div (hy i).ne' hw.ne', div_eq_mul_inv, show (weights lam θ i)⁻¹ = θ + lam i from inv_inv _]
      linear_combination -hd

/-- The reciprocal weights uniquely minimize the Burg objective over
positive vectors of unit sum. -/
theorem burg_strict_minimum (lam y : ι → ℝ) (θ : ℝ) (hθ : Admissible lam θ)
    (hroot : weightSum lam θ = 1) (hy : ∀ i, 0 < y i) (hysum : ∑ i, y i = 1)
    (hne : y ≠ weights lam θ) : burgCost lam (weights lam θ) < burgCost lam y := by
  obtain ⟨j, hj⟩ := not_forall.mp fun heq => hne (funext heq)
  have hratio (i : ι) : 0 < y i / weights lam θ i := div_pos (hy i) (inv_pos.mpr (hθ i))
  have hneq : y j / weights lam θ j ≠ 1 := by
    intro heq
    have hw : 0 < weights lam θ j := inv_pos.mpr (hθ j)
    have hh := (div_eq_iff hw.ne').mp heq
    exact hj (by simpa using hh)
  have hpos : ∑ i, (y i / weights lam θ i - 1 - Real.log (y i / weights lam θ i)) > 0 := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
    exact Finset.sum_lt_sum
      (fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hratio i)))
      ⟨j, Finset.mem_univ _, sub_pos.mpr (Real.log_lt_sub_one_of_pos (hratio j) hneq)⟩
  rw [← burg_gap lam y θ hθ hroot hy hysum] at hpos
  exact sub_pos.mp hpos

variable [DecidableEq ι]

/-- Conjugating a real diagonal by its supplied unitary eigenbasis. -/
noncomputable def spectralMatrix (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℝ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal fun i => (x i : ℂ))

private theorem spectral_mul (U : Matrix.unitaryGroup ι ℂ) (x y : ι → ℝ) :
    spectralMatrix U x * spectralMatrix U y = spectralMatrix U (fun i => x i * y i) := by
  simp only [spectralMatrix, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

private theorem spectral_one (U : Matrix.unitaryGroup ι ℂ) : spectralMatrix U (fun _ => 1) = 1 := by
  simp [spectralMatrix]

/-- Unitary reconstruction preserves the trace of the supplied spectrum. -/
theorem spectral_trace (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℝ) :
    (spectralMatrix U x).trace = ((∑ i, x i : ℝ) : ℂ) := by
  rw [spectralMatrix, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]

private theorem spectral_det (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℝ) :
    (spectralMatrix U x).det = ((∏ i, x i : ℝ) : ℂ) := by
  rw [spectralMatrix, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    mul_comm (Matrix.det (U : Matrix ι ι ℂ)), ← Matrix.det_mul, Unitary.coe_star_mul_self,
    Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]

/-- Algorithm 2 returns a strictly positive trace-one operator and the
inverse assembled from the reciprocal of its new spectrum. -/
theorem spectral_update (U : Matrix.unitaryGroup ι ℂ) (lam : ι → ℝ) (θ : ℝ) (hθ : Admissible lam θ)
    (hroot : weightSum lam θ = 1) :
    let X := spectralMatrix U (weights lam θ)
    let Y := spectralMatrix U (fun i => θ + lam i)
    X.PosDef ∧ X.trace = 1 ∧ X * Y = 1 ∧ Y * X = 1 := by
  have hu : IsUnit (U : Matrix ι ι ℂ) := (Unitary.toUnits U).isUnit
  have hpos : (spectralMatrix U (weights lam θ)).PosDef := by
    rw [spectralMatrix, Unitary.conjStarAlgAut_apply, hu.posDef_star_right_conjugate_iff,
      Matrix.posDef_diagonal_iff]
    exact fun i => Complex.zero_lt_real.mpr (inv_pos.mpr (hθ i))
  have hprod : (fun i => weights lam θ i * (θ + lam i)) = (fun _ => 1) :=
    funext fun i => inv_mul_cancel₀ (hθ i).ne'
  have hprod' : (fun i => (θ + lam i) * weights lam θ i) = (fun _ => 1) :=
    funext fun i => mul_inv_cancel₀ (hθ i).ne'
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [spectral_trace, ← weightSum, hroot, Complex.ofReal_one]
  · rw [spectral_mul, hprod, spectral_one]
  · rw [spectral_mul, hprod', spectral_one]

/-- The negative-logarithm likelihood gradient used in Algorithm 2. -/
noncomputable def likelihoodGradient (A ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-((A * ρ).trace)⁻¹) • A

/-- The Hermitian coefficient matrix to be diagonalized at line 2. -/
noncomputable def mirrorMatrix (η : ℝ) (A ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (η : ℂ) • likelihoodGradient A ρ + ρ⁻¹

/-- The linear term and Burg Bregman divergence in Algorithm 1, line 7. -/
noncomputable def mirrorObjective (η : ℝ) (A ρ X : Matrix ι ι ℂ) : ℝ :=
  η * ((likelihoodGradient A ρ * (X - ρ)).trace).re - Real.log X.det.re + Real.log ρ.det.re +
    ((ρ⁻¹ * (X - ρ)).trace).re

/-- The variable part of the matrix mirror objective. -/
noncomputable def matrixCost (Q X : Matrix ι ι ℂ) : ℝ := ((Q * X).trace).re - Real.log X.det.re

/-- Expanding the Burg Bregman divergence gives the coefficient matrix
of Algorithm 2 and a constant independent of the new state. -/
theorem mirror_expansion (η : ℝ) (A ρ X : Matrix ι ι ℂ) :
    mirrorObjective η A ρ X = matrixCost (mirrorMatrix η A ρ) X - matrixCost (mirrorMatrix η A ρ) ρ := by
  simp only [mirrorObjective, matrixCost, mirrorMatrix, Matrix.mul_sub, Matrix.add_mul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- In the supplied eigenbasis the actual trace/log-determinant objective
equals the scalar Burg objective on positive spectra. -/
theorem matrixCost_spectral (U : Matrix.unitaryGroup ι ℂ) (lam x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    matrixCost (spectralMatrix U lam) (spectralMatrix U x) = burgCost lam x := by
  rw [matrixCost, spectral_mul, spectral_trace, spectral_det, Complex.ofReal_re, Complex.ofReal_re,
    Real.log_prod (fun i _ => (hx i).ne'), burgCost, Finset.sum_sub_distrib]

/-- The trace-one spectral update strictly minimizes the original Burg
mirror objective among distinct positive trace-one spectra in the supplied eigenbasis. -/
theorem mirror_spectral_minimum (η : ℝ) (A ρ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ)
    (lam y : ι → ℝ) (hdiag : mirrorMatrix η A ρ = spectralMatrix U lam) (θ : ℝ)
    (hθ : Admissible lam θ) (hroot : weightSum lam θ = 1) (hy : ∀ i, 0 < y i)
    (hysum : ∑ i, y i = 1) (hne : y ≠ weights lam θ) :
    mirrorObjective η A ρ (spectralMatrix U (weights lam θ)) < mirrorObjective η A ρ (spectralMatrix U y) := by
  rw [mirror_expansion, mirror_expansion, hdiag,
    matrixCost_spectral U lam (weights lam θ) (fun i => inv_pos.mpr (hθ i)),
    matrixCost_spectral U lam y hy]
  exact sub_lt_sub_right (burg_strict_minimum lam y θ hθ hroot hy hysum hne) _

end QatlibQuantumMeasurement.Papers.StochMLE22
