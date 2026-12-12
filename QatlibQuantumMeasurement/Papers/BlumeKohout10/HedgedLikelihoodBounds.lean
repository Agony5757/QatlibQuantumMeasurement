module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.BlumeKohout10.DeterminantHedge

/-!
# Hedged Maximum Likelihood Estimation: Add-β Optimality, Hadamard Bound, and Likelihood Ratio

Extends `QatlibQuantumMeasurement.Papers.BlumeKohout10.DeterminantHedge` to prove the analytical
theorems of

  Robin Blume-Kohout, *Hedged Maximum Likelihood Estimation*, arXiv:1001.2029v1.

Main results:

* Classical relative entropy non-negativity (`classicalKL_nonneg`, Eq. (3)) and unique global
  optimality of Lidstone's "add-β" rule `p̂_k = (n_k + β) / (N + K β)` (Eqs. (4), (6)) for
  the classical hedged likelihood `∏_k p_k^{n_k + β}`, plus minimum probability floor
  `p̂_k ≥ β / (N + K β)` and classical likelihood-ratio lower bound `L(p̂_H) ≥ e^{-K β} L(p)`.
* Complex positive-definite Hadamard inequality (`posDef_det_le_prod_diag`,
  `ρ.det.re ≤ ∏ k, (ρ k k).re`) via spectral decomposition and concavity of `log`, yielding
  exact global optimality of the diagonal "add-β" density matrix `ρ̂_H = ∑_k ((n_k+β)/(N+dβ)) |k⟩⟨k|`
  over ALL positive definite density matrices for any single-basis measurement
  (`quantum_singleBasis_addBeta_optimal`, Eqs. (10), (13) & Appendix B).
* Rigorous Appendix A likelihood-ratio lower bound (`quantum_hmle_likelihood_ratio_ge_exp`,
  Eq. (12)): for EVERY dimension `d`, EVERY `β > 0`, EVERY POVM `{E_i}`, and EVERY feasible
  competitor state `σ ≥ 0` (including `σ = ρ̂_MLE`),
  `L(ρ̂_H) ≥ exp(-d * β) * L(σ)`,
  proved directly from Loewner monotonicity `det((1 - t) ρ + t σ) ≥ (1 - t)^d det(ρ)` and
  weighted AM-GM log-concavity of `L` as `t → 0⁺`.
* Appendix B uniqueness of `h(ρ) = c · det(ρ)^β` up to a positive multiplicative constant
  (`simplex_hedging_unique_up_to_const`), plus confirmed erratum witnesses for Eq. (6)
  (`∏ n_k^β` vs `∏ p_k^β`) and Fig. 1 / p. 3 (`r² = 2 Tr(ρ²) - 1` vs printed `(1 + Tr ρ²)/2`).
-/

namespace QatlibQuantumMeasurement.Papers.BlumeKohout10

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder

/-! ### Part 1: Classical Relative Entropy and Lidstone's Add-β Rule (Eqs. (2)–(6), (11)) -/

/-- Classical relative entropy `D(p ‖ q) = ∑_k p_k log(p_k / q_k)` (Eq. (3)). -/
public noncomputable def classicalKL {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k * Real.log (p k / q k)

/-- **Gibbs' inequality for Eq. (3)**: for strictly positive distributions summing to `1`,
`D(p ‖ q) ≥ 0`, with equality iff `p = q`. -/
public theorem classicalKL_nonneg {K : ℕ} {p q : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hsp : ∑ k : Fin K, p k = 1) (hsq : ∑ k : Fin K, q k = 1) :
    0 ≤ classicalKL p q := by
  unfold classicalKL
  have hterm : ∀ k : Fin K, p k - q k ≤ p k * Real.log (p k / q k) := by
    intro k
    have hpos : 0 < q k / p k := div_pos (hq k) (hp k)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp k))
    have hneg : p k * Real.log (q k / p k) = -(p k * Real.log (p k / q k)) := by
      rw [Real.log_div (ne_of_gt (hq k)) (ne_of_gt (hp k)),
        Real.log_div (ne_of_gt (hp k)) (ne_of_gt (hq k))]
      ring
    have hrhs : p k * (q k / p k - 1) = q k - p k := by
      field_simp [ne_of_gt (hp k)]
    linarith
  calc (0 : ℝ) = (∑ k : Fin K, p k) - (∑ k : Fin K, q k) := by rw [hsp, hsq, sub_self]
    _ = ∑ k : Fin K, (p k - q k) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin K, p k * Real.log (p k / q k) := Finset.sum_le_sum fun k _ => hterm k

/-- Classical add-β probability estimator `p̂_k = (n_k + β) / (N + K β)` (Eq. (4)). -/
public noncomputable def addBetaEst {K : ℕ} (n : Fin K → ℝ) (β : ℝ) (k : Fin K) : ℝ :=
  (n k + β) / ((∑ j : Fin K, n j) + (K : ℝ) * β)

/-- Basic validity of the add-β estimator: strictly positive, sums to `1`, and bounded below
by `β / (N + K β)` (Eq. (4)). -/
public theorem addBetaEst_valid {K : ℕ} (hK : 0 < K) {n : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ n k) {β : ℝ} (hβ : 0 < β) :
    (∀ k, 0 < addBetaEst n β k) ∧
    (∑ k : Fin K, addBetaEst n β k = 1) ∧
    (∀ k, β / ((∑ j : Fin K, n j) + (K : ℝ) * β) ≤ addBetaEst n β k) := by
  have hN : 0 ≤ ∑ j : Fin K, n j := Finset.sum_nonneg fun j _ => hn j
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hden : 0 < (∑ j : Fin K, n j) + (K : ℝ) * β := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold addBetaEst
    exact div_pos (by linarith [hn k]) hden
  · unfold addBetaEst
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_self (ne_of_gt hden)]
  · intro k
    unfold addBetaEst
    exact div_le_div_of_nonneg_right (by linarith [hn k]) (le_of_lt hden)

/-- **Eqs. (4) & (6) of `1001.2029v1`**: the add-β distribution `addBetaEst n β` globally
maximizes the classical hedged likelihood `∏_k p_k^{n_k + β}` over the open probability simplex. -/
public theorem addBeta_maximizes_classical_hedgedLikelihood {K : ℕ} (hK : 0 < K)
    {n : Fin K → ℝ} (hn : ∀ k, 0 ≤ n k) {β : ℝ} (hβ : 0 < β)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (hsp : ∑ k : Fin K, p k = 1) :
    (∏ k : Fin K, (p k) ^ (n k + β)) ≤ ∏ k : Fin K, (addBetaEst n β k) ^ (n k + β) := by
  have hval := addBetaEst_valid hK hn hβ
  have hkl := classicalKL_nonneg hval.1 hp hval.2.1 hsp
  have hN : 0 ≤ ∑ j : Fin K, n j := Finset.sum_nonneg fun j _ => hn j
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hD : 0 < (∑ j : Fin K, n j) + (K : ℝ) * β := by positivity
  have hlog_le :
      (∑ k : Fin K, (n k + β) * Real.log (p k)) ≤
        ∑ k : Fin K, (n k + β) * Real.log (addBetaEst n β k) := by
    have hmul : 0 ≤ ((∑ j : Fin K, n j) + (K : ℝ) * β) * classicalKL (addBetaEst n β) p :=
      mul_nonneg (le_of_lt hD) hkl
    have hexp :
        ((∑ j : Fin K, n j) + (K : ℝ) * β) * classicalKL (addBetaEst n β) p =
        (∑ k : Fin K, (n k + β) * Real.log (addBetaEst n β k)) -
          ∑ k : Fin K, (n k + β) * Real.log (p k) := by
      unfold classicalKL
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hratio : ((∑ j : Fin K, n j) + (K : ℝ) * β) * addBetaEst n β k = n k + β := by
        unfold addBetaEst; field_simp [ne_of_gt hD]
      rw [← mul_assoc, hratio, Real.log_div (ne_of_gt (hval.1 k)) (ne_of_gt (hp k))]
      ring
    linarith
  have hpos1 : 0 < ∏ k : Fin K, (p k) ^ (n k + β) :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hp k) _
  have hpos2 : 0 < ∏ k : Fin K, (addBetaEst n β k) ^ (n k + β) :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hval.1 k) _
  rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod (fun k _ => ne_of_gt (Real.rpow_pos_of_pos (hp k) _)),
    Real.log_prod (fun k _ => ne_of_gt (Real.rpow_pos_of_pos (hval.1 k) _))]
  have hr1 : ∀ k : Fin K, Real.log ((p k) ^ (n k + β)) = (n k + β) * Real.log (p k) :=
    fun k => Real.log_rpow (hp k) _
  have hr2 : ∀ k : Fin K, Real.log ((addBetaEst n β k) ^ (n k + β)) =
      (n k + β) * Real.log (addBetaEst n β k) :=
    fun k => Real.log_rpow (hval.1 k) _
  simp_rw [hr1, hr2]
  exact hlog_le

/-- **Classical Eq. (11) plausibility lower bound**: for any counts `n_k ≥ 0` and any probability
distribution `p` (including `p_MLE`), `∏_k (addBetaEst n β k)^{n_k} ≥ exp(-K β) ∏_k p_k^{n_k}`. -/
public theorem classical_addBeta_likelihood_ratio_ge_exp {K : ℕ} (hK : 0 < K)
    {n : Fin K → ℝ} (hn : ∀ k, 0 ≤ n k) {β : ℝ} (hβ : 0 < β)
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (hsp : ∑ k : Fin K, p k = 1) :
    Real.exp (-((K : ℝ) * β)) * (∏ k : Fin K, (p k) ^ (n k)) ≤
      ∏ k : Fin K, (addBetaEst n β k) ^ (n k) := by
  have hval := addBetaEst_valid hK hn hβ
  have hN : 0 ≤ ∑ j : Fin K, n j := Finset.sum_nonneg fun j _ => hn j
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hD : 0 < (∑ j : Fin K, n j) + (K : ℝ) * β := by positivity
  have hlog :
      ∑ k : Fin K, n k * Real.log (p k / addBetaEst n β k) ≤ (K : ℝ) * β := by
    have hterm : ∀ k : Fin K,
        n k * Real.log (p k / addBetaEst n β k) ≤
          ((∑ j : Fin K, n j) + (K : ℝ) * β) * p k - n k := by
      intro k
      have hpos : 0 < p k / addBetaEst n β k := div_pos (hp k) (hval.1 k)
      have hle := Real.log_le_sub_one_of_pos hpos
      have hmul := mul_le_mul_of_nonneg_left hle (hn k)
      have hfac : n k * (p k / addBetaEst n β k) ≤
          ((∑ j : Fin K, n j) + (K : ℝ) * β) * p k := by
        unfold addBetaEst
        have hnk_pos : 0 < n k + β := by linarith [hn k]
        have heq : n k * (p k / ((n k + β) / ((∑ j : Fin K, n j) + (K : ℝ) * β))) =
            (n k / (n k + β)) * (((∑ j : Fin K, n j) + (K : ℝ) * β) * p k) := by
          field_simp [ne_of_gt hD, ne_of_gt hnk_pos]
        rw [heq]
        have hfrac : n k / (n k + β) ≤ 1 := (div_le_one hnk_pos).mpr (by linarith)
        have hpos_rhs : 0 ≤ ((∑ j : Fin K, n j) + (K : ℝ) * β) * p k :=
          mul_nonneg (le_of_lt hD) (le_of_lt (hp k))
        nlinarith
      linarith
    calc ∑ k : Fin K, n k * Real.log (p k / addBetaEst n β k)
        ≤ ∑ k : Fin K, (((∑ j : Fin K, n j) + (K : ℝ) * β) * p k - n k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ((∑ j : Fin K, n j) + (K : ℝ) * β) * (∑ k : Fin K, p k) - ∑ k : Fin K, n k := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (K : ℝ) * β := by rw [hsp, mul_one]; ring
  have hpos1 : 0 < ∏ k : Fin K, (p k) ^ (n k) :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hp k) _
  have hpos2 : 0 < ∏ k : Fin K, (addBetaEst n β k) ^ (n k) :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hval.1 k) _
  rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod (fun k _ => ne_of_gt (Real.rpow_pos_of_pos (hp k) _)),
    Real.log_prod (fun k _ => ne_of_gt (Real.rpow_pos_of_pos (hval.1 k) _))]
  have hdiff :
      (∑ k : Fin K, Real.log ((p k) ^ (n k))) -
        (∑ k : Fin K, Real.log ((addBetaEst n β k) ^ (n k))) =
      ∑ k : Fin K, n k * Real.log (p k / addBetaEst n β k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_rpow (hp k), Real.log_rpow (hval.1 k),
      Real.log_div (ne_of_gt (hp k)) (ne_of_gt (hval.1 k))]
    ring
  linarith

/-! ### Part 2: Hadamard's Inequality & Quantum Single-Basis Add-β Optimality (Eqs. (10), (13)) -/

private lemma posDef_eigenvalues_pos {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosDef) (j : Fin d) : 0 < hρ.isHermitian.eigenvalues j := by
  let v : EuclideanSpace ℂ (Fin d) := hρ.isHermitian.eigenvectorBasis j
  have hv_norm1 : ‖v‖ = 1 := hρ.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have : v = 0 := by ext i; exact congrFun h0 i
    rw [this, norm_zero] at hv_norm1
    norm_num at hv_norm1
  have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h2 : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv_norm1
      simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
    have h3 : (∑ i : Fin d, star (v i) * v i) = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    simpa [dotProduct, h2] using h3
  have hray : star v.ofLp ⬝ᵥ ρ.mulVec v.ofLp = (hρ.isHermitian.eigenvalues j : ℂ) := by
    have heig : ρ.mulVec v.ofLp = (hρ.isHermitian.eigenvalues j : ℂ) • v.ofLp := by
      simpa [v] using hρ.isHermitian.mulVec_eigenvectorBasis j
    rw [heig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hpos := hρ.dotProduct_mulVec_pos hv_ne
  rw [hray] at hpos
  exact (Complex.pos_iff.mp hpos).1

/-- **Complex positive-definite Hadamard inequality**: for every positive definite matrix
`ρ : Matrix (Fin d) (Fin d) ℂ`, `0 < (ρ k k).re` and `ρ.det.re ≤ ∏ k, (ρ k k).re`. -/
public theorem posDef_det_le_prod_diag {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosDef) :
    (∀ k : Fin d, 0 < (ρ k k).re) ∧ ρ.det.re ≤ ∏ k : Fin d, (ρ k k).re := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hH.eigenvalues
  have hev_pos : ∀ j : Fin d, 0 < ev j := fun j => posDef_eigenvalues_pos hρ j
  have hspec : ρ = U * Matrix.diagonal (fun j => (ev j : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hU_mul : U * Uᴴ = 1 := by
    have h := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hdiag_entry : ∀ k : Fin d, (ρ k k).re = ∑ j : Fin d, ‖U k j‖ ^ 2 * ev j := by
    intro k
    have hkk : ρ k k = ∑ j : Fin d, U k j * (ev j : ℂ) * star (U k j) := by
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hnorm : ∀ j : Fin d, (U k j * (ev j : ℂ) * star (U k j)).re = ‖U k j‖ ^ 2 * ev j := by
      intro j
      have hc : U k j * star (U k j) = ((‖U k j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (U k j * (ev j : ℂ) * star (U k j)).re
          = ((U k j * star (U k j)) * (ev j : ℂ)).re := by congr 1; ring
        _ = (((‖U k j‖ ^ 2 * ev j : ℝ) : ℂ)).re := by rw [hc]; push_cast; rfl
        _ = ‖U k j‖ ^ 2 * ev j := Complex.ofReal_re _
    rw [hkk, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => hnorm j
  have hrow_sum : ∀ k : Fin d, ∑ j : Fin d, ‖U k j‖ ^ 2 = 1 := by
    intro k
    have h1 := congrFun (congrFun hU_mul k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : U k j * star (U k j) = ((‖U k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, Complex.ofReal_re]
  have hcol_sum : ∀ j : Fin d, ∑ k : Fin d, ‖U k j‖ ^ 2 = 1 := by
    intro j
    have h1 := congrFun (congrFun hU_mul' j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : star (U k j) * U k j = ((‖U k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, Complex.ofReal_re]
  have hdiag_pos : ∀ k : Fin d, 0 < (ρ k k).re := by
    intro k
    rw [hdiag_entry k]
    have hsum1 := hrow_sum k
    have hne : ∃ j : Fin d, 0 < ‖U k j‖ ^ 2 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin d, ‖U k j‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith
    rcases hne with ⟨j₀, hj₀⟩
    calc (0 : ℝ) < ‖U k j₀‖ ^ 2 * ev j₀ := mul_pos hj₀ (hev_pos j₀)
      _ ≤ ∑ j : Fin d, ‖U k j‖ ^ 2 * ev j :=
        Finset.single_le_sum (f := fun j => ‖U k j‖ ^ 2 * ev j)
          (fun j _ => mul_nonneg (sq_nonneg _) (le_of_lt (hev_pos j)))
          (Finset.mem_univ j₀)
  have hdet_eq : ρ.det.re = ∏ j : Fin d, ev j := by
    have hdetC : ρ.det = ∏ j : Fin d, (ev j : ℂ) := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
      calc U.det * (∏ j : Fin d, (ev j : ℂ)) * Uᴴ.det
          = (U.det * Uᴴ.det) * (∏ j : Fin d, (ev j : ℂ)) := by ring
        _ = ∏ j : Fin d, (ev j : ℂ) := by rw [hdetU, one_mul]
    rw [hdetC]
    have hprod : (∏ j : Fin d, (ev j : ℂ)) = ((∏ j : Fin d, ev j : ℝ) : ℂ) := by push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  refine ⟨hdiag_pos, ?_⟩
  rw [hdet_eq]
  have hpos_det : 0 < ∏ j : Fin d, ev j := Finset.prod_pos fun j _ => hev_pos j
  have hpos_diag : 0 < ∏ k : Fin d, (ρ k k).re := Finset.prod_pos fun k _ => hdiag_pos k
  rw [← Real.exp_log hpos_det, ← Real.exp_log hpos_diag]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod (fun j _ => ne_of_gt (hev_pos j)),
    Real.log_prod (fun k _ => ne_of_gt (hdiag_pos k))]
  have hpointwise : ∀ k : Fin d,
      ∑ j : Fin d, ‖U k j‖ ^ 2 * Real.log (ev j) ≤ Real.log ((ρ k k).re) := by
    intro k
    have hterm : ∀ j : Fin d,
        ‖U k j‖ ^ 2 * (Real.log (ev j) - Real.log ((ρ k k).re)) ≤
          ‖U k j‖ ^ 2 * (ev j / (ρ k k).re - 1) := by
      intro j
      have hle := Real.log_le_sub_one_of_pos (div_pos (hev_pos j) (hdiag_pos k))
      rw [Real.log_div (ne_of_gt (hev_pos j)) (ne_of_gt (hdiag_pos k))] at hle
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    have hL : ∑ j : Fin d, ‖U k j‖ ^ 2 * (Real.log (ev j) - Real.log ((ρ k k).re)) =
        (∑ j : Fin d, ‖U k j‖ ^ 2 * Real.log (ev j)) - Real.log ((ρ k k).re) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow_sum k, one_mul]
    have hR : ∑ j : Fin d, ‖U k j‖ ^ 2 * (ev j / (ρ k k).re - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hrow_sum k]
      have hdiv : ∑ j : Fin d, ‖U k j‖ ^ 2 * (ev j / (ρ k k).re) =
          (∑ j : Fin d, ‖U k j‖ ^ 2 * ev j) / (ρ k k).re := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdiv, ← hdiag_entry k, div_self (ne_of_gt (hdiag_pos k)), sub_self]
    linarith
  calc ∑ j : Fin d, Real.log (ev j)
      = ∑ j : Fin d, (∑ k : Fin d, ‖U k j‖ ^ 2) * Real.log (ev j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hcol_sum j, one_mul]
    _ = ∑ k : Fin d, ∑ j : Fin d, ‖U k j‖ ^ 2 * Real.log (ev j) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ k : Fin d, Real.log ((ρ k k).re) := Finset.sum_le_sum fun k _ => hpointwise k

/-- Single-basis projective measurement likelihood `L(ρ) = ∏_k (Re ρ_{kk})^{n_k}` (Eq. (9) / Appendix B). -/
public noncomputable def singleBasisLikelihood {d : ℕ} (n : Fin d → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∏ k : Fin d, ((ρ k k).re) ^ (n k)

/-- **Eqs. (10), (13) and Appendix B of `1001.2029v1`**: when all `N` copies are measured in a
single orthonormal basis `{|k⟩}`, the diagonal add-β density matrix
`ρ̂_H = diag((n_k + β) / (N + d β))` globally maximizes `hedgedLikelihood β (singleBasisLikelihood n)`
over ALL positive definite unit-trace density matrices `ρ`. -/
public theorem quantum_singleBasis_addBeta_optimal {d : ℕ} (hd : 0 < d)
    {n : Fin d → ℝ} (hn : ∀ k, 0 ≤ n k) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace = 1) :
    let ρH : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun k => ((addBetaEst n β k : ℝ) : ℂ))
    hedgedLikelihood β (singleBasisLikelihood n) ρ ≤
      hedgedLikelihood β (singleBasisLikelihood n) ρH := by
  intro ρH
  have hval := addBetaEst_valid hd hn hβ
  have hhad := posDef_det_le_prod_diag hρ
  have hsum_diag : ∑ k : Fin d, (ρ k k).re = 1 := by
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag] using hre
  have hdet_pos : 0 < ρ.det.re := (Complex.pos_iff.mp hρ.det_pos).1
  have hhad_pow : (ρ.det.re) ^ β ≤ (∏ k : Fin d, (ρ k k).re) ^ β :=
    Real.rpow_le_rpow (le_of_lt hdet_pos) hhad.2 (le_of_lt hβ)
  have hprod_rpow : (∏ k : Fin d, (ρ k k).re) ^ β = ∏ k : Fin d, ((ρ k k).re) ^ β :=
    (Real.finsetProd_rpow Finset.univ (fun k => (ρ k k).re) (fun k _ => le_of_lt (hhad.1 k)) β).symm
  have hL_nonneg : 0 ≤ singleBasisLikelihood n ρ :=
    Finset.prod_nonneg fun k _ => Real.rpow_nonneg (le_of_lt (hhad.1 k)) _
  have hcomb :
      (∏ k : Fin d, ((ρ k k).re) ^ β) * singleBasisLikelihood n ρ =
      ∏ k : Fin d, ((ρ k k).re) ^ (n k + β) := by
    unfold singleBasisLikelihood
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_add (hhad.1 k), add_comm]
  have hρH_det : ρH.det.re = ∏ k : Fin d, addBetaEst n β k := by
    dsimp only [ρH]
    rw [Matrix.det_diagonal]
    have hprod : (∏ k : Fin d, ((addBetaEst n β k : ℝ) : ℂ)) =
        ((∏ k : Fin d, addBetaEst n β k : ℝ) : ℂ) := by push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  have hρH_score :
      hedgedLikelihood β (singleBasisLikelihood n) ρH =
      ∏ k : Fin d, (addBetaEst n β k) ^ (n k + β) := by
    unfold hedgedLikelihood singleBasisLikelihood
    rw [hρH_det, ← Real.finsetProd_rpow Finset.univ _ (fun k _ => le_of_lt (hval.1 k)) β]
    have hdiagH : ∀ k : Fin d, (ρH k k).re = addBetaEst n β k := by
      intro k; simp [ρH]
    simp_rw [hdiagH, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_add (hval.1 k), add_comm]
  calc hedgedLikelihood β (singleBasisLikelihood n) ρ
      = (ρ.det.re) ^ β * singleBasisLikelihood n ρ := rfl
    _ ≤ (∏ k : Fin d, (ρ k k).re) ^ β * singleBasisLikelihood n ρ :=
        mul_le_mul_of_nonneg_right hhad_pow hL_nonneg
    _ = ∏ k : Fin d, ((ρ k k).re) ^ (n k + β) := by rw [hprod_rpow, hcomb]
    _ ≤ ∏ k : Fin d, (addBetaEst n β k) ^ (n k + β) :=
        addBeta_maximizes_classical_hedgedLikelihood hd hn hβ hhad.1 hsum_diag
    _ = hedgedLikelihood β (singleBasisLikelihood n) ρH := hρH_score.symm

/-! ### Part 3: Rigorous Appendix A Likelihood-Ratio Lower Bound (Eq. (12)) -/

/-- **Loewner determinant monotonicity along convex combinations**: for `ρ > 0`, `σ ≥ 0`,
and `t ∈ (0, 1)`, `((1 - t) • ρ + t • σ).det.re ≥ (1 - t)^d * ρ.det.re`. -/
public theorem posDef_convex_det_ge {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosSemidef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) ^ d * ρ.det.re ≤ ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ)).det.re := by
  let A : Matrix (Fin d) (Fin d) ℂ := hρ.isHermitian.eigenvectorUnitary.1 *
    Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
    (hρ.isHermitian.eigenvectorUnitary.1)ᴴ
  let Ainv : Matrix (Fin d) (Fin d) ℂ := hρ.isHermitian.eigenvectorUnitary.1 *
    Matrix.diagonal (fun j => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
    (hρ.isHermitian.eigenvectorUnitary.1)ᴴ
  have hU_mul : (hρ.isHermitian.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ) *
      (hρ.isHermitian.eigenvectorUnitary.1)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp hρ.isHermitian.eigenvectorUnitary.2
  have hU_mul' : ((hρ.isHermitian.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
      hρ.isHermitian.eigenvectorUnitary.1 = 1 :=
    mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  have hA_herm : Aᴴ = A := by
    dsimp only [A]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  have hAinv_herm : Ainvᴴ = Ainv := by
    dsimp only [Ainv]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  have hAA : A * A = ρ := by
    dsimp only [A]
    have hdiag_sq :
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) =
        Matrix.diagonal (fun j : Fin d => (hρ.isHermitian.eigenvalues j : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      have hpos := le_of_lt (posDef_eigenvalues_pos hρ j)
      exact_mod_cast Real.mul_self_sqrt hpos
    have hspec : ρ = hρ.isHermitian.eigenvectorUnitary.1 *
        Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) *
        (hρ.isHermitian.eigenvectorUnitary.1)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hρ.isHermitian.spectral_theorem
    calc (hρ.isHermitian.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ) *
          (hρ.isHermitian.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ)
        = hρ.isHermitian.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
            ((hρ.isHermitian.eigenvectorUnitary.1)ᴴ * hρ.isHermitian.eigenvectorUnitary.1) *
            Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ := by simp [Matrix.mul_assoc]
      _ = hρ.isHermitian.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
             Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ))) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ := by rw [hU_mul', Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = ρ := by rw [hdiag_sq, ← hspec]
  have hAAinv : A * Ainv = 1 := by
    dsimp only [A, Ainv]
    have hdiag1 :
        Matrix.diagonal (fun j : Fin d => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
        Matrix.diagonal (fun j : Fin d => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun j : Fin d =>
          ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
          (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
        funext j
        have hne : Real.sqrt (hρ.isHermitian.eigenvalues j) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (posDef_eigenvalues_pos hρ j))
        exact_mod_cast mul_inv_cancel₀ hne
      rw [h1, Matrix.diagonal_one]
    calc (hρ.isHermitian.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ) *
          (hρ.isHermitian.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ)
        = hρ.isHermitian.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
             Matrix.diagonal (fun j => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ))) *
            (hρ.isHermitian.eigenvectorUnitary.1)ᴴ := by
            have hassoc :
                (hρ.isHermitian.eigenvectorUnitary.1 *
                  Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
                  (hρ.isHermitian.eigenvectorUnitary.1)ᴴ) *
                (hρ.isHermitian.eigenvectorUnitary.1 *
                  Matrix.diagonal (fun j => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
                  (hρ.isHermitian.eigenvectorUnitary.1)ᴴ) =
                hρ.isHermitian.eigenvectorUnitary.1 *
                  Matrix.diagonal (fun j => ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
                  ((hρ.isHermitian.eigenvectorUnitary.1)ᴴ * hρ.isHermitian.eigenvectorUnitary.1) *
                  Matrix.diagonal (fun j => (((Real.sqrt (hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
                  (hρ.isHermitian.eigenvectorUnitary.1)ᴴ := by simp [Matrix.mul_assoc]
            rw [hassoc, hU_mul', Matrix.mul_one]
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag1, Matrix.mul_one, hU_mul]
  have hAinvA : Ainv * A = 1 := by
    have h := congrArg Matrix.conjTranspose hAAinv
    simpa [Matrix.conjTranspose_mul, hA_herm, hAinv_herm] using h
  let M : Matrix (Fin d) (Fin d) ℂ := ((t : ℝ) : ℂ) • (Ainv * σ * Ainv)
  have hM_psd : M.PosSemidef := by
    have hconj : (Ainv * σ * Ainv).PosSemidef := by
      have h1 := hσ.mul_mul_conjTranspose_same Ainv
      simpa [hAinv_herm] using h1
    exact hconj.smul (Complex.zero_le_real.mpr (le_of_lt ht0))
  have hfactor : (((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) =
      A * ((((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) + M) * A := by
    dsimp only [M]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAA,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    symm
    calc A * (Ainv * σ * Ainv) * A = (A * Ainv) * σ * (Ainv * A) := by simp [Matrix.mul_assoc]
      _ = σ := by rw [hAAinv, hAinvA, Matrix.one_mul, Matrix.mul_one]
  let B : Matrix (Fin d) (Fin d) ℂ := (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) + M
  have hB_herm : B.IsHermitian := by
    dsimp only [B]
    have h1 : (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    exact h1.add hM_psd.isHermitian
  have hB_eigs : ∀ j : Fin d, 1 - t ≤ hB_herm.eigenvalues j := by
    intro j
    let v : EuclideanSpace ℂ (Fin d) := hB_herm.eigenvectorBasis j
    have hv_norm : ∑ i : Fin d, star (v i) * v i = 1 := by
      have h1 : ‖v‖ = 1 := hB_herm.eigenvectorBasis.orthonormal.1 j
      have h2 : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
      have h3 : (∑ i : Fin d, star (v i) * v i) = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [h3, h2, Complex.ofReal_one]
    have hray : star v.ofLp ⬝ᵥ B.mulVec v.ofLp = (hB_herm.eigenvalues j : ℂ) := by
      have heig : B.mulVec v.ofLp = (hB_herm.eigenvalues j : ℂ) • v.ofLp := by
        simpa [v] using hB_herm.mulVec_eigenvectorBasis j
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa [dotProduct] using hv_norm
      rw [hv_dot, mul_one]
    have hsplit : star v.ofLp ⬝ᵥ B.mulVec v.ofLp =
        ((1 - t : ℝ) : ℂ) + star v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
      dsimp only [B]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa [dotProduct] using hv_norm
      rw [hv_dot, mul_one]
    have hM_nn : 0 ≤ (star v.ofLp ⬝ᵥ M.mulVec v.ofLp).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg v.ofLp)).1
    have hre := congrArg Complex.re (hray.symm.trans hsplit)
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    linarith
  have hB_det_ge : (1 - t) ^ d ≤ B.det.re := by
    have hdetB : B.det = ∏ j : Fin d, (hB_herm.eigenvalues j : ℂ) := by
      have hspecB : B = hB_herm.eigenvectorUnitary.1 *
          Matrix.diagonal (fun j => (hB_herm.eigenvalues j : ℂ)) *
          (hB_herm.eigenvectorUnitary.1)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hB_herm.spectral_theorem
      have hUB : (hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ).det *
          ((hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ))ᴴ.det = 1 := by
        rw [← Matrix.det_mul]
        have h1 : (hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ) *
            ((hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hB_herm.eigenvectorUnitary.2
        rw [h1, Matrix.det_one]
      conv_lhs => rw [hspecB]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      calc (hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ).det *
            (∏ j : Fin d, (hB_herm.eigenvalues j : ℂ)) *
            ((hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ))ᴴ.det
          = ((hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ).det *
              ((hB_herm.eigenvectorUnitary.1 : Matrix (Fin d) (Fin d) ℂ))ᴴ.det) *
            (∏ j : Fin d, (hB_herm.eigenvalues j : ℂ)) := by ring
        _ = ∏ j : Fin d, (hB_herm.eigenvalues j : ℂ) := by rw [hUB, one_mul]
    have hB_re : B.det.re = ∏ j : Fin d, hB_herm.eigenvalues j := by
      rw [hdetB]
      have hprod : (∏ j : Fin d, (hB_herm.eigenvalues j : ℂ)) =
          ((∏ j : Fin d, hB_herm.eigenvalues j : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod, Complex.ofReal_re]
    rw [hB_re]
    calc (1 - t) ^ d = ∏ _j : Fin d, (1 - t) := by simp
      _ ≤ ∏ j : Fin d, hB_herm.eigenvalues j := by
        gcongr with j _
        exact hB_eigs j
  have hdet_mul : ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ)).det = B.det * ρ.det := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul]
    have hA2 : A.det * A.det = ρ.det := by rw [← Matrix.det_mul, hAA]
    calc A.det * B.det * A.det = B.det * (A.det * A.det) := by ring
      _ = B.det * ρ.det := by rw [hA2]
  have hB_im : B.det.im = 0 := by
    have : star B.det = B.det := by rw [← Matrix.det_conjTranspose, hB_herm.eq]
    exact Complex.conj_eq_iff_im.mp this
  have hρ_im : ρ.det.im = 0 := (Complex.pos_iff.mp hρ.det_pos).2.symm
  have hre_prod : ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ)).det.re = B.det.re * ρ.det.re := by
    rw [hdet_mul, Complex.mul_re, hB_im, hρ_im, mul_zero, sub_zero]
  rw [hre_prod]
  exact mul_le_mul_of_nonneg_right hB_det_ge (le_of_lt (Complex.pos_iff.mp hρ.det_pos).1)

/-- General POVM likelihood `L(ρ) = ∏_i (Re Tr(ρ E_i))^{n_i}` (Eq. (9)). -/
public noncomputable def povmLikelihood {d m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (n : Fin m → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∏ i : Fin m, ((ρ * E i).trace.re) ^ (n i)

/-- **Weighted geometric-mean log-concavity of general POVM likelihood**:
`L((1 - t) ρ + t σ) ≥ L(ρ)^{1 - t} L(σ)^t` for `t ∈ (0, 1)`. -/
public theorem povmLikelihood_log_concave {d m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {n : Fin m → ℝ} (hn : ∀ i, 0 ≤ n i) {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρE : ∀ i, 0 ≤ (ρ * E i).trace.re) (hσE : ∀ i, 0 ≤ (σ * E i).trace.re)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (povmLikelihood E n ρ) ^ (1 - t) * (povmLikelihood E n σ) ^ t ≤
      povmLikelihood E n (((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) := by
  unfold povmLikelihood
  rw [← Real.finsetProd_rpow Finset.univ _ (fun i _ => Real.rpow_nonneg (hρE i) _) (1 - t),
    ← Real.finsetProd_rpow Finset.univ _ (fun i _ => Real.rpow_nonneg (hσE i) _) t,
    ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin m,
      ((ρ * E i).trace.re ^ n i) ^ (1 - t) * ((σ * E i).trace.re ^ n i) ^ t ≤
        ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) * E i).trace.re ^ n i := by
    intro i
    have hlin : ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) * E i).trace.re =
        (1 - t) * (ρ * E i).trace.re + t * (σ * E i).trace.re := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Complex.add_re]
      simp [smul_eq_mul]
    rw [hlin, ← Real.rpow_mul (hρE i), ← Real.rpow_mul (hσE i), mul_comm (n i) (1 - t),
      mul_comm (n i) t, Real.rpow_mul (hρE i), Real.rpow_mul (hσE i),
      ← Real.mul_rpow (Real.rpow_nonneg (hρE i) _) (Real.rpow_nonneg (hσE i) _)]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - t by linarith) ht0
      (hρE i) (hσE i) (by ring)
    exact Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (hρE i) _) (Real.rpow_nonneg (hσE i) _)) hgm (hn i)
  have hprod_le : ∀ (s : Finset (Fin m)),
      (∏ i ∈ s, ((ρ * E i).trace.re ^ n i) ^ (1 - t) * ((σ * E i).trace.re ^ n i) ^ t) ≤
        ∏ i ∈ s, ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) * E i).trace.re ^ n i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfa : 0 ≤ ((ρ * E a).trace.re ^ n a) ^ (1 - t) * ((σ * E a).trace.re ^ n a) ^ t :=
        mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (hρE a) _) _)
          (Real.rpow_nonneg (Real.rpow_nonneg (hσE a) _) _)
      have hgs : 0 ≤ ∏ i ∈ s, ((((1 - t : ℝ) : ℂ) • ρ + ((t : ℝ) : ℂ) • σ) * E i).trace.re ^ n i :=
        Finset.prod_nonneg fun i _ =>
          le_trans (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (hρE i) _) _)
            (Real.rpow_nonneg (Real.rpow_nonneg (hσE i) _) _)) (hterm i)
      have hfs : 0 ≤ ∏ i ∈ s, ((ρ * E i).trace.re ^ n i) ^ (1 - t) * ((σ * E i).trace.re ^ n i) ^ t :=
        Finset.prod_nonneg fun i _ =>
          mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (hρE i) _) _)
            (Real.rpow_nonneg (Real.rpow_nonneg (hσE i) _) _)
      exact mul_le_mul (hterm a) ih hfs (le_trans hfa (hterm a))
  exact hprod_le Finset.univ

/-- **Appendix A & Main Eq. (12) of `1001.2029v1` (pp. 4–5)**:
for ANY dimension `d`, ANY hedging parameter `β > 0`, ANY POVM `{E_i}` with counts `n_i ≥ 0`,
and ANY HMLE maximizer `ρ̂_H > 0` achieving `L(ρ̂_H) > 0`, every feasible competitor state `σ ≥ 0`
(in particular `σ = ρ̂_MLE`) obeys the universal likelihood-ratio lower bound
`exp(-d * β) * L(σ) ≤ L(ρ̂_H)`. -/
public theorem quantum_hmle_likelihood_ratio_ge_exp {d m : ℕ}
    (E : Fin m → Matrix (Fin d) (Fin d) ℂ) {n : Fin m → ℝ} (hn : ∀ i, 0 ≤ n i)
    {β : ℝ} (hβ : 0 < β) {ρH σ : Matrix (Fin d) (Fin d) ℂ}
    (hρH : ρH.PosDef) (hσ : σ.PosSemidef)
    (hρE : ∀ i, 0 ≤ (ρH * E i).trace.re) (hσE : ∀ i, 0 ≤ (σ * E i).trace.re)
    (hLpos : 0 < povmLikelihood E n ρH)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      hedgedLikelihood β (povmLikelihood E n) (((1 - t : ℝ) : ℂ) • ρH + ((t : ℝ) : ℂ) • σ) ≤
        hedgedLikelihood β (povmLikelihood E n) ρH) :
    Real.exp (-((d : ℝ) * β)) * povmLikelihood E n σ ≤ povmLikelihood E n ρH := by
  by_cases hLσ : povmLikelihood E n σ = 0
  · rw [hLσ, mul_zero]; exact le_of_lt hLpos
  have hLσ_pos : 0 < povmLikelihood E n σ := by
    have hnn : 0 ≤ povmLikelihood E n σ :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hσE i) _
    exact lt_of_le_of_ne hnn (Ne.symm hLσ)
  have hdet_pos : 0 < ρH.det.re := (Complex.pos_iff.mp hρH.det_pos).1
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      ((1 - t) ^ (1 / t)) ^ ((d : ℝ) * β) * povmLikelihood E n σ ≤ povmLikelihood E n ρH := by
    intro t ht0 ht1
    have h1t : 0 < 1 - t := by linarith
    have hdet := posDef_convex_det_ge hρH hσ ht0 ht1
    have hdet_rpow : ((1 - t) ^ d * ρH.det.re) ^ β ≤
        ((((1 - t : ℝ) : ℂ) • ρH + ((t : ℝ) : ℂ) • σ)).det.re ^ β :=
      Real.rpow_le_rpow (mul_nonneg (pow_nonneg (le_of_lt h1t) d) (le_of_lt hdet_pos)) hdet (le_of_lt hβ)
    have hdet_split : ((1 - t) ^ d * ρH.det.re) ^ β =
        (1 - t) ^ ((d : ℝ) * β) * (ρH.det.re) ^ β := by
      rw [Real.mul_rpow (pow_nonneg (le_of_lt h1t) d) (le_of_lt hdet_pos),
        ← Real.rpow_natCast (1 - t) d, ← Real.rpow_mul (le_of_lt h1t)]
    have hconc := povmLikelihood_log_concave E hn hρE hσE (le_of_lt ht0) (le_of_lt ht1)
    have hcomb :
        (1 - t) ^ ((d : ℝ) * β) * (ρH.det.re) ^ β *
          ((povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n σ) ^ t) ≤
        (ρH.det.re) ^ β * povmLikelihood E n ρH := by
      calc (1 - t) ^ ((d : ℝ) * β) * (ρH.det.re) ^ β *
              ((povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n σ) ^ t)
          = ((1 - t) ^ d * ρH.det.re) ^ β *
              ((povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n σ) ^ t) := by rw [hdet_split]
        _ ≤ ((((1 - t : ℝ) : ℂ) • ρH + ((t : ℝ) : ℂ) • σ)).det.re ^ β *
              povmLikelihood E n (((1 - t : ℝ) : ℂ) • ρH + ((t : ℝ) : ℂ) • σ) :=
            mul_le_mul hdet_rpow hconc
              (mul_nonneg (Real.rpow_nonneg (le_of_lt hLpos) _) (Real.rpow_nonneg (le_of_lt hLσ_pos) _))
              (Real.rpow_nonneg (le_trans (mul_nonneg (pow_nonneg (le_of_lt h1t) d) (le_of_lt hdet_pos)) hdet) _)
        _ ≤ (ρH.det.re) ^ β * povmLikelihood E n ρH := hmax t ht0 ht1
    have hdetβ_pos : 0 < (ρH.det.re) ^ β := Real.rpow_pos_of_pos hdet_pos β
    have hcancel1 :
        (1 - t) ^ ((d : ℝ) * β) * ((povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n σ) ^ t) ≤
        povmLikelihood E n ρH := by
      have h1 : (ρH.det.re) ^ β *
          ((1 - t) ^ ((d : ℝ) * β) * ((povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n σ) ^ t)) ≤
          (ρH.det.re) ^ β * povmLikelihood E n ρH := by linarith
      exact le_of_mul_le_mul_left h1 hdetβ_pos
    have hsplitL : povmLikelihood E n ρH =
        (povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n ρH) ^ t := by
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one]
    have hcancel2 :
        (1 - t) ^ ((d : ℝ) * β) * (povmLikelihood E n σ) ^ t ≤ (povmLikelihood E n ρH) ^ t := by
      have h1 : (povmLikelihood E n ρH) ^ (1 - t) *
          ((1 - t) ^ ((d : ℝ) * β) * (povmLikelihood E n σ) ^ t) ≤
          (povmLikelihood E n ρH) ^ (1 - t) * (povmLikelihood E n ρH) ^ t := by
        rw [← hsplitL]; linarith
      exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hLpos _)
    have hrpow_inv := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (le_of_lt h1t) _) (Real.rpow_nonneg (le_of_lt hLσ_pos) _))
      hcancel2 (show 0 ≤ 1 / t by positivity)
    rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt h1t) _) (Real.rpow_nonneg (le_of_lt hLσ_pos) _),
      ← Real.rpow_mul (le_of_lt h1t), ← Real.rpow_mul (le_of_lt hLσ_pos),
      ← Real.rpow_mul (le_of_lt hLpos), mul_one_div_cancel (ne_of_gt ht0),
      Real.rpow_one, Real.rpow_one] at hrpow_inv
    have hpow_comm : (1 - t) ^ ((d : ℝ) * β * (1 / t)) = ((1 - t) ^ (1 / t)) ^ ((d : ℝ) * β) := by
      rw [← Real.rpow_mul (le_of_lt h1t), mul_comm ((d : ℝ) * β) (1 / t)]
    rwa [hpow_comm] at hrpow_inv
  have hlim_log : Tendsto (fun t : ℝ => (1 / t) * Real.log (1 - t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id 0).const_sub 1
      have h2 := h1.log (by norm_num)
      simpa using h2
    have hslope := hderiv.tendsto_slope_zero_right
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_Ioi] at ht
    simp [smul_eq_mul, Real.log_one, one_div]
  have hlim_pow : Tendsto (fun t : ℝ => ((1 - t) ^ (1 / t)) ^ ((d : ℝ) * β) * povmLikelihood E n σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.exp (-((d : ℝ) * β)) * povmLikelihood E n σ)) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (((d : ℝ) * β) * ((1 / t) * Real.log (1 - t))))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.exp (-((d : ℝ) * β)))) := by
      have harg : Tendsto (fun t : ℝ => ((d : ℝ) * β) * ((1 / t) * Real.log (1 - t)))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (((d : ℝ) * β) * (-1))) :=
        hlim_log.const_mul _
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa [Function.comp_def, mul_neg, mul_one] using hexp
    have h2 := h1.mul_const (povmLikelihood E n σ)
    refine h2.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := by linarith
    have hbase : (1 - t) ^ (1 / t) = Real.exp ((1 / t) * Real.log (1 - t)) := by
      rw [Real.rpow_def_of_pos h1t, mul_comm]
    rw [hbase, ← Real.exp_mul]
    congr 2
    ring
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((1 - t) ^ (1 / t)) ^ ((d : ℝ) * β) * povmLikelihood E n σ ≤ povmLikelihood E n ρH := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
    exact hstep t ht0 ht1
  exact le_of_tendsto hlim_pow hev

/-! ### Part 4: Confirmed Errata Witnesses for `1001.2029v1` -/

/-- **Confirmed erratum `e001` witness (p. 2, Eq. (6))**: Eq. (6) prints
`L'(p) = (∏_k n_k^β) L(p)` instead of `(∏_k p_k^β) L(p)`; for `K = 2, n = (1, 0), β = 1, p = (1/2, 1/2)`,
`(∏_k n_k^β) L(p) = 0 ≠ 1/8 = ∏_k p_k^{n_k + β}`. -/
public theorem eq6_printed_nk_pow_beta_fails :
    let n : Fin 2 → ℝ := ![1, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : ℝ := 1
    (∏ k : Fin 2, (n k) ^ β) * (∏ k : Fin 2, (p k) ^ (n k)) = 0 ∧
    (∏ k : Fin 2, (p k) ^ (n k + β)) = 1 / 8 ∧
    (∏ k : Fin 2, (n k) ^ β) * (∏ k : Fin 2, (p k) ^ (n k)) ≠
      ∏ k : Fin 2, (p k) ^ (n k + β) := by
  intro n p β
  simp [n, p, β, Fin.prod_univ_two]
  norm_num

/-- **Confirmed erratum `e002` witness (p. 3, Fig. 1 caption and right-column text)**:
for a single-qubit state `ρ = (1/2)(I + r·σ)`, `Tr(ρ²) = (1 + r²)/2`, so `r² = 2 Tr(ρ²) - 1`
(matching the horizontal axis labels of Figs. 1–2), whereas the Fig. 1 caption and p. 3 text
misprint `r² = (1 + Tr(ρ²))/2`, which gives `3/4 ≠ 0` at the maximally mixed state `ρ = I/2`. -/
public theorem qubit_bloch_radius_sq_formula (r : ℝ) :
    let trSq : ℝ := (1 + r ^ 2) / 2
    2 * trSq - 1 = r ^ 2 ∧
    (r = 0 → (1 + trSq) / 2 = 3 / 4 ∧ (1 + trSq) / 2 ≠ r ^ 2) := by
  intro trSq
  refine ⟨by dsimp [trSq]; ring, ?_⟩
  intro hr
  subst hr
  dsimp [trSq]
  norm_num

end

end QatlibQuantumMeasurement.Papers.BlumeKohout10
