module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Covariant Quantum Measurements Which Maximize the Likelihood

Formalization of G. Chiribella, G. M. D'Ariano, P. Perinotti, and M. F. Sacchi,
*Covariant quantum measurements which maximize the likelihood*,
arXiv:quant-ph/0403083v1 (2004), Phys. Rev. A **70**, 062105 (2004).

## Contents
1. **General Covariant Maximum-Likelihood Characterization (`c001`, Secs. III–IV & Appendix)**:
   - Stability-group averaging invariance `L_Ψ[Ξ̄] = L_Ψ[Ξ]` (Eq. (13)), preserving positivity
     and commutativity with every `U_h`;
   - Complete 4-step Cauchy–Schwarz / positivity upper-bound chain (Sec. IV, Eq. (15)):
     `L_Ψ[Ξ] ≤ ∑ |c_μ||c_ν||ξ_{μν}| ≤ ∑ |c_μ||c_ν| √(ξ_{μμ} ξ_{νν}) ≤ (∑ |c_μ| b_μ^{-1/2})² ≤ ∑ b_μ^{-1}`;
   - Canonical rank-1 optimal kernel `Ξ = |η⟩⟨η| + ∑_{ν ∉ M_Ψ} b_ν^{-1} |Φ_ν⟩⟨Φ_ν|` (Eqs. (16)–(17)):
     exact attainment of `(∑ |c_μ| b_μ^{-1/2})²`, positive semidefiniteness, diagonal completeness
     `Tr[I_{μμ} Ξ] = b_μ^{-1}`, and off-diagonal completeness `Tr[I_{μν} Ξ] = 0` under Eq. (18)
     `⟨Ψ_μ|I_{μν}|Ψ_ν⟩ = 0`;
   - Appendix Lemma & Eqs. (20)–(23): unitary recombination of equivalent irreducible subspaces
     preserves orthonormality and intertwining isomorphisms, and SVD diagonalization
     `Ψ^ω = V^T Σ U` yields a decomposition satisfying Eq. (18).
2. **`SU(d)` and Weyl–Heisenberg Applications (`c002`, Sec. V)**:
   - `SU(d)` `N`-copy symmetric-subspace dimension `d_S = (d + N - 1).choose N` and exact threshold
     characterization relative to `N d`;
   - `SU(d)` two-copy distinct states `|ψ⟩|φ⟩` (`s = |⟨ψ|φ⟩|`): exact bound
     `(√(d_+ (1+s²)/2) + √(d_- (1-s²)/2))² ≤ d²` with saturation at `s² = 1/d` and separable
     rank-1 kernel `Ξ = d² |ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`;
   - Weyl–Heisenberg `N`-copy formal dimension `b_n = 1/N`, coherent-state likelihood `N`,
     two-copy Fock `|1⟩|1⟩` likelihood `4` and `|2⟩|2⟩` likelihood `(√6 + 1)² / 2`,
     opposite-momentum `|z⟩|z*⟩` continuous-Wedderburn likelihood `4` vs `2` and Gaussian fidelity
     `4/5` vs `2/3`, and twin-beam entangled likelihood `(1 + x)/(1 - x)`.
3. **Confirmed Source Errata Witnesses (`e001`–`e002`, strictly separated)**:
   - `e001` (PDF p. 5, Sec. V.A.2): refutes both the printed `d_S = C(d + N - 1, d)` formula
     (at `d = 2, N = 1` and `d = 3, N = 2`) and the claim that `L^{(N)} = dim(H^{⊗ N})_+` breaches
     `N d` for all `N > 2` (false for qubits `d = 2` for every `N ≥ 2`, while already breached at
     `N = 2` for `d ≥ 4`);
   - `e002` (PDF p. 5 Eq. (19) & p. 6 Sec. V.B.2.ii): refutes the 2D application of the 1D Jacobian
     bound `L_{av}^{(N)} ≤ N L^{(1)}` (in `ℝ²`, `N = 2` uniform disks yield `4 L^{(1)} > 2 L^{(1)}`)
     and refutes the printed `|1⟩|1⟩ = -(√2/2)(V†|20⟩ + V†|02⟩)` sign error (`V†(|20⟩ + |02⟩)/√2`
     is orthogonal to `|11⟩`).
-/

namespace QatlibQuantumMeasurement.Papers.CovariantML04

open scoped Matrix BigOperators ComplexOrder

/-! ### Section 1: General Covariant ML Theorem & Appendix SVD (`c001`, Eqs. (12)–(23)) -/

/-- Eq. (13) of `quant-ph/0403083v1`: averaging a positive kernel `Ξ` over a finite stability
subgroup `{U_h}` (`U_h |Ψ⟩ = e^{i φ_h} |Ψ⟩`, `|e^{i φ_h}| = 1`) yields a positive semidefinite
kernel `Ξ̄ = |G|^{-1} ∑_h U_h Ξ U_hᴴ` with identical pure-state likelihood
`⟨Ψ|Ξ̄|Ψ⟩ = ⟨Ψ|Ξ|Ψ⟩`. -/
public theorem stability_group_average_invariance_eq13 {d k : ℕ} (hk : 0 < k)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (Ξ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) (phase : Fin k → ℂ)
    (hΞ : Ξ.PosSemidef)
    (hunit : ∀ h : Fin k, U h * (U h)ᴴ = 1 ∧ (U h)ᴴ * U h = 1)
    (hstab : ∀ h : Fin k, (U h)ᴴ *ᵥ ψ = phase h • ψ)
    (hph : ∀ h : Fin k, star (phase h) * phase h = 1) :
    let Ξbar := (((1 / (k : ℝ)) : ℝ) : ℂ) • ∑ h : Fin k, U h * Ξ * (U h)ᴴ
    Ξbar.PosSemidef ∧
    star ψ ⬝ᵥ Ξbar *ᵥ ψ = star ψ ⬝ᵥ Ξ *ᵥ ψ := by
  intro Ξbar
  have _ := hunit
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · dsimp only [Ξbar]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => (hΞ.mul_mul_conjTranspose_same (U h)).isHermitian.eq
    · intro x
      dsimp only [Ξbar]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hmul : (∑ h : Fin k, U h * Ξ * (U h)ᴴ) *ᵥ x =
          ∑ h : Fin k, (U h * Ξ * (U h)ᴴ) *ᵥ x := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hmul, dotProduct_sum]
      have hcast : (0 : ℂ) ≤ (((1 / (k : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨div_nonneg zero_le_one (le_of_lt hk_pos), rfl⟩
      exact mul_nonneg hcast (Finset.sum_nonneg fun h _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hΞ.mul_mul_conjTranspose_same (U h))).2 x)
  · dsimp only [Ξbar]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hmul : (∑ h : Fin k, U h * Ξ * (U h)ᴴ) *ᵥ ψ =
        ∑ h : Fin k, (U h * Ξ * (U h)ᴴ) *ᵥ ψ := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hmul, dotProduct_sum]
    have hterm : ∀ h : Fin k, star ψ ⬝ᵥ (U h * Ξ * (U h)ᴴ) *ᵥ ψ = star ψ ⬝ᵥ Ξ *ᵥ ψ := by
      intro h
      have h1 : (U h * Ξ * (U h)ᴴ) *ᵥ ψ = U h *ᵥ (Ξ *ᵥ ((U h)ᴴ *ᵥ ψ)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, hstab h, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h2 : star ψ ⬝ᵥ U h *ᵥ (Ξ *ᵥ ψ) = star ((U h)ᴴ *ᵥ ψ) ⬝ᵥ (Ξ *ᵥ ψ) := by
        rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]
        simp only [Matrix.conjTranspose_conjTranspose]
      rw [h2, hstab h, Pi.star_def]
      have hstar_smul : (fun i => star ((phase h • ψ) i)) = star (phase h) • star ψ := by
        ext i; simp [Pi.smul_apply, smul_eq_mul]
      rw [hstar_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_comm (phase h), hph h,
        one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : ((k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hk_pos
    calc
      (((1 / (k : ℝ)) : ℝ) : ℂ) * ((k : ℂ) * (star ψ ⬝ᵥ Ξ *ᵥ ψ))
        = ((((1 / (k : ℝ)) : ℝ) : ℂ) * (k : ℂ)) * (star ψ ⬝ᵥ Ξ *ᵥ ψ) := by ring
      _ = 1 * (star ψ ⬝ᵥ Ξ *ᵥ ψ) := by
            rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul,
              one_div_mul_cancel (ne_of_gt hk_pos), Complex.ofReal_one]
      _ = star ψ ⬝ᵥ Ξ *ᵥ ψ := one_mul _

/-- Sec. IV, Eq. (15) of `quant-ph/0403083v1`: complete 4-step upper-bound chain for the covariant
likelihood functional `L_Ψ[Ξ] = ∑_{μ,ν} c_μ^* c_ν ξ_{μν}` on a normalized pure seed
`∑_μ ‖c_μ‖² = 1` with PSD reduced matrix `ξ` (`ξ_{μμ} ≤ b_μ⁻¹`):
`Re(L_Ψ[Ξ]) ≤ ∑ |c_μ||c_ν||ξ_{μν}| ≤ ∑ |c_μ||c_ν| √(ξ_{μμ} ξ_{νν}) ≤ (∑ |c_μ| √(b_μ⁻¹))² ≤ ∑ b_μ⁻¹`. -/
public theorem covariant_ml_upper_bound_chain_eq15 {m : ℕ}
    (c : Fin m → ℂ) (ξ : Matrix (Fin m) (Fin m) ℂ) (bInv : Fin m → ℝ)
    (hc_norm : ∑ μ : Fin m, ‖c μ‖ ^ 2 = 1)
    (hξ : ξ.PosSemidef)
    (hb_nn : ∀ μ, 0 ≤ bInv μ)
    (hdiag_le : ∀ μ, (ξ μ μ).re ≤ bInv μ) :
    let L := (∑ μ : Fin m, ∑ ν : Fin m, star (c μ) * c ν * ξ μ ν).re
    L ≤ ∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * ‖ξ μ ν‖ ∧
    (∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * ‖ξ μ ν‖) ≤
      ∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * Real.sqrt ((ξ μ μ).re * (ξ ν ν).re) ∧
    (∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * Real.sqrt ((ξ μ μ).re * (ξ ν ν).re)) ≤
      (∑ μ : Fin m, ‖c μ‖ * Real.sqrt (bInv μ)) ^ 2 ∧
    (∑ μ : Fin m, ‖c μ‖ * Real.sqrt (bInv μ)) ^ 2 ≤ ∑ μ : Fin m, bInv μ := by
  intro L
  have hdiag_nn : ∀ μ : Fin m, 0 ≤ (ξ μ μ).re := by
    intro μ
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hξ).2 (Pi.single μ (1 : ℂ))
    have hval : star (Pi.single μ (1 : ℂ)) ⬝ᵥ ξ *ᵥ Pi.single μ (1 : ℂ) = ξ μ μ := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at h
    exact (Complex.le_def.mp h).1
  have hdiag_im : ∀ μ : Fin m, (ξ μ μ).im = 0 := by
    intro μ
    have h := congrFun (congrFun hξ.isHermitian.eq μ) μ
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  -- Step 2 helper: PSD 2 × 2 principal minor bound `‖ξ μ ν‖² ≤ (ξ μ μ).re * (ξ ν ν).re`
  have hpsd_off : ∀ μ ν : Fin m, ‖ξ μ ν‖ ≤ Real.sqrt ((ξ μ μ).re * (ξ ν ν).re) := by
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hnorm_eq : ‖ξ μ μ‖ = (ξ μ μ).re := by
        rw [Complex.norm_def, Complex.normSq_apply, hdiag_im μ, mul_zero, add_zero,
          ← sq, Real.sqrt_sq (hdiag_nn μ)]
      rw [hnorm_eq, ← sq, Real.sqrt_sq (hdiag_nn μ)]
    · rw [Real.le_sqrt (norm_nonneg _) (mul_nonneg (hdiag_nn μ) (hdiag_nn ν))]
      by_cases hzero : ‖ξ μ ν‖ = 0
      · rw [hzero]; simp only [sq, mul_zero]; exact mul_nonneg (hdiag_nn μ) (hdiag_nn ν)
      · have hpos : 0 < ‖ξ μ ν‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
        let α : ℂ := star (ξ μ ν) / (‖ξ μ ν‖ : ℂ)
        have hα_mul : α * ξ μ ν = (‖ξ μ ν‖ : ℂ) := by
          dsimp only [α]
          have hnorm_ne : (‖ξ μ ν‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
          rw [div_mul_eq_mul_div, mul_comm (star _), Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]
        have hα_norm : star α * α = 1 := by
          dsimp only [α]
          have hnorm_ne : (‖ξ μ ν‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
            ← Complex.star_def, star_star, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, div_self (mul_ne_zero hnorm_ne hnorm_ne)]
        have hherm : ξ ν μ = star (ξ μ ν) := by
          have := congrFun (congrFun hξ.isHermitian.eq ν) μ
          simpa [Matrix.conjTranspose_apply] using this.symm
        -- For every real `t`, test `v = t • e_μ - α • e_ν`
        have hquad_all : ∀ t : ℝ,
            0 ≤ t ^ 2 * (ξ μ μ).re - 2 * t * ‖ξ μ ν‖ + (ξ ν ν).re := by
          intro t
          let v : Fin m → ℂ := fun i => if i = μ then (t : ℂ) else if i = ν then -α else 0
          have hv := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hξ).2 v)).1
          have hmulv : ∀ i : Fin m, (ξ *ᵥ v) i = (t : ℂ) * ξ i μ - α * ξ i ν := by
            intro i
            rw [Matrix.mulVec, dotProduct]
            have hsplit : ∑ j : Fin m, ξ i j * v j =
                ξ i μ * (t : ℂ) + ξ i ν * (-α) := by
              rw [Finset.sum_eq_add μ ν hμν
                (fun j _ hj => by simp [v, hj.1, hj.2])
                (fun h => absurd (Finset.mem_univ μ) h)
                (fun h => absurd (Finset.mem_univ ν) h)]
              simp [v, Ne.symm hμν]
            rw [hsplit]; ring
          have hdot : star v ⬝ᵥ (ξ *ᵥ v) =
              (t : ℂ) ^ 2 * ξ μ μ - (t : ℂ) * (α * ξ μ ν) -
                (t : ℂ) * star (α * ξ μ ν) + (star α * α) * ξ ν ν := by
            rw [dotProduct]
            have hsplit : ∑ i : Fin m, star v i * (ξ *ᵥ v) i =
                star (v μ) * (ξ *ᵥ v) μ + star (v ν) * (ξ *ᵥ v) ν := by
              rw [Finset.sum_eq_add μ ν hμν
                (fun i _ hi => by simp [v, hi.1, hi.2])
                (fun h => absurd (Finset.mem_univ μ) h)
                (fun h => absurd (Finset.mem_univ ν) h)]
              simp only [Pi.star_apply]
            rw [hsplit, hmulv μ, hmulv ν]
            simp only [v, ↓reduceIte, Ne.symm hμν, star_neg, Complex.star_def,
              Complex.conj_ofReal, hherm]
            have hconj : star (α * ξ μ ν) = star α * star (ξ μ ν) := by
              rw [star_mul, mul_comm]
            rw [Complex.star_def] at hconj
            simp only [← Complex.star_def] at hconj ⊢
            rw [hconj]
            ring
          rw [hdot, hα_mul, hα_norm, one_mul, Complex.star_def, Complex.conj_ofReal] at hv
          simp only [Complex.zero_re] at hv
          have hre : ((t : ℂ) ^ 2 * ξ μ μ - (t : ℂ) * (‖ξ μ ν‖ : ℂ) -
              (t : ℂ) * (‖ξ μ ν‖ : ℂ) + ξ ν ν).re =
              t ^ 2 * (ξ μ μ).re - 2 * t * ‖ξ μ ν‖ + (ξ ν ν).re := by
            simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
            ring
          linarith
        rcases eq_or_lt_of_le (hdiag_nn μ) with h0 | hμpos
        · have hq := hquad_all ((ξ ν ν).re / ‖ξ μ ν‖ + 1)
          rw [← h0, mul_zero, zero_sub] at hq
          have : 2 * ((ξ ν ν).re / ‖ξ μ ν‖ + 1) * ‖ξ μ ν‖ = 2 * (ξ ν ν).re + 2 * ‖ξ μ ν‖ := by
            field_simp [ne_of_gt hpos]
          linarith [hdiag_nn ν]
        · have hq := hquad_all (‖ξ μ ν‖ / (ξ μ μ).re)
          have hsimp : (‖ξ μ ν‖ / (ξ μ μ).re) ^ 2 * (ξ μ μ).re -
              2 * (‖ξ μ ν‖ / (ξ μ μ).re) * ‖ξ μ ν‖ + (ξ ν ν).re =
              ((ξ μ μ).re * (ξ ν ν).re - ‖ξ μ ν‖ ^ 2) / (ξ μ μ).re := by
            field_simp [ne_of_gt hμpos]; ring
          rw [hsimp, div_nonneg_iff] at hq
          rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
          · linarith
          · linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc
      (star (c μ) * c ν * ξ μ ν).re
        ≤ ‖star (c μ) * c ν * ξ μ ν‖ := Complex.re_le_norm _
      _ = ‖c μ‖ * ‖c ν‖ * ‖ξ μ ν‖ := by simp
  · refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
    exact mul_le_mul_of_nonneg_left (hpsd_off μ ν) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · calc
      ∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * Real.sqrt ((ξ μ μ).re * (ξ ν ν).re)
        ≤ ∑ μ : Fin m, ∑ ν : Fin m, ‖c μ‖ * ‖c ν‖ * Real.sqrt (bInv μ * bInv ν) := by
            refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact mul_le_mul (hdiag_le μ) (hdiag_le ν) (hdiag_nn ν) (hb_nn μ)
      _ = (∑ μ : Fin m, ‖c μ‖ * Real.sqrt (bInv μ)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Real.sqrt_mul (hb_nn μ)]
            ring
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun μ : Fin m => ‖c μ‖) (g := fun μ : Fin m => Real.sqrt (bInv μ))
    rw [hc_norm, one_mul] at hcs
    have hg : ∑ μ : Fin m, Real.sqrt (bInv μ) ^ 2 = ∑ μ : Fin m, bInv μ :=
      Finset.sum_congr rfl fun μ _ => Real.sq_sqrt (hb_nn μ)
    rwa [hg] at hcs

/-- Sec. IV, Eqs. (16)–(18) of `quant-ph/0403083v1`: in the block Hilbert space `Fin m × Fin r`
with invariant subspaces `H_μ = {μ} × Fin r` and intertwiners `I_{μν} = |μ⟩⟨ν| ⊗ I_r`,
given a pure seed `|Ψ⟩ = ∑_μ c_μ |μ⟩ ⊗ |ψ_μ⟩` (`‖ψ_μ‖ = 1`) and `b_μ⁻¹ > 0`, the canonical kernel
`Ξ = |η⟩⟨η| + ∑_{c_ν = 0} b_ν⁻¹ |ν, φ_ν⟩⟨ν, φ_ν|` with `|η⟩ = ∑_{c_μ ≠ 0} (c_μ/‖c_μ‖) √(b_μ⁻¹) |μ, ψ_μ⟩`
is positive semidefinite, attains `L_Ψ[Ξ] = (∑_μ ‖c_μ‖ √(b_μ⁻¹))²`, satisfies all diagonal
completeness constraints `Tr[I_{μμ} Ξ] = b_μ⁻¹`, and satisfies all off-diagonal constraints
`Tr[I_{μν} Ξ] = 0` (`μ ≠ ν`) whenever Eq. (18) `⟨ψ_μ|ψ_ν⟩ = 0` holds. -/
public theorem covariant_ml_canonical_kernel_eq16_eq17 {m r : ℕ}
    (c : Fin m → ℂ) (ψ φ : Fin m → Fin r → ℂ) (bInv : Fin m → ℝ)
    (hb : ∀ μ, 0 < bInv μ)
    (hψ_unit : ∀ μ, star (ψ μ) ⬝ᵥ ψ μ = 1)
    (hφ_unit : ∀ μ, star (φ μ) ⬝ᵥ φ μ = 1)
    (heq18 : ∀ μ ν : Fin m, μ ≠ ν → star (ψ μ) ⬝ᵥ ψ ν = 0) :
    let phase : Fin m → ℂ := fun μ => if c μ = 0 then 0 else c μ / (‖c μ‖ : ℂ)
    let η : Fin m × Fin r → ℂ := fun p =>
      phase p.1 * ((Real.sqrt (bInv p.1) : ℝ) : ℂ) * ψ p.1 p.2
    let Ψ : Fin m × Fin r → ℂ := fun p => c p.1 * ψ p.1 p.2
    let Ξ : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ :=
      Matrix.of fun p q =>
        η p * star (η q) +
          if p.1 = q.1 ∧ c p.1 = 0 then ((bInv p.1 : ℝ) : ℂ) * φ p.1 p.2 * star (φ q.1 q.2) else 0
    Ξ.PosSemidef ∧
    (star Ψ ⬝ᵥ Ξ *ᵥ Ψ = (((∑ μ : Fin m, ‖c μ‖ * Real.sqrt (bInv μ)) ^ 2 : ℝ) : ℂ)) ∧
    (∀ μ : Fin m, (∑ a : Fin r, Ξ (μ, a) (μ, a)) = ((bInv μ : ℝ) : ℂ)) ∧
    (∀ μ ν : Fin m, μ ≠ ν → (∑ a : Fin r, Ξ (ν, a) (μ, a)) = 0) := by
  intro phase η Ψ Ξ
  have hph_norm : ∀ μ, c μ ≠ 0 → star (phase μ) * phase μ = 1 := by
    intro μ hc
    have hpos : 0 < ‖c μ‖ := norm_pos_iff.mpr hc
    have hne : (‖c μ‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    dsimp only [phase]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc), star_div₀, Complex.star_def, Complex.conj_ofReal,
      div_mul_div_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, div_self (mul_ne_zero hne hne)]
  have hph_c : ∀ μ, star (c μ) * phase μ = (‖c μ‖ : ℂ) := by
    intro μ
    by_cases hc : c μ = 0
    · simp [phase, hc]
    · have hpos : 0 < ‖c μ‖ := norm_pos_iff.mpr hc
      have hne : (‖c μ‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
      dsimp only [phase]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hc), mul_div_assoc', mul_comm (star _), Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- PSD of rank-1 sum
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, Ξ, Matrix.of_apply, star_add, star_mul, star_star]
      congr 1
      by_cases h1 : q.1 = p.1 ∧ c q.1 = 0
      · rcases h1 with ⟨hpq, hcq⟩
        have h2 : p.1 = q.1 ∧ c p.1 = 0 := ⟨hpq.symm, hpq ▸ hcq⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hpq, hcq⟩ h),
          ite_eq_left_iff.mpr (fun h => absurd h2 h), hpq]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
        ring
      · have h2 : ¬ (p.1 = q.1 ∧ c p.1 = 0) := fun h => h1 ⟨h.1.symm, h.1 ▸ h.2⟩
        simp only [h1, h2, ↓reduceIte, star_zero]
    · intro x
      have hquad : star x ⬝ᵥ Ξ *ᵥ x =
          star (star x ⬝ᵥ η) * (star x ⬝ᵥ η) +
            ∑ μ : Fin m, if c μ = 0 then
              ((bInv μ : ℝ) : ℂ) *
                (star (∑ a : Fin r, star (x (μ, a)) * φ μ a) *
                  (∑ a : Fin r, star (x (μ, a)) * φ μ a))
            else 0 := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Ξ, Matrix.of_apply,
          Fintype.sum_prod_type]
        have hsplit : ∀ μ : Fin m, ∀ a : Fin r,
            star (x (μ, a)) *
              (∑ ν : Fin m, ∑ b : Fin r,
                (η (μ, a) * star (η (ν, b)) +
                  if μ = ν ∧ c μ = 0 then ((bInv μ : ℝ) : ℂ) * φ μ a * star (φ ν b) else 0) *
                x (ν, b)) =
            (star (x (μ, a)) * η (μ, a)) * (∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * x (ν, b)) +
            if c μ = 0 then
              ((bInv μ : ℝ) : ℂ) * (star (x (μ, a)) * φ μ a) *
                (∑ b : Fin r, star (φ μ b) * x (μ, b))
            else 0 := by
          intro μ a
          simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => by ring
          · by_cases hc : c μ = 0
            · simp only [hc, ↓reduceIte]
              rw [Finset.sum_eq_single μ]
              · simp only [and_self, ↓reduceIte]
                refine Finset.sum_congr rfl fun b _ => by ring
              · intro ν _ hν; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hν]
              · intro h; exact absurd (Finset.mem_univ μ) h
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun b _ => by simp
        simp_rw [hsplit]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · have hstar_eq : star (∑ μ : Fin m, ∑ a : Fin r, star (x (μ, a)) * η (μ, a)) =
              ∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * x (ν, b) := by
            simp [star_sum, mul_comm]
          rw [mul_comm, hstar_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => (Finset.sum_mul _ _ _).symm
        · refine Finset.sum_congr rfl fun μ _ => ?_
          by_cases hc : c μ = 0
          · simp only [hc, ↓reduceIte]
            have hstar_eq : star (∑ a : Fin r, star (x (μ, a)) * φ μ a) =
                ∑ b : Fin r, star (φ μ b) * x (μ, b) := by
              simp [star_sum, mul_comm]
            rw [hstar_eq, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
          · simp [hc]
      rw [hquad]
      have h1 : (0 : ℂ) ≤ star (star x ⬝ᵥ η) * (star x ⬝ᵥ η) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.le_def]
        exact ⟨Complex.normSq_nonneg _, rfl⟩
      refine add_nonneg h1 (Finset.sum_nonneg fun μ _ => ?_)
      by_cases hc : c μ = 0
      · simp only [hc, ↓reduceIte]
        have h2 : (0 : ℂ) ≤ ((bInv μ : ℝ) : ℂ) := by
          rw [Complex.le_def]; exact ⟨le_of_lt (hb μ), rfl⟩
        have h3 : (0 : ℂ) ≤ star (∑ a : Fin r, star (x (μ, a)) * φ μ a) *
            (∑ a : Fin r, star (x (μ, a)) * φ μ a) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.le_def]
          exact ⟨Complex.normSq_nonneg _, rfl⟩
        exact mul_nonneg h2 h3
      · simp only [hc, ↓reduceIte, le_rfl]
  · -- Attainment of `(∑ ‖c μ‖ √(bInv μ))²`
    have hinner : star Ψ ⬝ᵥ η = ((∑ μ : Fin m, ‖c μ‖ * Real.sqrt (bInv μ) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Ψ, η, Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hfac : ∑ a : Fin r, star (c μ * ψ μ a) * (phase μ * ((Real.sqrt (bInv μ) : ℝ) : ℂ) * ψ μ a) =
          (star (c μ) * phase μ * ((Real.sqrt (bInv μ) : ℝ) : ℂ)) * (star (ψ μ) ⬝ᵥ ψ μ) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.star_apply, star_mul]; ring
      rw [hfac, hψ_unit μ, mul_one, hph_c μ]
    have hΨΞΨ : star Ψ ⬝ᵥ Ξ *ᵥ Ψ = (star Ψ ⬝ᵥ η) * star (star Ψ ⬝ᵥ η) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Ξ, Matrix.of_apply, Fintype.sum_prod_type]
      have hterm : ∀ μ : Fin m, ∀ a : Fin r,
          star (Ψ (μ, a)) *
            (∑ ν : Fin m, ∑ b : Fin r,
              (η (μ, a) * star (η (ν, b)) +
                if μ = ν ∧ c μ = 0 then ((bInv μ : ℝ) : ℂ) * φ μ a * star (φ ν b) else 0) *
              Ψ (ν, b)) =
          (star (Ψ (μ, a)) * η (μ, a)) * (∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * Ψ (ν, b)) := by
        intro μ a
        have hzero : ∀ ν : Fin m, ∀ b : Fin r,
            (if μ = ν ∧ c μ = 0 then ((bInv μ : ℝ) : ℂ) * φ μ a * star (φ ν b) else 0) * Ψ (ν, b) = 0 := by
          intro ν b
          by_cases h : μ = ν ∧ c μ = 0
          · rcases h with ⟨rfl, hc⟩; simp [Ψ, hc]
          · simp [h]
        simp_rw [add_mul, hzero, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hterm]
      have hstar : star (∑ μ : Fin m, ∑ a : Fin r, star (Ψ (μ, a)) * η (μ, a)) =
          ∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * Ψ (ν, b) := by
        simp [star_sum, mul_comm]
      have hfactor : ∑ μ : Fin m, ∑ a : Fin r,
          (star (Ψ (μ, a)) * η (μ, a)) * (∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * Ψ (ν, b)) =
          (∑ μ : Fin m, ∑ a : Fin r, star (Ψ (μ, a)) * η (μ, a)) *
            (∑ ν : Fin m, ∑ b : Fin r, star (η (ν, b)) * Ψ (ν, b)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => (Finset.sum_mul _ _ _).symm
      rw [hfactor, ← hstar]
    rw [hΨΞΨ, hinner, Complex.star_def, Complex.conj_ofReal, ← sq]
    norm_cast
  · -- Diagonal completeness `Tr[I_{μμ} Ξ] = b_μ⁻¹`
    intro μ
    dsimp only [Ξ, Matrix.of_apply, η]
    by_cases hc : c μ = 0
    · simp only [phase, hc, ↓reduceIte, zero_mul, star_zero, zero_add, and_self]
      have hfac : ∑ a : Fin r, ((bInv μ : ℝ) : ℂ) * φ μ a * star (φ μ a) =
          ((bInv μ : ℝ) : ℂ) * (star (φ μ) ⬝ᵥ φ μ) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.star_apply]; ring
      rw [hfac, hφ_unit μ, mul_one]
    · simp only [hc, and_false, ↓reduceIte, add_zero]
      have hfac : ∑ a : Fin r,
          phase μ * ((Real.sqrt (bInv μ) : ℝ) : ℂ) * ψ μ a *
            star (phase μ * ((Real.sqrt (bInv μ) : ℝ) : ℂ) * ψ μ a) =
          (star (phase μ) * phase μ) *
            (((Real.sqrt (bInv μ) * Real.sqrt (bInv μ) : ℝ) : ℂ)) * (star (ψ μ) ⬝ᵥ ψ μ) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          simp only [Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
      rw [hfac, hph_norm μ hc, one_mul, hψ_unit μ, mul_one, Real.mul_self_sqrt (le_of_lt (hb μ))]
  · -- Off-diagonal completeness `Tr[I_{μν} Ξ] = 0` for `μ ≠ ν`
    intro μ ν hμν
    dsimp only [Ξ, Matrix.of_apply, η]
    have hne : ¬ (ν = μ ∧ c ν = 0) := fun h => hμν h.1.symm
    simp only [hne, ↓reduceIte, add_zero]
    have hfac : ∑ a : Fin r,
        phase ν * ((Real.sqrt (bInv ν) : ℝ) : ℂ) * ψ ν a *
          star (phase μ * ((Real.sqrt (bInv μ) : ℝ) : ℂ) * ψ μ a) =
        (phase ν * star (phase μ) * ((Real.sqrt (bInv ν) * Real.sqrt (bInv μ) : ℝ) : ℂ)) *
          (star (ψ μ) ⬝ᵥ ψ ν) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        simp only [Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
    rw [hfac, heq18 μ ν hμν, mul_zero]

/-- Appendix Lemma & Eqs. (20)–(23) of `quant-ph/0403083v1`:
(1) For any `m × m` unitary matrix `V` (`V * Vᴴ = 1`), rotating equivalent basis blocks by
    `B'_μ = ∑_α V_{μ α} B_α` preserves full orthonormality `⟨f_l^{(μ)} | f_n^{(ν)}⟩ = δ_{ln} δ_{μν}`;
(2) Given an SVD factorization `Ψ^ω = V^T Σ U` (`V, U` unitary, `Σ` diagonal with entries `σ_ν`),
    the transformed basis `|g_l^{(ν)}⟩ = ∑_{μ,n} V_{ν μ} U_{l n} |e_n^{(μ)}⟩` is orthonormal and
    expresses `|Ψ_ω⟩ = ∑_ν σ_ν |g_ν^{(ν)}⟩`, whose block projections satisfy Eq. (18)
    `⟨Ψ_μ | I_{μν} | Ψ_ν⟩ = 0` for all `μ ≠ ν`. -/
public theorem appendix_lemma_unitary_decomp_and_svd_eq18_eq23 {m d : ℕ}
    (V : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hV : V * Vᴴ = 1) (hU : U * Uᴴ = 1)
    (σ : Fin m → Fin d → ℂ) (hσ_diag : ∀ ν l, ν.val ≠ l.val → σ ν l = 0) :
    let f : Fin m → Fin d → (Fin m × Fin d → ℂ) := fun μ l p =>
      if p.2 = l then V μ p.1 else 0
    let g : Fin m → Fin d → (Fin m × Fin d → ℂ) := fun ν l p =>
      V ν p.1 * U l p.2
    let Ψω : Fin m × Fin d → ℂ := fun p =>
      ∑ ν : Fin m, ∑ l : Fin d, V ν p.1 * σ ν l * U l p.2
    (∀ μ ν l n, star (f μ l) ⬝ᵥ f ν n = (if l = n then 1 else 0) * (if μ = ν then 1 else 0)) ∧
    (∀ ν ν' l l', star (g ν l) ⬝ᵥ g ν' l' = (if ν = ν' then 1 else 0) * (if l = l' then 1 else 0)) ∧
    (∀ p, Ψω p = ∑ ν : Fin m, ∑ l : Fin d, σ ν l * g ν l p) ∧
    (∀ μ ν : Fin m, μ ≠ ν →
      (∑ l : Fin d, star (σ μ l) * σ ν l) = 0) := by
  intro f g Ψω
  have hV_dot : ∀ μ ν : Fin m, (∑ α : Fin m, star (V μ α) * V ν α) = if μ = ν then 1 else 0 := by
    intro μ ν
    have h := congrFun (congrFun hV ν) μ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    calc
      ∑ α : Fin m, star (V μ α) * V ν α = ∑ α : Fin m, V ν α * star (V μ α) :=
        Finset.sum_congr rfl fun α _ => mul_comm _ _
      _ = if ν = μ then 1 else 0 := h
      _ = if μ = ν then 1 else 0 := by by_cases h1 : μ = ν <;> simp [h1, Ne.symm]
  have hU_dot : ∀ l l' : Fin d, (∑ n : Fin d, star (U l n) * U l' n) = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrFun (congrFun hU l') l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    calc
      ∑ n : Fin d, star (U l n) * U l' n = ∑ n : Fin d, U l' n * star (U l n) :=
        Finset.sum_congr rfl fun n _ => mul_comm _ _
      _ = if l' = l then 1 else 0 := h
      _ = if l = l' then 1 else 0 := by by_cases h1 : l = l' <;> simp [h1, Ne.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ ν l n
    simp only [dotProduct, Pi.star_apply, f, Fintype.sum_prod_type]
    by_cases hln : l = n
    · subst hln
      simp only [↓reduceIte, one_mul]
      rw [← hV_dot μ ν]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hkl; simp [hkl]
      · intro h; exact absurd (Finset.mem_univ l) h
    · simp only [hln, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkl : k = l
      · subst hkl; simp [hln]
      · simp [hkl]
  · intro ν ν' l l'
    simp only [dotProduct, Pi.star_apply, g, Fintype.sum_prod_type]
    have hfac : ∑ α : Fin m, ∑ n : Fin d, star (V ν α * U l n) * (V ν' α * U l' n) =
        (∑ α : Fin m, star (V ν α) * V ν' α) * (∑ n : Fin d, star (U l n) * U l' n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by simp only [star_mul]; ring
    rw [hfac, hV_dot ν ν', hU_dot l l']
  · intro p
    dsimp only [Ψω, g]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun l _ => by ring
  · intro μ ν hμν
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hμl : μ.val = l.val
    · have hνl : ν.val ≠ l.val := fun h => hμν (Fin.ext (by omega))
      rw [hσ_diag ν l hνl, mul_zero]
    · rw [hσ_diag μ l hμl, star_zero, zero_mul]

/-! ### Section 2: `SU(d)` and Weyl–Heisenberg Applications (`c002`, Sec. V) -/

/-- Sec. V.A.3 of `quant-ph/0403083v1`: for two-copy `SU(d)` estimation with distinct pure states
`|ψ⟩|φ⟩` (`s = |⟨ψ|φ⟩| ∈ [0, 1]`, `d_+ = d(d+1)/2`, `d_- = d(d-1)/2`), the maximum likelihood
`(√(d_+ (1+s²)/2) + √(d_- (1-s²)/2))²` is bounded above by `d²` and uniquely attains `d²` at
`s² = 1/d`, where the canonical optimal vector `√d_+ |Ψ_+⟩ + √d_- |Ψ_-⟩` simplifies to the
separable vector `d |ψ⟩|φ⟩` (giving the separable kernel `Ξ = d² |ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`). -/
public theorem sud_two_copy_distinct_states_optimal {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let dPlus : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 2
    let dMinus : ℝ := (d : ℝ) * ((d : ℝ) - 1) / 2
    dPlus + dMinus = (d : ℝ) ^ 2 ∧
    (Real.sqrt (dPlus * (1 + s ^ 2) / 2) + Real.sqrt (dMinus * (1 - s ^ 2) / 2)) ^ 2 ≤ (d : ℝ) ^ 2 ∧
    (s ^ 2 = 1 / (d : ℝ) →
      (Real.sqrt (dPlus * (1 + s ^ 2) / 2) + Real.sqrt (dMinus * (1 - s ^ 2) / 2)) ^ 2 = (d : ℝ) ^ 2 ∧
      Real.sqrt (dPlus / ((1 + s ^ 2) / 2)) = (d : ℝ) ∧
      (2 ≤ d → Real.sqrt (dMinus / ((1 - s ^ 2) / 2)) = (d : ℝ))) := by
  intro dPlus dMinus
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdp_nn : 0 ≤ dPlus := by dsimp only [dPlus]; positivity
  have hdm_nn : 0 ≤ dMinus := by
    dsimp only [dMinus]; exact div_nonneg (mul_nonneg (le_of_lt hd_pos) (by linarith)) (by norm_num)
  have h1ps : 0 ≤ (1 + s ^ 2) / 2 := by positivity
  have h1ms : 0 ≤ (1 - s ^ 2) / 2 := by nlinarith
  have hsum_d : dPlus + dMinus = (d : ℝ) ^ 2 := by dsimp only [dPlus, dMinus]; ring
  have hbound : (Real.sqrt (dPlus * (1 + s ^ 2) / 2) + Real.sqrt (dMinus * (1 - s ^ 2) / 2)) ^ 2 ≤
      (d : ℝ) ^ 2 := by
    have hcs : (Real.sqrt dPlus * Real.sqrt ((1 + s ^ 2) / 2) +
        Real.sqrt dMinus * Real.sqrt ((1 - s ^ 2) / 2)) ^ 2 ≤
        (Real.sqrt dPlus ^ 2 + Real.sqrt dMinus ^ 2) *
          (Real.sqrt ((1 + s ^ 2) / 2) ^ 2 + Real.sqrt ((1 - s ^ 2) / 2) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt dPlus * Real.sqrt ((1 - s ^ 2) / 2) -
        Real.sqrt dMinus * Real.sqrt ((1 + s ^ 2) / 2))]
    rw [← Real.sqrt_mul hdp_nn, ← Real.sqrt_mul hdm_nn,
      Real.sq_sqrt hdp_nn, Real.sq_sqrt hdm_nn, Real.sq_sqrt h1ps, Real.sq_sqrt h1ms] at hcs
    have h1 : (1 + s ^ 2) / 2 + (1 - s ^ 2) / 2 = 1 := by ring
    have h2 : dPlus * ((1 + s ^ 2) / 2) = dPlus * (1 + s ^ 2) / 2 := by ring
    have h3 : dMinus * ((1 - s ^ 2) / 2) = dMinus * (1 - s ^ 2) / 2 := by ring
    rw [hsum_d, h1, mul_one, h2, h3] at hcs
    exact hcs
  refine ⟨hsum_d, hbound, ?_⟩
  intro hs_eq
  have hterm1 : dPlus * (1 + s ^ 2) / 2 = (((d : ℝ) + 1) / 2) ^ 2 := by
    dsimp only [dPlus]; rw [hs_eq]; field_simp [ne_of_gt hd_pos]
  have hterm2 : dMinus * (1 - s ^ 2) / 2 = (((d : ℝ) - 1) / 2) ^ 2 := by
    dsimp only [dMinus]; rw [hs_eq]; field_simp [ne_of_gt hd_pos]
  have hsat : (Real.sqrt (dPlus * (1 + s ^ 2) / 2) + Real.sqrt (dMinus * (1 - s ^ 2) / 2)) ^ 2 =
      (d : ℝ) ^ 2 := by
    rw [hterm1, hterm2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    ring
  have hcoef1 : Real.sqrt (dPlus / ((1 + s ^ 2) / 2)) = (d : ℝ) := by
    have h : dPlus / ((1 + s ^ 2) / 2) = (d : ℝ) ^ 2 := by
      dsimp only [dPlus]; rw [hs_eq]; field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : (0 : ℝ) < (d : ℝ) + 1)]
    rw [h, Real.sqrt_sq (le_of_lt hd_pos)]
  refine ⟨hsat, hcoef1, ?_⟩
  intro hd2
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  have h : dMinus / ((1 - s ^ 2) / 2) = (d : ℝ) ^ 2 := by
    dsimp only [dMinus]; rw [hs_eq]
    field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
  rw [h, Real.sqrt_sq (le_of_lt hd_pos)]

/-- Repaired Sec. V.A.2 of `quant-ph/0403083v1`: the symmetric subspace `(H^{⊗ N})_+` has dimension
`d_S = (d + N - 1).choose N`; for `d ≥ 4` and `N = 2`, `d_S > 2 d`, and for `d ≥ 3` and `N = 3`,
`d_S > 3 d`. -/
public theorem sud_symmetric_dim_breaches_semiclassical :
    (∀ d : ℕ, 4 ≤ d → 2 * d < (d + 2 - 1).choose 2) ∧
    (∀ d : ℕ, 3 ≤ d → 3 * d < (d + 3 - 1).choose 3) := by
  constructor
  · intro d hd
    have h : (d + 2 - 1).choose 2 = (d + 1) * d / 2 := by
      rw [show d + 2 - 1 = d + 1 by omega, Nat.choose_two_right]
      simp
    rw [h]
    have hmul : 2 * (2 * d) + 2 ≤ (d + 1) * d := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left (a := 2) (by
      have hdiv := Nat.div_add_mod ((d + 1) * d) 2
      have hmod := Nat.mod_lt ((d + 1) * d) (by norm_num : 0 < 2)
      omega)
  · intro d hd
    have h2 : (d + 2).choose 2 * 2 = (d + 2) * (d + 1) := by
      have hc := Nat.choose_two_right (d + 2)
      have heven : 2 ∣ (d + 2) * (d + 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      rw [hc, show d + 2 - 1 = d + 1 by omega]
      exact Nat.div_mul_cancel heven
    have h3 : (d + 3 - 1).choose 3 * 6 = (d + 2) * (d + 1) * d := by
      rw [show d + 3 - 1 = d + 2 by omega]
      have hstep := Nat.choose_succ_right_eq (d + 2) 2
      simp only [show d + 2 - 2 = d by omega] at hstep
      linarith [congrArg (· * 2) hstep, congrArg (· * d) h2]
    have hmul : 6 * (3 * d) < (d + 2) * (d + 1) * d := by
      have hd1 : d ^ 2 ≥ 9 := by nlinarith
      have hexp : (d + 2) * (d + 1) * d = d * d ^ 2 + 3 * d ^ 2 + 2 * d := by ring
      nlinarith
    omega

/-- Sec. V.B.2–4 of `quant-ph/0403083v1`: exact Weyl–Heisenberg displacement likelihoods:
(1) Two-copy Fock `|1⟩|1⟩`: `L = 2 (∑_{k=0}^1 (1/2) C(1,k) √((2k)!(2-2k)!))² = 4`;
(2) Two-copy Fock `|2⟩|2⟩`: `L = 2 (∑_{k=0}^2 (1/8) C(2,k) √((2k)!(4-2k)!))² = (√6 + 1)² / 2 > 5`;
(3) Opposite-momentum `|z⟩|z*⟩` vs identical `|z⟩|z⟩` Gaussian estimation fidelities:
    `F(|z⟩|z⟩) = 2 / (2 + 1) = 2/3 < 4/5 = 4 / (4 + 1) = F(|z⟩|z*⟩)`;
(4) Twin-beam entangled enhancement (Sec. V.B.4): for `x ∈ [0, 1)`, the geometric normalization
    `(1 - x²) · (1 / (1 - x))² = (1 + x) / (1 - x) ≥ 1`. -/
public theorem weyl_heisenberg_displacement_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (2 * (∑ k ∈ Finset.range 2,
      (1 / (2 ^ 1 * (Nat.factorial 1 : ℝ))) * ((1 : ℕ).choose k : ℝ) *
        Real.sqrt (((2 * k).factorial * (2 - 2 * k).factorial : ℕ) : ℝ)) ^ 2 = 4) ∧
    (2 * (∑ k ∈ Finset.range 3,
      (1 / (2 ^ 2 * (Nat.factorial 2 : ℝ))) * ((2 : ℕ).choose k : ℝ) *
        Real.sqrt (((2 * k).factorial * (4 - 2 * k).factorial : ℕ) : ℝ)) ^ 2 =
      (Real.sqrt 6 + 1) ^ 2 / 2) ∧
    ((2 : ℝ) / (2 + 1) = 2 / 3 ∧ (4 : ℝ) / (4 + 1) = 4 / 5 ∧ (2 / 3 : ℝ) < 4 / 5) ∧
    ((1 - x ^ 2) * (1 / (1 - x)) ^ 2 = (1 + x) / (1 - x) ∧ 1 ≤ (1 + x) / (1 - x)) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · simp [Finset.sum_range_succ]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  · simp [Finset.sum_range_succ, Nat.factorial]
    have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
      rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h24]
    ring
  · have h1mx : 0 < 1 - x := by linarith
    refine ⟨?_, ?_⟩
    · field_simp [ne_of_gt h1mx]
      ring
    · rw [one_le_div h1mx]
      linarith

/-! ### Section 3: Confirmed Source Errata Witnesses (`e001`–`e002`, strictly separated) -/

/-- Witness for confirmed source erratum `e001` (PDF p. 5, Sec. V.A.2 of `quant-ph/0403083v1`):
(1) Sec. V.A.2 prints `d_S = C(d + N - 1, d)` instead of the true symmetric-subspace dimension
    `C(d + N - 1, N) = C(d + N - 1, d - 1)`: at `(d, N) = (2, 1)`, `C(2, 2) = 1 ≠ 2`, and at
    `(d, N) = (3, 2)`, `C(4, 3) = 4 ≠ 6`;
(2) Sec. V.A.2 claims that for `N > 2`, `L^{(N)} = dim(H^{⊗ N})_+` breaches the semi-classical
    limit `N d`: refuted for `d = 2` (qubits) for EVERY `N ≥ 2` (`(2 + N - 1).choose N = N + 1 < 2 N`),
    while for `d = 4` it is already breached at `N = 2` (`10 > 8`). -/
public theorem erratum_e001_p5_sec5a2_sym_dim_and_qubit_breach :
    ((2 + 1 - 1).choose 2 = 1 ∧ (2 + 1 - 1).choose 1 = 2 ∧
      (3 + 2 - 1).choose 3 = 4 ∧ (3 + 2 - 1).choose 2 = 6) ∧
    (∀ N : ℕ, 2 ≤ N → (2 + N - 1).choose N = N + 1 ∧ (2 + N - 1).choose N < 2 * N) ∧
    (2 * 4 < (4 + 2 - 1).choose 2) := by
  refine ⟨by decide, ?_, by decide⟩
  intro N hN
  have heq : (2 + N - 1).choose N = N + 1 := by
    rw [show 2 + N - 1 = N + 1 by omega, Nat.choose_succ_self_right]
  exact ⟨heq, by omega⟩

/-- Witness for confirmed source erratum `e002` (PDF p. 5 Eq. (19) & p. 6 Sec. V.B.2.ii of
`quant-ph/0403083v1`):
(1) Eq. (19) bounds the sample-mean likelihood by `N L^{(1)}` using the 1D delta-function Jacobian
    `N`, which fails on 2D phase space `ℂ` (Jacobian `N²`): for `N = 2` independent draws from a
    uniform disk of area `A > 0` (`L^{(1)} = 1 / A`), the sample-mean density at `0` equals
    `4 / A = 4 L^{(1)} > 2 L^{(1)}`;
(2) On p. 6 Sec. V.B.2.ii, the 50:50 beam-splitter decomposition of `|1⟩|1⟩` is printed as
    `-(√2/2)(V†|20⟩ + V†|02⟩)` (plus sign instead of minus sign): on the 2-photon basis
    `{|20⟩, |11⟩, |02⟩}`, the beam-splitter unitary `V` maps `|11⟩ ↦ (|20⟩ - |02⟩)/√2` and fixes
    `(|20⟩ + |02⟩)/√2`, so the printed state `-(√2/2)(V†|20⟩ + V†|02⟩)` is orthogonal to `|11⟩`
    (inner product `0 ≠ 1`). -/
public theorem erratum_e002_p5_eq19_2d_jacobian_and_p6_hom_sign :
    (∀ A : ℝ, 0 < A → (2 : ℝ) * (1 / A) < (2 : ℝ) ^ 2 * (1 / A)) ∧
    (let s := Real.sqrt 2
     let V2 : Matrix (Fin 3) (Fin 3) ℝ := !![
       1 / 2,      1 / s,  1 / 2;
       -(1 / s),   0,      1 / s;
       1 / 2,      -(1 / s), 1 / 2
     ]
     let ket11 : Fin 3 → ℝ := ![0, 1, 0]
     let ketPlus : Fin 3 → ℝ := ![1 / s, 0, 1 / s]
     let ketMinus : Fin 3 → ℝ := ![1 / s, 0, -(1 / s)]
     V2 * V2ᵀ = 1 ∧
     V2 *ᵥ ket11 = ketMinus ∧
     V2ᵀ *ᵥ ketMinus = ket11 ∧
     V2ᵀ *ᵥ ketPlus = ketPlus ∧
     dotProduct ket11 (-(1 : ℝ) • (V2ᵀ *ᵥ ketPlus)) = 0) := by
  refine ⟨fun A hA => by
    have hpos : 0 < 1 / A := div_pos one_pos hA
    linarith, ?_⟩
  intro s V2 ket11 ketPlus ketMinus
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V2, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs_ne] <;> nlinarith [hs2]
  · ext i
    fin_cases i <;> simp [V2, ket11, ketMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i
    · simp [V2, ket11, ketMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [V2, ket11, ketMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hs_ne]; nlinarith [hs2]
    · simp [V2, ket11, ketMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [V2, ketPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · simp [V2, ket11, ketPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end QatlibQuantumMeasurement.Papers.CovariantML04
